module

public import FMS.Sec8.TailSize
public import FMS.Sec8.BlockBestResponse
public import FMS.Defs.Applications.WeightedELSentence

@[expose] public section

namespace FMS.Sec8.WeightedELSize

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6 TailSize

variable {n : ℕ}

private theorem term_size_le (C : WELCondition) {t : ℚ × LabelFormula ℚ} (h : t ∈ C.terms) :
    ratBits t.1 + t.2.bitSize ratBits ≤ C.size := by
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

private theorem length_le_size (C : WELCondition) : C.length ≤ C.size := by
  cases C with
  | mk terms =>
    change terms.length ≤ (terms.map _).sum
    induction terms with
    | nil => simp
    | cons term terms ih =>
      have h : 1 ≤ term.2.bitSize ratBits := by cases term.2 <;> simp [LabelFormula.bitSize] <;> omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem padded_term_bounds (C : WELCondition) (i : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (hC : C.size ≤ m) :
    (C.termAt i).2.size ≤ m ∧ (C.termAt i).1.num.natAbs.size + (C.termAt i).1.den.size ≤ m := by
  by_cases hi : i < C.terms.length
  · have he : C.termAt i = C.terms[i] := (List.getElem_eq_getD (h := hi) (0, .ff)).symm
    have h := term_size_le C (List.getElem_mem (l := C.terms) hi)
    have hf := LabelFormula.size_le_bitSize ratBits C.terms[i].2
    rw [he]
    simp only [ratBits, InputNumber.bitSize] at h
    omega
  · have he : C.termAt i = (0, .ff) := by simp [WELCondition.termAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : C.terms.length ≤ i)]
    simp [he, LabelFormula.size, hm]

private theorem qshape_labelMatrix {α : Type} (atom : α → QFMatrix n) (M : ℕ)
    (h : ∀ x, qshape (atom x) ≤ M) (φ : LabelFormula α) :
    qshape (labelMatrix atom φ) ≤ φ.size * (M + 1) := by
  induction φ <;> simp only [labelMatrix, LabelFormula.size, qshape]
  all_goals first | exact (h _).trans (by omega) | nlinarith

variable {k states actions signals rewards entries extra : ℕ}
  (G : GameInput k states actions signals rewards entries)

private theorem qshape_welAtom {N m : ℕ} (tw : TailWitness N rewards n) (u : Fin N) (q : ℚ)
    (hR : rewards ≤ m) (hm : 1 ≤ m) :
    qshape (G.welAtom tw u q) ≤ 16 * m := by
  unfold GameInput.welAtom
  refine (qshape_anyOf_le _ 14 ?_).trans ?_
  · intro p hp
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hp
    simp
  · rw [List.length_map]
    have hlen : (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ =>
        (G.reward ρ).value = q)).length ≤ m := (List.length_filter_le _ _).trans (by simpa)
    omega

private theorem qshape_welSatConstraints {N ℓ m : ℕ} (ww : WELWitness N rewards ℓ n)
    (C : WELCondition) (hN : N ≤ m) (hℓ : ℓ ≤ m) (hR : rewards ≤ m)
    (hm : 1 ≤ m) (hC : C.size ≤ m) :
    qshape (G.welSatConstraints C ww) ≤ 69 * m ^ 4 := by
  unfold GameInput.welSatConstraints
  refine allOf_step (c := 67) (j := 3) _ hN hm fun u =>
    allOf_step (c := 65) (j := 2) _ hℓ hm fun i => ?_
  have hf := qshape_labelMatrix (G.welAtom ww.tail u) (16 * m)
    (fun q => qshape_welAtom G ww.tail u q hR hm) (C.termAt i).2
  have hmul := Nat.mul_le_mul_right (16 * m + 1) (padded_term_bounds C i hm hC).1
  rw [qshape_boolFlag]
  nlinarith

private theorem qshape_welComponentValue {N R ℓ m : ℕ} (ww : WELWitness N R ℓ n)
    (C : WELCondition) (hℓ : ℓ ≤ m) (hm : 1 ≤ m) (hC : C.size ≤ m) (u : Fin N) :
    qshape (welComponentValue C ww u) ≤ 20 * m ^ 2 := by
  have hp := pshape_sum_le (List.ofFn fun i : Fin ℓ => monomial (C.termAt i).1 [ww.sat u i])
    (5 + m) (fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have h := (padded_term_bounds C i hm hC).2
      simp only [pshape_monomial, List.length_cons, List.length_nil]
      omega)
  simp only [List.length_ofFn] at hp
  have hmul := Nat.mul_le_mul_right (5 + m) hℓ
  simp only [welComponentValue, qshape_eq, pshape_var]
  nlinarith

/-- First-step constraints have polynomial shape whenever the bottom-state constraints do. -/
theorem qshape_valueConstraintsWith {N R m : ℕ} (tw : TailWitness N R n)
    (cvM : Fin N → QFMatrix n) (hN0 : 0 < N) (y : Fin n)
    (hN : N ≤ m) (hR : R ≤ m) (hm : 1 ≤ m)
    (hcv : ∀ x, qshape (cvM x) ≤ 100 * m ^ 2) :
    qshape (valueConstraintsWith cvM hN0 tw y) ≤ 200 * m ^ 3 := by
  have hsum : ∀ x : Fin N, pshape (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
      monomial 1 [tw.lab x z ρ, tw.value z]))) ≤ 1 + N * (1 + R * 8) := by
    intro x
    refine (pshape_sum_le _ (1 + R * 8) fun p hp => ?_).trans (by simp)
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hp
    refine (pshape_sum_le _ 8 fun q hq => ?_).trans (by simp)
    obtain ⟨ρ, rfl⟩ := List.mem_ofFn.mp hq
    simp
  have hrow : ∀ x : Fin N, qshape (ExFOR.casesOn (isOne (tw.bottom x))
      (cvM x) (eq (var (tw.value x)) (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
        monomial 1 [tw.lab x z ρ, tw.value z]))))) ≤ 160 * m ^ 2 := by
    intro x
    have h1 := hcv x
    have h2 := hsum x
    have e1 : N * (1 + R * 8) ≤ m * (1 + m * 8) := Nat.mul_le_mul hN (by omega)
    have e2 : m * (1 + m * 8) = m + 8 * m ^ 2 := by ring
    have hm2 : m ≤ m ^ 2 := by nlinarith
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    simp only [qshape_casesOn, qshape_isOne, qshape_eq, pshape_var]
    omega
  have hall := allOf_step _ hN hm hrow
  have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  simp only [valueConstraintsWith, qshape_conj, qshape_eq, pshape_var]
  change _ ≤ 162 * m ^ 3 at hall
  omega

/-- Width, degree and shape bounds at the scale including the weighted conditions. -/
theorem welBlock_bounds (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (cond : Fin k → WELCondition) :
    GBR.BlockBounds G b (G.welBlock cond b)
      ((G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b +
        ∑ j, (cond j).size + 1) ^ 5) := by
  let N := GameInput.stateCount (states := states) (signals := signals) b
  let m := G.inputSize b numbers + N + ∑ j, (cond j).size + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hN : N + 1 ≤ m := by dsimp [m]; omega
  have hgame : k + rewards + entries ≤ G.inputSize b numbers := by
    unfold GameInput.inputSize GameInput.gameSize
    omega
  have hR : rewards + 1 ≤ m := by dsimp [m]; omega
  have hE : entries ≤ m := by dsimp [m]; omega
  have hk : k ≤ m := by dsimp [m]; omega
  have hsize j : (cond j).size ≤ m :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (cond i).size) (Finset.mem_univ j)).trans
      (by dsimp [m]; omega)
  have hℓ : welTermCount cond ≤ m :=
    Finset.sup_le fun j _ => (length_le_size (cond j)).trans (hsize j)
  have hp2 : m ^ 2 ≤ m ^ 5 := Nat.pow_le_pow_right hm (by omega)
  have hp3 : m ^ 3 ≤ m ^ 5 := Nat.pow_le_pow_right hm (by omega)
  have hp4 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right hm (by omega)
  have hp5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  refine ⟨?_, ?_, ?_⟩
  · have h := welWitnessWidth_le N rewards (welTermCount cond)
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hN 3) hR
    have h2 := Nat.mul_le_mul (hN.trans' (Nat.le_succ _)) hℓ
    change welWitnessWidth N rewards _ ≤ 11 * m ^ 5
    rw [show 6 * (N + 1) ^ 3 * (rewards + 1) = 6 * ((N + 1) ^ 3 * (rewards + 1)) by ring] at h
    rw [show m ^ 3 * m = m ^ 4 by ring] at h1
    rw [show m * m = m ^ 2 by ring] at h2
    omega
  · intro n extra num hb i x y w c
    exact (G.welPayoffConstraints_degree_le cond num b hb i x y w c).trans
      (max_le_max (by omega) (by omega))
  · intro n extra num hb i x y w c
    let ww := welWitnessAt w
    have hl := qshape_labelConstraints G num (m := m) (by omega) hm b hb i x c ww.tail
      (by omega) hE hk
    have hr := qshape_closure ww.tail (m := m) (by omega) (by omega) hm
    have hc := qshape_component ww.tail (m := m) (by omega) (by omega) hm
    have hs := qshape_welSatConstraints G ww (cond i) (by omega) hℓ (by omega) hm (hsize i)
    have hv := qshape_valueConstraintsWith ww.tail (welComponentValue (cond i) ww)
      (G.stateCount_pos b hb) y (by omega) (by omega) hm
      (fun u => (qshape_welComponentValue ww (cond i) hℓ hm (hsize i) u).trans (by omega))
    change qshape (G.welPayoffConstraints cond num b hb i x y w c) ≤ 4000 * m ^ 5
    simp only [GameInput.welPayoffConstraints, qshape_allOf_cons, qshape_allOf_nil]
    dsimp [ww] at hl hr hc hs hv
    omega

end FMS.Sec8.WeightedELSize

end
