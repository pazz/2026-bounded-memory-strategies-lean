module

public import FMS.Defs.Applications.ParitySentence
public import FMS.Sec6.SentenceSize

/-! Shape bounds for the support and reward occurrence constraints of §8.1. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FMS.Sec8.TailSize

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {n : ℕ}

/-! ### Shape helpers -/

theorem qshape_allOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (allOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [qshape_allOf_cons, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem qshape_anyOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (anyOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp [anyOf, qshape]
  | cons p ps ih =>
    have e : qshape (anyOf (p :: ps)) = 1 + qshape p + qshape (anyOf ps) := rfl
    rw [e, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem qshape_anyOf_ofFn_le {d : ℕ} (f : Fin d → QFMatrix n) (B : ℕ)
    (h : ∀ i, qshape (f i) ≤ B) : qshape (anyOf (List.ofFn f)) ≤ 1 + d * (1 + B) := by
  have := qshape_anyOf_le (List.ofFn f) B (fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i)
  simpa using this

/-- One nesting level: `1 + d(1 + B) ≤ (c+2) m^(j+1)` when `d ≤ m` and `B ≤ c m^j`. -/
theorem step_le {d m c j B : ℕ} (hd : d ≤ m) (hm : 1 ≤ m) (hB : B ≤ c * m ^ j) :
    1 + d * (1 + B) ≤ (c + 2) * m ^ (j + 1) := by
  have h1 : 1 ≤ m ^ (j + 1) := Nat.one_le_pow _ _ hm
  have h2 : m ≤ m ^ (j + 1) := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
  have h3 : d * (1 + B) ≤ m * (1 + c * m ^ j) := Nat.mul_le_mul hd (by omega)
  have h4 : m * (1 + c * m ^ j) = m + c * m ^ (j + 1) := by ring
  nlinarith

theorem pow_le_pow_of_le' {m a b : ℕ} (hm : 1 ≤ m) (h : a ≤ b) : m ^ a ≤ m ^ b :=
  Nat.pow_le_pow_right hm h

@[simp] theorem qshape_isOne (f : Fin n) : qshape (isOne f) = 14 := by
  simp [isOne]
@[simp] theorem qshape_isZero (f : Fin n) : qshape (isZero f) = 13 := by
  simp [isZero]

theorem qshape_boolFlag (g : QFMatrix n) (f : Fin n) :
    qshape (boolFlag g f) = 31 + 2 * qshape g := by
  simp [boolFlag]; ring

theorem qshape_present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R) :
    qshape (tw.present x y ρ) = 13 := by
  simp [TailWitness.present]

theorem allOf_step {d m c j : ℕ} (f : Fin d → QFMatrix n) (hd : d ≤ m) (hm : 1 ≤ m)
    (h : ∀ i, qshape (f i) ≤ c * m ^ j) : qshape (allOf (List.ofFn f)) ≤ (c + 2) * m ^ (j + 1) :=
  (qshape_allOf_ofFn_le f _ h).trans (step_le hd hm le_rfl)

/-! ### The pieces of the tail formula -/

section Pieces

variable {N R m : ℕ} (tw : TailWitness N R n) (hN : N ≤ m) (hR : R ≤ m) (hm : 1 ≤ m)
include hN hR hm

theorem qshape_closure : qshape (closureConstraints tw) ≤ 200 * m ^ 4 := by
  have hL : closureRounds N ≤ m := (Nat.size_le.2 N.lt_two_pow_self).trans hN
  have hbase : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      if x = y then isOne (tw.reach 0 x y)
      else boolFlag (anyOf (List.ofFn fun ρ => tw.present x y ρ)) (tw.reach 0 x y)))) ≤
      (61 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun x => allOf_step _ hN hm fun y => ?_
    have hany := qshape_anyOf_ofFn_le (fun ρ => tw.present x y ρ) 13
      (fun ρ => (qshape_present tw x y ρ).le)
    split_ifs
    · simp only [qshape_isOne, pow_one]; omega
    · rw [qshape_boolFlag, pow_one]
      have : R * (1 + 13) ≤ m * 14 := Nat.mul_le_mul hR le_rfl
      omega
  have hround : qshape (allOf (List.ofFn fun s : Fin (closureRounds N) =>
      allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun z : Fin N =>
        boolFlag (anyOf (List.ofFn fun y : Fin N =>
            .conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))))
          (tw.reach s.succ x z))))) ≤ (93 + 2 + 2 + 2) * m ^ (1 + 1 + 1 + 1) := by
    refine allOf_step _ hL hm fun s => allOf_step _ hN hm fun x => allOf_step _ hN hm fun z => ?_
    rw [qshape_boolFlag, pow_one]
    have hany := qshape_anyOf_ofFn_le (fun y : Fin N =>
      QFMatrix.conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))) 29
      (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have e3 : m ^ 3 ≤ m ^ 4 := pow_le_pow_of_le' hm (by omega)
  have e1 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have f3 : m ^ (1 + 1 + 1) = m ^ 3 := rfl
  have f4 : m ^ (1 + 1 + 1 + 1) = m ^ 4 := rfl
  rw [closureConstraints, qshape_conj]
  omega

theorem qshape_component : qshape (componentConstraints tw) ≤ 400 * m ^ 3 := by
  have ha : qshape (allOf (List.ofFn fun x : Fin N =>
      boolFlag (allOf (List.ofFn fun y : Fin N =>
          .imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))))
        (tw.bottom x))) ≤ (93 + 2) * m ^ (1 + 1) := by
    refine allOf_step _ hN hm fun x => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_allOf_ofFn_le (fun y : Fin N =>
      QFMatrix.imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))) 29 (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have hb : qshape (allOf (List.ofFn fun y : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun z => tw.present y z ρ)) (tw.out y ρ)))) ≤
      (61 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun y => allOf_step _ hR hm fun ρ => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_anyOf_ofFn_le (fun z => tw.present y z ρ) 13
      (fun z => (qshape_present tw y z ρ).le)
    have : N * (1 + 13) ≤ m * 14 := Nat.mul_le_mul hN le_rfl
    omega
  have hc : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun y : Fin N =>
          .conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))))
        (tw.occ x ρ)))) ≤ (93 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun x => allOf_step _ hR hm fun ρ => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_anyOf_ofFn_le (fun y : Fin N =>
      QFMatrix.conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))) 29 (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have e2 : m ^ 2 ≤ m ^ 3 := pow_le_pow_of_le' hm (by omega)
  have e1 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have f2 : m ^ (1 + 1) = m ^ 2 := rfl
  have f3 : m ^ (1 + 1 + 1) = m ^ 3 := rfl
  rw [componentConstraints, qshape_allOf_cons, qshape_allOf_cons, qshape_allOf_cons,
    qshape_allOf_nil]
  omega

end Pieces

theorem pshape_sum_le (ps : List (SparsePoly n)) (B : ℕ) (h : ∀ p ∈ ps, pshape p ≤ B) :
    pshape (sum ps) ≤ 1 + ps.length * B := by
  have h1 := pshape_sum ps
  have h2 := sum_map_le ps pshape B h
  omega

section GamePieces

variable {k states actions signals rewards entries extra : ℕ}
  (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
  {m : ℕ} (hR : rewards ≤ m) (hm : 1 ≤ m)
include hR hm

theorem qshape_labelConstraints (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n)
    (hN : GameInput.stateCount (states := states) (signals := signals) b ≤ m)
    (hE : entries ≤ m) (hk : k ≤ m) :
    qshape (G.labelConstraints numbers b hb player x c tw) ≤ 23 * m ^ 5 := by
  unfold GameInput.labelConstraints
  refine allOf_step (c := 21) (j := 4) _ hN hm fun src => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm src = q
  obtain ⟨v, mm, s⟩ := q
  refine allOf_step (c := 19) (j := 3) _ hN hm fun dst => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm dst = q'
  obtain ⟨v', mm', s'⟩ := q'
  refine allOf_step (c := 17) (j := 2) _ hR hm fun ρ => ?_
  simp only [qshape_eq, pshape_var]
  have hp := pshape_outcomes (G.labelOutcomes player v v' s' ρ)
    (fun t => c (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
      [x i (actionIndex (s i) (mm i) ((G.entry t).action i)),
        x i (updateIndex (s i) (mm i) ((G.entry t).action i) (mm' i))]).flatten)
    (fun _ => 1) (1 + 2 * k) (fun _ => rfl)
    (fun t => by simp only [List.length_cons, length_flatten_pairs]; omega)
  have hl : (G.labelOutcomes player v v' s' ρ).length ≤ entries :=
    (List.length_filter_le _ _).trans (by simp)
  have e1 : (G.labelOutcomes player v v' s' ρ).length * (5 + (1 + 2 * k)) ≤ m * (6 + 2 * m) :=
    Nat.mul_le_mul (hl.trans hE) (by omega)
  have e2 : m * (6 + 2 * m) = 6 * m + 2 * m ^ 2 := by ring
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  omega

end GamePieces

end FMS.Sec8.TailSize

end
