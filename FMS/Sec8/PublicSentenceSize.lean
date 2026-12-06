module

public import FMS.Sec7.MainTwo
public import FMS.Sec8.PublicSentenceProof

/-!
# Size bounds for the public Nash sentence
-/

@[expose] public section

namespace FMS.Sec8.PublicSentence

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6

variable {k states actions signals rewards entries : ℕ}

/-- The public expansion has polynomial size in the original unary mode bounds. -/
theorem public_expansion_size (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (m : Modes b) (ε : InputNumber) :
    let L := G.inputSize b (fun _ : Fin 1 => ε)
    (G.publicInput b m).inputSize (fun _ => 1) (publicNumbers ε) +
      stateCount (states := publicStates k states signals b) (signals := publicStates k states signals b)
        (fun _ : Fin k => 1) + 1 ≤
      (13 * (k + 3) * 3 + 2 * k + 6) * (L + 1) ^ (2 * (3 * k + 2) + (k + 1) * (2 * k + 1)) := by
  let L := G.inputSize b (fun _ : Fin 1 => ε)
  let M := L + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  have hGame : G.gameSize ≤ L := by
    unfold L GameInput.inputSize
    omega
  have hd : k + states + actions + signals + rewards + entries + G.precision ≤ G.gameSize := by
    unfold GameInput.gameSize
    omega
  have hB (i : Fin k) : b i ≤ M := by
    have h := FMS.Sec7.le_boundSum b i
    unfold M L GameInput.inputSize
    omega
  have hProd : (∏ i, b i) ≤ M ^ k := by
    simpa using (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hB i))
  have hMax : publicModeBound b ≤ M := Finset.sup_le fun i _ => hB i
  have hSig : (∏ _ : Fin k, signals) ≤ M ^ k := by
    simpa using (Nat.pow_le_pow_left (show signals ≤ M by omega) k)
  have hA : publicActions actions b ≤ M ^ 2 := by
    simpa only [publicActions, pow_two] using Nat.mul_le_mul (show actions ≤ M by omega) hMax
  have hN : publicStates k states signals b ≤ M ^ (2 * k + 1) := by
    calc
      _ ≤ M * (M ^ k * M ^ k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hSig hProd)
      _ = _ := by rw [← pow_add, ← pow_succ']; congr 1; omega
  have hE : publicEntries k signals entries b ≤ M ^ (3 * k + 1) := by
    calc
      _ ≤ M * ((M ^ k * M ^ k) * M ^ k) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hSig hProd) (Nat.pow_le_pow_left hMax k))
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
  have hSC : stateCount (states := publicStates k states signals b)
      (signals := publicStates k states signals b) (fun _ : Fin k => 1) ≤
      M ^ ((k + 1) * (2 * k + 1)) := by
    simp only [stateCount, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow,
      one_mul, ← pow_succ']
    exact (Nat.pow_le_pow_left hN (k + 1)).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  let j := 3 * k + 2
  let X := M ^ j
  have hj : 2 ≤ j := by omega
  have hX : 1 ≤ X := Nat.one_le_pow _ _ hM
  have hMX : M ≤ X := by simpa using Nat.pow_le_pow_right hM (show 1 ≤ j by omega)
  have hAX := hA.trans (Nat.pow_le_pow_right hM hj)
  have hNX := hN.trans (Nat.pow_le_pow_right hM (show 2 * k + 1 ≤ j by omega))
  have hEX := hE.trans (Nat.pow_le_pow_right hM (show 3 * k + 1 ≤ j by omega))
  have hGS := gameSize_publicInput_le G b m
  have hCost : (G.publicInput b m).gameSize ≤ (k + 3) * 3 * 13 * X ^ 2 := by
    refine hGS.trans ?_
    calc
      _ ≤ (k + 3) * (3 * X) * (13 * X) := by
        gcongr <;> omega
      _ = _ := by ring
  have hNum : ε.bitSize ≤ L := by
    unfold L GameInput.inputSize
    simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero]
    omega
  have hInput : (G.publicInput b m).inputSize (fun _ => 1) (publicNumbers ε) =
      (G.publicInput b m).gameSize + 2 * k + 3 + ε.bitSize := by
    simp [GameInput.inputSize, publicNumbers, decisionNumbers, InputNumber.bitSize]
    omega
  have hJ : 2 * j ≤ 2 * (3 * k + 2) + (k + 1) * (2 * k + 1) := Nat.le_add_right _ _
  let power := M ^ (2 * (3 * k + 2) + (k + 1) * (2 * k + 1))
  have hPower : 1 ≤ power := Nat.one_le_pow _ _ hM
  have hXP : X ^ 2 ≤ power := by
    rw [show X ^ 2 = M ^ (2 * j) by change (M ^ j) ^ 2 = _; rw [← pow_mul, Nat.mul_comm]]
    exact Nat.pow_le_pow_right hM hJ
  have hMP : M ≤ power := by simpa using Nat.pow_le_pow_right hM (show
    1 ≤ 2 * (3 * k + 2) + (k + 1) * (2 * k + 1) by omega)
  have hNP := hSC.trans (Nat.pow_le_pow_right hM
    (Nat.le_add_left ((k + 1) * (2 * k + 1)) (2 * (3 * k + 2))))
  change _ + _ + 1 ≤ (13 * (k + 3) * 3 + 2 * k + 6) * power
  rw [hInput]
  calc
    _ ≤ (k + 3) * 3 * 13 * power + (2 * k + 3) * power + 2 * power + power := by
      have hcost := hCost.trans (Nat.mul_le_mul_left _ hXP)
      have hconstant := Nat.mul_le_mul_left (2 * k + 3) hPower
      simp only [Nat.mul_one] at hconstant
      omega
    _ = _ := by ring


section Matrix

variable (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
  (hb : ∀ i, 0 < b i) (ε : InputNumber)

private theorem public_matrix_degree :
    (G.publicNashMatrix b hb ε).degree ≤ max 3 (2 * k + 2) := by
  rw [public_matrix_eq]
  exact StartFamily.family_matrix_degree (G.publicBase b hb) b hb ε _ _

private theorem public_sentence_size_aux (hb : ∀ i, 0 < b i) {P : ℕ}
    (H : ∀ m, CoreBounds (G.publicInput b m) (publicNumbers ε) (fun _ => 1) P)
    (hbP : ∀ i, b i ≤ P) (hProd : (∏ i, b i) ≤ P) :
    (G.publicNashSentence b ε).size ≤ 40000000 * P ^ 10 := by
  rw [publicNashSentence, dite_eq_left hb, public_matrix_eq]
  exact StartFamily.family_sentence_size (G.publicBase b hb) b ε _ _ hb H hbP hProd

private theorem public_size_poly (k : ℕ) : ∃ C e : ℕ,
    ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (ε : InputNumber),
      (G.publicNashSentence b ε).size ≤ C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e := by
  let K := 13 * (k + 3) * 3 + 2 * k + 6
  let d := 2 * (3 * k + 2) + (k + 1) * (2 * k + 1)
  refine ⟨40000000 * K ^ 50, d * 50, ?_⟩
  intro states actions signals rewards entries G b ε
  let M := G.inputSize b (fun _ : Fin 1 => ε) + 1
  let Q := K * M ^ d
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hM : 1 ≤ M := Nat.succ_pos _
  have hD : k ≤ d := by dsimp only [d]; omega
  have hQ : 1 ≤ Q := Nat.mul_pos hK (Nat.one_le_pow _ _ hM)
  have hMQ : M ≤ Q := by
    calc
      M = M ^ 1 := by simp
      _ ≤ M ^ d := Nat.pow_le_pow_right hM (by dsimp only [d]; omega)
      _ ≤ Q := by change _ ≤ K * _; exact Nat.le_mul_of_pos_left _ hK
  by_cases hb : ∀ i, 0 < b i
  · let m₀ : Modes b := fun i => ⟨0, hb i⟩
    let P := ((G.publicInput b m₀).inputSize (fun _ => 1) (publicNumbers ε) +
      stateCount (states := publicStates k states signals b) (signals := publicStates k states signals b)
        (fun _ : Fin k => 1) + 1) ^ 5
    have hCore (m : Modes b) : CoreBounds (G.publicInput b m) (publicNumbers ε) (fun _ => 1) P :=
      coreBounds _ _ _
    have hp : P ≤ Q ^ 5 := Nat.pow_le_pow_left (public_expansion_size G b m₀ ε) 5
    have hMode (i : Fin k) : b i ≤ M := by
      have h := FMS.Sec7.le_boundSum b i
      unfold M GameInput.inputSize
      omega
    have hModeProd : (∏ i, b i) ≤ M ^ k := by
      simpa using (Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => hMode i))
    have hMQ5 : M ≤ Q ^ 5 := hMQ.trans (Nat.le_self_pow (by decide) _)
    have hMk : M ^ k ≤ Q ^ 5 := (Nat.pow_le_pow_right hM hD).trans
      ((Nat.le_mul_of_pos_left _ hK).trans (Nat.le_self_pow (by decide) _))
    have hm (m : Modes b) : CoreBounds (G.publicInput b m) (publicNumbers ε) (fun _ => 1) (Q ^ 5) := by
      exact (hCore m).mono hp
    have hSize := public_sentence_size_aux G b ε hb hm
      (fun i => (hMode i).trans hMQ5) (hModeProd.trans hMk)
    refine hSize.trans_eq ?_
    change 40000000 * ((K * M ^ d) ^ 5) ^ 10 =
      (40000000 * K ^ 50) * M ^ (d * 50)
    rw [← pow_mul (K * M ^ d) 5 10]
    change 40000000 * (K * M ^ d) ^ 50 = _
    rw [mul_pow, ← pow_mul M d 50, ← Nat.mul_assoc]
  · rw [publicNashSentence, dite_eq_right hb]
    change (existsForall (e := 0) (u := 0) .falsity).size ≤ _
    have h := Nat.one_le_pow (d * 50) M hM
    have h' := Nat.one_le_pow 50 K hK
    change 4 ≤ (40000000 * K ^ 50) * M ^ (d * 50)
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ h)

end Matrix

/-- Fixed-player size, degree and alternation bounds for the cleared public Nash sentence. -/
theorem public_sentence_bounds (k : ℕ) : ∃ C e : ℕ,
    ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.publicNashSentence b ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
      p.altDepth ≤ 2 := by
  obtain ⟨C, e, hSize⟩ := public_size_poly k
  refine ⟨4 * (C + 1) ^ 2, 2 * e, ?_⟩
  intro states actions signals rewards entries G b ε
  let p := G.publicNashSentence b ε
  let M := G.inputSize b (fun _ : Fin 1 => ε) + 1
  let T := M ^ e
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h := hSize G b ε
  change p.size ≤ C * T at h
  have hdeg : p.matrixDegree ≤ max 3 (2 * k + 2) := by
    dsimp only [p]
    rw [publicNashSentence]
    split
    · change (_ : QFMatrix _).degree ≤ _
      apply deg_relabel
      exact public_matrix_degree _ _ _ _
    · change (QFMatrix.falsity : QFMatrix (0 + 0 + 0)).degree ≤ _
      exact deg_falsity
  have halt : p.altDepth ≤ 2 := by
    dsimp only [p]
    rw [publicNashSentence]
    split <;> apply altDepth_existsForall
  have hsize : p.clearDenominators.size ≤ (2 * C + 1) * C * T ^ 2 := by
    refine p.size_clearDenominators_le.trans ?_
    calc
      _ ≤ ((2 * C + 1) * T) * (C * T) := Nat.mul_le_mul (by rw [Nat.add_mul, Nat.mul_assoc]; omega) h
      _ = _ := by ring
  have hcoef : 3 * p.size + 1 ≤ (3 * C + 1) * T := by rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hB : (3 * C + 1) * T ≤ 4 * (C + 1) ^ 2 * T ^ 2 :=
    Nat.mul_le_mul (by nlinarith) (Nat.le_self_pow (by decide) _)
  have hcomp : p.size ≤ 4 * (C + 1) ^ 2 * T ^ 2 := by omega
  have heq : T ^ 2 = M ^ (2 * e) := by
    change (M ^ e) ^ 2 = _
    rw [← pow_mul, Nat.mul_comm]
  change p.clearDenominators.size ≤ 4 * (C + 1) ^ 2 * M ^ (2 * e) ∧ _
  rw [← heq]
  exact ⟨hsize.trans (Nat.mul_le_mul_right _ (by nlinarith)),
    p.integerCoefficients_clearDenominators, p.matrixBounds_clearDenominators hcomp hdeg
      (hcoef.trans hB), by simpa using halt⟩

end FMS.Sec8.PublicSentence

end
