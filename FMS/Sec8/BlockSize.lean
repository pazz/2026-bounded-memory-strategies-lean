module

public import FMS.Sec8.BlockBestResponse

@[expose] public section

namespace FMS.Sec8.BlockSize

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries extra : ℕ}

/-- The usual sentence bounds remain valid when the scale is enlarged. -/
theorem coreBounds_mono (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) {M M' : ℕ}
    (h : M ≤ M') (core : CoreBounds G numbers b M) : CoreBounds G numbers b M' :=
  ⟨core.one_le.trans h, core.k_le.trans h,
    core.C_le.trans (Nat.mul_le_mul_left _ h), core.X_le.trans h,
    core.W_le.trans (Nat.mul_le_mul_left _ h), fun i => (core.sw_le i).trans h,
    core.qconst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)),
    fun i => (core.qstrat i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)),
    fun hb j n x y w c => (core.qpay hb j n x y w c).trans (Nat.mul_le_mul_left _ h)⟩

/-- The chain-state term in the scale is bounded polynomially in the enlarged input. -/
theorem scale_le (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (numbers : Fin extra → InputNumber) (additionalSize : ℕ) :
    30000000 * ((G.inputSize b numbers +
        GameInput.stateCount (states := states) (signals := signals) b + additionalSize + 1) ^ 5) ^ 8 ≤
      (30000000 * 2 ^ 40) *
        (G.inputSize b numbers + additionalSize + 1) ^ (40 * (2 * k + 1)) := by
  set L := G.inputSize b numbers + additionalSize
  have hN : GameInput.stateCount (states := states) (signals := signals) b ≤
      (L + 1) ^ (2 * k + 1) :=
    (stateCount_le G b numbers).trans (Nat.pow_le_pow_left (by dsimp [L]; omega) _)
  have hL : L + 1 ≤ (L + 1) ^ (2 * k + 1) := by
    nth_rw 1 [← pow_one (L + 1)]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : G.inputSize b numbers +
      GameInput.stateCount (states := states) (signals := signals) b + additionalSize + 1 ≤
      2 * (L + 1) ^ (2 * k + 1) := by dsimp [L] at *; omega
  rw [← pow_mul, mul_assoc]
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm _).trans (le_of_eq ?_))
  rw [mul_pow, ← pow_mul]
  ring_nf

theorem nashSentence_size_le (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) {M : ℕ}
    (core : CoreBounds G (decisionNumbers θ ε) b M) (bounds : GBR.BlockBounds G b P M) :
    (G.nashSentenceWith b P θ ε).size ≤ 30000000 * M ^ 8 := by
  have hP := core.one_le
  rw [GameInput.nashSentenceWith]
  split_ifs with hb
  · refine (size_existsForall_le _).trans ?_
    simp only [qshape_conj, qshape_relabel]
    have p12 : M ^ 1 ≤ M ^ 2 := pow_le_pow_of_one_le hP (by omega)
    have p1 : M ^ 1 = M := pow_one M
    refine nash_arith hP core.k_le ?_ ?_ core.qconst (le_refl _)
      (qshape_allOf_ofFn_le _ _ fun i => ?_)
    · have hW := bounds.width_le
      have := Nat.mul_le_mul core.k_le (show 1 + P.width ≤ 1 + 11 * M by omega)
      have e : M * (1 + 11 * M) = M + 11 * M ^ 2 := by ring
      have := core.C_le
      have := core.X_le
      omega
    · have := sum_le_card_mul (fun i => stratWidth signals (b i) actions +
          (1 + P.width))
        (13 * M) (fun i => by have := core.sw_le i; have := bounds.width_le; omega)
      have := Nat.mul_le_mul_right (13 * M) core.k_le
      have e : M * (13 * M) = 13 * M ^ 2 := by ring
      omega
    · refine (qshape_player_le (s := 328125 * M ^ 5) (p := 4000 * M) _ _ _ _ _
        (by rw [qshape_relabel]; exact core.qstrat i)
        (by rw [qshape_relabel]; exact core.qstrat i) (bounds.qshape_le _ hb i _ _ _ _)
        (bounds.qshape_le _ hb i _ _ _ _)).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 M hP
    omega

theorem thresholdSentence_size_le (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) {M : ℕ}
    (core : CoreBounds G (decisionNumbers θ ε) b M) (bounds : GBR.BlockBounds G b P M) :
    (G.thresholdSentenceWith b P θ ε).size ≤ 30000000 * M ^ 8 := by
  have hP := core.one_le
  rw [GameInput.thresholdSentenceWith]
  split_ifs with hb
  · refine (size_existsForall_le _).trans (threshold_arith hP ?_ ?_ ?_)
    · have := core.C_le; have := core.sw_le 0; omega
    · have := core.sw_le 1; have := bounds.width_le; omega
    · have p25 : M ^ 2 ≤ M ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p15 : M ^ 1 ≤ M ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p1 : M ^ 1 = M := pow_one M
      refine (qshape_player_le (s := 328125 * M ^ 5 + 15625 * M ^ 2)
        (p := 328125 * M ^ 5 + 4000 * M) _ _ _ _ _
        (by rw [qshape_relabel]; have := core.qconst; omega)
        (by rw [qshape_relabel]; have := core.qstrat 1; omega)
        (by rw [qshape_relabel]; have := core.qstrat 0; omega)
        (le_trans (bounds.qshape_le _ hb 0 _ _ _ _) (by omega))).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', pshape_monomial, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      have h1 : (-1 : ℚ).num.natAbs.size = 1 := by simp
      have h2 : (-1 : ℚ).den.size = 1 := by simp
      rw [h1, h2]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 M hP
    omega

/-! ### Degree -/

theorem nashSentence_matrixDegree (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) {M : ℕ}
    (bounds : GBR.BlockBounds G b P M) :
    (G.nashSentenceWith b P θ ε).matrixDegree ≤ max 3 (2 * k + 2) := by
  rw [GameInput.nashSentenceWith]
  split_ifs with hb
  · refine (matrixDegree_existsForall _).trans ?_
    apply deg_conj (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
    apply deg_allOf_ofFn
    intro i
    refine deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
      (deg_allOf_cons (bounds.degree_le (decisionNumbers θ ε) hb i _ _ _ _)
        (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
          (by omega))) (bounds.degree_le (decisionNumbers θ ε) hb i _ _ _ _))
          (deg_le (pdeg_var (by omega)) (pdeg_sum_cons (pdeg_var (by omega))
            (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)))) deg_allOf_nil))
  · exact (matrixDegree_existsForall _).trans deg_falsity

theorem thresholdSentence_matrixDegree (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) {M : ℕ}
    (bounds : GBR.BlockBounds G b P M) :
    (G.thresholdSentenceWith b P θ ε).matrixDegree ≤ 6 := by
  rw [GameInput.thresholdSentenceWith]
  split_ifs with hb
  · refine (matrixDegree_existsForall _).trans ?_
    refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
      (deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
        (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
          (by omega))) (bounds.degree_le (decisionNumbers θ ε) hb 0 _ _ _ _))
          (deg_le (pdeg_sum_cons (pdeg_var (by omega)) (pdeg_sum_cons
            (pdeg_monomial (by simp)) pdeg_sum_nil)) (pdeg_var (by omega)))) deg_allOf_nil))
  · exact (matrixDegree_existsForall _).trans deg_falsity

end FMS.Sec8.BlockSize

end
