module

public import FMS.Sec8.MemorylessSentence
public import FMS.Sec6.SentenceSize

/-!
# Corollary 8.7(1): size, degree and blocks of the memoryless-optimality sentence

* `qshape_shapleyConstraints`: the Shapley block has shape at most `250 m⁴` when the states,
  actions and entries are at most `m`; its degree is at most `4` (`degree_shapleyConstraints`).
* `sentence_size_le`: with the scale `P = (L + N + 1)^5` of `Sec6.coreBounds` (`L` the input
  size at memory bound one, `N` the number of states of the induced chain), the sentence has size
  at most `K P⁸` for an absolute `K`; `Sec6.scale_le` turns this into a polynomial in `L`.
* `sentence_matrixDegree`: matrix degree at most `6` (the payoff relation at `k = 2`).
* `sentence_prefixBlocks`: five quantifier blocks.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.MemorylessExact

open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6

variable {states actions signals rewards entries : ℕ}

section Shapley

variable {n : ℕ}

theorem qshape_stochasticRow_le {d : ℕ} (x : Fin d → Fin n) :
    qshape (stochasticRow true x) ≤ 40 * (d + 1) := by
  have hin : qshape (allOf (List.ofFn fun j : Fin d =>
      QFMatrix.conj (le (constant 0) (var (x j))) (le (var (x j)) (constant 1)))) ≤
      1 + d * (1 + 28) :=
    qshape_allOf_ofFn_le _ _ fun j => by simp
  have hrow : pshape (rowSum x) = 1 + 6 * d := by
    simp only [pshape, rowSum, List.map_ofFn]
    rw [List.sum_ofFn]
    simp only [Function.comp_apply, List.length_cons, List.length_nil]
    simp; ring
  simp only [stochasticRow, qshape_conj, qshape_eq, hrow, pshape_constant, ite_true]
  simp at hin ⊢
  omega

/-- The entry terms of one matrix inequality. -/
theorem pshape_flatMap_le (row : Fin actions → List (Fin entries))
    (hrow : ∀ a, (row a).length ≤ entries)
    (g : Fin actions → Fin entries → List (ℚ × List (Fin n)))
    (hg : ∀ a t, (g a t).length ≤ 3)
    (hterm : ∀ a t, ∀ τ ∈ g a t, 3 + τ.1.num.natAbs.size + τ.1.den.size + τ.2.length ≤ 9) :
    pshape (⟨(List.finRange actions).flatMap fun a => (row a).flatMap (g a)⟩ : SparsePoly n) ≤
      1 + 27 * actions * entries := by
  unfold pshape
  simp only
  have hmem : ∀ τ ∈ (List.finRange actions).flatMap fun a => (row a).flatMap (g a),
      3 + τ.1.num.natAbs.size + τ.1.den.size + τ.2.length ≤ 9 := by
    intro τ hτ
    simp only [List.mem_flatMap] at hτ
    obtain ⟨a, -, t, -, hτ⟩ := hτ
    exact hterm a t τ hτ
  have h1 := Sec6.sum_map_le _ _ 9 hmem
  have hlen : ((List.finRange actions).flatMap fun a => (row a).flatMap (g a)).length ≤
      actions * (entries * 3) := by
    rw [List.length_flatMap]
    have := Sec6.sum_map_le (List.finRange actions)
      (fun a => ((row a).flatMap (g a)).length) (entries * 3) (fun a _ => by
        rw [List.length_flatMap]
        have h1 := Sec6.sum_map_le (row a) (fun t => (g a t).length) 3 (fun t _ => hg a t)
        have h2 := hrow a
        calc _ ≤ (row a).length * 3 := by simpa [Function.comp_def] using h1
          _ ≤ entries * 3 := Nat.mul_le_mul_right _ h2)
    simpa [Function.comp_def] using this
  have := Nat.mul_le_mul_right 9 hlen
  nlinarith

theorem natAbs_size_one : ((1 : ℚ).num.natAbs).size = 1 := by simp
theorem natAbs_size_neg_one : ((-1 : ℚ).num.natAbs).size = 1 := by simp

/-- **Shape of the Shapley block.** -/
theorem qshape_shapleyConstraints (G : GameInput 2 states actions signals rewards entries)
    {extra : ℕ} (numbers : Fin extra → InputNumber) (c : Fin (G.constantWidth numbers) → Fin n)
    (lam : Fin n) (vlam : Fin states → Fin n) (p q : Fin states → Fin actions → Fin n)
    {m : ℕ} (hs : states ≤ m) (ha : actions ≤ m) (he : entries ≤ m) (hm : 1 ≤ m) :
    qshape (G.shapleyConstraints numbers c lam vlam p q) ≤ 250 * m ^ 4 := by
  have hrow : ∀ x a, (G.row x a).length ≤ entries := fun x a =>
    (List.length_filter_le _ _).trans (by simp)
  have hterm : ∀ (coef : Fin n) (x : Fin states) (t : Fin entries),
      ∀ τ ∈ [((1 : ℚ), [coef, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [coef, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [coef, c (G.probIndex numbers t), lam, vlam (G.entry t).target])],
      3 + τ.1.num.natAbs.size + τ.1.den.size + τ.2.length ≤ 9 := by
    intro coef x t τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl <;> simp
  have hP : ∀ x a₁, pshape (⟨(List.finRange actions).flatMap fun a₀ =>
      (G.row x ![a₀, a₁]).flatMap fun t =>
        [((1 : ℚ), [p x a₀, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [p x a₀, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [p x a₀, c (G.probIndex numbers t), lam, vlam (G.entry t).target])]⟩ :
        SparsePoly n) ≤ 1 + 27 * actions * entries := fun x a₁ =>
    pshape_flatMap_le _ (fun a => hrow x _) _ (fun _ _ => by simp)
      (fun a t => hterm (p x a) x t)
  have hQ : ∀ x a₀, pshape (⟨(List.finRange actions).flatMap fun a₁ =>
      (G.row x ![a₀, a₁]).flatMap fun t =>
        [((1 : ℚ), [q x a₁, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [q x a₁, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [q x a₁, c (G.probIndex numbers t), lam, vlam (G.entry t).target])]⟩ :
        SparsePoly n) ≤ 1 + 27 * actions * entries := fun x a₀ =>
    pshape_flatMap_le _ (fun a => hrow x _) _ (fun _ _ => by simp)
      (fun a t => hterm (q x a) x t)
  have hae : 27 * actions * entries ≤ 27 * m ^ 2 := by
    have := Nat.mul_le_mul ha he; rw [sq]; nlinarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  unfold shapleyConstraints
  refine (qshape_allOf_ofFn_le _ (248 * m ^ 3) fun x => ?_).trans ?_
  swap
  · have := Nat.mul_le_mul hs (le_refl (1 + 248 * m ^ 3))
    have e : m * (1 + 248 * m ^ 3) = m + 248 * m ^ 4 := by ring
    have : m ≤ m ^ 4 := by nlinarith [Nat.one_le_pow 3 m hm]
    omega
  simp only [qshape_allOf_cons, qshape_allOf_nil]
  have h1 := qshape_stochasticRow_le (p x)
  have h2 := qshape_stochasticRow_le (q x)
  have h3 := qshape_allOf_ofFn_le (fun a₁ : Fin actions =>
    le (var (vlam x)) (⟨(List.finRange actions).flatMap fun a₀ =>
      (G.row x ![a₀, a₁]).flatMap fun t =>
        [((1 : ℚ), [p x a₀, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [p x a₀, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [p x a₀, c (G.probIndex numbers t), lam, vlam (G.entry t).target])]⟩))
    (9 + 27 * m ^ 2) (fun a₁ => by rw [qshape_le, pshape_var]; have := hP x a₁; omega)
  have h4 := qshape_allOf_ofFn_le (fun a₀ : Fin actions =>
    le (⟨(List.finRange actions).flatMap fun a₁ =>
      (G.row x ![a₀, a₁]).flatMap fun t =>
        [((1 : ℚ), [q x a₁, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [q x a₁, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [q x a₁, c (G.probIndex numbers t), lam, vlam (G.entry t).target])]⟩)
      (var (vlam x)))
    (9 + 27 * m ^ 2) (fun a₀ => by rw [qshape_le, pshape_var]; have := hQ x a₀; omega)
  have h5 : actions * (1 + (9 + 27 * m ^ 2)) ≤ m * (10 + 27 * m ^ 2) := Nat.mul_le_mul ha (by omega)
  have h6 : m * (10 + 27 * m ^ 2) = 10 * m + 27 * m ^ 3 := by ring
  have h7 : m ≤ m ^ 3 := by nlinarith
  have h8 : 40 * (actions + 1) ≤ 80 * m := by omega
  have key : ∀ X₁ X₂ X₃ X₄ : ℕ, X₁ ≤ 40 * (actions + 1) → X₂ ≤ 40 * (actions + 1) →
      X₃ ≤ 1 + actions * (1 + (9 + 27 * m ^ 2)) → X₄ ≤ 1 + actions * (1 + (9 + 27 * m ^ 2)) →
      1 + X₁ + (1 + X₂ + (1 + X₃ + (1 + X₄ + 1))) ≤ 248 * m ^ 3 := by
    intro X₁ X₂ X₃ X₄ g1 g2 g3 g4
    have h9 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
    linarith
  exact key _ _ _ _ h1 h2 h3 h4

theorem degree_strat_row {d : ℕ} (x : Fin d → Fin n) : (stochasticRow true x).degree ≤ 1 := by
  simp only [stochasticRow, rowSum]
  deg_tac
  apply pdeg_mk
  intro t ht
  simp only [List.mem_ofFn] at ht
  obtain ⟨u, rfl⟩ := ht
  simp

/-- **Degree of the Shapley block**: every monomial has at most four factors. -/
theorem degree_shapleyConstraints (G : GameInput 2 states actions signals rewards entries)
    {extra : ℕ} (numbers : Fin extra → InputNumber) (c : Fin (G.constantWidth numbers) → Fin n)
    (lam : Fin n) (vlam : Fin states → Fin n) (p q : Fin states → Fin actions → Fin n) :
    (G.shapleyConstraints numbers c lam vlam p q).degree ≤ 4 := by
  unfold shapleyConstraints
  have hmk : ∀ (f : Fin actions → Fin n) (row : Fin actions → List (Fin entries)),
      (⟨(List.finRange actions).flatMap fun a => (row a).flatMap fun t =>
        [((1 : ℚ), [f a, c (G.probIndex numbers t), lam,
          c (G.rewardIndex numbers ((G.entry t).reward 0))]),
        ((1 : ℚ), [f a, c (G.probIndex numbers t), vlam (G.entry t).target]),
        ((-1 : ℚ), [f a, c (G.probIndex numbers t), lam, vlam (G.entry t).target])]⟩ :
        SparsePoly n).degree ≤ 4 := by
    intro f row
    refine pdeg_mk fun τ hτ => ?_
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hτ
    obtain ⟨a, -, t, -, hτ⟩ := hτ
    rcases hτ with rfl | rfl | rfl <;> simp
  refine deg_allOf_ofFn fun x => ?_
  refine deg_allOf_cons ((degree_strat_row _).trans (by omega))
    (deg_allOf_cons ((degree_strat_row _).trans (by omega))
    (deg_allOf_cons (deg_allOf_ofFn fun a₁ => deg_le (pdeg_var (by omega)) (hmk _ _))
    (deg_allOf_cons (deg_allOf_ofFn fun a₀ => deg_le (hmk _ _) (pdeg_var (by omega)))
      deg_allOf_nil)))

end Shapley

section Sentence

variable (G : GameInput 2 states actions signals rewards entries) (ε : InputNumber)

open MLayout

/-- Small atoms of the matrix. -/
theorem qshape_small_le {n : ℕ} (a b c : Fin n) :
    qshape (le (sum [var a, monomial (-1) [b]]) (var c)) ≤ 40 ∧
    qshape (le (var a) (sum [var b, var c])) ≤ 40 ∧
    qshape (lt (constant 0) (var a)) ≤ 40 ∧
    qshape (lt (var a) (constant 1)) ≤ 40 ∧
    qshape (lt (var a) (var b)) ≤ 40 ∧
    qshape (lt (sum [var a, monomial (-1) [b]]) (var c)) ≤ 40 := by
  simp

theorem qshape_mat_le (P : ℕ) (hc : CoreBounds G (valueNumbers ε) (fun _ : Fin 2 => 1) P)
    (hsh : ∀ {n : ℕ} (c : Fin (G.constantWidth (valueNumbers ε)) → Fin n) (lam : Fin n)
      (vlam : Fin states → Fin n) (p q : Fin states → Fin actions → Fin n),
      qshape (G.shapleyConstraints (valueNumbers ε) c lam vlam p q) ≤ 250 * P) :
    qshape (mat G ε) ≤ 1400000 * P ^ 5 := by
  have hP := hc.one_le
  have p25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
  have p15 : P ≤ P ^ 5 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
  have h1 := hc.qconst
  have h2 := hc.qstrat 0
  have h3 := hc.qpay (fun _ => Nat.one_pos) 0 _ (profile G ε (x₀ G ε) (x₁' G ε)) (yI G ε) (wI G ε)
    (cI G ε)
  have h4 := hc.qpay (fun _ => Nat.one_pos) 0 _ (profile G ε (x₀' G ε) (x₁ G ε)) (yI' G ε) (wI' G ε)
    (cI G ε)
  have h5 := hsh (cI G ε) (lam G ε) (vlam G ε) (pI G ε) (qI G ε)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := qshape_small_le (vI G ε) (epsI G ε) (yI G ε)
  obtain ⟨-, t2, -, -, -, -⟩ := qshape_small_le (yI' G ε) (vI G ε) (epsI G ε)
  obtain ⟨-, -, u3, u4, u5, u6⟩ := qshape_small_le (lam G ε) (lam₀ G ε) (ηI G ε)
  obtain ⟨-, -, w3, -, -, -⟩ := qshape_small_le (ηI G ε) (lam₀ G ε) (lam G ε)
  obtain ⟨-, -, z3, -, -, -⟩ := qshape_small_le (lam₀ G ε) (lam₀ G ε) (lam G ε)
  obtain ⟨-, -, -, -, -, v6⟩ := qshape_small_le (vlam G ε G.initial) (vI G ε) (ηI G ε)
  obtain ⟨-, -, -, -, -, y6⟩ := qshape_small_le (vI G ε) (vlam G ε G.initial) (ηI G ε)
  have h2' : qshape (strat signals 1 actions) ≤ 328125 * P ^ 5 := h2
  simp only [mat, qshape_allOf_cons, qshape_allOf_nil, qshape_imp, qshape_conj, qshape_relabel]
  omega

/-- Widths of the blocks. -/
theorem widths_le (P : ℕ) (hc : CoreBounds G (valueNumbers ε) (fun _ : Fin 2 => 1) P)
    (hm : states + states * actions + states * actions ≤ 3 * P) :
    G.valueExWidth ε ≤ 6 * P ∧ valueUnivWidth states actions signals ≤ 27 * P ∧
      shapleyWidth states actions ≤ 3 * P := by
  have hP := hc.one_le
  have hC := hc.C_le
  have hS : oneStratWidth actions signals ≤ P := hc.sw_le 0
  have hW : oneWitnessWidth states signals ≤ 11 * P := hc.W_le
  refine ⟨?_, ?_, ?_⟩
  · unfold valueExWidth; omega
  · unfold valueUnivWidth; omega
  · unfold shapleyWidth; omega

/-- **Size of the sentence** at the scale of `Sec6.coreBounds`. -/
theorem sentence_size_le_scale :
    (G.memorylessOptimalSentence ε).size ≤ 60000000 *
      ((G.inputSize (fun _ : Fin 2 => 1) (valueNumbers ε) +
        GameInput.stateCount (states := states) (signals := signals) (fun _ : Fin 2 => 1) + 1) ^ 5)
        ^ 8 := by
  have hc := coreBounds G (valueNumbers ε) (fun _ : Fin 2 => 1)
  set m := G.inputSize (fun _ : Fin 2 => 1) (valueNumbers ε) +
    GameInput.stateCount (states := states) (signals := signals) (fun _ : Fin 2 => 1) + 1 with hmdef
  set P := m ^ 5 with hPdef
  have hP := hc.one_le
  have hm1 : 1 ≤ m := by omega
  have hgame : states + actions + entries ≤ G.gameSize := by unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ G.inputSize (fun _ : Fin 2 => 1) (valueNumbers ε) := by
    unfold GameInput.inputSize; omega
  have hs : states ≤ m := by omega
  have ha : actions ≤ m := by omega
  have he : entries ≤ m := by omega
  have m4 : m ^ 4 ≤ P := pow_le_pow_of_one_le hm1 (by omega)
  have m2 : m ^ 2 ≤ P := pow_le_pow_of_one_le hm1 (by omega)
  have m1 : m ≤ P := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ P := pow_le_pow_of_one_le hm1 (by omega)
  have hsh : ∀ {n : ℕ} (c : Fin (G.constantWidth (valueNumbers ε)) → Fin n) (lam : Fin n)
      (vlam : Fin states → Fin n) (p q : Fin states → Fin actions → Fin n),
      qshape (G.shapleyConstraints (valueNumbers ε) c lam vlam p q) ≤ 250 * P :=
    fun c lam vlam p q =>
      (qshape_shapleyConstraints G _ c lam vlam p q hs ha he hm1).trans (by omega)
  have hsa : states * actions ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs ha
  obtain ⟨wE, wU, w5⟩ := widths_le G ε P hc (by omega)
  have hq := qshape_mat_le G ε P hc hsh
  have hrel := size_relabel_le_shape (Fin.cast (by simp only [Nw, E₁, U₁, E₅]; omega) : Fin (Nw G ε) →
    Fin (0 + G.valueExWidth ε + valueUnivWidth states actions signals + 1 + 1 +
      shapleyWidth states actions)) (mat G ε)
  simp only [memorylessOptimalSentence, memorylessOptimalCompanion, Formula.size, mat_eq]
  have hn : 0 + G.valueExWidth ε + valueUnivWidth states actions signals + 1 + 1 +
      shapleyWidth states actions + 1 ≤ 40 * P := by omega
  have hmul := Nat.mul_le_mul hn hq
  have p58 : P ^ 5 ≤ P ^ 7 := pow_le_pow_of_one_le hP (by omega)
  have e1 : 40 * P * (1400000 * P ^ 5) = 56000000 * P ^ 6 := by ring
  have p68 : P ^ 6 ≤ P ^ 8 := pow_le_pow_of_one_le hP (by omega)
  have p18 : P ≤ P ^ 8 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_of_one_le hP (by omega)
  have hrel' := hrel.trans hmul
  omega

/-- **Matrix degree** of the sentence. -/
theorem sentence_matrixDegree : (G.memorylessOptimalSentence ε).matrixDegree ≤ 6 := by
  simp only [memorylessOptimalSentence, memorylessOptimalCompanion, Formula.matrixDegree, mat_eq]
  refine (degree_relabel_le _ _).trans ?_
  have hpay : ∀ (x : (i : Fin 2) → Fin (stratWidth signals ((fun _ : Fin 2 => 1) i) actions) →
      Fin (Nw G ε)) y w, (G.payoffConstraints (valueNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos)
        0 x y w (cI G ε)).degree ≤ 6 :=
    fun x y w => (degree_payoffConstraints G _ _ _ 0 x y w _).trans (by norm_num)
  have hc := Const.degree_constantMatrix G (valueNumbers ε)
  simp only [mat]
  deg_tac
  all_goals first
    | exact deg_relabel (hc.trans (by norm_num))
    | exact deg_relabel ((degree_strat _ _ _).trans (by norm_num))
    | exact hpay _ _ _
    | exact (degree_shapleyConstraints G _ _ _ _ _ _).trans (by norm_num)

/-- **Five quantifier blocks.** -/
theorem sentence_prefixBlocks :
    (G.memorylessOptimalSentence ε).prefixBlocks.length = 5 := by
  simp [memorylessOptimalSentence, memorylessOptimalCompanion, Formula.prefixBlocks]

end Sentence

end FMS.Sec8.MemorylessExact

end
