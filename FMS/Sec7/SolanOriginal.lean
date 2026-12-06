module

public import FMS.Sec2.Forest
public import FMS.Sec2.Decompose
public import FMS.Sec2.MeanPayoff
public import FMS.Statements.Sec7.Stationary

/-!
# Lemma 7.9: transition perturbation for Markov chains

`lemma_7_9`. The proof follows the paper, with the
forest formula and the Markov chain tree theorem proved in `FMS/Sec2/Forest.lean` (no external
hypothesis):

* **Reach probabilities** (`reachProb_mul_det`). With interior `p` the transient states, the
  reach probabilities of a BSCC `B` solve the killed first-step system with boundary data
  `1_B`, so by Cramer's rule `reachProb x B · det K = cramer K b x`; both sides are sums of
  products of `t = #transient` transition probabilities with nonnegative coefficients
  (`det_killedMatrix`, `cramer_killedMatrix`). On recurrent states `reachProb = 1_B`.
* **Cycle ratios** (`cycleRatio_mul_treeEdgeSum`). Multiplying the killed first-step system
  for the return cycle of `c ∈ B` by the stationary tree weights `Aᵢ`
  (`treeWeight_stationary`) gives `A_c 𝔼_c[∑_{t<T} H] = ∑_{i ∈ B} Aᵢ ∑ⱼ P(i,j) H(i,j)`
  (`treeWeight_mul_integral_hitSum`), so the cycle ratio is a ratio of sums of products of
  `m = |B|` transition probabilities with nonnegative coefficients (the labels are positive).
* **Comparison** ([Sol2003, Lemma 7], `sum_prod_le_pow`). If `P' ≤ L P` and `P ≤ L P'`
  entrywise, numerators grow by at most `L^t`, `L^m` and denominators shrink by at most the
  same factors, so `reachProb' ≤ L^(2t) reachProb`, `cycleRatio' ≤ L^(2m) cycleRatio`
  (`reachProb_le_pow`, `cycleRatio_le_pow`), and by the decomposition `expectedMPR_eq_sum`
  and `t + m ≤ N`, `v' ≤ L^(2N) v` (`expectedMPR_le_pow`).
* **Conclusion.** `rdist ≤ η` gives `L = 1 + η` in both directions
  (`le_mul_of_rdist_le`); with `0 ≤ v, v' ≤ C` (`expectedMPR_mem_Icc'`),
  `|v' - v| ≤ ((1+η)^(2N) - 1) C ≤ 4NηC` for `2Nη ≤ 1/2` (`one_add_pow_le`, an elementary
  replacement of the paper's `e^x - 1 ≤ 2x`).
-/

@[expose] public section

namespace FMS.Sec7

open FMS MarkovChain Matrix Finset MeasureTheory

/-! ### Elementary comparisons -/

section Generic

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `rdist x y ≤ η` for positive `x, y` gives the two multiplicative bounds. -/
theorem le_mul_of_rdist_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {η : NNReal}
    (h : rdist x y ≤ (η : ENNReal)) : y ≤ (1 + η) * x ∧ x ≤ (1 + η) * y := by
  have hm : 0 < min x y := lt_min hx hy
  rw [rdist, ite_eq_right hm.ne'] at h
  have h' : max x y / min x y - 1 ≤ η := by
    have := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 h
    simpa using this
  have hmax : max x y ≤ (1 + η) * min x y :=
    (div_le_iff₀ hm).1 (by linarith)
  have hη : (0 : ℝ) ≤ 1 + η := by positivity
  constructor
  · calc y ≤ max x y := le_max_right _ _
      _ ≤ (1 + η) * min x y := hmax
      _ ≤ (1 + η) * x := mul_le_mul_of_nonneg_left (min_le_left _ _) hη
  · calc x ≤ max x y := le_max_left _ _
      _ ≤ (1 + η) * min x y := hmax
      _ ≤ (1 + η) * y := mul_le_mul_of_nonneg_left (min_le_right _ _) hη

/-- `(1 + x)^k (1 - k x) ≤ 1` for `0 ≤ x`, `k x ≤ 1`. -/
theorem one_add_pow_mul_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, (k : ℝ) * x ≤ 1 → (1 + x) ^ k * (1 - k * x) ≤ 1
  | 0, _ => by simp
  | k + 1, h => by
    push_cast at h
    have hk : (k : ℝ) * x ≤ 1 := by linarith
    have ih := one_add_pow_mul_le hx k hk
    have hpos : 0 ≤ (1 + x) ^ k := pow_nonneg (by linarith) k
    calc (1 + x) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * x)
        = (1 + x) ^ k * ((1 + x) * (1 - (k + 1) * x)) := by push_cast; ring
      _ ≤ (1 + x) ^ k * (1 - k * x) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hx]) hpos
      _ ≤ 1 := ih

/-- `(1 + x)^k ≤ 1 + 2 k x` for `0 ≤ x`, `k x ≤ 1/2`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (h : (k : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ k ≤ 1 + 2 * k * x := by
  have h1 := one_add_pow_mul_le hx k (by linarith)
  have hy : 0 ≤ (1 + x) ^ k := pow_nonneg (by linarith) k
  have ha : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + 2 * (k * x)),
    mul_nonneg (mul_nonneg hy ha) (by linarith : (0 : ℝ) ≤ 1 - 2 * (k * x))]

/-- From `x' D' = N'`, `x D = N`, `N' ≤ a N` and `D ≤ b D'`: `x' ≤ a b x`. -/
theorem le_of_mul_eq {x x' N N' D D' a b : ℝ} (hD' : 0 < D') (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hx' : x' * D' = N') (hxD : x * D = N) (hN : N' ≤ a * N) (hD : D ≤ b * D') :
    x' ≤ a * b * x := by
  have : x' * D' ≤ (a * b * x) * D' :=
    calc x' * D' = N' := hx'
      _ ≤ a * N := hN
      _ = a * x * D := by rw [← hxD]; ring
      _ ≤ a * x * (b * D') := mul_le_mul_of_nonneg_left hD (mul_nonneg ha hx)
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hD'

theorem card_add_card_le (p q : S → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → ¬ q x) :
    Fintype.card {x // p x} + Fintype.card {x // q x} ≤ Fintype.card S := by
  rw [Fintype.card_subtype, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ hp => h x hp)]
  exact Finset.card_le_univ _

variable (p : S → Prop) [DecidablePred p]

theorem det_killedMatrix_nonneg {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, p i → ∑ j, P i j = 1) : 0 ≤ (killedMatrix p P).det := by
  rw [det_killedMatrix P hrow]
  exact Finset.sum_nonneg fun f _ => mul_nonneg (det_choiceMatrix_nonneg f)
    (Finset.prod_nonneg fun i _ => hP _ _)

/-- [Sol2003, Lemma 7] for the killed determinant. -/
theorem det_killedMatrix_le {P P' : Matrix S S ℝ} (hP' : ∀ i j, 0 ≤ P' i j)
    (hrow : ∀ i, p i → ∑ j, P i j = 1) (hrow' : ∀ i, p i → ∑ j, P' i j = 1) {L : ℝ}
    (h : ∀ i j, P' i j ≤ L * P i j) :
    (killedMatrix p P').det ≤ L ^ Fintype.card {x // p x} * (killedMatrix p P).det := by
  rw [det_killedMatrix P' hrow', det_killedMatrix P hrow]
  exact sum_prod_le_pow (Q := fun (i : {x // p x}) j => P i j)
    (Q' := fun (i : {x // p x}) j => P' i j) univ _ (fun f => det_choiceMatrix_nonneg f)
    (fun i j => hP' _ _) (fun i j => h _ _)

/-- [Sol2003, Lemma 7] for the Cramer numerator with nonnegative boundary data. -/
theorem cramer_killedMatrix_le {P P' : Matrix S S ℝ} (hP' : ∀ i j, 0 ≤ P' i j)
    (hrow : ∀ i, p i → ∑ j, P i j = 1) (hrow' : ∀ i, p i → ∑ j, P' i j = 1) {L : ℝ}
    (h : ∀ i j, P' i j ≤ L * P i j) (g : S → ℝ) (hg : ∀ s, 0 ≤ g s) (x : {x // p x}) :
    (killedMatrix p P').cramer (fun i => ∑ j, P' i j * (if p j then 0 else g j)) x ≤
      L ^ Fintype.card {x // p x} *
        (killedMatrix p P).cramer (fun i => ∑ j, P i j * (if p j then 0 else g j)) x := by
  rw [cramer_killedMatrix P' hrow' g x, cramer_killedMatrix P hrow g x]
  exact sum_prod_le_pow (Q := fun (i : {x // p x}) j => P i j)
    (Q' := fun (i : {x // p x}) j => P' i j) univ _
    (fun f => mul_nonneg (det_choiceMatrix_nonneg f) (exitValue_nonneg hg _))
    (fun i j => hP' _ _) (fun i j => h _ _)

/-- [Sol2003, Lemma 7] for the tree-weighted edge sums `∑ᵢ Aᵢ ∑ⱼ P(i,j) g(i,j)` of a class. -/
theorem treeEdgeSum_le {P P' : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hP' : ∀ i j, 0 ≤ P' i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hrow' : ∀ i, ∑ j, P' i j = 1) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ i j, P' i j ≤ L * P i j) (g : S → S → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    ∑ i : {x // p x}, treeWeight P' p i * ∑ j, P' i j * g i j ≤
      L ^ Fintype.card {x // p x} * ∑ i : {x // p x}, treeWeight P p i * ∑ j, P i j * g i j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hA : treeWeight P' p i ≤
      L ^ Fintype.card {x // p x ∧ x ≠ i} * treeWeight P p i :=
    det_killedMatrix_le (fun x => p x ∧ x ≠ i) hP' (fun k _ => hrow k) (fun k _ => hrow' k) h
  have hA0 : 0 ≤ treeWeight P p i :=
    det_killedMatrix_nonneg (fun x => p x ∧ x ≠ i) hP (fun k _ => hrow k)
  have hA0' : 0 ≤ treeWeight P' p i :=
    det_killedMatrix_nonneg (fun x => p x ∧ x ≠ i) hP' (fun k _ => hrow' k)
  have hS0 : 0 ≤ ∑ j, P i j * g i j := Finset.sum_nonneg fun j _ => mul_nonneg (hP _ _) (hg _ _)
  have hS0' : 0 ≤ ∑ j, P' i j * g i j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hP' _ _) (hg _ _)
  have hS : ∑ j, P' i j * g i j ≤ L * ∑ j, P i j * g i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc P' i j * g i j ≤ (L * P i j) * g i j := mul_le_mul_of_nonneg_right (h _ _) (hg _ _)
      _ = L * (P i j * g i j) := by ring
  have hk : Fintype.card {x // p x ∧ x ≠ i} + 1 ≤ Fintype.card {x // p x} :=
    Fintype.card_lt_of_injective_of_notMem (fun y : {x // p x ∧ x ≠ i} => (⟨y.1, y.2.1⟩ : {x // p x}))
      (fun a b hab => Subtype.ext (congrArg Subtype.val hab : _))
      (b := i) (by rintro ⟨y, hy⟩; exact y.2.2 (congrArg Subtype.val hy))
  have hL0 : 0 ≤ L := by linarith
  calc treeWeight P' p i * ∑ j, P' i j * g i j
      ≤ (L ^ Fintype.card {x // p x ∧ x ≠ i} * treeWeight P p i) * (L * ∑ j, P i j * g i j) :=
        mul_le_mul hA hS hS0' (mul_nonneg (pow_nonneg hL0 _) hA0)
    _ = L ^ (Fintype.card {x // p x ∧ x ≠ i} + 1) * (treeWeight P p i * ∑ j, P i j * g i j) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hk) (mul_nonneg hA0 hS0)

end Generic

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-! ### Reach probabilities as forest ratios -/

theorem reachProb_of_mem (M : MarkovChain S) {B : Set S} {x : S} (hx : x ∈ B) :
    M.reachProb x B = 1 := by
  rw [M.reachProb_eq, Set.indicator_of_notMem (show x ∉ Bᶜ from fun h => h hx), sub_zero]

theorem reachProb_of_mem_other (M : MarkovChain S) {B C : Set S} (hB : M.IsBSCC B)
    (hC : M.IsBSCC C) {x : S} (hxC : x ∈ C) (hxB : x ∉ B) : M.reachProb x B = 0 := by
  have hdisj : ∀ y ∈ C, y ∉ B := fun y hy hyB =>
    hxB ((M.eq_of_isBSCC_of_mem hB hC hyB hy) ▸ hxC)
  have hesc : 1 ≤ M.escapeProb B x := by
    have := M.le_escapeProb B (v := C.indicator 1) (fun y => by
        by_cases hy : y ∈ C <;> simp [hy])
      (fun y => by
        by_cases hy : y ∈ C
        · rw [Set.indicator_of_mem hy, Pi.one_apply, escMul, ← M.P_row_sum y]
          refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
          rcases (M.P_nonneg y j).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hjC := hC.2.1 y hy j hpos
            rw [Set.indicator_of_mem (show j ∈ Bᶜ from hdisj j hjC),
              Set.indicator_of_mem hjC, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hy]
          exact M.escMul_nonneg B (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z) y) x
    simpa [hxC] using this
  rw [M.reachProb_eq, Set.indicator_of_mem (show x ∈ Bᶜ from hxB),
    le_antisymm (M.escapeProb_le_one B x) hesc, sub_self]

/-- Reach probabilities are harmonic off the target. -/
theorem reachProb_harmonic (M : MarkovChain S) (B : Set S) {y : S} (hy : y ∉ B) :
    M.reachProb y B = ∑ j, M.P y j * M.reachProb j B := by
  simp_rw [M.reachProb_eq]
  rw [Set.indicator_of_mem (show y ∈ Bᶜ from hy), ← M.escMul_escapeProb B y, escMul]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, M.P_row_sum]

/-- On a recurrent state, the reach probability of a BSCC `B` is the indicator of `B`. -/
theorem reachProb_of_recurrent (M : MarkovChain S) {B : Set S} (hB : M.IsBSCC B) {x : S}
    (hx : M.IsRecurrent x) : M.reachProb x B = B.indicator 1 x := by
  by_cases hxB : x ∈ B
  · rw [reachProb_of_mem M hxB, Set.indicator_of_mem hxB, Pi.one_apply]
  · obtain ⟨C, hC, hxC⟩ := hx
    rw [reachProb_of_mem_other M hB hC hxC hxB, Set.indicator_of_notMem hxB]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Every state reaches a recurrent state. -/
theorem exists_reach_recurrent (M : MarkovChain S) (p : S → Prop)
    (hp : ∀ x, p x ↔ ¬ M.IsRecurrent x) (i : S) :
    ∃ y, ¬ p y ∧ Relation.ReflTransGen (fun a b => 0 < M.P a b) i y := by
  obtain ⟨C, hC, c, hc, hr⟩ := M.exists_isBSCC_reachable i
  exact ⟨c, fun h => (hp c).1 h ⟨C, hC, hc⟩, hr⟩

/-- **Reach probabilities by Cramer's rule** on the transient states `p`, with the boundary
data `1_B` on the recurrent states. -/
theorem reachProb_mul_det (M : MarkovChain S) {B : Set S} (hB : M.IsBSCC B) (p : S → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ ¬ M.IsRecurrent x) (x : {x // p x}) :
    M.reachProb x B * (killedMatrix p M.P).det =
      (killedMatrix p M.P).cramer
        (fun i => ∑ j, M.P i j * (if p j then 0 else B.indicator 1 j)) x := by
  have hmul : killedMatrix p M.P *ᵥ (fun i : {x // p x} => M.reachProb i B) =
      fun i : {x // p x} => ∑ j, M.P i j * (if p j then 0 else B.indicator 1 j) := by
    funext i
    have hiB : (i : S) ∉ B := fun h => (hp i).1 i.2 ⟨B, hB, h⟩
    have hrec : ∀ j, ¬ p j → M.reachProb j B = B.indicator 1 j := fun j hj =>
      reachProb_of_recurrent M hB (not_not.1 fun h => hj ((hp j).2 h))
    have hh := reachProb_harmonic M B hiB
    have hsplit : ∑ j, M.P i j * M.reachProb j B =
        ∑ k : {x // p x}, M.P i k * M.reachProb k B +
          ∑ j, M.P i j * (if p j then 0 else B.indicator 1 j) := by
      rw [← sum_dite_subtype (p := p) (fun k => M.P i k * M.reachProb k B),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p j
      · simp [hj]
      · simp [hj, hrec j hj]
    simp only [mulVec, dotProduct, killedMatrix, of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith
  rw [cramer_eq_det_smul_of_mulVec_eq hmul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### Cycle ratios as tree-weighted edge sums -/

/-- Multiplying the killed first-step system by the stationary tree weights:
`A_c 𝔼_c[∑_{t<T} H] = ∑_{i ∈ B} Aᵢ H̄(i)`. -/
theorem treeWeight_mul_integral_hitSum (M : MarkovChain S) {B : Set S} [DecidablePred (· ∈ B)]
    (hB : M.IsBSCC B) {c : S} (hc : c ∈ B) (H : S → S → ℝ) :
    treeWeight M.P (· ∈ B) c * ∫ ω, hitSum c H ω ∂(M.runMeasure c) =
      ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean H i := by
  obtain ⟨u, hu⟩ := M.exists_killed_solution hB hc (M.stepMean H)
  rw [M.integral_hitSum hB hc hc H hu]
  set A := treeWeight M.P (· ∈ B)
  have hstat : ∀ j, j ∈ B → ∑ i : {x // x ∈ B}, A i * M.P i j = A j := fun j hj =>
    treeWeight_stationary M.P_nonneg M.P_row_sum (fun i j hi h => hB.2.1 i hi j h)
      (fun i j hi hj => hB.2.2 i hi j hj) j hj
  have hzero : ∀ j, j ∉ B → ∀ i : {x // x ∈ B}, M.P i j = 0 := fun j hj i =>
    le_antisymm (le_of_not_gt fun h => hj (hB.2.1 i i.2 j h)) (M.P_nonneg _ _)
  have h1 : ∑ i : {x // x ∈ B}, A i * u i = ∑ i : {x // x ∈ B}, A i * M.stepMean H i +
      ∑ i : {x // x ∈ B}, A i * M.killedMul c u i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, ← hu i i.2]
  have h2 : ∑ i : {x // x ∈ B}, A i * M.killedMul c u i =
      ∑ i : {x // x ∈ B}, A i * u i - A c * u c := by
    calc ∑ i : {x // x ∈ B}, A i * M.killedMul c u i
        = ∑ j, (∑ i : {x // x ∈ B}, A i * M.P i j) * (if j = c then 0 else u j) := by
          simp only [killedMul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, (if h : j ∈ B then A j * (if j = c then 0 else u j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ B
          · rw [dite_eq_left hj, hstat j hj]
          · rw [dite_eq_right hj, Finset.sum_eq_zero fun i _ => by rw [hzero j hj i, mul_zero],
              zero_mul]
      _ = ∑ k : {x // x ∈ B}, A k * (if (k : S) = c then 0 else u k) :=
          sum_dite_subtype (p := (· ∈ B)) (fun k => A k * (if (k : S) = c then 0 else u k))
      _ = ∑ k : {x // x ∈ B}, (A k * u k - if k = ⟨c, hc⟩ then A c * u c else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = ⟨c, hc⟩
          · subst hk; simp
          · have : (k : S) ≠ c := fun h => hk (Subtype.ext h)
            simp [this, hk]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
  linarith

/-- `A_c` times the cycle reward and duration of `c` are the tree-weighted edge sums. -/
theorem cycleRatio_mul_treeEdgeSum (M : MarkovChain S) {B : Set S} [DecidablePred (· ∈ B)]
    (hB : M.IsBSCC B) {c : S} (hc : c ∈ B) :
    0 < ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.d i ∧
      M.cycleRatio c * ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.d i =
        ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.r i := by
  have hA : 0 < treeWeight M.P (· ∈ B) c :=
    treeWeight_pos M.P_nonneg M.P_row_sum (fun i j hi hj => hB.2.2 i hi j hj) hc
  have hED : 0 < M.expectedCycleDuration c := IsRecurrent.expectedCycleDuration_pos M ⟨B, hB, hc⟩
  have eR := treeWeight_mul_integral_hitSum M hB hc M.r
  have eD := treeWeight_mul_integral_hitSum M hB hc M.d
  change _ * M.expectedCycleReward c = _ at eR
  change _ * M.expectedCycleDuration c = _ at eD
  rw [← eR, ← eD, cycleRatio]
  refine ⟨mul_pos hA hED, ?_⟩
  field_simp

/-! ### One-sided comparison -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem isBSCC_iff_of_supp {M M' : MarkovChain S} (hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j)
    (C : Set S) : M'.IsBSCC C ↔ M.IsBSCC C := by
  have hE : M'.Edge = M.Edge := funext₂ fun i j => propext (hsupp i j).symm
  unfold IsBSCC Reachable
  rw [hE]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem isRecurrent_iff_of_supp {M M' : MarkovChain S}
    (hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j) (x : S) :
    M'.IsRecurrent x ↔ M.IsRecurrent x := by
  unfold IsRecurrent
  simp only [isBSCC_iff_of_supp hsupp]

/-- Reach probabilities change by at most `L^(2t)`, `t` the number of transient states. -/
theorem reachProb_le_pow {M M' : MarkovChain S} (hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j)
    {L : ℝ} (hL : 1 ≤ L) (h1 : ∀ i j, M'.P i j ≤ L * M.P i j)
    (h2 : ∀ i j, M.P i j ≤ L * M'.P i j) (p : S → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ ¬ M.IsRecurrent x) {B : Set S} (hB : M.IsBSCC B) (s : S) :
    M'.reachProb s B ≤ L ^ (2 * Fintype.card {x // p x}) * M.reachProb s B := by
  have hB' : M'.IsBSCC B := (isBSCC_iff_of_supp hsupp B).2 hB
  have hp' : ∀ x, p x ↔ ¬ M'.IsRecurrent x := fun x => by
    rw [hp, isRecurrent_iff_of_supp hsupp]
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ M.reachProb s B := ENNReal.toReal_nonneg
  by_cases hs : p s
  · have e1 := reachProb_mul_det M hB p hp ⟨s, hs⟩
    have e2 := reachProb_mul_det M' hB' p hp' ⟨s, hs⟩
    have hD' : 0 < (killedMatrix p M'.P).det :=
      det_killedMatrix_pos _ M'.P_nonneg (fun i _ => M'.P_row_sum i)
        (fun i _ => exists_reach_recurrent M' p hp' i)
    have hN := cramer_killedMatrix_le p M'.P_nonneg (fun i _ => M.P_row_sum i)
      (fun i _ => M'.P_row_sum i) h1 (B.indicator 1)
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) ⟨s, hs⟩
    have hD := det_killedMatrix_le p M.P_nonneg (fun i _ => M'.P_row_sum i)
      (fun i _ => M.P_row_sum i) h2
    calc M'.reachProb s B ≤ L ^ Fintype.card {x // p x} * L ^ Fintype.card {x // p x} *
          M.reachProb s B := le_of_mul_eq hD' hr0 (pow_nonneg hL0 _) e2 e1 hN hD
      _ = _ := by rw [two_mul, pow_add]
  · have hrec : M.IsRecurrent s := not_not.1 fun h => hs ((hp s).2 h)
    rw [reachProb_of_recurrent M' hB' ((isRecurrent_iff_of_supp hsupp s).2 hrec),
      ← reachProb_of_recurrent M hB hrec]
    exact le_mul_of_one_le_left hr0 (one_le_pow₀ hL)

/-- Cycle ratios change by at most `L^(2m)`, `m` the size of the class. -/
theorem cycleRatio_le_pow {M M' : MarkovChain S} (hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j)
    (hlab : ∀ i j, 0 < M.P i j → M.r i j = M'.r i j ∧ M.d i j = M'.d i j ∧ 0 ≤ M.r i j)
    {L : ℝ} (hL : 1 ≤ L) (h1 : ∀ i j, M'.P i j ≤ L * M.P i j)
    (h2 : ∀ i j, M.P i j ≤ L * M'.P i j) {B : Set S} [DecidablePred (· ∈ B)]
    (hB : M.IsBSCC B) {c : S} (hc : c ∈ B) :
    0 ≤ M.cycleRatio c ∧
      M'.cycleRatio c ≤ L ^ (2 * Fintype.card {x // x ∈ B}) * M.cycleRatio c := by
  have hB' : M'.IsBSCC B := (isBSCC_iff_of_supp hsupp B).2 hB
  have hL0 : 0 ≤ L := by linarith
  have hz' : ∀ i j, ¬ 0 < M.P i j → M'.P i j = 0 := fun i j h =>
    le_antisymm (not_lt.1 fun h' => h ((hsupp i j).2 h')) (M'.P_nonneg i j)
  have hz : ∀ i j, ¬ 0 < M.P i j → M.P i j = 0 := fun i j h =>
    le_antisymm (not_lt.1 h) (M.P_nonneg i j)
  set hr : S → S → ℝ := fun i j => if 0 < M.P i j then M.r i j else 0
  set hd : S → S → ℝ := fun i j => if 0 < M.P i j then M.d i j else 0
  have hr0 : ∀ i j, 0 ≤ hr i j := fun i j => by
    simp only [hr]; split_ifs with h
    · exact (hlab i j h).2.2
    · exact le_rfl
  have hd0 : ∀ i j, 0 ≤ hd i j := fun i j => by
    simp only [hd]; split_ifs with h
    · exact (M.d_pos i j h).le
    · exact le_rfl
  have sr : ∀ i, M.stepMean M.r i = ∑ j, M.P i j * hr i j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      simp only [hr]; split_ifs with h
      · rfl
      · rw [hz i j h, zero_mul, zero_mul]
  have sd : ∀ i, M.stepMean M.d i = ∑ j, M.P i j * hd i j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      simp only [hd]; split_ifs with h
      · rfl
      · rw [hz i j h, zero_mul, zero_mul]
  have sr' : ∀ i, M'.stepMean M'.r i = ∑ j, M'.P i j * hr i j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      simp only [hr]; split_ifs with h
      · rw [(hlab i j h).1]
      · rw [hz' i j h, zero_mul, zero_mul]
  have sd' : ∀ i, M'.stepMean M'.d i = ∑ j, M'.P i j * hd i j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      simp only [hd]; split_ifs with h
      · rw [(hlab i j h).2.1]
      · rw [hz' i j h, zero_mul, zero_mul]
  obtain ⟨hD, e⟩ := cycleRatio_mul_treeEdgeSum M hB hc
  obtain ⟨hD', e'⟩ := cycleRatio_mul_treeEdgeSum M' hB' hc
  simp only [sr, sd] at hD e
  simp only [sr', sd'] at hD' e'
  have hR0 : 0 ≤ ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * ∑ j, M.P i j * hr i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (det_killedMatrix_nonneg _ M.P_nonneg fun k _ => M.P_row_sum k)
      (Finset.sum_nonneg fun j _ => mul_nonneg (M.P_nonneg _ _) (hr0 _ _))
  have hcr : 0 ≤ M.cycleRatio c := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hD
    linarith
  refine ⟨hcr, ?_⟩
  have hN := treeEdgeSum_le (· ∈ B) M.P_nonneg M'.P_nonneg M.P_row_sum M'.P_row_sum hL h1 hr hr0
  have hDD := treeEdgeSum_le (· ∈ B) M'.P_nonneg M.P_nonneg M'.P_row_sum M.P_row_sum hL h2 hd hd0
  calc M'.cycleRatio c ≤ L ^ Fintype.card {x // x ∈ B} * L ^ Fintype.card {x // x ∈ B} *
        M.cycleRatio c := le_of_mul_eq hD' hcr (pow_nonneg hL0 _) e' e hN hDD
    _ = _ := by rw [two_mul, pow_add]

/-- **One-sided comparison of the values**: `v' ≤ L^(2n) v`. -/
theorem expectedMPR_le_pow {M M' : MarkovChain S} (hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j)
    (hlab : ∀ i j, 0 < M.P i j → M.r i j = M'.r i j ∧ M.d i j = M'.d i j ∧ 0 ≤ M.r i j)
    {L : ℝ} (hL : 1 ≤ L) (h1 : ∀ i j, M'.P i j ≤ L * M.P i j)
    (h2 : ∀ i j, M.P i j ≤ L * M'.P i j) (s : S) :
    M'.expectedMPR s ≤ L ^ (2 * Fintype.card S) * M.expectedMPR s := by
  classical
  let e : M.BSCC ≃ M'.BSCC := Equiv.subtypeEquivRight fun C => (isBSCC_iff_of_supp hsupp C).symm
  let rep : M.BSCC → S := fun C => C.2.1.some
  rw [M'.expectedMPR_eq_sum (rep ∘ e.symm) (fun C => (e.symm C).2.1.some_mem) s,
    M.expectedMPR_eq_sum rep (fun C => C.2.1.some_mem) s, Finset.mul_sum,
    ← e.sum_comp]
  refine Finset.sum_le_sum fun C _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change M'.reachProb s C.val * M'.cycleRatio (rep C) ≤ _
  have hc : rep C ∈ C.val := C.2.1.some_mem
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hcr0, hcr⟩ := cycleRatio_le_pow hsupp hlab hL h1 h2 C.2 hc
  have hreach := reachProb_le_pow hsupp hL h1 h2 (fun x => ¬ M.IsRecurrent x) (fun _ => Iff.rfl)
    C.2 s
  have hr0 : 0 ≤ M.reachProb s C.val := ENNReal.toReal_nonneg
  have hr0' : 0 ≤ M'.reachProb s C.val := ENNReal.toReal_nonneg
  have hcard := card_add_card_le (fun x => ¬ M.IsRecurrent x) (· ∈ C.val)
    (fun x hx hxC => hx ⟨C.val, C.2, hxC⟩)
  calc M'.reachProb s C.val * M'.cycleRatio (rep C)
      ≤ (L ^ (2 * Fintype.card {x // ¬ M.IsRecurrent x}) * M.reachProb s C.val) *
          (L ^ (2 * Fintype.card {x // x ∈ C.val}) * M.cycleRatio (rep C)) :=
        (mul_le_mul_of_nonneg_left hcr hr0').trans
          (mul_le_mul_of_nonneg_right hreach (mul_nonneg (pow_nonneg hL0 _) hcr0))
    _ = L ^ (2 * (Fintype.card {x // ¬ M.IsRecurrent x} + Fintype.card {x // x ∈ C.val})) *
          (M.reachProb s C.val * M.cycleRatio (rep C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega))
          (mul_nonneg hr0 hcr0)

/-- **Lemma 7.9** (Transition perturbation). -/
theorem lemma_7_9 : FMS.Statements.lemma_7_9_stmt := by
  intro St _ _ _ _ M M' η C hsupp hlab hrd hη hC s
  set n := Fintype.card St
  have hfac : ∀ i j, M'.P i j ≤ (1 + η) * M.P i j ∧ M.P i j ≤ (1 + η) * M'.P i j := by
    intro i j
    by_cases hp : 0 < M.P i j
    · exact le_mul_of_rdist_le hp ((hsupp i j).1 hp) (hrd i j hp)
    · have h0 : M.P i j = 0 := le_antisymm (not_lt.1 hp) (M.P_nonneg i j)
      have h0' : M'.P i j = 0 :=
        le_antisymm (not_lt.1 fun h => hp ((hsupp i j).2 h)) (M'.P_nonneg i j)
      simp [h0, h0']
  have hL : (1 : ℝ) ≤ 1 + η := le_add_of_nonneg_right η.2
  have hv1 := expectedMPR_le_pow hsupp
    (fun i j h => ⟨(hlab i j h).1, (hlab i j h).2.1, (hlab i j h).2.2.le⟩) hL
    (fun i j => (hfac i j).1) (fun i j => (hfac i j).2) s
  have hv2 := expectedMPR_le_pow (M := M') (M' := M) (fun i j => (hsupp i j).symm)
    (fun i j h => by
      obtain ⟨a, b, c⟩ := hlab i j ((hsupp i j).2 h)
      exact ⟨a.symm, b.symm, a ▸ c.le⟩) hL
    (fun i j => (hfac i j).2) (fun i j => (hfac i j).1) s
  have hv := M.expectedMPR_mem_Icc' s (a := 0) (b := C) fun i j h =>
    ⟨by simpa using (hlab i j h).2.2.le, (div_le_iff₀ (M.d_pos i j h)).1 (hC i j h)⟩
  have hv' := M'.expectedMPR_mem_Icc' s (a := 0) (b := C) fun i j h => by
    obtain ⟨a, b, c⟩ := hlab i j ((hsupp i j).2 h)
    refine ⟨by simpa [← a] using c.le, ?_⟩
    rw [← a, ← b]
    exact (div_le_iff₀ (M.d_pos i j ((hsupp i j).2 h))).1 (hC i j ((hsupp i j).2 h))
  have h4 : 4 * (n : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    · have hpos' : (0 : ℝ) < 4 * n := by positivity
      push_cast at hη
      calc 4 * (n : ℝ) * η ≤ 4 * n * (4 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hη hpos'.le
        _ = 1 := mul_inv_cancel₀ hpos'.ne'
  have hF : (1 + (η : ℝ)) ^ (2 * n) ≤ 1 + 4 * n * η := by
    have := one_add_pow_le η.coe_nonneg (2 * n)
      (by push_cast; linarith [show 2 * (n : ℝ) * η = 4 * n * η / 2 by ring])
    push_cast at this
    linarith [show 2 * (2 * (n : ℝ)) * η = 4 * n * η by ring]
  set F := (1 + (η : ℝ)) ^ (2 * n)
  have hF1 : 1 ≤ F := one_le_pow₀ hL
  have hC0 : 0 ≤ C := hv.1.trans hv.2
  have k1 : (F - 1) * M.expectedMPR s ≤ 4 * n * η * C :=
    (mul_le_mul_of_nonneg_left hv.2 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hC0)
  have k2 : (F - 1) * M'.expectedMPR s ≤ 4 * n * η * C :=
    (mul_le_mul_of_nonneg_left hv'.2 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hC0)
  rw [abs_le]
  constructor <;> nlinarith

end FMS.Sec7

end
