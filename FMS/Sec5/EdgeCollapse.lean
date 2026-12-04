module

public import FMS.Sec2.Reach
public import FMS.Statements.Sec5.EdgeCollapse

/-!
# Edge collapse (Lemma 5.7)

Write `T = {s // s ∉ R}` for the retained states, `i = source`, `j = target`,
`M' = M.collapseEdges R i j …` and `mass(y) = ∑_{x∈R} P(y,x)` (zero unless `y = i`).

The proof uses no coupling of runs. Everything reduces to one identity of one-step sums
(`collapse_sum`): for labels `L` with collapsed labels `L'`, a function `G` on the states of
`M` and a function `g` on `T` that agree on `T`,
`∑ₖ P(y,k)(L(y,k) + G k) = ∑ₖ P'(y,k)(L'(y,k) + g k) + ∑_{x∈R} P(y,x)(G x - L(x,j) - g j)`.
With it:

* reachability between retained states is the same in `M` and `M'`, and every removed state
  steps to `j`, so the BSCCs correspond (`bsccEquiv` in `FMS/Sec2/Reach.lean`);
* the escape probabilities `escapeProb` of a BSCC `C` and of its retained part agree on `T`,
  because each one yields a sub-solution of the other chain's system (`escapeProb_collapse`),
  hence the reach probabilities agree (`reachProb_eq`);
* a solution of `M'`'s cycle linear system extends to a solution of `M`'s
  (`x ↦ L(x,j) + 1_{j≠t} u'(j)` on `R`), so by first-step analysis (`integral_hitSum`) the
  expected cycle rewards and durations agree.
-/

@[expose] public section

namespace FMS.Sec5

open MeasureTheory FMS.MarkovChain Finset

variable {St : Type*} [Fintype St] [DecidableEq St]

/-! ### Generic one-step sums -/

theorem stepMean_add_killedMul (M : MarkovChain St) (H : St → St → ℝ) (u : St → ℝ) (s y : St) :
    M.stepMean H y + M.killedMul s u y = ∑ k, M.P y k * (H y k + if k = s then 0 else u k) := by
  simp only [stepMean, killedMul, ← sum_add_distrib, mul_add]

omit [Fintype St] [DecidableEq St] in
theorem indicator_preimage_subtype {p : St → Prop} (C : Set St) (v : St → ℝ) (k : Subtype p) :
    (Subtype.val ⁻¹' C)ᶜ.indicator (fun l : Subtype p => v l) k = Cᶜ.indicator v k := by
  by_cases h : (k : St) ∈ C <;> simp [Set.indicator, h]

/-- Sums over the states split into retained and removed states. -/
theorem sum_split (R : Finset St) (f : St → ℝ) :
    ∑ k, f k = ∑ k : {s // s ∉ R}, f k + ∑ x ∈ R, f x := by
  rw [← Finset.sum_subtype (Finset.univ \ R) (by simp : ∀ k, k ∈ Finset.univ \ R ↔ k ∉ R) f,
    Finset.sum_sdiff (Finset.subset_univ R)]

section Collapse

variable {M : MarkovChain St} {R : Finset St} {i j : {s // s ∉ R}}

theorem collapse_P (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) (a b : {s // s ∉ R}) :
    (M.collapseEdges R i j hA hX hE).P a b =
      M.P a b + if b = j then M.collapseMass R a else 0 := rfl

/-- A removed state steps to `j` with probability one. -/
theorem P_removed_eq_zero (hX : ∀ x ∈ R, M.P x j = 1) {x : St} (hx : x ∈ R) {k : St}
    (hk : k ≠ j) : M.P x k = 0 := by
  have h2 : M.P x j + M.P x k ≤ ∑ l, M.P x l := by
    rw [← Finset.sum_pair (Ne.symm hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => M.P_nonneg x l
  rw [hX x hx, M.P_row_sum] at h2
  linarith [M.P_nonneg x k]

theorem sum_removed (hX : ∀ x ∈ R, M.P x j = 1) {x : St} (hx : x ∈ R) (f : St → ℝ) :
    ∑ k, M.P x k * f k = f j := by
  rw [Finset.sum_eq_single (j : St) (fun k _ hk => by rw [P_removed_eq_zero hX hx hk, zero_mul])
    (by simp), hX x hx, one_mul]

theorem P_of_collapseMass_eq_zero {y : St} (h : M.collapseMass R y = 0) {x : St} (hx : x ∈ R) :
    M.P y x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => M.P_nonneg y x)).1 h x hx

/-- **The key identity** comparing one-step sums of `M` and of the collapsed chain. -/
theorem collapse_sum (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) (L : St → St → ℝ)
    (L' : {s // s ∉ R} → {s // s ∉ R} → ℝ)
    (hL' : ∀ a b, L' a b = if a = i ∧ b = j then M.collapseLabel R L a b else L a b)
    (G : St → ℝ) (g : {s // s ∉ R} → ℝ) (hG : ∀ k : {s // s ∉ R}, G k = g k)
    (y : {s // s ∉ R}) :
    ∑ k, M.P y k * (L y k + G k) =
      ∑ k, (M.collapseEdges R i j hA hX hE).P y k * (L' y k + g k) +
        ∑ x ∈ R, M.P y x * (G x - (L x j + g j)) := by
  have hA' : ∑ k : {s // s ∉ R}, M.P y k * (L' y k + g k) =
      ∑ k : {s // s ∉ R}, M.P y k * (L y k + g k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL']
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [hA, zero_mul, zero_mul]
    · rfl
  have hB : M.collapseMass R y * L' y j = ∑ x ∈ R, M.P y x * (L y x + L x j) := by
    by_cases hm : M.collapseMass R y = 0
    · rw [hm, zero_mul]
      exact (sum_eq_zero fun x hx => by rw [P_of_collapseMass_eq_zero hm hx, zero_mul]).symm
    · have hy : y = i := by
        by_contra hy
        exact hm (sum_eq_zero fun x hx => hE y (fun h => hy (Subtype.ext h)) x hx)
      subst hy
      rw [hL', ite_eq_left ⟨rfl, rfl⟩, collapseLabel, mul_div_cancel₀ _ hm]
  have hM' : ∑ k, (M.collapseEdges R i j hA hX hE).P y k * (L' y k + g k) =
      ∑ k : {s // s ∉ R}, M.P y k * (L' y k + g k) + M.collapseMass R y * (L' y j + g j) := by
    simp only [collapse_P, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hR : ∑ x ∈ R, M.P y x * (L y x + G x) = ∑ x ∈ R, M.P y x * (L y x + L x j) +
      M.collapseMass R y * g j + ∑ x ∈ R, M.P y x * (G x - (L x j + g j)) := by
    rw [collapseMass, Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [sum_split R, hM', hA', mul_add, hB, hR]
  simp only [hG]
  ring

/-- `collapse_sum` without labels. -/
theorem collapse_sum_zero (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0)
    (G : St → ℝ) (g : {s // s ∉ R} → ℝ) (hG : ∀ k : {s // s ∉ R}, G k = g k)
    (y : {s // s ∉ R}) :
    ∑ k, M.P y k * G k =
      ∑ k, (M.collapseEdges R i j hA hX hE).P y k * g k + ∑ x ∈ R, M.P y x * (G x - g j) := by
  have := collapse_sum hA hX hE (fun _ _ => 0) (fun _ _ => 0)
    (fun a b => by simp [collapseLabel]) G g hG y
  simpa only [zero_add] using this

/-! ### Reachability and BSCCs -/

theorem edge_collapse_of_edge (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) {a b : {s // s ∉ R}} (h : M.Edge a b) :
    (M.collapseEdges R i j hA hX hE).Edge a b := by
  change 0 < (M.collapseEdges R i j hA hX hE).P a b
  rw [collapse_P]
  refine lt_of_lt_of_le h (le_add_of_nonneg_right ?_)
  split_ifs
  · exact Finset.sum_nonneg fun x _ => M.P_nonneg a x
  · exact le_rfl

theorem edge_collapse_source (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) {x : St} (hx : x ∈ R) (h : 0 < M.P i x) :
    (M.collapseEdges R i j hA hX hE).Edge i j := by
  change 0 < (M.collapseEdges R i j hA hX hE).P i j
  rw [collapse_P, ite_eq_left rfl, hA, zero_add]
  exact lt_of_lt_of_le h (Finset.single_le_sum (fun y _ => M.P_nonneg i y) hx)

theorem reachable_of_edge_collapse (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) {a b : {s // s ∉ R}}
    (h : (M.collapseEdges R i j hA hX hE).Edge a b) : M.Reachable a b := by
  change 0 < (M.collapseEdges R i j hA hX hE).P a b at h
  rw [collapse_P] at h
  by_cases hP : 0 < M.P a b
  · exact Relation.ReflTransGen.single hP
  split_ifs at h with hb
  · subst hb
    have hm : 0 < M.collapseMass R a := by linarith [M.P_nonneg a b]
    obtain ⟨x, hx, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun y _ => M.P_nonneg a y)).1 hm
    exact (Relation.ReflTransGen.single (r := M.Edge) hpos).tail (show M.Edge x b by
      rw [MarkovChain.Edge, hX x hx]; exact one_pos)
  · exact absurd (by simpa using h) hP

/-- **Reachability between retained states** is the same in `M` and the collapsed chain. -/
theorem reachable_collapse_iff (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) (a b : {s // s ∉ R}) :
    (M.collapseEdges R i j hA hX hE).Reachable a b ↔ M.Reachable a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact ih.trans (reachable_of_edge_collapse hA hX hE e)
  · intro h
    have key : ∀ {s : St}, M.Reachable a s →
        (∀ hs : s ∉ R, (M.collapseEdges R i j hA hX hE).Reachable a ⟨s, hs⟩) ∧
          (s ∈ R → (M.collapseEdges R i j hA hX hE).Reachable a i ∧ 0 < M.P i s) := by
      intro s hs
      induction hs with
      | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h a.2⟩
      | @tail b c _ e ih =>
        constructor
        · intro hc
          by_cases hb : b ∈ R
          · obtain ⟨hai, hix⟩ := ih.2 hb
            have hcj : c = j := by
              by_contra hcj
              exact (ne_of_gt e) (P_removed_eq_zero hX hb hcj)
            have : (⟨c, hc⟩ : {s // s ∉ R}) = j := Subtype.ext hcj
            rw [this]
            exact hai.tail (edge_collapse_source hA hX hE hb hix)
          · exact (ih.1 hb).tail (edge_collapse_of_edge hA hX hE (a := ⟨b, hb⟩) e)
        · intro hc
          have hbi : b = i := by
            by_contra hbi
            exact (ne_of_gt e) (hE b hbi c hc)
          subst hbi
          exact ⟨ih.1 i.2, e⟩
    exact key h |>.1 b.2

theorem exists_reachable_retained (hX : ∀ x ∈ R, M.P x j = 1) (s : St) :
    ∃ t : {s // s ∉ R}, M.Reachable s t := by
  by_cases hs : s ∈ R
  · exact ⟨j, Relation.ReflTransGen.single (show 0 < M.P s j by rw [hX s hs]; exact one_pos)⟩
  · exact ⟨⟨s, hs⟩, Relation.ReflTransGen.refl⟩

/-! ### Reach probabilities -/

/-- The escape probabilities of a BSCC `C` of `M` and of its retained part agree on retained
states. -/
theorem escapeProb_collapse (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) {C : Set St} (hC : M.IsBSCC C)
    (t : {s // s ∉ R}) :
    M.escapeProb C t = (M.collapseEdges R i j hA hX hE).escapeProb (Subtype.val ⁻¹' C) t := by
  set M' := M.collapseEdges R i j hA hX hE
  set C' : Set {s // s ∉ R} := Subtype.val ⁻¹' C
  have hCR : ∀ x ∈ R, x ∈ C → (j : St) ∈ C := fun x hx hxC =>
    hC.2.1 x hxC j (show 0 < M.P x j by rw [hX x hx]; exact one_pos)
  apply le_antisymm
  · -- the restriction of `escapeProb C` is a sub-solution for `M'`
    refine M'.le_escapeProb C' (v := fun k : {s // s ∉ R} => M.escapeProb C k)
      (fun k => M.escapeProb_le_one C k) (fun k => ?_) t
    have hsum := collapse_sum_zero hA hX hE (Cᶜ.indicator (M.escapeProb C))
      (C'ᶜ.indicator fun l => M.escapeProb C l)
      (fun l => (indicator_preimage_subtype C _ l).symm) k
    have hcorr : ∑ x ∈ R, M.P k x * (Cᶜ.indicator (M.escapeProb C) x -
        C'ᶜ.indicator (fun l => M.escapeProb C l) j) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (M.P_nonneg k x) ?_
      rw [indicator_preimage_subtype, sub_nonpos]
      calc Cᶜ.indicator (M.escapeProb C) x ≤ M.escapeProb C x :=
            Set.indicator_le_self' (fun y _ => M.escapeProb_nonneg C y) x
        _ ≤ M.escMul C (M.escapeProb C) x := M.escapeProb_le_escMul C x
        _ = Cᶜ.indicator (M.escapeProb C) j := sum_removed hX hx _
    calc M.escapeProb C k ≤ M.escMul C (M.escapeProb C) k := M.escapeProb_le_escMul C k
      _ = _ := hsum
      _ ≤ M'.escMul C' (fun l => M.escapeProb C l) k := by
        rw [escMul]; linarith
  · -- the extension of `escapeProb C'` is a sub-solution for `M`
    set a' := M'.escapeProb C'
    let ext : St → ℝ := fun k => if h : k ∈ R then C'ᶜ.indicator a' j else a' ⟨k, h⟩
    have hext : ∀ k : {s // s ∉ R}, ext k = a' k := fun k => dite_eq_right k.2
    have hind : ∀ k : {s // s ∉ R}, Cᶜ.indicator ext k = C'ᶜ.indicator a' k := fun k => by
      rw [← indicator_preimage_subtype C ext k, funext hext]
    have hle := M.le_escapeProb C (v := ext) (fun k => ?_) (fun k => ?_) t
    · rwa [hext] at hle
    · simp only [ext]
      split_ifs
      · unfold Set.indicator
        split_ifs
        · exact M'.escapeProb_le_one C' j
        · exact zero_le_one
      · exact M'.escapeProb_le_one C' _
    · by_cases hk : k ∈ R
      · refine le_of_eq ?_
        rw [escMul, sum_removed hX hk, hind]
        exact dite_eq_left hk
      · have hsum := collapse_sum_zero hA hX hE (Cᶜ.indicator ext) (C'ᶜ.indicator a') hind
          ⟨k, hk⟩
        have hcorr : ∑ x ∈ R, M.P k x * (Cᶜ.indicator ext x - C'ᶜ.indicator a' j) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx' : ext x = C'ᶜ.indicator a' j := dite_eq_left hx
          by_cases hxC : x ∈ C
          · have hj : (j : {s // s ∉ R}) ∈ C' := hCR x hx hxC
            rw [Set.indicator_of_notMem (by simpa using hxC),
              Set.indicator_of_notMem (by simpa using hj), sub_self, mul_zero]
          · rw [Set.indicator_of_mem (by simpa using hxC), hx', sub_self, mul_zero]
        rw [hcorr, add_zero] at hsum
        calc ext k = a' ⟨k, hk⟩ := dite_eq_right hk
          _ ≤ M'.escMul C' a' ⟨k, hk⟩ := M'.escapeProb_le_escMul C' _
          _ = M.escMul C ext k := hsum.symm

variable [MeasurableSpace St] [MeasurableSingletonClass St]

theorem reachProb_collapse (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) {C : Set St} (hC : M.IsBSCC C)
    (t : {s // s ∉ R}) :
    M.reachProb t C = (M.collapseEdges R i j hA hX hE).reachProb t (Subtype.val ⁻¹' C) := by
  have hfun : (M.collapseEdges R i j hA hX hE).escapeProb (Subtype.val ⁻¹' C) =
      fun k : {s // s ∉ R} => M.escapeProb C k := funext fun k => (escapeProb_collapse hA hX hE hC k).symm
  rw [reachProb_eq, reachProb_eq, hfun, indicator_preimage_subtype]

/-! ### Cycle values -/

/-- First-step analysis transfers: the expected sum of an edge label up to the return to a
retained recurrent state `t` is the same in `M` and in the collapsed chain. -/
theorem integral_hitSum_collapse (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) (L : St → St → ℝ)
    (L' : {s // s ∉ R} → {s // s ∉ R} → ℝ)
    (hL' : ∀ a b, L' a b = if a = i ∧ b = j then M.collapseLabel R L a b else L a b)
    {C : Set St} (hC : M.IsBSCC C) (t : {s // s ∉ R}) (ht : (t : St) ∈ C) :
    ∫ ω, hitSum (t : St) L ω ∂(M.runMeasure t) =
      ∫ ω, hitSum t L' ω ∂((M.collapseEdges R i j hA hX hE).runMeasure t) := by
  set M' := M.collapseEdges R i j hA hX hE
  have hC' : M'.IsBSCC (Subtype.val ⁻¹' C) :=
    isBSCC_preimage (ι := Function.Embedding.subtype (· ∉ R))
      (reachable_collapse_iff hA hX hE) (exists_reachable_retained hX) hC
  obtain ⟨u', hu'⟩ := M'.exists_killed_solution hC' ht (M'.stepMean L')
  let ext : St → ℝ := fun k =>
    if h : k ∈ R then L k j + (if j = t then 0 else u' j) else u' ⟨k, h⟩
  have hext : ∀ k : {s // s ∉ R}, ext k = u' k := fun k => dite_eq_right k.2
  have hG : ∀ k : {s // s ∉ R}, (if (k : St) = t then 0 else ext k) =
      (if k = t then 0 else u' k) := fun k => by
    simp only [Subtype.coe_inj, hext]
  have hsol : ∀ y ∈ C, ext y = M.stepMean L y + M.killedMul t ext y := by
    intro y hy
    rw [stepMean_add_killedMul]
    by_cases hyR : y ∈ R
    · rw [sum_removed hX hyR, hG]
      exact dite_eq_left hyR
    · have hsum := collapse_sum hA hX hE L L' hL' (fun k => if k = t then 0 else ext k)
        (fun k => if k = t then 0 else u' k) hG ⟨y, hyR⟩
      have hcorr : ∑ x ∈ R, M.P y x * ((if x = t then 0 else ext x) -
          (L x j + if j = t then 0 else u' j)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxt : x ≠ t := fun h => t.2 (h ▸ hx)
        rw [ite_eq_right hxt, show ext x = _ from dite_eq_left hx, sub_self, mul_zero]
      rw [hcorr, add_zero] at hsum
      rw [hsum, show ext y = u' ⟨y, hyR⟩ from dite_eq_right hyR, hu' ⟨y, hyR⟩ hy,
        stepMean_add_killedMul]
  rw [M.integral_hitSum hC ht ht L hsol, M'.integral_hitSum hC' ht ht L' hu', hext]

theorem cycleRatio_collapse (hA : M.P i j = 0) (hX : ∀ x ∈ R, M.P x j = 1)
    (hE : ∀ k : St, k ≠ i → ∀ x ∈ R, M.P k x = 0) (t : {s // s ∉ R})
    (ht : M.IsRecurrent t) :
    M.cycleRatio t = (M.collapseEdges R i j hA hX hE).cycleRatio t := by
  obtain ⟨C, hC, htC⟩ := ht
  simp only [cycleRatio, expectedCycleReward, expectedCycleDuration, cycleReward_eq_hitSum,
    cycleDuration_eq_hitSum]
  rw [integral_hitSum_collapse hA hX hE M.r (M.collapseEdges R i j hA hX hE).r (fun _ _ => rfl)
      hC t htC,
    integral_hitSum_collapse hA hX hE M.d (M.collapseEdges R i j hA hX hE).d (fun _ _ => rfl)
      hC t htC]

end Collapse

/-- **Lemma 5.7 (Edge Collapse)**. -/
theorem lemma_5_7 : Statements.lemma_5_7_stmt := by
  intro St _ _ _ _ M R i j hA hX hE
  exact isSummary_of_embedding (reachable_collapse_iff hA hX hE) (exists_reachable_retained hX)
    (fun C hC t => reachProb_collapse hA hX hE hC t) (fun t ht => cycleRatio_collapse hA hX hE t ht)

end FMS.Sec5

end
