module

public import FMS.Sec5.EdgeCollapse
public import FMS.Statements.Sec5.StateElim
public import FMS.Sec5.Summary

/-!
# State elimination (Lemma 5.10)

Write `T = {i // i ≠ n}` for the retained states, `M' = M.eliminateState n hn` and
`P'(y,k) = P(y,k) + P(y,n) P(n,k)`.

The paper's proof goes through an intermediate chain `M''` with auxiliary states and
Lemma 5.7. Here `M'` is compared with `M` directly, as in `FMS/Sec5/EdgeCollapse.lean`:
everything reduces to one identity of one-step sums (`elim_sum`): for labels `L` with
eliminated labels `L' = stateElimLabel n L`, a function `G` on the states of `M` and a
function `g` on `T` that agree on `T`, and `y ∈ T`,
`∑ₖ P(y,k)(L(y,k) + G k) = ∑_{k:T} P'(y,k)(L'(y,k) + g k) + P(y,n)(G n - ∑_{k:T} P(n,k)(L(n,k) + g k))`.
With it:

* reachability between retained states is the same in `M` and `M'` (a path never visits `n`
  twice in a row, since `P(n,n) = 0`), and `n` has a retained successor, so the BSCCs
  correspond (`bsccEquiv` in `FMS/Sec2/Reach.lean`);
* the escape probabilities of a BSCC `C` and of its retained part agree on `T`
  (`escapeProb_elim`), hence the reach probabilities agree;
* a solution `u'` of `M'`'s cycle linear system extends to one of `M`'s by
  `u(n) = ∑_{k:T} P(n,k)(L(n,k) + 1_{k≠t} u'(k))`, so by first-step analysis
  (`integral_hitSum`) the expected cycle rewards and durations agree.

So `M'` is a summary of `M` (`isSummary_eliminateState`), and Lemma 5.10 follows from
Lemma 5.6: `lemma_5_10_of_summary_sufficient`
derives it from the statement of Lemma 5.6, and `lemma_5_10` applies it to the proof.
-/

@[expose] public section

namespace FMS.Sec5

open MeasureTheory FMS.MarkovChain Finset

universe u v w

variable {St : Type*} [Fintype St] [DecidableEq St]

/-! ### Generic sums over the retained states -/

/-- Sums over the states split into the retained states and `n`. -/
theorem sum_ne_add (n : St) (f : St → ℝ) :
    ∑ k, f k = ∑ k : {k // k ≠ n}, f k + f n := by
  simpa only [add_comm (f n)] using Fintype.sum_eq_add_sum_subtype_ne f n

section Elim

variable {M : MarkovChain St} {n : St}

/-- From `n`, only retained states are entered. -/
theorem sum_from_elim (hn : M.P n n = 0) (f : St → ℝ) :
    ∑ k, M.P n k * f k = ∑ k : {k // k ≠ n}, M.P n k * f k := by
  rw [sum_ne_add n, hn, zero_mul, add_zero]

theorem sum_P_elim (hn : M.P n n = 0) : ∑ k : {k // k ≠ n}, M.P n k = 1 := by
  simpa [M.P_row_sum] using (sum_from_elim hn (fun _ => (1 : ℝ))).symm

theorem elim_P (hn : M.P n n = 0) (a b : {i // i ≠ n}) :
    (M.eliminateState n hn).P a b = M.P a b + M.P a n * M.P n b := rfl

theorem elim_P_mul_label (hn : M.P n n = 0) (L : St → St → ℝ) (a b : {i // i ≠ n}) :
    (M.eliminateState n hn).P a b * M.stateElimLabel n L a b =
      M.P a b * L a b + M.P a n * M.P n b * (L a n + L n b) := by
  rw [elim_P]
  unfold stateElimLabel stateElimProb
  have h0 := M.P_nonneg a b
  have h1 := mul_nonneg (M.P_nonneg a n) (M.P_nonneg n b)
  by_cases h : M.P a b + M.P a n * M.P n b = 0
  · have ha : M.P a b = 0 := by linarith
    have hb : M.P a n * M.P n b = 0 := by linarith
    rw [ha, hb]
    simp
  · exact mul_div_cancel₀ _ h

/-- **The key identity** comparing one-step sums of `M` and of the eliminated chain. -/
theorem elim_sum (hn : M.P n n = 0) (L : St → St → ℝ) (G : St → ℝ) (g : {i // i ≠ n} → ℝ)
    (hG : ∀ k : {i // i ≠ n}, G k = g k) (y : {i // i ≠ n}) :
    ∑ k, M.P y k * (L y k + G k) =
      ∑ k, (M.eliminateState n hn).P y k * (M.stateElimLabel n L y k + g k) +
        M.P y n * (G n - ∑ k : {i // i ≠ n}, M.P n k * (L n k + g k)) := by
  have h1 : ∀ k : {i // i ≠ n},
      (M.eliminateState n hn).P y k * (M.stateElimLabel n L y k + g k) =
        M.P y k * (L y k + g k) + M.P y n * (M.P n k * (L n k + g k)) +
          M.P y n * L y n * M.P n k := by
    intro k
    rw [mul_add, elim_P_mul_label, elim_P]
    ring
  rw [sum_ne_add n (fun k => M.P y k * (L y k + G k))]
  simp only [hG, h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_P_elim hn]
  ring

/-- `elim_sum` without labels. -/
theorem elim_sum_zero (hn : M.P n n = 0) (G : St → ℝ) (g : {i // i ≠ n} → ℝ)
    (hG : ∀ k : {i // i ≠ n}, G k = g k) (y : {i // i ≠ n}) :
    ∑ k, M.P y k * G k =
      ∑ k, (M.eliminateState n hn).P y k * g k +
        M.P y n * (G n - ∑ k : {i // i ≠ n}, M.P n k * g k) := by
  have := elim_sum hn (fun _ _ => 0) G g hG y
  simpa [stateElimLabel] using this

/-! ### Reachability and BSCCs -/

theorem elim_edge_iff (hn : M.P n n = 0) (a b : {i // i ≠ n}) :
    (M.eliminateState n hn).Edge a b ↔ M.Edge a b ∨ (M.Edge a n ∧ M.Edge n b) := by
  change 0 < M.P a b + M.P a n * M.P n b ↔ 0 < M.P a b ∨ (0 < M.P a n ∧ 0 < M.P n b)
  have h0 := M.P_nonneg a b
  have h1 := mul_nonneg (M.P_nonneg a n) (M.P_nonneg n b)
  constructor
  · intro h
    rcases h0.lt_or_eq with h2 | h2
    · exact Or.inl h2
    · rw [← h2, zero_add] at h
      exact Or.inr ⟨pos_of_mul_pos_left h (M.P_nonneg n b),
        pos_of_mul_pos_right h (M.P_nonneg a n)⟩
  · rintro (h | ⟨h2, h3⟩)
    · linarith
    · linarith [mul_pos h2 h3]

/-- **Reachability between retained states** is the same in `M` and the eliminated chain. -/
theorem reachable_elim_iff (hn : M.P n n = 0) (a b : {i // i ≠ n}) :
    (M.eliminateState n hn).Reachable a b ↔ M.Reachable a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      rcases (elim_edge_iff hn _ _).1 e with e | ⟨e1, e2⟩
      · exact ih.tail e
      · exact (ih.tail e1).tail e2
  · intro h
    have key : ∀ {s : St}, M.Reachable a s →
        (∀ hs : s ≠ n, (M.eliminateState n hn).Reachable a ⟨s, hs⟩) ∧
          (s = n → ∃ p : {i // i ≠ n}, (M.eliminateState n hn).Reachable a p ∧ M.Edge p n) := by
      intro s hs
      induction hs with
      | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h a.2⟩
      | @tail b c _ e ih =>
        constructor
        · intro hc
          by_cases hb : b = n
          · obtain ⟨p, hp, hpn⟩ := ih.2 hb
            rw [hb] at e
            exact hp.tail ((elim_edge_iff hn p ⟨c, hc⟩).2 (Or.inr ⟨hpn, e⟩))
          · exact (ih.1 hb).tail ((elim_edge_iff hn ⟨b, hb⟩ ⟨c, hc⟩).2 (Or.inl e))
        · intro hc
          rw [hc] at e
          have hb : b ≠ n := by
            intro hbn
            rw [hbn] at e
            exact (ne_of_gt e) hn
          exact ⟨⟨b, hb⟩, ih.1 hb, e⟩
    exact (key h).1 b.2

/-- Every state reaches a retained state: `n` has a retained successor. -/
theorem exists_reachable_elim (hn : M.P n n = 0) (s : St) :
    ∃ t : {i // i ≠ n}, M.Reachable s t := by
  by_cases hs : s = n
  · rw [hs]
    obtain ⟨k, -, hk⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (f := fun y : {i // i ≠ n} => M.P n y) (fun y _ => M.P_nonneg n y)).1
      (by rw [sum_P_elim hn]; exact one_pos)
    exact ⟨k, Relation.ReflTransGen.single hk⟩
  · exact ⟨⟨s, hs⟩, Relation.ReflTransGen.refl⟩

/-! ### Reach probabilities -/

/-- The escape probabilities of a BSCC `C` of `M` and of its retained part agree on retained
states. -/
theorem escapeProb_elim (hn : M.P n n = 0) {C : Set St} (hC : M.IsBSCC C)
    (t : {i // i ≠ n}) :
    M.escapeProb C t = (M.eliminateState n hn).escapeProb (Subtype.val ⁻¹' C) t := by
  set M' := M.eliminateState n hn
  set C' : Set {i // i ≠ n} := Subtype.val ⁻¹' C with hC'
  apply le_antisymm
  · -- the restriction of `escapeProb C` is a sub-solution for `M'`
    refine M'.le_escapeProb C' (v := fun k : {i // i ≠ n} => M.escapeProb C k)
      (fun k => M.escapeProb_le_one C k) (fun k => ?_) t
    have hsum := elim_sum_zero hn (Cᶜ.indicator (M.escapeProb C))
      (C'ᶜ.indicator fun l => M.escapeProb C l)
      (fun l => (indicator_preimage_subtype C _ l).symm) k
    have hcorr : M.P k n * (Cᶜ.indicator (M.escapeProb C) n -
        ∑ l : {i // i ≠ n}, M.P n l * C'ᶜ.indicator (fun l => M.escapeProb C l) l) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (M.P_nonneg k n) ?_
      simp only [hC', indicator_preimage_subtype]
      rw [← sum_from_elim hn (Cᶜ.indicator (M.escapeProb C)), sub_nonpos]
      calc Cᶜ.indicator (M.escapeProb C) n ≤ M.escapeProb C n :=
            Set.indicator_le_self' (fun y _ => M.escapeProb_nonneg C y) n
        _ ≤ M.escMul C (M.escapeProb C) n := M.escapeProb_le_escMul C n
    calc M.escapeProb C k ≤ M.escMul C (M.escapeProb C) k := M.escapeProb_le_escMul C k
      _ = _ := hsum
      _ ≤ M'.escMul C' (fun l => M.escapeProb C l) k := by
        rw [escMul]; linarith
  · -- the extension of `escapeProb C'` is a sub-solution for `M`
    set a' := M'.escapeProb C'
    let ext : St → ℝ := fun k =>
      if h : k = n then ∑ l : {i // i ≠ n}, M.P n l * C'ᶜ.indicator a' l else a' ⟨k, h⟩
    have hext : ∀ k : {i // i ≠ n}, ext k = a' k := fun k => dite_eq_right k.2
    have hextn : ext n = ∑ l : {i // i ≠ n}, M.P n l * C'ᶜ.indicator a' l := dite_eq_left rfl
    have hind : ∀ k : {i // i ≠ n}, Cᶜ.indicator ext k = C'ᶜ.indicator a' k := fun k => by
      rw [← indicator_preimage_subtype C ext k, funext hext]
    have hind1 : ∀ l, C'ᶜ.indicator a' l ≤ 1 := fun l => by
      unfold Set.indicator
      split_ifs
      · exact M'.escapeProb_le_one C' l
      · exact zero_le_one
    have hle := M.le_escapeProb C (v := ext) (fun k => ?_) (fun k => ?_) t
    · rwa [hext] at hle
    · by_cases hk : k = n
      · rw [hk, hextn]
        calc _ ≤ ∑ l : {i // i ≠ n}, M.P n l * 1 :=
              Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hind1 l) (M.P_nonneg n l)
          _ = 1 := by simp [sum_P_elim hn]
      · rw [show ext k = a' ⟨k, hk⟩ from dite_eq_right hk]
        exact M'.escapeProb_le_one C' _
    · by_cases hk : k = n
      · rw [hk]
        refine le_of_eq ?_
        rw [escMul, sum_from_elim hn, hextn]
        exact Finset.sum_congr rfl fun l _ => by rw [hind]
      · have hsum := elim_sum_zero hn (Cᶜ.indicator ext) (C'ᶜ.indicator a') hind ⟨k, hk⟩
        have hcorr : Cᶜ.indicator ext n -
            ∑ l : {i // i ≠ n}, M.P n l * C'ᶜ.indicator a' l = 0 := by
          by_cases hnC : n ∈ C
          · have h0 : ∑ l : {i // i ≠ n}, M.P n l * C'ᶜ.indicator a' l = 0 :=
              Finset.sum_eq_zero fun l _ => by
                by_cases hl : M.P n l = 0
                · rw [hl, zero_mul]
                · have hlC : (l : St) ∈ C :=
                    hC.2.1 n hnC l (lt_of_le_of_ne (M.P_nonneg n l) (Ne.symm hl))
                  rw [Set.indicator_of_notMem (by simpa [hC'] using hlC), mul_zero]
            rw [Set.indicator_of_notMem (by simpa using hnC), h0, sub_self]
          · rw [Set.indicator_of_mem (by simpa using hnC), hextn, sub_self]
        dsimp only at hsum
        rw [hcorr, mul_zero, add_zero] at hsum
        calc ext k = a' ⟨k, hk⟩ := dite_eq_right hk
          _ ≤ M'.escMul C' a' ⟨k, hk⟩ := M'.escapeProb_le_escMul C' _
          _ = M.escMul C ext k := hsum.symm

variable [MeasurableSpace St] [MeasurableSingletonClass St]

theorem reachProb_elim (hn : M.P n n = 0) {C : Set St} (hC : M.IsBSCC C)
    (t : {i // i ≠ n}) :
    M.reachProb t C = (M.eliminateState n hn).reachProb t (Subtype.val ⁻¹' C) := by
  have hfun : (M.eliminateState n hn).escapeProb (Subtype.val ⁻¹' C) =
      fun k : {i // i ≠ n} => M.escapeProb C k :=
    funext fun k => (escapeProb_elim hn hC k).symm
  rw [reachProb_eq, reachProb_eq, hfun, indicator_preimage_subtype]

/-! ### Cycle values -/

/-- First-step analysis transfers: the expected sum of an edge label up to the return to a
retained recurrent state `t` is the same in `M` and in the eliminated chain. -/
theorem integral_hitSum_elim (hn : M.P n n = 0) (L : St → St → ℝ) {C : Set St}
    (hC : M.IsBSCC C) (t : {i // i ≠ n}) (ht : (t : St) ∈ C) :
    ∫ ω, hitSum (t : St) L ω ∂(M.runMeasure t) =
      ∫ ω, hitSum t (fun a b : {i // i ≠ n} => M.stateElimLabel n L a b) ω ∂((M.eliminateState n hn).runMeasure t) := by
  set M' := M.eliminateState n hn
  have hC' : M'.IsBSCC (Subtype.val ⁻¹' C) :=
    isBSCC_preimage (ι := Function.Embedding.subtype (· ≠ n))
      (reachable_elim_iff hn) (exists_reachable_elim hn) hC
  obtain ⟨u', hu'⟩ := M'.exists_killed_solution hC' ht (M'.stepMean fun a b => M.stateElimLabel n L a b)
  let g : {i // i ≠ n} → ℝ := fun k => if k = t then 0 else u' k
  let ext : St → ℝ := fun k =>
    if h : k = n then ∑ l : {i // i ≠ n}, M.P n l * (L n l + g l) else u' ⟨k, h⟩
  have hext : ∀ k : {i // i ≠ n}, ext k = u' k := fun k => dite_eq_right k.2
  have hextn : ext n = ∑ l : {i // i ≠ n}, M.P n l * (L n l + g l) := dite_eq_left rfl
  have hG : ∀ k : {i // i ≠ n}, (if (k : St) = t then 0 else ext k) = g k := fun k => by
    simp only [g, Subtype.coe_inj, hext]
  have hsol : ∀ y ∈ C, ext y = M.stepMean L y + M.killedMul t ext y := by
    intro y hy
    rw [stepMean_add_killedMul]
    by_cases hyn : y = n
    · rw [hyn, sum_from_elim hn, hextn]
      exact Finset.sum_congr rfl fun l _ => by rw [hG]
    · have hsum := elim_sum hn L (fun k => if k = t then 0 else ext k) g hG ⟨y, hyn⟩
      have hcorr : (if n = (t : St) then 0 else ext n) -
          ∑ l : {i // i ≠ n}, M.P n l * (L n l + g l) = 0 := by
        rw [ite_eq_right (fun h => t.2 h.symm), hextn, sub_self]
      dsimp only at hsum
      rw [hcorr, mul_zero, add_zero] at hsum
      rw [hsum, show ext y = u' ⟨y, hyn⟩ from dite_eq_right hyn, hu' ⟨y, hyn⟩ hy,
        stepMean_add_killedMul]
  rw [M.integral_hitSum hC ht ht L hsol, M'.integral_hitSum hC' ht ht _ hu', hext]

theorem cycleRatio_elim (hn : M.P n n = 0) (t : {i // i ≠ n}) (ht : M.IsRecurrent t) :
    M.cycleRatio t = (M.eliminateState n hn).cycleRatio t := by
  obtain ⟨C, hC, htC⟩ := ht
  have h1 := integral_hitSum_elim hn M.r hC t htC
  have h2 := integral_hitSum_elim hn M.d hC t htC
  simp only [cycleRatio, expectedCycleReward, expectedCycleDuration, cycleReward_eq_hitSum,
    cycleDuration_eq_hitSum]
  exact congrArg₂ (· / ·) h1 h2

/-- **The eliminated chain is a summary of `M`**, with the retained states shared. -/
theorem isSummary_eliminateState (hn : M.P n n = 0) :
    (M.eliminateState n hn).IsSummary M (Function.Embedding.refl St)
      (Function.Embedding.subtype (· ≠ n)) :=
  isSummary_of_embedding (reachable_elim_iff hn) (exists_reachable_elim hn)
    (fun _ hC t => reachProb_elim hn hC t) (fun t ht => cycleRatio_elim hn t ht)

end Elim

/-! ### Lemma 5.10 from Lemma 5.6 -/

/-- **Lemma 5.10 (state elimination)**, from the statement of Lemma 5.6. -/
theorem lemma_5_10_of_summary_sufficient
    (h56 : Statements.lemma_5_6_stmt.{u, u, u}) :
    Statements.lemma_5_10_stmt.{u} := by
  intro St _ _ _ _ M n hn s
  exact h56 St {i // i ≠ n} St M (M.eliminateState n hn) _ _ (isSummary_eliminateState hn) s s rfl

/-- **Lemma 5.10 (state elimination)**. -/
theorem lemma_5_10 : Statements.lemma_5_10_stmt.{u} :=
  lemma_5_10_of_summary_sufficient lemma_5_6

end FMS.Sec5

end
