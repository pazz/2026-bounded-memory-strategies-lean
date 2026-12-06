module

public import FMS.Sec2.Reach
public import FMS.Statements.Sec5.LoopElim
public import FMS.Sec5.Summary

/-!
# Loop elimination (Lemma 5.13)

Write `α = P(n,n)`, `q = 1 - α` and `M' = M.eliminateLoop n hloop hexit`. The rows `y ≠ n`
of `M'` (probabilities and labels) are those of `M`.

As in the paper, the proof shows that `M'` is a summary of `M` (`isSummary_loopElim`, with
the identity embedding on both sides) and then applies Lemma 5.6. It uses no coupling of runs,
only one identity of one-step sums at `n` (`loopElim_sum`): for labels `L`, the
loop-eliminated labels `L' = loopElimLabel n L` and any `G`,
`∑ₖ P(n,k)(L(n,k) + G k) = α G n + q ∑ₖ P'(n,k)(L'(n,k) + G k)`. With it:

* reachability is the same in `M` and `M'` (only the self-loop at `n` is dropped), so the
  BSCCs are the same (`bsccEquiv` in `FMS/Sec2/Reach.lean`);
* for every `C`, the escape probability of one chain, cut off on `C`, is a sub-solution of the
  other chain's escape system, so the escape probabilities agree off `C`, and hence the reach
  probabilities agree (`reachProb_loopElim`);
* a solution `u'` of `M'`'s cycle linear system for the return to `t` gives one of `M`'s:
  `u'` itself if `t ≠ n`, and `u'` with `u n = q u' n` if `t = n`. By first-step analysis
  (`integral_hitSum`) the expected cycle reward and duration in `M` are those in `M'` times
  `q` (if `t = n`, the paper's `𝔼^{M'}_n[XRS] = 𝔼^M_n[XRS]/(1-α)`) or `1`, so the cycle
  ratios agree (`cycleRatio_loopElim`).

Lemma 5.13 then follows from Lemma 5.6 (`lemma_5_6`):
`lemma_5_13_of_summary_sufficient` derives it from the statement of Lemma 5.6, and
`lemma_5_13` applies it to the proof.
-/

@[expose] public section

namespace FMS.Sec5

open MeasureTheory FMS.MarkovChain Finset

variable {St : Type*} [Fintype St] [DecidableEq St]

section Loop

variable {M : MarkovChain St} {n : St} {hloop : 0 < M.P n n} {hexit : M.P n n < 1}

theorem loopElim_P_of_ne {y : St} (hy : y ≠ n) (k : St) :
    (M.eliminateLoop n hloop hexit).P y k = M.P y k := by
  simp [eliminateLoop, hy, MarkovChain.row]

theorem loopElim_P_self (k : St) :
    (M.eliminateLoop n hloop hexit).P n k = if k = n then 0 else M.P n k / M.exitProb n := by
  simp [eliminateLoop, loopElimRow]

theorem loopElim_r :
    (M.eliminateLoop n hloop hexit).r = M.loopElimLabel n M.r := rfl

theorem loopElim_d :
    (M.eliminateLoop n hloop hexit).d = M.loopElimLabel n M.d := rfl

theorem loopElimLabel_of_ne (L : St → St → ℝ) {y : St} (hy : y ≠ n) (k : St) :
    M.loopElimLabel n L y k = L y k := by
  simp [loopElimLabel, hy]

theorem exitProb_pos (hexit : M.P n n < 1) : 0 < M.exitProb n := by
  rw [M.exitProb_eq]; exact sub_pos.mpr hexit

/-- **The key identity** at `n`: `∑ₖ P(n,k)(L(n,k) + G k) = α G n + q ∑ₖ P'(n,k)(L'(n,k) + G k)`. -/
theorem loopElim_sum (L : St → St → ℝ) (G : St → ℝ) :
    ∑ k, M.P n k * (L n k + G k) =
      M.P n n * G n + M.exitProb n *
        ∑ k, (M.eliminateLoop n hloop hexit).P n k * (M.loopElimLabel n L n k + G k) := by
  have hq := exitProb_pos (M := M) hexit
  have hqs : ∑ k ∈ univ.erase n, M.P n k = M.exitProb n := by
    rw [M.exitProb_eq, ← M.P_row_sum n, ← Finset.add_sum_erase _ _ (mem_univ n)]
    ring
  rw [← Finset.add_sum_erase _ _ (mem_univ n), ← Finset.add_sum_erase _ _ (mem_univ n),
    loopElim_P_self, ite_eq_left rfl, zero_mul, zero_add, Finset.mul_sum]
  have hterm : ∀ k ∈ univ.erase n,
      M.exitProb n * ((M.eliminateLoop n hloop hexit).P n k * (M.loopElimLabel n L n k + G k)) =
        M.P n k * (L n k + G k) + M.P n k * (M.P n n / M.exitProb n * L n n) := by
    intro k hk
    have hkn : k ≠ n := Finset.ne_of_mem_erase hk
    rw [loopElim_P_self, ite_eq_right hkn]
    by_cases hP : M.P n k = 0
    · simp [hP]
    · simp only [loopElimLabel, ne_eq, not_true_eq_false, ite_false, hkn, hP, or_self]
      field_simp
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hqs]
  field_simp
  ring

/-- `loopElim_sum` without labels. -/
theorem loopElim_sum_zero (G : St → ℝ) :
    ∑ k, M.P n k * G k =
      M.P n n * G n + M.exitProb n * ∑ k, (M.eliminateLoop n hloop hexit).P n k * G k := by
  simpa [loopElimLabel] using loopElim_sum (hloop := hloop) (hexit := hexit) (fun _ _ => 0) G

/-! ### Reachability -/

theorem loopElim_edge {a b : St} (h : (M.eliminateLoop n hloop hexit).Edge a b) :
    M.Edge a b := by
  change 0 < (M.eliminateLoop n hloop hexit).P a b at h
  change 0 < M.P a b
  by_cases ha : a = n
  · subst ha
    rw [loopElim_P_self] at h
    split_ifs at h
    · exact absurd h (lt_irrefl _)
    · exact (div_pos_iff_of_pos_right (exitProb_pos hexit)).1 h
  · rwa [loopElim_P_of_ne ha] at h

theorem edge_loopElim {a b : St} (h : M.Edge a b) (hab : a ≠ b) :
    (M.eliminateLoop n hloop hexit).Edge a b := by
  change 0 < (M.eliminateLoop n hloop hexit).P a b
  by_cases ha : a = n
  · subst ha
    rw [loopElim_P_self, ite_eq_right (Ne.symm hab)]
    exact div_pos h (exitProb_pos hexit)
  · rwa [loopElim_P_of_ne ha]

/-- Reachability is the same in `M` and `M'`: only the self-loop at `n` is removed. -/
theorem reachable_loopElim_iff (a b : St) :
    (M.eliminateLoop n hloop hexit).Reachable a b ↔ M.Reachable a b := by
  constructor
  · intro h
    exact Relation.ReflTransGen.mono (fun _ _ e => loopElim_edge e) a b h
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ e ih =>
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · exact ih.tail (edge_loopElim e hbc)

/-! ### Reach probabilities -/

/-- One-step escape sums at `n`. -/
theorem escMul_loopElim_self (C : Set St) (v : St → ℝ) :
    M.escMul C v n = M.P n n * Cᶜ.indicator v n +
      M.exitProb n * (M.eliminateLoop n hloop hexit).escMul C v n :=
  loopElim_sum_zero _

theorem escMul_loopElim_of_ne (C : Set St) (v : St → ℝ) {y : St} (hy : y ≠ n) :
    M.escMul C v y = (M.eliminateLoop n hloop hexit).escMul C v y := by
  simp only [escMul, loopElim_P_of_ne hy]

/-- A sub-solution transfer: if `v` is a fixed point bounded by `1` of the escape system of
`M₁`, `Cᶜ.indicator v` is a sub-solution of the escape system of `M₂`, provided the two
agree away from `n` and satisfy the stated inequality at `n`. -/
theorem escapeProb_le_of_transfer {M₁ M₂ : MarkovChain St} (C : Set St)
    (hne : ∀ v : St → ℝ, ∀ y, y ≠ n → M₁.escMul C v y = M₂.escMul C v y)
    (hn : n ∉ C → M₁.escapeProb C n ≤ M₂.escMul C (M₁.escapeProb C) n) {y : St} (hy : y ∉ C) :
    M₁.escapeProb C y ≤ M₂.escapeProb C y := by
  set v := M₁.escapeProb C
  have hw := M₂.le_escapeProb C (v := Cᶜ.indicator v)
    (fun z => (Set.indicator_le_self' (fun z _ => M₁.escapeProb_nonneg C z) z).trans
      (M₁.escapeProb_le_one C z)) (fun z => ?_) y
  · rwa [Set.indicator_of_mem (by simpa using hy)] at hw
  · unfold escMul
    rw [Set.indicator_indicator, Set.inter_self]
    by_cases hz : z ∈ C
    · rw [Set.indicator_of_notMem (by simpa using hz)]
      exact M₂.escMul_nonneg C (fun z => M₁.escapeProb_nonneg C z) z
    · rw [Set.indicator_of_mem (by simpa using hz)]
      by_cases hzn : z = n
      · subst hzn; exact hn hz
      · rw [← escMul, ← hne v z hzn]
        exact M₁.escapeProb_le_escMul C z

theorem escapeProb_loopElim (C : Set St) {y : St} (hy : y ∉ C) :
    M.escapeProb C y = (M.eliminateLoop n hloop hexit).escapeProb C y := by
  set M' := M.eliminateLoop n hloop hexit
  have hq := exitProb_pos (M := M) hexit
  apply le_antisymm
  · refine escapeProb_le_of_transfer C (fun v z hz => escMul_loopElim_of_ne C v hz)
      (fun hn => ?_) hy
    have h1 := M.escapeProb_le_escMul C n
    rw [escMul_loopElim_self (hloop := hloop) (hexit := hexit),
      Set.indicator_of_mem (by simpa using hn), M.exitProb_eq] at h1
    rw [M.exitProb_eq] at hq
    nlinarith
  · refine escapeProb_le_of_transfer C (fun v z hz => (escMul_loopElim_of_ne C v hz).symm)
      (fun hn => ?_) hy
    have h1 := M'.escapeProb_le_escMul C n
    rw [escMul_loopElim_self (hloop := hloop) (hexit := hexit),
      Set.indicator_of_mem (by simpa using hn), M.exitProb_eq]
    rw [M.exitProb_eq] at hq
    nlinarith

end Loop

variable [MeasurableSpace St] [MeasurableSingletonClass St]

theorem reachProb_loopElim {M : MarkovChain St} {n : St} (hloop : 0 < M.P n n)
    (hexit : M.P n n < 1) (C : Set St) (s : St) :
    M.reachProb s C = (M.eliminateLoop n hloop hexit).reachProb s C := by
  rw [reachProb_eq, reachProb_eq]
  by_cases hs : s ∈ C
  · simp [Set.indicator_of_notMem (by simpa using hs : s ∉ Cᶜ)]
  · rw [Set.indicator_of_mem (by simpa using hs), Set.indicator_of_mem (by simpa using hs),
      escapeProb_loopElim C hs]

/-! ### Cycle values -/

/-- First-step analysis transfers: the expected sum of an edge label up to the return to a
recurrent state `t` in `M` is `c` times that in `M'`, with `c = q` if `t = n` and `c = 1`
otherwise. -/
theorem integral_hitSum_loopElim {M : MarkovChain St} {n : St} (hloop : 0 < M.P n n)
    (hexit : M.P n n < 1) (L : St → St → ℝ) {C : Set St} (hC : M.IsBSCC C) {t : St}
    (ht : t ∈ C) :
    ∫ ω, hitSum t L ω ∂(M.runMeasure t) =
      (if t = n then M.exitProb n else 1) *
        ∫ ω, hitSum t (M.loopElimLabel n L) ω ∂((M.eliminateLoop n hloop hexit).runMeasure t) := by
  set M' := M.eliminateLoop n hloop hexit
  set L' := M.loopElimLabel n L
  have hC' : M'.IsBSCC C :=
    isBSCC_preimage (ι := Function.Embedding.refl St) (fun a b => reachable_loopElim_iff a b)
      (fun s => ⟨s, Relation.ReflTransGen.refl⟩) hC
  obtain ⟨u', hu'⟩ := M'.exists_killed_solution hC' ht (M'.stepMean L')
  let u : St → ℝ := fun y => if y = n ∧ t = n then M.exitProb n * u' n else u' y
  have hG : ∀ k, (if k = t then 0 else u k) = (if k = t then 0 else u' k) := fun k => by
    by_cases hkt : k = t
    · simp [hkt]
    · simp only [hkt, ite_false, u]
      rw [ite_eq_right fun h => hkt (h.1.trans h.2.symm)]
  have hstep : ∀ (N : MarkovChain St) (H : St → St → ℝ) (w : St → ℝ) (y : St),
      N.stepMean H y + N.killedMul t w y = ∑ k, N.P y k * (H y k + if k = t then 0 else w k) :=
    fun N H w y => by simp only [stepMean, killedMul, ← sum_add_distrib, mul_add]
  have hsol : ∀ y ∈ C, u y = M.stepMean L y + M.killedMul t u y := by
    intro y hy
    rw [hstep]
    simp only [hG]
    have hu'y := hu' y hy
    rw [hstep] at hu'y
    by_cases hyn : y = n
    · subst hyn
      rw [loopElim_sum (hloop := hloop) (hexit := hexit), ← hu'y, M.exitProb_eq]
      by_cases htn : t = y
      · subst htn
        simp [u, M.exitProb_eq]
      · simp only [u, htn, and_false, ite_false, Ne.symm htn]
        ring
    · have hrow : ∀ k, M'.P y k * (L' y k + if k = t then 0 else u' k) =
          M.P y k * (L y k + if k = t then 0 else u' k) := fun k => by
        rw [loopElim_P_of_ne hyn, show L' y k = L y k from loopElimLabel_of_ne L hyn k]
      simp only [hrow] at hu'y
      rw [← hu'y]
      simp [u, hyn]
  rw [M.integral_hitSum hC ht ht L hsol, M'.integral_hitSum hC' ht ht L' hu']
  by_cases htn : t = n
  · subst htn; simp [u]
  · simp [u, htn]

theorem cycleRatio_loopElim {M : MarkovChain St} {n : St} (hloop : 0 < M.P n n)
    (hexit : M.P n n < 1) (t : St) (ht : M.IsRecurrent t) :
    M.cycleRatio t = (M.eliminateLoop n hloop hexit).cycleRatio t := by
  obtain ⟨C, hC, htC⟩ := ht
  simp only [cycleRatio, expectedCycleReward, expectedCycleDuration, cycleReward_eq_hitSum,
    cycleDuration_eq_hitSum]
  rw [integral_hitSum_loopElim hloop hexit M.r hC htC,
    integral_hitSum_loopElim hloop hexit M.d hC htC, loopElim_r, loopElim_d]
  have hc : (if t = n then M.exitProb n else 1) ≠ 0 := by
    split_ifs
    · exact (exitProb_pos hexit).ne'
    · exact one_ne_zero
  exact mul_div_mul_left _ _ hc

/-- **Loop elimination yields a summary**: `M'` is a summary of `M`, with the identity
embedding on both sides. -/
theorem isSummary_loopElim {M : MarkovChain St} {n : St} (hloop : 0 < M.P n n)
    (hexit : M.P n n < 1) :
    (M.eliminateLoop n hloop hexit).IsSummary M (Function.Embedding.refl St)
      (Function.Embedding.refl St) :=
  isSummary_of_embedding (fun a b => reachable_loopElim_iff a b)
    (fun s => ⟨s, Relation.ReflTransGen.refl⟩)
    (fun C _ t => reachProb_loopElim hloop hexit C t)
    (fun t ht => cycleRatio_loopElim hloop hexit t ht)

/-! ### Lemma 5.13 from Lemma 5.6 -/

universe u v w

/-- **Lemma 5.13 (loop elimination)**, from the statement of Lemma 5.6. -/
theorem lemma_5_13_of_summary_sufficient
    (h56 : Statements.lemma_5_6_stmt.{u, u, u}) :
    Statements.lemma_5_13_stmt.{u} := by
  intro S _ _ _ _ M n hloop hexit s
  exact h56 S S S M (M.eliminateLoop n hloop hexit) (Function.Embedding.refl S)
    (Function.Embedding.refl S) (isSummary_loopElim hloop hexit) s s rfl

/-- **Lemma 5.13 (loop elimination)**. -/
theorem lemma_5_13 : Statements.lemma_5_13_stmt.{u} :=
  lemma_5_13_of_summary_sufficient lemma_5_6

end FMS.Sec5

end
