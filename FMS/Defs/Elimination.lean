module

public import FMS.Defs.MarkovChain

/-!
# State-space reductions (§5)

The elementary reductions of Definitions 5.8 and 5.11 and the construction in
Lemma 5.7 produce chains whose states are the retained subtype, or the original
type for loop elimination. The transition rows are built as `Distr`s. Labels on newly absent
edges are zero. Unaffected rows or edges retain their original labels.
-/

@[expose] public section

namespace FMS.MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

private theorem sum_excluding (f : S → ℝ) (n : S) :
    (∑ j : {j // j ≠ n}, f j) + f n = ∑ j, f j := by
  rw [← Finset.sum_subtype (Finset.univ.erase n) (by simp : ∀ j, j ∈ Finset.univ.erase n ↔ j ≠ n)]
  exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ n)

/-- Probability of leaving `n` in one step. -/
def exitProb (n : S) : ℝ := ∑ j : {j // j ≠ n}, M.P n j

theorem exitProb_eq (n : S) : M.exitProb n = 1 - M.P n n := by
  have h := sum_excluding (M.P n) n
  rw [M.P_row_sum] at h
  exact eq_sub_of_add_eq h

private theorem weightedDuration_nonneg {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < p → 0 < d) :
    0 ≤ p * d := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_pos h (hd h)).le

/-- Probability of the direct edge or the two-step path through `n`. -/
def stateElimProb (n i j : S) : ℝ := M.P i j + M.P i n * M.P n j

/-- Conditional average of a label after removing a state. -/
noncomputable def stateElimLabel (n : S) (label : S → S → ℝ) (i j : S) : ℝ :=
  (M.P i j * label i j + (M.P i n * M.P n j) * (label i n + label n j)) /
    M.stateElimProb n i j

/-- Transition row after removing a state without a loop. -/
def stateElimRow (n : S) (hn : M.P n n = 0) (i : {i // i ≠ n}) :
    Distr {j // j ≠ n} where
  prob j := M.stateElimProb n i j
  nonneg j := add_nonneg (M.P_nonneg i j) (mul_nonneg (M.P_nonneg i n) (M.P_nonneg n j))
  sum_eq_one := by
    simp only [stateElimProb, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ j : {j // j ≠ n}, M.P i j) + M.P i n * M.exitProb n = 1
    simpa [M.exitProb_eq, hn, M.P_row_sum] using sum_excluding (M.P i) n

/-- Eliminate a state without a self-loop (Definition 5.8). The new labels are
conditional averages over the direct edge and the path through `n`. -/
noncomputable def eliminateState (n : S) (hn : M.P n n = 0) : MarkovChain {i // i ≠ n} where
  P i j := M.stateElimRow n hn i j
  r i j := M.stateElimLabel n M.r i j
  d i j := M.stateElimLabel n M.d i j
  P_nonneg i := (M.stateElimRow n hn i).nonneg
  P_row_sum i := (M.stateElimRow n hn i).sum_eq_one
  d_pos i j hp := by
    change 0 < M.stateElimProb n i j at hp
    apply div_pos _ hp
    have hVia : 0 < M.P i n * M.P n j → 0 < M.d i n + M.d n j := by
      intro h
      exact add_pos (M.d_pos i n (pos_of_mul_pos_left h (M.P_nonneg n j)))
        (M.d_pos n j (pos_of_mul_pos_right h (M.P_nonneg i n)))
    have hEdge : 0 < M.P i j ∨ 0 < M.P i n * M.P n j := by
      by_contra! h
      exact (not_lt_of_ge (add_nonpos h.1 h.2)) hp
    rcases hEdge with hDirect | hIndirect
    · exact add_pos_of_pos_of_nonneg (mul_pos hDirect (M.d_pos i j hDirect))
        (weightedDuration_nonneg (mul_nonneg (M.P_nonneg i n) (M.P_nonneg n j)) hVia)
    · exact add_pos_of_nonneg_of_pos (weightedDuration_nonneg (M.P_nonneg i j) (M.d_pos i j))
        (mul_pos hIndirect (hVia hIndirect))

/-- Transition row at a state, conditioned on leaving it. -/
noncomputable def loopElimRow (n : S) (hq : 0 < M.exitProb n) : Distr S where
  prob j := if j = n then 0 else M.P n j / M.exitProb n
  nonneg j := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (M.P_nonneg n j) hq.le
  sum_eq_one := by
    rw [← sum_excluding _ n]
    have h (j : {j // j ≠ n}) : (if (j : S) = n then 0 else M.P n j / M.exitProb n) =
        M.P n j / M.exitProb n := ite_eq_right j.property
    simp only [h, ite_true, add_zero, ← Finset.sum_div]
    exact div_self hq.ne'

/-- Label after replacing a loop and its following exit by a single edge. -/
noncomputable def loopElimLabel (n : S) (label : S → S → ℝ) (i j : S) : ℝ := by
  classical
  exact if i ≠ n then label i j
    else if j = n ∨ M.P n j = 0 then 0
    else label n j + M.P n n / M.exitProb n * label n n

/-- Remove a positive self-loop at a nonabsorbing state (Definition 5.11). The outgoing
edges from `n` are conditioned on exit and include the expected contribution of the loop. -/
noncomputable def eliminateLoop (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) :
    MarkovChain S := by
  have hq : 0 < M.exitProb n := by rw [M.exitProb_eq]; exact sub_pos.mpr hexit
  let row (i : S) := if i = n then M.loopElimRow n hq else M.row i
  refine
    { P := fun i j => row i j
      r := M.loopElimLabel n M.r
      d := M.loopElimLabel n M.d
      P_nonneg := fun i => (row i).nonneg
      P_row_sum := fun i => (row i).sum_eq_one
      d_pos := ?_ }
  intro i j hp
  by_cases hi : i = n
  · subst i
    simp only [row, ite_true] at hp
    change 0 < (if j = n then 0 else M.P n j / M.exitProb n) at hp
    split_ifs at hp with hj
    · exact (lt_irrefl _ hp).elim
    have hjp : 0 < M.P n j := (div_pos_iff_of_pos_right hq).mp hp
    simpa [loopElimLabel, hj, hjp.ne'] using
      add_pos (M.d_pos n j hjp) (mul_pos (div_pos hloop hq) (M.d_pos n n hloop))
  · simpa [loopElimLabel, hi] using M.d_pos i j (by simpa [row, hi, MarkovChain.row] using hp)

@[simp] theorem eliminateLoop_P_self (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) :
    (M.eliminateLoop n hloop hexit).P n n = 0 := by
  simp [eliminateLoop, loopElimRow]

/-- The total probability of entering the states to be collapsed from `i`. -/
def collapseMass (removed : Finset S) (i : S) : ℝ := ∑ x ∈ removed, M.P i x

/-- Transition row after redirecting all mass into `removed` to `target`. -/
def collapseRow (removed : Finset S) (target i : {s // s ∉ removed}) :
    Distr {s // s ∉ removed} where
  prob j := M.P i j + if j = target then M.collapseMass removed i else 0
  nonneg j := add_nonneg (M.P_nonneg i j) (by
    split_ifs
    · exact Finset.sum_nonneg fun x _ => M.P_nonneg i x
    · exact le_rfl)
  sum_eq_one := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_subtype (Finset.univ \ removed) (by simp : ∀ j,
      j ∈ Finset.univ \ removed ↔ j ∉ removed)]
    rw [collapseMass, Finset.sum_sdiff (Finset.subset_univ removed), M.P_row_sum]

/-- The probability-weighted average of the two-edge path labels through `removed`. -/
noncomputable def collapseLabel (removed : Finset S) (label : S → S → ℝ) (i j : S) : ℝ :=
  (∑ x ∈ removed, M.P i x * (label i x + label x j)) / M.collapseMass removed i

/-- Collapse paths `source → x → target` through a set of states (Lemma 5.7).
Each removed state exits to `target` with probability one, and only `source` can enter
a removed state. The direct edge from `source` to `target` is initially absent. -/
noncomputable def collapseEdges (removed : Finset S) (source target : {s // s ∉ removed})
    (hAbsent : M.P source target = 0)
    (hExit : ∀ x ∈ removed, M.P x target = 1)
    (hEntry : ∀ k : S, k ≠ source → ∀ x ∈ removed, M.P k x = 0) :
    MarkovChain {s // s ∉ removed} where
  P i j := M.collapseRow removed target i j
  r i j := if i = source ∧ j = target then M.collapseLabel removed M.r i j else M.r i j
  d i j := if i = source ∧ j = target then M.collapseLabel removed M.d i j else M.d i j
  P_nonneg i := (M.collapseRow removed target i).nonneg
  P_row_sum i := (M.collapseRow removed target i).sum_eq_one
  d_pos i j hp := by
    change 0 < M.P i j + (if j = target then M.collapseMass removed i else 0) at hp
    by_cases hi : i = source <;> by_cases hj : j = target
    · subst i
      subst j
      simp only [true_and, ite_true]
      simp only [hAbsent, ite_true, zero_add] at hp
      apply div_pos _ hp
      have hDuration (x : S) (hx : x ∈ removed) (h : 0 < M.P source x) :
          0 < M.d source x + M.d x target :=
        add_pos (M.d_pos source x h) (M.d_pos x target (by rw [hExit x hx]; exact one_pos))
      obtain ⟨x, hx, hpos⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun y _ => M.P_nonneg source y)).mp hp
      exact Finset.sum_pos' (fun y hy => weightedDuration_nonneg
        (M.P_nonneg source y) (hDuration y hy)) ⟨x, hx, mul_pos hpos (hDuration x hx hpos)⟩
    · simpa [hj] using M.d_pos i j (by simpa [hj] using hp)
    · have hMass : M.collapseMass removed i = 0 := Finset.sum_eq_zero
        fun x hx => hEntry i (fun h => hi (Subtype.ext h)) x hx
      simpa [hi] using M.d_pos i j (by simpa [hMass, hj] using hp)
    · simpa [hi] using M.d_pos i j (by simpa [hj] using hp)

end FMS.MarkovChain

end
