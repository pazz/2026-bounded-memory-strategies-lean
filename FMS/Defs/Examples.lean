module

public import FMS.Defs.Solution
public import FMS.Defs.Elimination

/-!
# The running example

The chain of Example 5.1 (Figure 2a), whose expected mean payoff is `5/3`.
The value is proved in `FMS/Sec5/Procedure.lean`. The examples below check the other numbers
the paper gives for this chain: the BSCC `{2,3}` and the labels in Figures 2b–2d.
-/

@[expose] public section

namespace FMS.Examples

/-- The running example (Example 5.1). States `0,1,2` stand for the paper's
`1,2,3`. Edges, labelled `(P, r)`, all with duration `1`: `1 → 2` with `(1,0)`, a self-loop
at `2` with `(1/2,4)`, `2 → 3` with `(1/2,0)`, and `3 → 2` with `(1,1)`. -/
noncomputable def runningExample : MarkovChain (Fin 3) where
  P := !![0, 1, 0; 0, 1/2, 1/2; 0, 1, 0]
  r := fun i j => !![0, 0, 0; 0, 4, 0; 0, 1, 0] i j
  d := fun _ _ => 1
  P_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  P_row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  d_pos := fun _ _ _ => one_pos

/-- In the running example, `{1, 2}` (the paper's `{2,3}`) is a BSCC. -/
example : runningExample.IsBSCC {1, 2} := by
  refine ⟨⟨1, by simp⟩, ?_, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with rfl | rfl <;> fin_cases j <;>
      simp_all [MarkovChain.Edge, runningExample]
  · intro i hi j hj
    have e12 : runningExample.Edge 1 2 := by
      simp [MarkovChain.Edge, runningExample]
    have e21 : runningExample.Edge 2 1 := by
      simp [MarkovChain.Edge, runningExample]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single e12
    · exact Relation.ReflTransGen.single e21
    · exact Relation.ReflTransGen.refl

/-- The edge from paper state `2` to `3` after removing the loop at `2`
(Figure 2b). -/
example :
    let M' := runningExample.eliminateLoop 1
      (by norm_num [runningExample]) (by norm_num [runningExample])
    (M'.P 1 2, M'.r 1 2, M'.d 1 2) = (1, 4, 2) := by
  norm_num [MarkovChain.eliminateLoop, MarkovChain.loopElimRow, MarkovChain.loopElimLabel,
    MarkovChain.exitProb_eq, Distr.prob, runningExample]

/-- The new self-loop at paper state `2` after directly eliminating `3`
(Figure 2d). -/
example :
    let s : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    let M' := runningExample.eliminateState 2 (by norm_num [runningExample])
    (M'.P s s, M'.r s s, M'.d s s) = (1, 5 / 2, 3 / 2) := by
  norm_num [MarkovChain.eliminateState, MarkovChain.stateElimRow, MarkovChain.stateElimLabel,
    MarkovChain.stateElimProb, Distr.prob, runningExample]

/-- Removing the loop at paper state `2` and then eliminating state `3`
gives the other absorbing label from the figure (Figure 2c). -/
example :
    let s : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    let M' := runningExample.eliminateLoop 1
      (by norm_num [runningExample]) (by norm_num [runningExample])
    let M'' := M'.eliminateState 2 (by norm_num [M', MarkovChain.eliminateLoop, MarkovChain.row,
      runningExample])
    (M''.P s s, M''.r s s, M''.d s s) = (1, 5, 3) := by
  norm_num [MarkovChain.eliminateState, MarkovChain.stateElimRow, MarkovChain.stateElimLabel,
    MarkovChain.stateElimProb, MarkovChain.eliminateLoop, MarkovChain.loopElimRow,
    MarkovChain.loopElimLabel, MarkovChain.exitProb_eq, MarkovChain.row, Distr.prob, runningExample]

end FMS.Examples

end
