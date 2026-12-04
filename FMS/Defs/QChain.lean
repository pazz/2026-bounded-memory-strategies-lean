module

public import FMS.Defs.Procedure
public import FMS.Defs.Examples
public meta import FMS.Defs.Procedure

/-!
# Executable rational elimination

`QChain S` has the same fields and invariants as the real chain over any finite state
type. This lets elimination on an input `Fin n` recurse over the same literal subtypes
as the real procedure. Row sums, nonnegativity and duration positivity are proof fields
and are erased during execution. The cast into the real chain is entrywise. Matrices
are represented by entry functions, so evaluating an updated entry can recompute earlier entries.

The elementary operations compute over `ℚ`. Their well-formedness proofs use the
corresponding real operations, with pointwise cast identities for the probabilities and
durations. The cast theorems also verify the reward formulas. The rational exit mass is
computed as `1 - P n n`, using `MarkovChain.exitProb_eq` for the real comparison.
Both procedures select the first eligible state in their input order and restrict the
order to the surviving subtype. The public `valueQ` starts with `List.finRange n`, so
the real comparison uses `procedureWithOrder` with this order. The meta import of
`Procedure` makes the Lean interpreter code for the shared order function and
its finite-type and finite-sum dependencies available to the evaluations below.

## Intended statement

For every `n : ℕ`, `M : QChain (Fin n)` and `s : Fin n`,
`(valueQ M s : ℝ) = M.toReal.expectedMPR s`.
This can be shown by casting `QChain.valueWithOrder` to the terminal formula for
`MarkovChain.procedureWithOrder` with the same order and applying the ordered
strengthening of the correctness statement of `FMS.Defs.Procedure`.
-/

@[expose] public section

namespace FMS

universe u

/-- A finite Markov chain with exact rational probabilities, rewards and durations. -/
structure QChain (S : Type u) [Fintype S] [DecidableEq S] where
  P : Matrix S S ℚ
  r : S → S → ℚ
  d : S → S → ℚ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j, P i j = 1
  d_pos : ∀ i j, 0 < P i j → 0 < d i j

namespace QChain

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- Cast all entries to the corresponding real chain. -/
def toReal (M : QChain S) : MarkovChain S where
  P i j := M.P i j
  r i j := M.r i j
  d i j := M.d i j
  P_nonneg i j := by exact_mod_cast M.P_nonneg i j
  P_row_sum i := by exact_mod_cast M.P_row_sum i
  d_pos i j hp := by exact_mod_cast M.d_pos i j (by exact_mod_cast hp)

/-- Package rational data whose probabilities and durations cast to a well-formed real chain. -/
def ofRealWitness (P : Matrix S S ℚ) (r d : S → S → ℚ)
    (witness : ∃ R : MarkovChain S, (∀ i j, (P i j : ℝ) = R.P i j) ∧
      (∀ i j, (d i j : ℝ) = R.d i j)) : QChain S where
  P := P
  r := r
  d := d
  P_nonneg i j := by
    obtain ⟨R, hP, _⟩ := witness
    have h : (0 : ℝ) ≤ (P i j : ℝ) := hP i j ▸ R.P_nonneg i j
    exact_mod_cast h
  P_row_sum i := by
    obtain ⟨R, hP, _⟩ := witness
    have h : (∑ j, (P i j : ℝ)) = 1 := by simpa only [hP] using R.P_row_sum i
    exact_mod_cast h
  d_pos i j hp := by
    obtain ⟨R, hP, hd⟩ := witness
    have h : (0 : ℝ) < (P i j : ℝ) := by exact_mod_cast hp
    rw [hP] at h
    have h' : (0 : ℝ) < (d i j : ℝ) := hd i j ▸ R.d_pos i j h
    exact_mod_cast h'

private theorem realChain_eq {A B : MarkovChain S} (hP : A.P = B.P)
    (hr : A.r = B.r) (hd : A.d = B.d) : A = B := by
  cases A
  cases B
  cases hP
  cases hr
  cases hd
  rfl

variable (M : QChain S)

/-- Probability of the direct edge or the two-step path through the eliminated state. -/
def stateProb (n i j : S) : ℚ := M.P i j + M.P i n * M.P n j

/-- Conditional average of the direct and two-step labels. -/
def stateLabel (n : S) (label : S → S → ℚ) (i j : S) : ℚ :=
  (M.P i j * label i j + (M.P i n * M.P n j) * (label i n + label n j)) /
    M.stateProb n i j

/-- Casting the updated probability agrees with real state elimination. -/
theorem cast_stateProb (n : S) (hn : M.P n n = 0) (i j : {i // i ≠ n}) :
    (M.stateProb n i j : ℝ) =
      (M.toReal.eliminateState n (by change (M.P n n : ℝ) = 0; exact_mod_cast hn)).P i j := by
  simp [stateProb, toReal, MarkovChain.eliminateState, MarkovChain.stateElimRow,
    MarkovChain.stateElimProb]

/-- Casting the conditional label agrees with the real state-elimination formula. -/
theorem cast_stateLabel (n i j : S) (label : S → S → ℚ) :
    (M.stateLabel n label i j : ℝ) =
      M.toReal.stateElimLabel n (fun a b => label a b) i j := by
  simp [stateLabel, stateProb, toReal, MarkovChain.stateElimLabel, MarkovChain.stateElimProb]

/-- Eliminate a zero-diagonal state by merging the direct and two-step paths. -/
def eliminateState (n : S) (hn : M.P n n = 0) : QChain {i // i ≠ n} := by
  refine ofRealWitness (fun i j => M.stateProb n i j)
    (fun i j => M.stateLabel n M.r i j) (fun i j => M.stateLabel n M.d i j) ?_
  exact ⟨M.toReal.eliminateState n (by change (M.P n n : ℝ) = 0; exact_mod_cast hn),
    M.cast_stateProb n hn, fun i j => M.cast_stateLabel n i j M.d⟩

/-- Casting a state elimination gives the same reduced chain as eliminating after casting. -/
theorem toReal_eliminateState (n : S) (hn : M.P n n = 0) :
    (M.eliminateState n hn).toReal = M.toReal.eliminateState n (by change (M.P n n : ℝ) = 0; exact_mod_cast hn) :=
  realChain_eq (funext fun i => funext fun j => M.cast_stateProb n hn i j)
    (funext fun i => funext fun j => M.cast_stateLabel n i j M.r)
    (funext fun i => funext fun j => M.cast_stateLabel n i j M.d)

/-- Transition probability after conditioning the modified row on leaving its state. -/
def loopProb (n i j : S) : ℚ :=
  if i ≠ n then M.P i j else if j = n then 0 else M.P n j / (1 - M.P n n)

/-- Edge label including the expected contribution of skipped self-loops. -/
def loopLabel (n : S) (label : S → S → ℚ) (i j : S) : ℚ :=
  if i ≠ n then label i j
  else if j = n ∨ M.P n j = 0 then 0
  else label n j + M.P n n / (1 - M.P n n) * label n n

/-- Casting the conditioned transition probability agrees with real loop elimination. -/
theorem cast_loopProb (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) (i j : S) :
    (M.loopProb n i j : ℝ) =
      (M.toReal.eliminateLoop n (by change (0 : ℝ) < (M.P n n : ℝ); exact_mod_cast hloop) (by change (M.P n n : ℝ) < 1; exact_mod_cast hexit)).P i j := by
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n <;>
      simp [loopProb, MarkovChain.eliminateLoop, MarkovChain.loopElimRow,
        MarkovChain.exitProb_eq, toReal, hj]
  · rw [M.toReal.eliminateLoop_P_of_ne j hi]
    simp [loopProb, hi, toReal]

/-- Casting the updated label agrees with the real loop-elimination formula. -/
theorem cast_loopLabel (n i j : S) (label : S → S → ℚ) :
    (M.loopLabel n label i j : ℝ) =
      M.toReal.loopElimLabel n (fun a b => label a b) i j := by
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n ∨ M.P n j = 0 <;>
      simp [loopLabel, MarkovChain.loopElimLabel, MarkovChain.exitProb_eq, toReal, hj]
  · simp [loopLabel, MarkovChain.loopElimLabel, hi]

/-- Condition the outgoing edges on leaving a state and account for the skipped loops. -/
def eliminateLoop (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) : QChain S := by
  refine ofRealWitness (M.loopProb n) (M.loopLabel n M.r) (M.loopLabel n M.d) ?_
  refine ⟨M.toReal.eliminateLoop n ?_ ?_, M.cast_loopProb n hloop hexit,
    fun i j => M.cast_loopLabel n i j M.d⟩
  · change (0 : ℝ) < (M.P n n : ℝ)
    exact_mod_cast hloop
  · change (M.P n n : ℝ) < 1
    exact_mod_cast hexit

@[simp] theorem eliminateLoop_P_self (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) :
    (M.eliminateLoop n hloop hexit).P n n = 0 := by
  simp [eliminateLoop, ofRealWitness, loopProb]

/-- Casting a loop elimination gives the same chain as eliminating after casting. -/
theorem toReal_eliminateLoop (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) :
    (M.eliminateLoop n hloop hexit).toReal =
      M.toReal.eliminateLoop n (by change (0 : ℝ) < (M.P n n : ℝ); exact_mod_cast hloop) (by change (M.P n n : ℝ) < 1; exact_mod_cast hexit) :=
  realChain_eq (funext fun i => funext fun j => M.cast_loopProb n hloop hexit i j)
    (funext fun i => funext fun j => M.cast_loopLabel n i j M.r)
    (funext fun i => funext fun j => M.cast_loopLabel n i j M.d)

/-- The terminal value formula of §5.3, to be read after all eliminations. -/
def terminalValue (s : S) : ℚ :=
  if M.P s s = 1 then M.r s s / M.d s s
  else ∑ i ∈ Finset.univ.erase s, M.P s i * (M.r i i / M.d i i)

/-- Casting the terminal formula commutes with its arithmetic and absorbing-state test. -/
theorem toReal_terminalValue (s : S) : (M.terminalValue s : ℝ) = M.toReal.terminalValue s := by
  have hcast : (M.P s s : ℝ) = 1 ↔ M.P s s = 1 := by norm_cast
  by_cases h : M.P s s = 1 <;>
    simp [terminalValue, MarkovChain.terminalValue, MarkovChain.IsAbsorbing, toReal, hcast, h]

/-- Run the rational procedure with the first eligible state in the given exhaustive order. -/
def valueWithOrder {T : Type u} [Fintype T] [DecidableEq T]
    (M : QChain T) (s : T) (order : List T)
    (complete : ∀ i, i ∈ order) : ℚ := by
  let eligible := fun i => decide (i ≠ s ∧ M.P i i < 1)
  match hfind : order.find? eligible with
  | none =>
    exact if hloop : 0 < M.P s s ∧ M.P s s < 1 then
      (M.eliminateLoop s hloop.1 hloop.2).terminalValue s
    else M.terminalValue s
  | some n =>
    have hn : n ≠ s ∧ M.P n n < 1 := by
      have h : eligible n = true := List.find?_some hfind
      exact of_decide_eq_true h
    let noLoop := if hp : 0 < M.P n n then M.eliminateLoop n hp hn.2 else M
    have hzero : noLoop.P n n = 0 := by
      by_cases hp : 0 < M.P n n
      · simpa only [noLoop, dite_eq_left hp] using M.eliminateLoop_P_self n hp hn.2
      · simpa only [noLoop, dite_eq_right hp] using le_antisymm (le_of_not_gt hp) (M.P_nonneg n n)
    exact valueWithOrder (T := {i : T // i ≠ n}) (noLoop.eliminateState n hzero) ⟨s, Ne.symm hn.1⟩
      (MarkovChain.survivingOrder order n) (MarkovChain.mem_survivingOrder order complete n)
termination_by Fintype.card T
decreasing_by exact Fintype.card_subtype_lt (x := n) (by simp)

end QChain

/-- Compute the mean-payoff ratio of an exact rational chain, using ascending state order. -/
def valueQ {n : ℕ} (M : QChain (Fin n)) (s : Fin n) : ℚ :=
  M.valueWithOrder s (List.finRange n) (by simp)

namespace Examples

/-- Rational data for the edges of Example 5.1, with paper state `1` indexed by `0`. -/
def runningExampleQ : QChain (Fin 3) where
  P := !![0, 1, 0; 0, 1/2, 1/2; 0, 1, 0]
  r i j := !![0, 0, 0; 0, 4, 0; 0, 1, 0] i j
  d _ _ := 1
  P_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  P_row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  d_pos := fun _ _ _ => one_pos

/-- The rational data cast to the existing real running example. -/
theorem runningExampleQ_toReal : runningExampleQ.toReal = runningExample := by
  apply QChain.realChain_eq
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [runningExampleQ, runningExample, QChain.toReal]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [runningExampleQ, runningExample, QChain.toReal]
  · funext i j
    norm_num [runningExampleQ, runningExample, QChain.toReal]

#eval valueQ runningExampleQ 0

/-- From transient state `0`, go to absorbing states `1` and `2` with probabilities
`1/4` and `3/4`. Their loop reward/duration pairs are `(6, 2)` and `(4, 1)`.
By hand the value at `0` is `(1/4) * (6/2) + (3/4) * (4/1) = 15/4`.
State `0` has a self-loop of probability `1/2` before the final loop elimination,
so its original exit probabilities are `1/8` and `3/8`. -/
def twoBSCCsQ : QChain (Fin 3) where
  P := !![1/2, 1/8, 3/8; 0, 1, 0; 0, 0, 1]
  r i j := !![1, 0, 0; 0, 6, 0; 0, 0, 4] i j
  d i j := !![1, 1, 1; 1, 2, 1; 1, 1, 1] i j
  P_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  P_row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  d_pos := by intro i j _; fin_cases i <;> fin_cases j <;> norm_num

#eval valueQ twoBSCCsQ 0

end Examples

end FMS

end
