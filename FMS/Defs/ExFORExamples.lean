module

public import FMS.Defs.ExFOR
public import Mathlib.Data.Rat.BigOperators

/-! # Small §6 examples -/

@[expose] public section

namespace FMS.FOR.ExFOR

private def singlePlayer : GameInput 1 1 1 1 1 1 where
  precision := 1
  initial := 0
  initialSignal := fun _ => 0
  reward := fun _ => .binary 1
  entry := fun _ => ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, 0, .positive 1 0⟩

private def twoPlayers : GameInput 2 1 1 1 1 1 where
  precision := 1
  initial := 0
  initialSignal := fun _ => 0
  reward := fun _ => .binary 0
  entry := fun _ => ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, 0, .positive 1 0⟩

private def twoEntryInput : GameInput 1 1 1 1 2 2 where
  precision := 2
  initial := 0
  initialSignal := fun _ => 0
  reward := fun r => .binary (r.val : ℚ)
  entry := fun t => ⟨0, fun _ => 0, fun _ => t, fun _ => 0, 0,
    .positive (if t = 0 then 3 else 2) 2⟩

private theorem twoEntryInput_valid : twoEntryInput.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · change 0 < (3 : ℕ) ∧ (3 : ℕ).size = 2
      decide +kernel
    · change 0 < (2 : ℕ) ∧ (2 : ℕ).size = 2
      decide +kernel
  · intro v a
    have hv : v = 0 := Subsingleton.elim _ _
    have ha : a = fun _ => 0 := Subsingleton.elim _ _
    rw [hv, ha]
    decide +kernel
  · intro t u h
    exact congrFun (congrArg (fun o => o.2.2.1) h) 0
  · intro r s h
    apply Fin.ext
    change (r.val : ℚ) = (s.val : ℚ) at h
    exact_mod_cast h

example : twoEntryInput.Valid := twoEntryInput_valid

example : ∃ game, twoEntryInput.Represents game :=
  twoEntryInput.exists_represents twoEntryInput_valid

example : twoEntryInput.probability 0 = 3 / 5 ∧ twoEntryInput.probability 1 = 2 / 5 := by
  decide +kernel

private def nash : Sentence := singlePlayer.nashSentence (fun _ => 1) (.binary 0) (.binary 0)
private def threshold : Sentence :=
  twoPlayers.thresholdSentence (fun _ => 1) (.binary 0) (.binary 0)

example : (strat 1 1 1).size = 84 := by decide +kernel
example : nash.altDepth = 2 := by decide +kernel
example : nash.size = 1520 := by decide +kernel
example : threshold.altDepth = 2 := by decide +kernel
example : threshold.size = 926 := by decide +kernel

-- An empty bounded opponent class makes the threshold problem infeasible.
example : ¬ Sentence.realize (twoPlayers.thresholdSentence ![1, 0] (.binary 0) (.binary 0)) := by
  have hb : ¬ ∀ i, 0 < (![1, 0] : Fin 2 → ℕ) i := by decide
  rw [GameInput.thresholdSentence, dite_eq_right hb]
  change ¬ (∃ _ : Fin 0 → ℝ, ∀ _ : Fin 0 → ℝ, False)
  simp

private def evalRat {n : ℕ} (v : Fin n → ℚ) (p : SparsePoly n) : ℚ :=
  (p.terms.map fun (c, xs) => c * (xs.map v).prod).sum

private theorem evalRat_cast {n : ℕ} (v : Fin n → ℚ) (p : SparsePoly n) :
    (evalRat v p : ℝ) = p.realize (fun i => (v i : ℝ)) := by
  simp [evalRat, SparsePoly.realize, Rat.cast_list_sum, Rat.cast_list_prod,
    List.map_map, Function.comp_def]

private def checkRat {n : ℕ} (v : Fin n → ℚ) : QFMatrix n → Bool
  | .truth => true
  | .falsity => false
  | .atom .eq p q => decide (evalRat v p = evalRat v q)
  | .atom .lt p q => decide (evalRat v p < evalRat v q)
  | .atom .le p q => decide (evalRat v p ≤ evalRat v q)
  | .neg p => !(checkRat v p)
  | .conj p q => checkRat v p && checkRat v q
  | .disj p q => checkRat v p || checkRat v q
  | .imp p q => !(checkRat v p) || checkRat v q

private theorem checkRat_iff {n : ℕ} (v : Fin n → ℚ) (p : QFMatrix n) :
    checkRat v p = true ↔ p.realize (fun i => (v i : ℝ)) := by
  induction p with
  | atom op p q =>
    cases op <;> simp [checkRat, QFMatrix.realize, Comparison.realize, ← evalRat_cast]
  | neg p hp => cases h : checkRat v p <;> simp [checkRat, QFMatrix.realize, ← hp, h]
  | imp p q hp hq =>
    cases h : checkRat v p <;> simp [checkRat, QFMatrix.realize, ← hp, ← hq, h]
  | _ => simp_all [checkRat, QFMatrix.realize]

private def noExtra : Fin 0 → InputNumber := Fin.elim0
private def tinyPayoff := singlePlayer.payoffMatrix noExtra (fun _ => 1) (by simp) 0

-- On this chain, the constant and strategy coordinates, all snapshot labels, and the
-- final/output values are all one. Confirm the expected value against the actual matrix.
example : (singlePlayer.constantMatrix noExtra).realize (fun _ => 1) := by
  simpa using (checkRat_iff (fun _ => 1) (singlePlayer.constantMatrix noExtra)).mp (by decide +kernel)

example : tinyPayoff.realize (fun _ => 1) := by
  simpa using (checkRat_iff (fun _ => 1) tinyPayoff).mp (by decide +kernel)

private def scaledExample := GameInput.numberMatrix (n := 7) (.scaled 3 (-5)) 0
  (fun bit kind => Fin.natAdd 1 (finProdFinEquiv (bit, kind)))

-- The products select bits 0 and 2 of 5, with base 2 because the exponent is negative.
private def scaledAssignment : Fin 7 → ℚ := ![96, 2, 2, 4, 2, 16, 32]

example : scaledExample.realize (fun i => (scaledAssignment i : ℝ)) :=
  (checkRat_iff scaledAssignment scaledExample).mp (by decide +kernel)

example : Sentence.realize nash := by
  -- The candidate coordinates are all one except the two extra input constants.
  refine ⟨fun i => ((if i.val = 3 ∨ i.val = 4 then 0 else 1 : ℚ) : ℝ), ?_⟩
  intro u
  change Fin 14 → ℝ at u
  refine ⟨?_, ⟨⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩, trivial⟩⟩
  · rw [QFMatrix.realize_relabel, QFMatrix.realize_relabel]
    change (singlePlayer.constantMatrix (decisionNumbers (.binary 0) (.binary 0))).realize
      (fun i => ((if i.val = 3 ∨ i.val = 4 then 0 else 1 : ℚ) : ℝ))
    exact (checkRat_iff _ _).mp (by decide +kernel)
  · rw [QFMatrix.realize_relabel, QFMatrix.realize_relabel]
    change (strat 1 1 1).realize (fun _ => ((1 : ℚ) : ℝ))
    exact (checkRat_iff _ _).mp (by decide +kernel)
  · change tinyPayoff.realize (fun _ => ((1 : ℚ) : ℝ))
    exact (checkRat_iff _ _).mp (by decide +kernel)
  · intro h
    -- Every valid deviation has the same two rows and the same absorbing payoff.
    obtain ⟨hStrat, hInit, hSteps, hFinal, _⟩ := h
    rw [QFMatrix.realize_relabel, QFMatrix.realize_relabel] at hStrat
    change (strat 1 1 1).realize (fun j => u (Fin.castAdd 12 j)) at hStrat
    have rows := realize_strat_rows (s := 1) (b := 1) (a := 1) _ hStrat 0 0
    have hAct : u 0 = 1 := by
      have hRow := (realize_stochasticRow _ _ _ rows.1).2
      simp only [Fin.sum_univ_one] at hRow
      exact hRow
    have hUpdate : u 1 = 1 := by
      have hRow := (realize_stochasticRow _ _ _ (rows.2 0)).2
      simp only [Fin.sum_univ_one] at hRow
      exact hRow
    obtain ⟨⟨_, ⟨hp, _, hd, hr, _, _⟩, _⟩, _⟩ := hInit
    change ((1 : ℚ) : ℝ) * (u 5 * 1) + 0 =
      ((1 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * (u 0 * (u 1 * 1))) + 0 at hp
    change (isOne (7 : Fin 14)).realize u at hd
    change ((1 : ℚ) : ℝ) * (u 6 * (u 5 * 1)) + 0 =
      ((1 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * (u 0 * (u 1 * 1)))) + 0 at hr
    norm_num [hAct, hUpdate] at hp
    norm_num [hAct, hUpdate, hp] at hr
    obtain ⟨⟨⟨_, hLoop, _, _⟩, _⟩, _⟩ := hSteps
    obtain hExit | ⟨_, hPresent, _, hReward, hDuration, _⟩ := hLoop
    · obtain ⟨hBad, _⟩ := hExit
      change ((0 : ℚ) : ℝ) * 1 + 0 < (0 : ℝ) at hBad
      norm_num at hBad
    · change (isOne (9 : Fin 14)).realize u at hPresent
      change (eq (var (11 : Fin 14)) (var 6)).realize u at hReward
      change (eq (var (12 : Fin 14)) (var 7)).realize u at hDuration
      simp [isOne, eq, QFMatrix.realize, Comparison.realize, realize_var, realize_constant]
        at hPresent hReward hDuration hd
      obtain ⟨hOutput, hValue, _, _⟩ := hFinal
      change (eq (var (2 : Fin 14)) (var 13)).realize u at hOutput
      simp [eq, QFMatrix.realize, Comparison.realize, realize_var] at hOutput
      obtain ⟨_, hDiag⟩ | ⟨hAbsent, _⟩ := hValue
      · change (eq (monomial 1 [13, 12]) (var (11 : Fin 14))).realize u at hDiag
        norm_num [eq, QFMatrix.realize, Comparison.realize, SparsePoly.realize, monomial, var,
          hDuration, hd, hReward, hr] at hDiag
        change ((1 : ℚ) : ℝ) * (u 2 * 1) + 0 ≤
          ((1 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) * 1) + (((1 : ℚ) : ℝ) * (((0 : ℚ) : ℝ) * 1) + 0)
        norm_num [hOutput, hDiag]
      · change (isZero (9 : Fin 14)).realize u at hAbsent
        simp [isZero, eq, QFMatrix.realize, Comparison.realize, realize_var, realize_constant,
          hPresent] at hAbsent

end FMS.FOR.ExFOR

end
