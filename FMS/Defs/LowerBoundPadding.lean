module

public import FMS.Statements.Sec4.OnePlayer
public import FMS.Statements.Sec4.Irredundant
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace FMS.LowerBoundPadding

open Statements.LowerBound Statements.IrredundantLB

/-- The least power of two at least as large as the given dimension. -/
def dyadicSize (d : ℕ) : ℕ := 2 ^ Nat.clog 2 d

theorem le_dyadicSize (d : ℕ) : d ≤ dyadicSize d :=
  Nat.le_pow_clog (by decide) d

theorem dyadicSize_lt_twice {d : ℕ} (hd : 0 < d) : dyadicSize d < 2 * d := by
  unfold dyadicSize
  generalize hc : Nat.clog 2 d = c
  cases c with
  | zero => simp; omega
  | succ c =>
    have h : 2 ^ c < d := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    rw [pow_succ]
    omega

instance (d : ℕ) : NeZero (dyadicSize d) := ⟨by unfold dyadicSize; positivity⟩

/-- Keep the existing clauses and fill every extra slot with a copy of the first clause. -/
def padClauses {n m : ℕ} [NeZero n] (φ : CNF3 n m) : CNF3 (dyadicSize n) m :=
  fun i => φ (if h : i.val < n then ⟨i.val, h⟩ else 0)

theorem padClauses_noComplementary {n m : ℕ} [NeZero n] {φ : CNF3 n m}
    (hφ : NoComplementaryLiterals φ) : NoComplementaryLiterals (padClauses φ) :=
  fun _i => hφ _

theorem padClauses_satisfiable {n m : ℕ} [NeZero n] (φ : CNF3 n m) :
    Satisfiable (padClauses φ) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨ν, fun i => ?_⟩
    simpa [ClauseSat, padClauses, i.isLt] using hν (Fin.castLE (le_dyadicSize n) i)
  · rintro ⟨ν, hν⟩
    exact ⟨ν, fun i => hν (if h : i.val < n then ⟨i.val, h⟩ else 0)⟩

/-- Keep each term and leave all extra variables unused. -/
def padVariables {n m : ℕ} (φ : DNF n m) : DNF n (dyadicSize m) :=
  fun i j => if h : j.val < m then φ i ⟨j.val, h⟩ else none

theorem padVariables_termSat {n m : ℕ} (φ : DNF n m) (ν : Valuation (dyadicSize m))
    (i : Fin n) :
    TermSat (padVariables φ) ν i ↔ TermSat φ (ν ∘ Fin.castLE (le_dyadicSize m)) i := by
  constructor
  · intro h j b hj
    exact h (Fin.castLE (le_dyadicSize m) j) b (by simpa [padVariables, j.isLt] using hj)
  · intro h j b hj
    by_cases hm : j.val < m
    · exact h ⟨j.val, hm⟩ b (by simpa [padVariables, hm] using hj)
    · simp [padVariables, hm] at hj

theorem padVariables_evalOn {n m : ℕ} (φ : DNF n m) (ν : Valuation (dyadicSize m))
    (S : Finset (Fin n)) :
    EvalOn (padVariables φ) S ν ↔ EvalOn φ S (ν ∘ Fin.castLE (le_dyadicSize m)) := by
  simp only [EvalOn, padVariables_termSat]

theorem padVariables_positive {n m : ℕ} (φ : DNF n m) (k : ℕ) :
    Positive (padVariables φ) k ↔ Positive φ k := by
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, fun ν => ?_⟩
    let ν' : Valuation (dyadicSize m) := fun j => if hj : j.val < m then ν ⟨j.val, hj⟩ else false
    have he : ν' ∘ Fin.castLE (le_dyadicSize m) = ν := by
      funext j
      simp [ν', j.isLt]
    simpa only [padVariables_evalOn, he] using h ν'
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, fun ν => ?_⟩
    simpa only [padVariables_evalOn] using h (ν ∘ Fin.castLE (le_dyadicSize m))

end FMS.LowerBoundPadding

end
