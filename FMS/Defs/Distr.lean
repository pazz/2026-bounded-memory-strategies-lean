module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite probability distributions, `𝒟(X)`

Paper, Section 2, first paragraph: "We write `𝒟(X)` for the set of all
probability distributions over `X`." Every set `X` the paper applies `𝒟` to is finite
(actions, memory modes, reward/signal/state triples), so a distribution is a function
`X → ℝ` with non-negative values summing to `1`.

## Design choice

`Distr X` is a structure over a `Fintype X` holding a real-valued mass function, not Mathlib's
`PMF X` (values in `ℝ≥0∞`) nor `Convexity.StdSimplex ℝ X` (finitely supported `Finsupp`; the
older `stdSimplex` set is deprecated in this Mathlib). Reasons:

* §6 treats strategy probabilities as real variables of polynomial constraints, and §7
  perturbs them multiplicatively; both are arithmetic in `ℝ`, which `ℝ≥0∞` makes painful.
* Concrete distributions (examples, the ℚ version in `FMS.Defs.QChain`) are written as plain functions.

`Distr.toPMF` converts to Mathlib's `PMF`, which is used to build measures (see
`FMS.Defs.MarkovChain`).
-/

@[expose] public section

namespace FMS

open scoped ENNReal

/-- A probability distribution `𝒟(X)` over a finite set `X`: a function `X → ℝ` with
non-negative values that sum to `1`. -/
structure Distr (X : Type*) [Fintype X] where
  /-- The probability of each element. -/
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x, prob x = 1

namespace Distr

variable {X : Type*} [Fintype X]

instance : CoeFun (Distr X) (fun _ => X → ℝ) := ⟨Distr.prob⟩

@[ext] theorem ext {p q : Distr X} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact funext h

theorem le_one (p : Distr X) (x : X) : p x ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

/-- The Dirac distribution at `x`. -/
noncomputable def dirac [DecidableEq X] (x : X) : Distr X where
  prob y := if y = x then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- A distribution is *Dirac* (deterministic) if it puts mass `1` on a single element. -/
def IsDirac (p : Distr X) : Prop := ∃ x, p x = 1

/-- The same distribution as a Mathlib `PMF` (values in `ℝ≥0∞`). -/
noncomputable def toPMF (p : Distr X) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.sum_eq_one,
      ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (p : Distr X) (x : X) : p.toPMF x = ENNReal.ofReal (p x) := rfl

end Distr

end FMS

end
