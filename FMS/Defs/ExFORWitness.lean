module

public import FMS.Defs.FOR
public import Mathlib.Data.Multiset.ZeroCons

/-!
# Parameters of the §6 witness bound

The bound uses the individual nonempty quantifier blocks and the integer coefficient sizes
of the matrix's sign tests. Each atom compares the difference of its two sides to zero.
Collecting by factor multiset counts duplicate terms and ignores factor order.
-/

@[expose] public section

namespace FMS.FOR

/-- The written prefix, including any empty blocks. -/
def Formula.prefixBlocks : {n : ℕ} → Formula n → List (Quantifier × ℕ)
  | _, .matrix _ => []
  | _, .block q width body => (q, width) :: body.prefixBlocks

/-- Coefficient of a commutative monomial after collecting equal terms. -/
def SparsePoly.coefficient {n : ℕ} (p : SparsePoly n) (factors : Multiset (Fin n)) : ℚ :=
  (p.terms.filter (fun term => (term.2 : Multiset (Fin n)) = factors) |>.map Prod.fst).sum

/-- Each atom is an integer sign test with at most `τ` coefficient bits, including sign.
The binary magnitude convention, including length zero for zero, matches `SparsePoly.size`. -/
def QFMatrix.integerCoefficientBound {n : ℕ} (τ : ℕ) : QFMatrix n → Prop
  | .truth | .falsity => True
  | .atom _ p q => ∀ factors,
    let c := p.coefficient factors - q.coefficient factors
    c.den = 1 ∧ 1 + c.num.natAbs.size ≤ τ
  | .neg p => p.integerCoefficientBound τ
  | .conj p q | .disj p q | .imp p q =>
    p.integerCoefficientBound τ ∧ q.integerCoefficientBound τ

/-- Bounds on the number of comparisons, degree and integer coefficient lengths of the matrix. -/
def Formula.matrixBounds : {n : ℕ} → Formula n → ℕ → ℕ → ℕ → Prop
  | _, .matrix p, s, d, τ => p.atomCount ≤ s ∧ p.degree ≤ d ∧ p.integerCoefficientBound τ
  | _, .block _ _ body, s, d, τ => body.matrixBounds s d τ

/-- A concrete form of the exponent in Lemma 6.5 with a uniform constant `C`.
The degree is raised to two as in the TeX proof. -/
def witnessExponent (C d τ : ℕ) (blocks : List (Quantifier × ℕ)) : ℕ :=
  τ * (2 * max 2 d) ^ (blocks.map fun b => C * b.2).prod

end FMS.FOR

end
