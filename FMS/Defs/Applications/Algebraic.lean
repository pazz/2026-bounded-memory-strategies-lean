module

public import FMS.Defs.ExFORWitness
public import Mathlib.Algebra.Polynomial.Derivative

/-! # Algebraic witnesses for the exact §8 searches -/

@[expose] public section

namespace FMS.FOR

/-- Dense integer coefficients, least significant degree first. -/
noncomputable def integerPolynomial (p : List ℤ) : Polynomial ℝ :=
  p.foldr (fun a q => Polynomial.C (a : ℝ) + Polynomial.X * q) 0

/-- Real univariate representation with the sign of each successive derivative specifying
the root. Coordinate polynomials share the same nonvanishing denominator. -/
structure RealUnivariateWitness (n : ℕ) where
  root : List ℤ
  denominator : List ℤ
  numerator : Fin n → List ℤ
  thom : List Ordering

def RealUnivariateWitness.Decodes {n : ℕ} (w : RealUnivariateWitness n) (v : Fin n → ℝ) : Prop :=
  let p := integerPolynomial w.root
  p ≠ 0 ∧ w.thom.length = p.natDegree ∧
  ∃ t : ℝ, p.eval t = 0 ∧
    (∀ j : Fin w.thom.length,
      let deriv := (Polynomial.derivative^[j.val + 1] p).eval t
      match w.thom.get j with
      | .lt => deriv < 0
      | .eq => deriv = 0
      | .gt => 0 < deriv) ∧
    (integerPolynomial w.denominator).eval t ≠ 0 ∧
    ∀ i, v i = (integerPolynomial (w.numerator i)).eval t /
      (integerPolynomial w.denominator).eval t

/-- Bits in a dense representation, including signs and one delimiter bit per coefficient. -/
def RealUnivariateWitness.bitSize {n : ℕ} (w : RealUnivariateWitness n) : ℕ :=
  let bits (p : List ℤ) := 1 + (p.map (fun a => 2 + a.natAbs.size)).sum
  bits w.root + bits w.denominator + ∑ i, bits (w.numerator i) + 2 * w.thom.length

end FMS.FOR

end
