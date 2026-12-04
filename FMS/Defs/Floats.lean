module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Nat.Bits

/-!
# Floating-point numbers and relative error

The preliminaries (Section 2) give `ℚ(u)` as unsigned,
normalised dyadic mantissas with signed, unbounded exponents, plus a separate zero.
Definition 7.1 adds a binary-length bound on exponents of strategy coefficients.
We count magnitude bits, following the nonnegative exponents in its use in Lemma 7.5.
The sign, where needed, is separate.

Relative distance takes values in `ℝ≥0∞` to express the distance between zero
and a positive number. The real-valued error budget `gamma` is used at `2 ≤ u`,
where its denominator is positive. The paper's formula is singular at `u = 1`.

Rounded operations are specified by their extremal representable result. This
gives semantic specifications for both directions of rounding without choosing
an implementation that expands a binary exponent into a large integer.
-/

@[expose] public section

namespace FMS

open scoped ENNReal

/-- An encoding of a member of the paper's `ℚ(u)`. The precision is the type
index; a positive float stores the integer `i` in the value `mantissa * 2⁻ⁱ`. -/
inductive UFloat (u : ℕ) where
  | zero
  | positive (mantissa : ℕ) (exponent : ℤ)
      (lower : 2 ^ (u - 1) ≤ mantissa) (upper : mantissa < 2 ^ u)

namespace UFloat

variable {u : ℕ}

/-- The exact real value of the encoded dyadic. -/
noncomputable def toReal : UFloat u → ℝ
  | .zero => 0
  | .positive m i _ _ => m * (2 : ℝ) ^ (-i)

theorem toReal_nonneg (a : UFloat u) : 0 ≤ a.toReal := by
  cases a <;> simp only [toReal] <;> positivity

/-- The exponent field has at most `bits` binary magnitude bits. Zero has no
exponent field. -/
def HasExponentBits (bits : ℕ) : UFloat u → Prop
  | .zero => True
  | .positive _ i _ _ => i.natAbs.size ≤ bits

/-- Membership of a real value in the paper's `ℚ(u)`. -/
def IsRepresentable (x : ℝ) : Prop := ∃ a : UFloat u, a.toReal = x

/-- The greatest member of `ℚ(u)` at or below the exact value. -/
def RoundsDown (x : ℝ) (a : UFloat u) : Prop :=
  a.toReal ≤ x ∧ ∀ b : UFloat u, b.toReal ≤ x → b.toReal ≤ a.toReal

/-- The least member of `ℚ(u)` at or above the exact value. -/
def RoundsUp (x : ℝ) (a : UFloat u) : Prop :=
  x ≤ a.toReal ∧ ∀ b : UFloat u, x ≤ b.toReal → a.toReal ≤ b.toReal

/-- `a ⊕ᵘ b`, rounded downward. -/
def RoundedAdd (a b c : UFloat u) : Prop := RoundsDown (a.toReal + b.toReal) c

/-- `a ⊗ᵘ b`, rounded downward. -/
def RoundedMul (a b c : UFloat u) : Prop := RoundsDown (a.toReal * b.toReal) c

/-- `a ⊘ᵘ b`, rounded downward, with a positive divisor. -/
def RoundedDiv (a b c : UFloat u) : Prop :=
  0 < b.toReal ∧ RoundsDown (a.toReal / b.toReal) c

/-- A sum with a specified rounding direction and an explicit summation order,
associated to the right. The initial zero contributes an exact addition. -/
inductive RoundedSum (round : ℝ → UFloat u → Prop) : List (UFloat u) → UFloat u → Prop where
  | nil : RoundedSum round [] .zero
  | cons {a b c : UFloat u} {xs : List (UFloat u)} :
      RoundedSum round xs b → round (a.toReal + b.toReal) c → RoundedSum round (a :: xs) c

end UFloat

/-- Relative distance on nonnegative reals. The conventions `0/0 = 1` and
`c/0 = ∞` for positive `c` give distance zero and infinity respectively. -/
noncomputable def rdist (x y : ℝ) : ℝ≥0∞ :=
  if min x y = 0 then
    if max x y = 0 then 0 else ⊤
  else ENNReal.ofReal (max x y / min x y - 1)

/-- The relative-error budget `Γᵤ(t)` of Equation (3), used at `2 ≤ u`. -/
noncomputable def gamma (u t : ℕ) : ℝ :=
  (1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ)))) ^ t - 1

/-- The paper's `(u,t)`-closeness, on nonnegative reals and at precisions where
the error formula has a positive denominator. -/
def UClose (u t : ℕ) (x y : ℝ) : Prop :=
  2 ≤ u ∧ 0 ≤ x ∧ 0 ≤ y ∧ rdist x y ≤ ENNReal.ofReal (gamma u t)

example : (UFloat.positive (u := 4) 9 4 (by decide) (by decide)).toReal = 9 / 16 := by
  norm_num [UFloat.toReal, zpow_neg]

example : rdist 2 3 = ENNReal.ofReal (1 / 2) := by
  have h : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [rdist, min_eq_left (by norm_num : (2 : ℝ) ≤ 3), max_eq_right (by norm_num : (2 : ℝ) ≤ 3)]
  simp [h, show (2 : ℝ) ≠ 0 by norm_num]

example : rdist 0 0 = 0 := by simp [rdist]

example : rdist 0 1 = ⊤ := by norm_num [rdist]

end FMS

end
