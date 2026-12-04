module

public import FMS.Defs.ApproxChain
meta import FMS.Defs.ApproxChain
meta import FMS.Defs.QChain
public import FMS.Defs.ExFORConstants

/-!
# Working precision and dyadic output (§7.3)

Input rows are ANRs with signed ordinary binary-rational rewards and unit duration.
Preparing the chain lifts the rows, shifts rewards, and rounds downward. Output
coarsening uses a common fractional grid and works on signed terms.
-/

@[expose] public section

namespace FMS

/-- Unit-duration input for Lemma 7.13. -/
structure ApproxInput (u : ℕ) (S : Type) [Fintype S] where
  row : S → ANR u S
  reward : S → S → ℚ

namespace ApproxInput

open FOR.ExFOR

variable {u : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Decoded input before shifting the rewards. -/
noncomputable def toReal (I : ApproxInput u S) : MarkovChain S where
  P i := (I.row i).toDistr
  r i j := I.reward i j
  d _ _ := 1
  P_nonneg i := (I.row i).toDistr.nonneg
  P_row_sum i := (I.row i).toDistr.sum_eq_one
  d_pos _ _ _ := one_pos

/-- Rectangular payload size, with unary precision and ordinary binary rewards. -/
def bitSize (I : ApproxInput u S) : ℕ :=
  1 + Fintype.card S + u + ∑ i, ∑ j,
    (((I.row i).coeff j).payloadBits + (InputNumber.binary (I.reward i j)).bitSize)

/-- Largest absolute input reward, evaluated over the explicit edge table. -/
def maxReward (reward : S → S → ℚ) (order : List S) : ℚ :=
  order.foldl (fun C i => order.foldl (fun C j => max C |reward i j|) C) 0

/-- Lift each row and prepare positive working labels on its support. -/
def prepare {v U : ℕ} {m : Type → Type} [Monad m] (op : FloatArithmetic U m)
    (coeff : S → S → UFloat v) (reward : S → S → ℚ) (order : List S) :
    m (ApproxChain U S) := do
  let shift := maxReward reward order + 1
  let one ← op.literal 1
  let zeroEdge : UFloat U × UFloat U × UFloat U := (.zero, .zero, .zero)
  let rows ← FloatArithmetic.tabulate order (fun (_ : S) => zeroEdge)
      fun i => do
    let lifted ← op.liftRow order (coeff i)
    FloatArithmetic.tabulate order zeroEdge fun j => do
      let p := lifted j
      if p.isZero then return (.zero, .zero, .zero)
      return (p, ← op.literal (reward i j + shift), one)
  return ⟨fun i j => (rows i j).1, fun i j => (rows i j).2.1, fun i j => (rows i j).2.2⟩

/-- The shifted-chain computation before the final signed dyadic coarsening. -/
def shiftedValue {v U : ℕ} {m : Type → Type} [Monad m] (op : FloatArithmetic U m)
    (coeff : S → S → UFloat v) (reward : S → S → ℚ) (s : S)
    (order : List S) (complete : ∀ i, i ∈ order) (nodup : order.Nodup) : m (UFloat U) := do
  let chain ← prepare op coeff reward order
  ApproxChain.procedureWithOrder op chain s order complete nodup

end ApproxInput

namespace ApproxPrecision

/-- Both single-step error polynomials in Lemmas 7.10 and 7.11. -/
def eliminationError (n : ℕ) (C : ℚ) : ℚ := 64 * C * n^2 * (4*n + 3)

/-- Error coefficient for the rounded terminal formula. -/
def terminalError (n : ℕ) (C : ℚ) : ℚ := 128 * C * (n + 1)

/-- The coefficient of two to the power minus the working precision in Lemma 7.13. -/
def totalError (n : ℕ) (C : ℚ) : ℚ :=
  (16 * (n : ℚ)^2 + 12) * C + ((n - 1 : ℕ) : ℚ) * eliminationError n (2*C) +
    n * eliminationError n (2*C) + terminalError n (2*C)

/-- The nonnegative ceiling of the base-two logarithm of a positive rational. -/
def ceilLog₂ (x : ℚ) : ℕ :=
  if x ≤ 1 then 0 else (⌈x⌉.toNat - 1).log2 + 1

/-- Choose the precision for Lemma 7.13. The second logarithm gives strict
slack in the total absolute error. The last enforces the rate-growth budget
using the paper's upper bound on the one-step relative error. -/
def working (u n : ℕ) (C ε : ℚ) : ℕ :=
  max u (max (1000*n^2) (max (ceilLog₂ (4 * totalError n C / ε) + 1)
    (ceilLog₂ (128 * (n : ℚ)^2 * ((4*n - 1 : ℕ) : ℚ)))))

/-- A uniform arithmetic-gate count for preparation, eliminations and readout.
A state step uses at most thirteen label/weight gates per pair and one sum of
length at most n per row. A loop step uses at most four gates per state plus
four for the shared corrections. The bound also counts the preparation gates. -/
def chainGates (n : ℕ) : ℕ := 32 * (n + 1)^3

/-- Exponent magnitude width after the indicated number of gates, with slack
for widening and renormalizing mantissas. -/
def exponentBits (inputBits precision gates : ℕ) : ℕ :=
  inputBits + (precision + 2).size + gates + 2

/-- Output size bound using the binary input size and the final grid width. -/
def outputBits (inputBits : ℕ) (ε : ℚ) : ℕ :=
  inputBits + 2 * ceilLog₂ (16 / ε) + 5

end ApproxPrecision

/-- A signed binary dyadic on an explicit fractional grid. -/
structure ApproxDyadic where
  numerator : ℤ
  fractionalBits : ℕ
  deriving Repr

namespace ApproxDyadic

def value (a : ApproxDyadic) : ℚ := a.numerator / (2 : ℚ)^a.fractionalBits

def bitSize (a : ApproxDyadic) : ℕ := 2 + a.numerator.natAbs.size + a.fractionalBits

/-- Floor to the requested fractional grid. -/
def floorTo (t : ℕ) (x : ℚ) : ApproxDyadic := ⟨⌊x * (2 : ℚ)^t⌋, t⟩

/-- Finish the signed sum given the coarsened shifted numerator. -/
def finish (t : ℕ) (z : ℤ) (shift ε : ℚ) : ApproxDyadic :=
  floorTo t ((⟨z, t+3⟩ : ApproxDyadic).value +
    (floorTo (t+3) (ε/2)).value - (floorTo (t+3) shift).value)

/-- Lemma 7.13's output relation. Coarsen each term at fractional precision
t+3, then floor the signed sum at precision t. Only the shifted value needs
a real-to-grid conversion in this specification. -/
def coarsen (shifted : ℝ) (shift ε : ℚ) (y : ApproxDyadic) : Prop :=
  let t := ApproxPrecision.ceilLog₂ (16 / ε)
  ∃ z : ℤ,
    (z : ℝ) ≤ shifted * (2 : ℝ)^(t+3) ∧ shifted * (2 : ℝ)^(t+3) < (z : ℝ) + 1 ∧
    y = finish t z shift ε

end ApproxDyadic

namespace ApproxInput

variable {u : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Run Lemma 7.13 at the selected working precision and coarsen its output. -/
def Approximates (I : ApproxInput u S) (s : S) (order : List S)
    (complete : ∀ i, i ∈ order) (ε : ℚ) (y : ApproxDyadic) : Prop :=
  ∃ nodup : order.Nodup,
  let R := maxReward I.reward order
  let U := ApproxPrecision.working u (Fintype.card S) (2*R+1) ε
  ∃ v ∈ (shiftedValue (FloatArithmetic.relational U)
      (fun i => (I.row i).coeff) I.reward s order complete nodup).run,
    ApproxDyadic.coarsen v.toReal (R+1) ε y

/-- Reference evaluation including the final one-sided dyadic coarsening. -/
def valueWithOrder (I : ApproxInput u S) (s : S) (order : List S)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) (ε : ℚ) : Option ApproxDyadic := do
  if ε ≤ 0 ∨ 1 ≤ ε then failure
  let R := maxReward I.reward order
  let U := ApproxPrecision.working u (Fintype.card S) (2*R+1) ε
  let v ← shiftedValue (FloatArithmetic.rational U)
    (fun i => (I.row i).coeff) I.reward s order complete nodup
  let t := ApproxPrecision.ceilLog₂ (16 / ε)
  return ApproxDyadic.finish t (ApproxDyadic.floorTo (t+3) v.toRat).numerator (R+1) ε

end ApproxInput

namespace Examples

/-- Run the rounded version on the rational table of the running example.
That table casts to the paper example by runningExampleQ_toReal. -/
def runningExampleApprox : Option ℚ := do
  let order := (List.finRange 3).reverse
  let op := FloatArithmetic.rational 16
  let coeff ← FloatArithmetic.tabulate order (fun (_ : Fin 3) => (UFloat.zero : UFloat 16)) fun i =>
    FloatArithmetic.tabulate order UFloat.zero fun j => op.literal (runningExampleQ.P i j)
  let v ← ApproxInput.shiftedValue op coeff runningExampleQ.r 0 order (by simp [order]) (by simp [order, List.nodup_finRange])
  return v.toRat - (ApproxInput.maxReward runningExampleQ.r order + 1)

#eval runningExampleApprox
#eval runningExampleApprox.map (fun v => decide (|v - 5/3| < (1/10000 : ℚ)))

end Examples

end FMS

end
