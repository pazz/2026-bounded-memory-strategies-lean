module

public import FMS.Defs.ApproxValue

/-!
# Representing an induced chain (Lemma 7.14)

The expression for each edge enumerates the explicit game outcomes, taking the
product of the decoded game, action and update probabilities. Each distribution
has its own normalization denominator. Positive arithmetic is evaluated with
outward rounded intervals, and zero outcome weights are recognized from their
input encodings. Signed rewards are shifted before forming the conditional means.
-/

@[expose] public section

namespace FMS

/-- Positive arithmetic expressions for the expanded edge computations. -/
inductive PositiveExpr
  | literal (value : ℝ)
  | add (a b : PositiveExpr)
  | mul (a b : PositiveExpr)
  | div (a b : PositiveExpr)

namespace PositiveExpr

def size : PositiveExpr → ℕ
  | .literal _ => 1
  | .add a b | .mul a b | .div a b => a.size + b.size + 1

noncomputable def value : PositiveExpr → ℝ
  | .literal x => x
  | .add a b => a.value + b.value
  | .mul a b => a.value * b.value
  | .div a b => a.value / b.value

def sum (xs : List PositiveExpr) : PositiveExpr := xs.foldr .add (.literal 0)

def product (xs : List PositiveExpr) : PositiveExpr := xs.foldr .mul (.literal 1)

/-- Endpoints are stored at the same precision. -/
structure Interval (v : ℕ) where
  lo : UFloat v
  hi : UFloat v

def outward (v : ℕ) (lo hi : ℝ) : SetM (Interval v) :=
  {a | UFloat.RoundsDown lo a.lo ∧ UFloat.RoundsUp hi a.hi}

/-- Directed interval evaluation. In division the denominator endpoints
are reversed, and both must be positive. -/
noncomputable def evaluate (v : ℕ) : PositiveExpr → SetM (Interval v)
  | .literal x => outward v x x
  | .add a b => do
    let x ← evaluate v a
    let y ← evaluate v b
    outward v (x.lo.toReal + y.lo.toReal) (x.hi.toReal + y.hi.toReal)
  | .mul a b => do
    let x ← evaluate v a
    let y ← evaluate v b
    outward v (x.lo.toReal * y.lo.toReal) (x.hi.toReal * y.hi.toReal)
  | .div a b => do
    let x ← evaluate v a
    let y ← evaluate v b
    {z | 0 < y.lo.toReal ∧ 0 < y.hi.toReal ∧
      z ∈ (outward v (x.lo.toReal / y.hi.toReal) (x.hi.toReal / y.lo.toReal)).run}

end PositiveExpr

open FOR.ExFOR in
/-- The additional ANR condition on the explicit §6 game rows. Missing entries
are zero coefficients on the full outcome alphabet. -/
def FOR.ExFOR.GameInput.HasANR {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) : Prop :=
  ∀ s a, UClose G.precision (rewards^k * signals^k * states) (G.rowMass s a : ℝ) 1

/-- Each mixed-precision strategy row comes with the encoding used in the
induced calculation and its agreement with the semantic distribution. -/
structure EncodedDistr {X : Type} [Fintype X] (p : Distr X) where
  precision : ℕ
  row : ANR precision X
  decodes : row.toDistr = p

/-- Independent action and update row encodings for one player. -/
structure EncodedStrategy {A Sig : Type} [Fintype A] (σ : FMStrategy A Sig) where
  act : ∀ m s, EncodedDistr (σ.act m s)
  up : ∀ m s a, EncodedDistr (σ.up m s a)

/-- The witness fits a common bound on mantissa precision and exponent width. -/
def EncodedStrategy.Fits {A Sig : Type} [Fintype A] {σ : FMStrategy A Sig}
    (enc : EncodedStrategy σ) (bits : ℕ) : Prop :=
  (∀ m s, (enc.act m s).precision ≤ bits ∧
    ∀ a, ((enc.act m s).row.coeff a).HasExponentBits bits) ∧
  (∀ m s a, (enc.up m s a).precision ≤ bits ∧
    ∀ n, ((enc.up m s a).row.coeff n).HasExponentBits bits)

namespace EncodedDistr

variable {X : Type} [Fintype X] {p : Distr X}

/-- Each independently represented row includes its unary precision. -/
def bitSize (r : EncodedDistr p) : ℕ :=
  1 + r.precision + ∑ j, (r.row.coeff j).payloadBits

/-- Expand the exact normalization of a single coordinate in an explicit order. -/
noncomputable def expression (r : EncodedDistr p) (order : List X) (i : X) : PositiveExpr :=
  .div (.literal (r.row.coeff i).toReal)
    (.sum (order.map fun j => .literal (r.row.coeff j).toReal))

end EncodedDistr

/-- Explicit table size for a mixed-precision strategy, with numbered memory. -/
def EncodedStrategy.bitSize {A Sig : Type} [Fintype A] [Fintype Sig] {σ : FMStrategy A Sig}
    (enc : EncodedStrategy σ) : ℕ :=
  2 * (1 + (Fintype.card σ.Mem).size) +
    ∑ m, ∑ s, ((enc.act m s).bitSize + ∑ a, (enc.up m s a).bitSize)

namespace InducedApprox

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
variable {G : GameInput k states actions signals rewards entries}
variable {game : Game k (Fin states) (Fin actions) (Fin signals)}
variable {σ : FMProfile k (Fin actions) (Fin signals)}

def coeffIsPositive : ANRCoeff → Bool
  | .zero => false
  | .positive m _ => m != 0

noncomputable def gameFactor (t : Fin entries) : PositiveExpr :=
  let entry := G.entry t
  .div (.literal (entry.coeff.number.value : ℝ))
    (.sum ((G.row entry.source entry.action).map fun q =>
      .literal ((G.entry q).coeff.number.value : ℝ)))

/-- Explicit positive outcome terms for the edge. Each player may provide
different action and update precisions, even across rows of the same table. -/
noncomputable def outcomes (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ) :
    List (Fin entries × PositiveExpr) := by
  classical
  exact (List.finRange entries).filterMap fun t =>
    let e := G.entry t
    let acts := fun j => (enc j).act (x.2.1 j) (x.2.2 j)
    let ups := fun j => (enc j).up (x.2.1 j) (x.2.2 j) (e.action j)
    if e.source = x.1 ∧ e.target = y.1 ∧ e.signal = y.2.2 ∧ coeffIsPositive e.coeff = true ∧
        (∀ j, ((acts j).row.coeff (e.action j)).isZero = false ∧
          ((ups j).row.coeff (y.2.1 j)).isZero = false) then
      some (t, .mul (gameFactor (G := G) t) (.product ((List.finRange k).map fun j =>
        .mul ((acts j).expression (List.finRange actions) (e.action j))
          ((ups j).expression (Finset.univ.toList) (y.2.1 j)))))
    else none

/-- Exact reward bound over the explicit game reward alphabet. -/
def maxReward (G : GameInput k states actions signals rewards entries) : ℚ :=
  (List.finRange rewards).foldl (fun C i => max C |(G.reward i).value|) 0

/-- The probability and shifted conditional reward expressions for an edge.
An absent edge has no conditional-reward quotient. -/
noncomputable def edge (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) (x y : game.InducedState σ) :
    Option (PositiveExpr × PositiveExpr) :=
  let terms := outcomes (game := game) G enc x y
  if terms.isEmpty then none else
    let p := PositiveExpr.sum (terms.map Prod.snd)
    let mass := PositiveExpr.sum (terms.map fun (t, w) =>
      .mul (.literal (((G.reward ((G.entry t).reward j)).value + maxReward G + 1 : ℚ) : ℝ)) w)
    some (p, .div mass p)

/-- A rectangular bound on the size of each expanded edge expression. -/
def treeBound (entries actions : ℕ) (memory : Fin k → ℕ) : ℕ :=
  let weight := 2*entries + 5 + k*(2*actions + 8) + 2 * ∑ j, memory j
  entries * (2*weight + 4) + 3

/-- A choice of output precision with slack for the transition perturbation. -/
def outputPrecision (N : ℕ) (C τ : ℚ) : ℕ :=
  max (1000 * (N + 1)^2) (ApproxPrecision.ceilLog₂ (64 * (N + 1) * C / τ) + 1)

/-- A choice of interval precision with slack for edge evaluation and the
upper-rounded row sum. -/
def intervalPrecision (N B U : ℕ) (C τ : ℚ) : ℕ :=
  max (U + ApproxPrecision.ceilLog₂ (32 * (B + N + 1)))
    (ApproxPrecision.ceilLog₂ (16 * B * C / τ) + 1)

/-- Sufficient precision constraints from the proof of Lemma 7.14. The
upper row sum has up to N additional rounded gates beyond the edge trees. -/
def Precisions (N B U V : ℕ) (C τ : ℚ) : Prop :=
  2 ≤ U ∧ U ≤ V ∧
    gamma U 2 ≤ (4 * (N : ℝ))⁻¹ ∧ 4 * (N : ℝ) * C * gamma U 2 < (τ : ℝ)/2 ∧
    gamma V (2 * (B + N + 1)) ≤ gamma U 1 / 8 ∧ (C : ℝ) * gamma V B < (τ : ℝ)/4

noncomputable def edgeInterval (V : ℕ) (τ shift : ℚ) :
    Option (PositiveExpr × PositiveExpr) → SetM (Interval V × ℚ)
  | none => pure (⟨.zero, .zero⟩, 0)
  | some (p, r) => do
    let prob ← p.evaluate V
    let reward ← r.evaluate V
    let t := ApproxPrecision.ceilLog₂ (8 / τ)
    return (prob, (ApproxDyadic.floorTo t (reward.lo.toRat - shift)).value)

/-- Relation defining the represented chain. A singleton support uses coefficient
one. Other rows divide each lower endpoint by an upper-rounded sum. -/
def Builds (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) (τ : ℚ) (B V : ℕ) {U : ℕ}
    (out : ApproxInput U (game.InducedState σ)) : Prop :=
  Precisions (Fintype.card (game.InducedState σ)) B U V (2*maxReward G+1) τ ∧
  (∀ x y p r, edge (game := game) G enc j x y = some (p, r) → p.size ≤ B ∧ r.size ≤ B) ∧
  ∀ x, ∃ bounds : game.InducedState σ → Interval V × ℚ,
    (∀ y, bounds y ∈ (edgeInterval V τ (maxReward G+1) (edge (game := game) G enc j x y)).run ∧
      out.reward x y = (bounds y).2) ∧
    let singleton := ∃! y, ((bounds y).1.lo).isZero = false
    (singleton → ∀ y, (out.row x).coeff y ∈
      ((FloatArithmetic.relational U).literal (if ((bounds y).1.lo).isZero then 0 else 1)).run) ∧
    (¬ singleton → ∃ order : List (game.InducedState σ), order.Nodup ∧ (∀ y, y ∈ order) ∧
        ∃ total : UFloat V,
          UFloat.RoundedSum UFloat.RoundsUp (order.map fun y => (bounds y).1.hi) total ∧
          0 < total.toReal ∧ ∀ y,
            UFloat.RoundsDown ((bounds y).1.lo.toReal / total.toReal) ((out.row x).coeff y))

end InducedApprox

end FMS

end
