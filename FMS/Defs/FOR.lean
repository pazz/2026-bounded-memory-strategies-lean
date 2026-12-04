module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# First-order formulas over the reals for §6

A formula is a prenex prefix and a quantifier-free matrix. This covers the strategy and
payoff constraints of Steps 1 and 2 and the prenex forms of the Step 3 sentences. Free variables
in a context of width `n` are numbered by `Fin n`. Construction code can enumerate named finite
families and use `QFMatrix.relabel` to assemble constraints in a common context. A block appends
finitely many reals to the current valuation. Closed formulas use context width zero.

Mathlib's `Language.ring` has only `0, 1, +, *, -`. Its real interpretation can be made with
`Ring.compatibleRingOfRing`, and a sum with `Language.order` and an expansion by rational
constants can support `Formula.Realize`. In that syntax an existential is a derived connective
and prenex form is a predicate. The syntax below represents the polynomial input to the
decision procedure, with explicit binary coefficient costs and explicit quantifier blocks.
Realization uses rational casts, real arithmetic and order, and ordinary Lean quantifiers.

A `SparsePoly` is a list of rational coefficients paired with lists of variable factors.
Repeated factors encode exponents in unary, and equal monomials may occur several times.
This charges for the expanded terms of each polynomial while keeping the Boolean syntax a tree.
A literal pays for the binary magnitude of its numerator and the binary positive denominator
of its reduced rational. Large powers from succinct input use the auxiliary variables and
bounded-degree equations of §6's constant circuit, with their cost counted in the formula.

The size counts constructor tags, list markers, coefficient bits, variable indices, and
binder entries, including unused ones. It is polynomially equivalent to a delimited sparse
binary encoding with explicit binders. For sentences it bounds the total number of quantified
variables, comparison occurrences, monomial occurrences, and maximum total degree. Convert each
comparison to a sign test on the left minus the right and multiply by the product of its
positive denominators. Each resulting coefficient bit length is bounded linearly in the charged
bits, including the cost of adding duplicate monomials. The resulting sparse input has
polynomial length. These are the input parameters used by the fixed-block real decision
bound (Basu–Pollack–Roy, 2nd ed., Remark 13.10; Renegar, Parts I–II).

Alternation depth counts maximal nonempty runs of identical quantifiers. A matrix has depth
zero, an existential prefix alone has depth one, and an existential block followed by a
universal block has depth two, as in the paragraph after Theorem 3.2.
-/

@[expose] public section

namespace FMS.FOR

/-- A sparse list of rational monomials. Each factor is a variable in the current context. -/
structure SparsePoly (n : ℕ) where
  terms : List (ℚ × List (Fin n))

namespace SparsePoly

variable {n m : ℕ}

/-- Interpret the sparse sum of products over the reals. -/
def realize (p : SparsePoly n) (v : Fin n → ℝ) : ℝ :=
  (p.terms.map fun (c, xs) => (c : ℝ) * (xs.map v).prod).sum

/-- Charge for the list terminator and each monomial's markers, sign, coefficient and factors. -/
def size (p : SparsePoly n) : ℕ :=
  1 + (p.terms.map fun term =>
    3 + term.1.num.natAbs.size + term.1.den.size +
      (term.2.map fun i => 1 + i.val.size).sum).sum

/-- A syntactic upper bound on total degree, before combining or cancelling monomials. -/
def degree (p : SparsePoly n) : ℕ :=
  p.terms.foldr (fun term d => max term.2.length d) 0

theorem degree_le_size (p : SparsePoly n) : p.degree ≤ p.size := by
  have factors_le_size (xs : List (Fin n)) :
      xs.length ≤ (xs.map fun i => 1 + i.val.size).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  unfold degree size
  induction p.terms with
  | nil => exact Nat.zero_le _
  | cons term terms ih =>
    obtain ⟨c, xs⟩ := term
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, max_le_iff]
    have hx := factors_le_size xs
    exact ⟨by omega, by omega⟩

/-- Change variable labels, allowing two labels to be identified. -/
def relabel (f : Fin n → Fin m) (p : SparsePoly n) : SparsePoly m :=
  ⟨p.terms.map fun (c, xs) => (c, xs.map f)⟩

@[simp]
theorem realize_relabel (f : Fin n → Fin m) (p : SparsePoly n) (v : Fin m → ℝ) :
    (p.relabel f).realize v = p.realize (v ∘ f) := by
  simp [relabel, realize, List.map_map, Function.comp_def]

end SparsePoly

/-- The comparison in a polynomial atom. -/
inductive Comparison
  | eq | lt | le

/-- Compare the two values in the usual real order. -/
def Comparison.realize (op : Comparison) (x y : ℝ) : Prop :=
  match op with
  | .eq => x = y
  | .lt => x < y
  | .le => x ≤ y

/-- Boolean combinations of polynomial comparisons in a context of width `n`. -/
inductive QFMatrix (n : ℕ)
  | truth
  | falsity
  | atom (op : Comparison) (p q : SparsePoly n)
  | neg (p : QFMatrix n)
  | conj (p q : QFMatrix n)
  | disj (p q : QFMatrix n)
  | imp (p q : QFMatrix n)

namespace QFMatrix

variable {n m : ℕ}

/-- Evaluate a matrix at a valuation of its free variables. -/
def realize (v : Fin n → ℝ) : QFMatrix n → Prop
  | .truth => True
  | .falsity => False
  | .atom op p q => op.realize (p.realize v) (q.realize v)
  | .neg p => ¬ realize v p
  | .conj p q => realize v p ∧ realize v q
  | .disj p q => realize v p ∨ realize v q
  | .imp p q => realize v p → realize v q

/-- Charge one tag per node and count both polynomial arguments of each comparison. -/
def size : QFMatrix n → ℕ
  | .truth | .falsity => 1
  | .atom _ p q => 1 + p.size + q.size
  | .neg p => 1 + p.size
  | .conj p q | .disj p q | .imp p q => 1 + p.size + q.size

/-- Number of comparison occurrences, counting repeated subformulas separately. -/
def atomCount : QFMatrix n → ℕ
  | .truth | .falsity => 0
  | .atom _ _ _ => 1
  | .neg p => p.atomCount
  | .conj p q | .disj p q | .imp p q => p.atomCount + q.atomCount

/-- Maximum syntactic total degree among the sides of the comparisons. -/
def degree : QFMatrix n → ℕ
  | .truth | .falsity => 0
  | .atom _ p q => max p.degree q.degree
  | .neg p => p.degree
  | .conj p q | .disj p q | .imp p q => max p.degree q.degree

theorem atomCount_le_size (p : QFMatrix n) : p.atomCount ≤ p.size := by
  induction p <;> simp only [size, atomCount] <;> omega

theorem degree_le_size (p : QFMatrix n) : p.degree ≤ p.size := by
  induction p with
  | truth | falsity => exact Nat.zero_le _
  | atom _ p q =>
    have hp := p.degree_le_size
    have hq := q.degree_le_size
    simp only [size, degree, max_le_iff]
    exact ⟨by omega, by omega⟩
  | neg p ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | conj p q hp hq | disj p q hp hq | imp p q hp hq =>
    simp only [size, degree, max_le_iff]
    exact ⟨by omega, by omega⟩

/-- Change the context of all variable occurrences. -/
def relabel (f : Fin n → Fin m) : QFMatrix n → QFMatrix m
  | .truth => .truth
  | .falsity => .falsity
  | .atom op p q => .atom op (p.relabel f) (q.relabel f)
  | .neg p => .neg (relabel f p)
  | .conj p q => .conj (relabel f p) (relabel f q)
  | .disj p q => .disj (relabel f p) (relabel f q)
  | .imp p q => .imp (relabel f p) (relabel f q)

@[simp]
theorem realize_relabel (f : Fin n → Fin m) (p : QFMatrix n) (v : Fin m → ℝ) :
    (relabel f p).realize v ↔ p.realize (v ∘ f) := by
  induction p <;> simp_all [relabel, realize]

end QFMatrix

/-- The kind of a quantifier block. -/
inductive Quantifier
  | ex | all
  deriving DecidableEq

/-- A prenex formula with `n` free variables. A block appends its variables to the context. -/
inductive Formula : ℕ → Type
  | matrix {n : ℕ} (p : QFMatrix n) : Formula n
  | block {n : ℕ} (q : Quantifier) (width : ℕ) (body : Formula (n + width)) : Formula n

/-- A formula with no free variables. -/
abbrev Sentence := Formula 0

namespace Formula

/-- Interpret blocks as quantification over real vectors. -/
def realize : {n : ℕ} → Formula n → (Fin n → ℝ) → Prop
  | _, .matrix p, v => p.realize v
  | _, .block .ex w body, v => ∃ x : Fin w → ℝ, body.realize (Fin.append v x)
  | _, .block .all w body, v => ∀ x : Fin w → ℝ, body.realize (Fin.append v x)

/-- Charge one tag per prefix node and one entry per bound variable, including unused variables.
Binder names are implicit consecutive indices. -/
def size : {n : ℕ} → Formula n → ℕ
  | _, .matrix p => 1 + p.size
  | _, .block _ w body => 1 + w + body.size

/-- Total number of bound variables, counting every declared coordinate once. -/
def boundVarCount : {n : ℕ} → Formula n → ℕ
  | _, .matrix _ => 0
  | _, .block _ w body => w + body.boundVarCount

theorem boundVarCount_le_size {n : ℕ} (p : Formula n) : p.boundVarCount ≤ p.size := by
  induction p with
  | matrix _ => exact Nat.zero_le _
  | block _ w body ih =>
    simp only [boundVarCount, size]
    omega

/-- Count new runs of equal quantifiers after the given preceding nonempty block, if any. -/
def altDepthFrom : {n : ℕ} → Option Quantifier → Formula n → ℕ
  | _, _, .matrix _ => 0
  | _, prev, .block q w body =>
    if w = 0 then altDepthFrom prev body
    else (if prev = some q then 0 else 1) + altDepthFrom (some q) body

/-- The number of quantifier blocks after skipping empty blocks and merging adjacent
blocks of the same kind. -/
def altDepth {n : ℕ} (p : Formula n) : ℕ :=
  altDepthFrom none p

end Formula

/-- Truth of a closed formula in the reals. -/
def Sentence.realize (p : Sentence) : Prop :=
  Formula.realize p Fin.elim0

section Examples

/-- The sentence `∃ x, ∀ y, x = 1/2 ∧ 0 ≤ y*y`. -/
private def exampleSentence : Sentence :=
  .block .ex 1 <| .block .all 1 <| .matrix <|
    .conj (.atom .eq ⟨[(1, [Fin.castAdd 1 (0 : Fin 1)])]⟩ ⟨[(mkRat 1 2, [])]⟩)
      (.atom .le ⟨[]⟩
        ⟨[(1, [Fin.natAdd 1 (0 : Fin 1), Fin.natAdd 1 (0 : Fin 1)])]⟩)

example : Sentence.realize exampleSentence := by
  refine ⟨fun _ => (mkRat 1 2 : ℝ), ?_⟩
  intro y
  simp only [Formula.realize, QFMatrix.realize, Comparison.realize, SparsePoly.realize,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    Fin.append_left, Fin.append_right, Fin.elim0_append, Function.comp_apply,
    Rat.cast_one, one_mul, mul_one, add_zero, true_and,
    mul_self_nonneg]

example : exampleSentence.size = 33 := by decide +kernel

example : exampleSentence.altDepth = 2 := by decide

example : (Formula.matrix (n := 0) .truth).altDepth = 0 := by decide

-- The empty universal block does not split the existential run.
example : (Formula.block (n := 0) .ex 1
    (.block .all 0 (.block .ex 1 (.matrix .truth)))).altDepth = 1 := by decide

end Examples

end FMS.FOR

end
