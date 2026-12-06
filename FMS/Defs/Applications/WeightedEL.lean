module

public import FMS.Defs.Applications.TailSearch

/-!
# Weighted Emerson–Lei conditions

Paper, Section 8.1 (revised version):

> Let `R_j` denote the finite set of different transition rewards for player `j`. For a play `ρ`
> with reward vectors `(r_t)_{t≥0}`, let `Inf_j(ρ) ⊆ R_j` be the set of values `x` such that
> `r_t[j] = x` for infinitely many `t`. A *weighted Emerson–Lei condition* for player `j` is an
> objective of the form `f_j(ρ) = ∑_{i=1}^ℓ w_i φ_i(ρ)` with rational weights `w_i`. Here each
> `φ_i` is a Boolean formula over the atoms `x ∈ Inf_j(ρ)` for `x ∈ R_j`, and `φ_i(ρ)` is `1` if
> `φ_i` holds and `0` otherwise. […] Our bounds are in terms of the size of this representation,
> where weights `w_i` are given in binary.

## Syntax and semantics

* `LabelFormula α`: Boolean formulas (`tt`, `ff`, atoms, `¬`, `∧`, `∨`) over atoms `a : α`, with
  `eval` at a Boolean valuation of the atoms, the node count `size`, and `bitSize`, which also
  charges the binary length of each atom. For reward labels, `α = ℚ`: the atom `x` stands for
  `x ∈ Inf_j`, and `φ.holds S` evaluates `φ` with `Inf_j = S`.
* `WELCondition`: a list of pairs `(w_i, φ_i)` with `w_i : ℚ` and `φ_i : LabelFormula ℚ`.
  `valueQ S = ∑ᵢ wᵢ ⟦φᵢ⟧(S)` is the component value, `size` the representation length (binary
  weights, `ratBits`, and `bitSize` of the formulas), `absWeightSum = ∑ᵢ |wᵢ|` and
  `weightBound = max 1 ⌈∑ᵢ |wᵢ|⌉₊`, which replaces the reward bound in the Theorem 3.3 transfer
  (`abs_valueQ_le_weightBound`). `scale c` multiplies all weights by `c` (the normalisation for
  `ε ≥ 1/2` "divides the weights"; `valueQ_scale`).

## The payoff

The paper: almost surely `Inf_j(ρ)` is the set `R_j(B)` of player `j`'s rewards on the
positive-probability transitions inside the reached BSCC `B`, and `f_j(ρ)` is the component value
`c_j(B)`. On the Lean side `Game.componentLabels σ B` is the set of reward *vectors* on internal
supported transitions of `B`, and `Game.tailPayoff σ j value` is the expected mean payoff of the
auxiliary chain (`Defs/Applications/Tail.lean`). So:

* `Game.infLabels j labels` is the set of player `j`'s reward values of `labels` (the paper's
  `R_j(B)`).
* `Game.welValue j C labels = C.valueQ (infLabels j labels)` is the rational component value;
* `Game.welPayoff σ j C = G.tailPayoff σ j (welValue j C ·)`.

-/

@[expose] public section

namespace FMS

/-- Boolean formulas over atoms of type `α`. For reward labels (`α = ℚ`) the atom `x` stands for
`x ∈ Inf_j(ρ)`. -/
inductive LabelFormula (α : Type) where
  | tt
  | ff
  | atom (a : α)
  | neg (φ : LabelFormula α)
  | conj (φ ψ : LabelFormula α)
  | disj (φ ψ : LabelFormula α)
  deriving DecidableEq

namespace LabelFormula

variable {α : Type}

/-- Truth value at a valuation of the atoms. -/
def eval (v : α → Bool) : LabelFormula α → Bool
  | tt => true
  | ff => false
  | atom a => v a
  | neg φ => !(eval v φ)
  | conj φ ψ => eval v φ && eval v ψ
  | disj φ ψ => eval v φ || eval v ψ

/-- Number of nodes. -/
def size : LabelFormula α → ℕ
  | tt | ff | atom _ => 1
  | neg φ => 1 + size φ
  | conj φ ψ | disj φ ψ => 1 + size φ + size ψ

/-- Number of nodes plus the bit length `atomBits a` of every atom occurrence. -/
def bitSize (atomBits : α → ℕ) : LabelFormula α → ℕ
  | tt | ff => 1
  | atom a => 1 + atomBits a
  | neg φ => 1 + bitSize atomBits φ
  | conj φ ψ | disj φ ψ => 1 + bitSize atomBits φ + bitSize atomBits ψ

theorem size_le_bitSize (atomBits : α → ℕ) (φ : LabelFormula α) : φ.size ≤ φ.bitSize atomBits := by
  induction φ <;> simp only [size, bitSize] <;> omega

/-- Evaluation with `Inf_j = S`: the atom `x` holds iff `x ∈ S`. -/
def holds [DecidableEq α] (φ : LabelFormula α) (S : Finset α) : Bool :=
  φ.eval fun a => decide (a ∈ S)

section Holds

variable [DecidableEq α] (S : Finset α)

end Holds

end LabelFormula

/-- Bit length of a binary rational, as `InputNumber.bitSize (.binary q)` of §6. -/
def ratBits (q : ℚ) : ℕ := (FOR.ExFOR.InputNumber.binary q).bitSize

/-- A weighted Emerson–Lei condition `∑ᵢ wᵢ φᵢ` (for one player). -/
structure WELCondition where
  /-- The pairs `(wᵢ, φᵢ)`. -/
  terms : List (ℚ × LabelFormula ℚ)
  deriving DecidableEq

namespace WELCondition

open LabelFormula

/-- `∑ wᵢ ⟦φᵢ⟧(S)` for a list of terms. -/
def termsValue (ts : List (ℚ × LabelFormula ℚ)) (S : Finset ℚ) : ℚ :=
  (ts.map fun t => if t.2.holds S then t.1 else 0).sum

@[simp] theorem termsValue_nil (S : Finset ℚ) : termsValue [] S = 0 := rfl

@[simp] theorem termsValue_cons (t : ℚ × LabelFormula ℚ) (ts : List (ℚ × LabelFormula ℚ))
    (S : Finset ℚ) :
    termsValue (t :: ts) S = (if t.2.holds S then t.1 else 0) + termsValue ts S := by
  simp [termsValue]

variable (C : WELCondition)

/-- Number of terms `ℓ`. -/
def length : ℕ := C.terms.length

/-- The component value `∑ᵢ wᵢ ⟦φᵢ⟧` with `Inf_j = S`. -/
def valueQ (S : Finset ℚ) : ℚ := termsValue C.terms S

/-- The component value as a real number. -/
noncomputable def value (S : Finset ℚ) : ℝ := (C.valueQ S : ℝ)

/-- Size of the representation: binary weights and formulas with binary atoms. -/
def size : ℕ := (C.terms.map fun t => ratBits t.1 + t.2.bitSize ratBits).sum

/-- `∑ᵢ |wᵢ|`. -/
def absWeightSum : ℚ := (C.terms.map fun t => |t.1|).sum

/-- The integer bound `C = max 1 ⌈∑ᵢ |wᵢ|⌉₊ ≥ ∑ᵢ |wᵢ|` of the approximate transfer. It is at
least `1`, so that it can serve as a precision multiplier even for an empty or all-zero
condition. -/
def weightBound : ℕ := max 1 ⌈C.absWeightSum⌉₊

/-- The `i`-th term, `(0, ff)` past the end (padding). -/
def termAt (i : ℕ) : ℚ × LabelFormula ℚ := C.terms.getD i (0, .ff)

/-- All weights multiplied by `c`. -/
def scale (c : ℚ) : WELCondition := ⟨C.terms.map fun t => (c * t.1, t.2)⟩

theorem absWeightSum_le_weightBound : C.absWeightSum ≤ C.weightBound :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

theorem abs_valueQ_le (S : Finset ℚ) : |C.valueQ S| ≤ C.absWeightSum := by
  obtain ⟨ts⟩ := C
  simp only [valueQ, absWeightSum]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [termsValue_cons, List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

theorem abs_valueQ_le_weightBound (S : Finset ℚ) : |C.valueQ S| ≤ C.weightBound :=
  (C.abs_valueQ_le S).trans C.absWeightSum_le_weightBound

theorem valueQ_scale (c : ℚ) (S : Finset ℚ) : (C.scale c).valueQ S = c * C.valueQ S := by
  obtain ⟨ts⟩ := C
  simp only [valueQ, scale]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, termsValue_cons, ih]
    split_ifs <;> ring

/-- The value as a sum over the padded index range `Fin ℓ`, for `ℓ ≥ length`; this is the form
used by the sentence (`WeightedELSentence.lean`). -/
theorem valueQ_eq_sum_termAt {ℓ : ℕ} (hℓ : C.length ≤ ℓ) (S : Finset ℚ) :
    C.valueQ S = ∑ i : Fin ℓ, if (C.termAt i).2.holds S then (C.termAt i).1 else 0 := by
  obtain ⟨ts⟩ := C
  simp only [valueQ, termAt, length] at hℓ ⊢
  induction ts generalizing ℓ with
  | nil => simp
  | cons t ts ih =>
    obtain _ | ℓ := ℓ
    · simp at hℓ
    · rw [Fin.sum_univ_succ, termsValue_cons, ih (by simpa using hℓ)]
      simp

theorem valueQ_div (s : ℚ) (S : Finset ℚ) : (C.scale (1 / s)).valueQ S = C.valueQ S / s := by
  rw [valueQ_scale, one_div, inv_mul_eq_div]

end WELCondition

/-! ### The payoff of a game -/

namespace Game

variable {k : ℕ} {S A Sig : Type*}
variable [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- Player `j`'s reward values among the reward vectors `labels`: the paper's `R_j(B)` for
`labels = componentLabels σ B`, i.e. `Inf_j(ρ)` for the plays that end in `B`. -/
def infLabels (j : Fin k) (labels : Finset (Fin k → G.rewards)) : Finset ℚ :=
  labels.image fun r => (r j : ℚ)

/-- Rational component value of a weighted Emerson–Lei condition. -/
def welValue (j : Fin k) (C : WELCondition) (labels : Finset (Fin k → G.rewards)) : ℚ :=
  C.valueQ (G.infLabels j labels)

/-- Expected payoff of player `j` for the weighted Emerson–Lei condition `C`: the expected mean
payoff of the auxiliary chain with component values `c_j(B) = C.value (R_j(B))`. -/
noncomputable def welPayoff (j : Fin k) (C : WELCondition) : ℝ :=
  G.tailPayoff σ j fun labels => (G.welValue j C labels : ℝ)

end Game

end FMS

end
