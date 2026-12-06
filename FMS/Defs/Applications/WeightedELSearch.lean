module

public import FMS.Defs.Applications.WeightedEL

/-!
# Weighted Emerson–Lei conditions: the evaluator with a value bound, and the play objective

Paper, Section 8.1 (revised version):

> For Theorem 3.3, rounding as in Lemma 7.5 preserves supports, and hence BSCCs and component
> values, so the results of Section 7 carry over with `C` an integer upper bound on `∑ᵢ |wᵢ|`
> (`C = 1` for Emerson–Lei conditions). For `ε ≥ 1/2`, the normalisation divides the weights
> `wᵢ` instead of the rewards.

## The evaluator with a value bound (`C` as a parameter)

`TailSearch.UpperPayoff` (`TailSearch.lean`) fixes the precision of Lemma 7.14 for the constant
`2·maxReward G + 1`, i.e. for component values bounded by the largest absolute reward
`maxReward G`. A weighted condition's component values are bounded by `∑ᵢ |wᵢ|`, which is
unrelated to the rewards. The definitions below take the bound `Cv` on the absolute component
values as a parameter and use `2·Cv + 1` where the existing ones use `2·maxReward G + 1`.
Nothing else changes; in particular the edge-reward shift `maxReward G + 1` of
`InducedApprox.Builds` is kept (the tail evaluator overrides the rewards anyway).

* `InducedApprox.BuildsC G enc j Cp τ B V out`: `InducedApprox.Builds` with the precision
  constant `Cp` in `Precisions` instead of `2·maxReward G + 1`.
* `TailSearch.BuildsC`, `TailSearch.UpperPayoffC`, `TailSearch.ImplementsC`: `TailSearch.Builds`,
  `UpperPayoff`, `Implements` with the value bound `Cv` (precision constant `2·Cv + 1`).
* The existing definitions are the instances at `Cv = maxReward G`
  (`InducedApprox.builds_iff_buildsC`, `TailSearch.builds_iff_buildsC`,
  `TailSearch.upperPayoff_iff_upperPayoffC`, `TailSearch.implements_iff_implementsC`, all
  `Iff.rfl`). No existing definition is edited, so no frozen fingerprint changes.

## The objective on plays

`infValues R c` is `Inf(c) ∩ R`, the values of `R` taken infinitely often by the sequence `c`
(for `R = G.rewards` and `c t = r_t[j]` this is the paper's `Inf_j(ρ)`, since every stage reward
lies in `G.rewards`). `welObjective C R c = C.value (infValues R c)` is the paper's
`f_j(ρ) = ∑ᵢ wᵢ φᵢ(ρ)`. It is stated in the style of `parityObjective` (`Tail.lean`).
-/

@[expose] public section

namespace FMS

/-! ### The evaluator with a value bound -/

namespace InducedApprox

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
variable {game : Game k (Fin states) (Fin actions) (Fin signals)}
variable {σ : FMProfile k (Fin actions) (Fin signals)}

/-- `InducedApprox.Builds` with the precision constant `Cp` as a parameter (the existing
definition uses `Cp = 2·maxReward G + 1`). -/
def BuildsC (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) (Cp τ : ℚ) (B V : ℕ) {U : ℕ}
    (out : ApproxInput U (game.InducedState σ)) : Prop :=
  Precisions (Fintype.card (game.InducedState σ)) B U V Cp τ ∧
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

namespace TailSearch

open FOR.ExFOR

variable {k states actions signals rewards entries : ℕ}

/-- `TailSearch.Builds` with the precision constant `Cp` of Lemma 7.14 as a parameter. -/
def BuildsC (G : GameInput k states actions signals rewards entries)
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    {σ : FMProfile k (Fin actions) (Fin signals)}
    (enc : ∀ i, EncodedStrategy (σ i)) (j : Fin k)
    (value : Finset (Fin k → game.rewards) → ℚ) (Cp τ : ℚ) (B V : ℕ) {U : ℕ}
    (out : ApproxInput U (game.InducedState σ)) : Prop :=
  ∃ rows : ApproxInput U (game.InducedState σ),
    InducedApprox.BuildsC (game := game) G enc j Cp τ B V rows ∧ out.row = rows.row ∧
      ∀ x y, out.reward x y = game.tailReward σ j value x y

/-- The tail-chain evaluator relation for component values bounded in absolute value by `Cv`:
`TailSearch.UpperPayoff` with `2·Cv + 1` in place of `2·maxReward G + 1`. -/
def UpperPayoffC (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) (Cv : ℚ)
    (ε : ℚ) (bits : ℕ) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) (w : ℚ) : Prop :=
  let N := Fintype.card (game.InducedState σ)
  let B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem)
  let C := 2 * Cv + 1
  let U := InducedApprox.outputPrecision N C (ε/12)
  let V := InducedApprox.intervalPrecision N B U C (ε/12)
  ∃ (enc : ∀ i, EncodedStrategy (σ i)) (chain : ApproxInput U (game.InducedState σ))
    (order : List (game.InducedState σ)) (complete : ∀ x, x ∈ order)
    (a : ApproxDyadic),
    (∀ i, (enc i).Fits bits) ∧
    BuildsC G enc j (value j) C (ε/12) B V chain ∧
    chain.Approximates (game.initState σ) order complete (ε/6) a ∧
    w = a.value + ε/12

/-- `TailSearch.Implements` for the evaluator relation `UpperPayoffC` with value bound `Cv`. -/
def ImplementsC (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) (Cv : ℚ)
    (b : Fin k → ℕ) (u u' : ℕ) (ε : ℚ)
    (eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)) : Prop :=
  ∀ σ j, (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
    UpperPayoffC G game value Cv ε (max u u') σ j (eval σ j)

end TailSearch

/-! ### The objective on plays -/

/-- The values of `R` taken infinitely often by the sequence `c`: `Inf(c) ∩ R`. -/
noncomputable def infValues (R : Finset ℚ) (c : ℕ → ℚ) : Finset ℚ := by
  classical
  exact R.filter fun x => ∀ n, ∃ t ≥ n, c t = x

/-- The weighted Emerson–Lei objective `f(ρ) = ∑ᵢ wᵢ φᵢ(ρ)` of the reward sequence `c`, with
`Inf(ρ)` read inside the reward alphabet `R`. -/
noncomputable def welObjective (C : WELCondition) (R : Finset ℚ) (c : ℕ → ℚ) : ℝ :=
  C.value (infValues R c)

end FMS

end
