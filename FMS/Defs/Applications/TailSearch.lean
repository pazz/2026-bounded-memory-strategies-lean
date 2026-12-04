module

public import FMS.Defs.ApproxSearch
public import FMS.Defs.Applications.Tail

/-!
# Tail-chain evaluation for parity, liminf and limsup searches

The paper's parity transfer of Theorem 3.3 and the proof of Corollary 8.8
(liminf and limsup):

> For each profile, compute the support of the induced chain, its BSCCs and the good ones
> exactly from the input coefficients. The exact transition probabilities are not given by
> `u`-bit ANRs, so, as in §7, apply the construction of Lemma 7.14 to the auxiliary chain with
> its `0/1` rewards (`C=1`), which are the same before and after rounding, and then Lemma 7.13.

> For approximation, assign each internal transition its component's value and assign reward
> zero elsewhere. Rounding preserves these values, so the same auxiliary-chain argument
> applies, with `C` bounding the absolute rewards.

`TailSearch.UpperPayoff` is `ApproxSearch.UpperPayoff` with the rewards of the represented chain
replaced by the exact rewards of the auxiliary chain `Game.tailChain`:

* the rows are those of a chain built by `InducedApprox.Builds` (Lemma 7.14 at `τ = ε/12`), which
  do not depend on the rewards;
* the reward of the edge `(x, y)` is `tailReward value x y`: the component value of the BSCC of
  the endpoint induced chain containing both endpoints, if `(x, y)` is an edge, and `0`
  otherwise. This is the rational form of the reward of `Game.tailChain`
  (`tailChain_r_eq_tailReward`), so the exact value approximated is
  `game.tailPayoff σ j (fun l => value l)`;
* the component values are `parityValue`, `liminfValue` and `limsupValue`; their real casts are
  the component values of `Game.parityPayoff`, `Game.liminfPayoff` and `Game.limsupPayoff`
  (`parityPayoff_eq_tailPayoff`, `liminfPayoff_eq_tailPayoff`, `limsupPayoff_eq_tailPayoff`).

The support, the BSCCs and the realised labels are specified semantically (through the endpoint
chain `Game.inducedChain` and `Game.componentLabels`); the paper computes them exactly from the
input coefficients, since a zero coefficient is recognised from its encoding. The precision
selectors are those of `ApproxSearch.UpperPayoff`, whose bound `C = 2·maxReward + 1` also bounds
every component value (`|value| ≤ maxReward` for liminf/limsup, `≤ 1` for parity).

The search relations of §7.4 (`ApproxSearch.NashAccepts`, `ApproxSearch.AchieveAccepts`) take an
abstract evaluator, so they are reused with an evaluator implementing `TailSearch.UpperPayoff`
(`TailSearch.Implements`).
-/

@[expose] public section

namespace FMS

namespace Game

variable {k : ℕ} {S A Sig : Type*}
variable [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- Rational form of the reward of `Game.tailChain`. -/
noncomputable def tailReward (j : Fin k) (value : Finset (Fin k → G.rewards) → ℚ)
    (x y : G.InducedState σ) : ℚ := by
  classical
  let M := G.inducedChain σ j
  exact if h : M.Edge x y ∧ ∃ C, M.IsBSCC C ∧ x ∈ C ∧ y ∈ C then
    value (G.componentLabels σ (Classical.choose h.2)) else 0

theorem tailChain_r_eq_tailReward (j : Fin k) (value : Finset (Fin k → G.rewards) → ℚ)
    (x y : G.InducedState σ) :
    (G.tailChain σ j fun l => (value l : ℝ)).r x y = (G.tailReward σ j value x y : ℝ) := by
  unfold tailChain tailReward
  dsimp only
  split_ifs <;> simp

/-- Parity component value: `1` iff the largest supported priority of player `j` is even. -/
noncomputable def parityValue (j : Fin k) (labels : Finset (Fin k → G.rewards)) : ℚ :=
  if Even (labels.sup fun r => ((r j : ℚ).floor).toNat) then 1 else 0

/-- Liminf component value: the least supported reward of player `j` (`0` if none). -/
noncomputable def liminfValue (j : Fin k) (labels : Finset (Fin k → G.rewards)) : ℚ :=
  if h : labels.Nonempty then labels.inf' h fun r => (r j : ℚ) else 0

/-- Limsup component value: the largest supported reward of player `j` (`0` if none). -/
noncomputable def limsupValue (j : Fin k) (labels : Finset (Fin k → G.rewards)) : ℚ :=
  if h : labels.Nonempty then labels.sup' h fun r => (r j : ℚ) else 0

theorem parityPayoff_eq_tailPayoff (j : Fin k) :
    G.parityPayoff σ j = G.tailPayoff σ j fun l => (G.parityValue j l : ℝ) := by
  unfold parityPayoff parityValue
  congr 1
  funext l
  split_ifs <;> simp

theorem liminfPayoff_eq_tailPayoff (j : Fin k) :
    G.liminfPayoff σ j = G.tailPayoff σ j fun l => (G.liminfValue j l : ℝ) := by
  unfold liminfPayoff liminfValue
  congr 1
  funext l
  split_ifs with h
  · rw [Finset.apply_inf'_eq_inf'_comp h (f := fun r : Fin k → G.rewards => (r j : ℚ))
      ((↑) : ℚ → ℝ) (fun x y => Rat.cast_min x y), Finset.inf'_eq_csInf_image]
    rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem limsupPayoff_eq_tailPayoff (j : Fin k) :
    G.limsupPayoff σ j = G.tailPayoff σ j fun l => (G.limsupValue j l : ℝ) := by
  unfold limsupPayoff limsupValue
  congr 1
  funext l
  split_ifs with h
  · rw [Finset.apply_sup'_eq_sup'_comp h (f := fun r : Fin k → G.rewards => (r j : ℚ))
      ((↑) : ℚ → ℝ) (fun x y => Rat.cast_max x y), Finset.sup'_eq_csSup_image]
    rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end Game

namespace TailSearch

open FOR.ExFOR

variable {k states actions signals rewards entries : ℕ}

/-- Lemma 7.14's rows with the exact auxiliary-chain rewards.

**Proof obligation (exact support).** The rewards are defined from the support of the exact
endpoint chain `game.inducedChain σ j`, while the rows are the rounded rows of
`InducedApprox.Builds`. The two talk about the same BSCCs only if the rounded rows have exactly
the exact support: `(out.row x).coeff y` is nonzero iff `game.inducedChain σ j` has an edge from
`x` to `y`. Zero outcome weights are recognised from their encodings, so this is a property of
the Lemma 7.14 construction that the soundness proof of the tail evaluator must establish. -/
def Builds (G : GameInput k states actions signals rewards entries)
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    {σ : FMProfile k (Fin actions) (Fin signals)}
    (enc : ∀ i, EncodedStrategy (σ i)) (j : Fin k)
    (value : Finset (Fin k → game.rewards) → ℚ) (τ : ℚ) (B V : ℕ) {U : ℕ}
    (out : ApproxInput U (game.InducedState σ)) : Prop :=
  ∃ rows : ApproxInput U (game.InducedState σ),
    InducedApprox.Builds (game := game) G enc j τ B V rows ∧ out.row = rows.row ∧
      ∀ x y, out.reward x y = game.tailReward σ j value x y

/-- The tail-chain evaluator relation: as `ApproxSearch.UpperPayoff`, with `TailSearch.Builds`. -/
def UpperPayoff (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ)
    (ε : ℚ) (bits : ℕ) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) (w : ℚ) : Prop :=
  let N := Fintype.card (game.InducedState σ)
  let B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem)
  let C := 2 * InducedApprox.maxReward G + 1
  let U := InducedApprox.outputPrecision N C (ε/12)
  let V := InducedApprox.intervalPrecision N B U C (ε/12)
  ∃ (enc : ∀ i, EncodedStrategy (σ i)) (chain : ApproxInput U (game.InducedState σ))
    (order : List (game.InducedState σ)) (complete : ∀ x, x ∈ order)
    (a : ApproxDyadic),
    (∀ i, (enc i).Fits bits) ∧
    Builds G enc j (value j) (ε/12) B V chain ∧
    chain.Approximates (game.initState σ) order complete (ε/6) a ∧
    w = a.value + ε/12

/-- Connection of an evaluator to the tail-chain construction on the profiles of the searches,
as `ApproxSearch.Implements`. -/
def Implements (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ)
    (b : Fin k → ℕ) (u u' : ℕ) (ε : ℚ)
    (eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)) : Prop :=
  ∀ σ j, (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
    UpperPayoff G game value ε (max u u') σ j (eval σ j)

end TailSearch

end FMS

end
