module

public import FMS.Defs.Induced

/-!
# ε-Nash equilibria and ε-achieving strategies with respect to an admissible set

Paper, Definition 3.1:

> Consider some `k`-player game with objectives `(𝒪ⱼ)_{j≤k}` and a set `𝒜` of admissible
> strategy profiles. Let `ε ≥ 0`. An `ε`-Nash equilibrium *with respect to* `𝒜` is a strategy
> profile `(σ[j])_{j≤k} ∈ 𝒜` so that any unilateral deviation by a player `j` that yields
> another profile in `𝒜` can at most increase their expected payoff by `ε`. That is, for any
> profile `σ' ∈ 𝒜` where `σ'[i] = σ[i]` for all `i ≠ j`, it holds that
> `𝔼^{σ'}[𝒪ⱼ] ≤ 𝔼^σ[𝒪ⱼ] + ε`.
>
> In the two-player zero-sum case, a player 1 strategy `σ` *`ε`-achieves* `θ ∈ ℝ` with respect
> to `𝒜` if `(σ,π) ∈ 𝒜` for some `π` and `inf_{π | (σ,π) ∈ 𝒜} 𝔼^{σ,π}[𝒪₁] ≥ θ - ε`.

## Design choices and deviations

* **Objectives** are the mean-payoff objectives, and `𝔼^σ[𝒪ⱼ]` is `G.payoff σ j`, the induced
  chain semantics (see `FMS.Defs.Induced`). Reachability objectives (§4) get their own
  semantics.
* **Admissible sets** are sets of *finite-memory* profiles, `Set (FMProfile k A Sig)`, because the
  outcome is only defined for those. Every admissible set the paper uses (`𝓑(𝐛)`, and the
  memoryless / stationary classes of §8) consists of finite-memory profiles. **Not expressible
  yet:** admissible sets containing non-finite-memory strategies, such as "all
  strategies" in the optimality criteria of §2 or in the external results used in §8 (Solan,
  Solan–Vieille). Statements that need them require a scoping decision first.
* **Comparison of implementations.** `σ' i = σ i` compares memory implementations,
  not realised strategies. For the deviating player this only adds profiles with the same
  payoff (by the semantics bridge of `FMS.Hypotheses`); for the other players it is stricter than the paper, so statements
  should construct deviations as `Function.update σ j τ`.
* **Mean payoff only.** Both notions use `FMS.Game.payoff`, the mean-payoff
  outcome. Reachability objectives (§4) need their own outcome and their own (or
  objective-parametrised) versions of these definitions.
* **Zero-sum.** Use player `0`'s payoff; `payoff σ 1 = -payoff σ 0` in zero-sum
  games is a consequence of almost-sure convergence of the averages, not a definitional fact.
* `ε ≥ 0` is not built into the definitions (it is a hypothesis of the statements that use them).
* **ε-achieving** is stated with a `∀` instead of the real infimum:
  `∀ π, (σ,π) ∈ 𝒜 → θ - ε ≤ 𝔼^{σ,π}[𝒪₁]`. For a nonempty set of payoffs these are equivalent
  (`inf X ≥ c ⟺ ∀ x ∈ X, x ≥ c`), and the `∀` form avoids Mathlib's junk value of `sInf` on
  sets of reals that are not bounded below. The nonemptiness clause is kept as in the paper.
  Player 1 of the paper is `(0 : Fin 2)` and the profile `(σ,π)` is `![σ, π]`.
* `ε`-achieving is defined for every two-player game; the paper uses it for zero-sum games
  (`FMS.Game.IsZeroSum`), which is a hypothesis of the statements that use it.
-/

@[expose] public section

namespace FMS

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- `σ` is an `ε`-Nash equilibrium of `G` with respect to the admissible set `Adm`
(Definition 3.1): `σ ∈ Adm`, and every `σ' ∈ Adm` that agrees with `σ` except for
player `j` gives player `j` at most `ε` more. -/
def IsEpsNashWrt (G : Game k S A Sig) (Adm : Set (FMProfile k A Sig)) (ε : ℝ)
    (σ : FMProfile k A Sig) : Prop :=
  σ ∈ Adm ∧ ∀ σ' ∈ Adm, ∀ j : Fin k, (∀ i, i ≠ j → σ' i = σ i) →
    G.payoff σ' j ≤ G.payoff σ j + ε

/-- In a two-player game, the player 1 strategy `σ` `ε`-achieves `θ` with respect to `Adm`
(Definition 3.1): `(σ,π) ∈ Adm` for some `π`, and
`inf_{π | (σ,π) ∈ Adm} 𝔼^{σ,π}[𝒪₁] ≥ θ - ε` (stated for every such `π`, see the module
docstring). Player 1 is `0 : Fin 2`. -/
def EpsAchievesWrt (G : Game 2 S A Sig) (Adm : Set (FMProfile 2 A Sig)) (ε θ : ℝ)
    (σ : FMStrategy A Sig) : Prop :=
  (∃ π, ![σ, π] ∈ Adm) ∧ ∀ π, ![σ, π] ∈ Adm → θ - ε ≤ G.payoff ![σ, π] 0

/-- An `ε`-Nash equilibrium with respect to `𝓑(𝐛)` (the problem of Theorem 3.2, `k ≥ 2`). -/
def IsEpsNashBounded (G : Game k S A Sig) (b : Fin k → ℕ) (ε : ℝ) (σ : FMProfile k A Sig) :
    Prop :=
  G.IsEpsNashWrt (boundedProfiles b) ε σ

end Game

end FMS

end
