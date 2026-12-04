module

public import FMS.Defs.PlayMeasure
public import FMS.Defs.Solution

/-!
# Play measures and the induced-chain bridge

The statements below are unnumbered in the paper. They make precise the semantics of
strategies, memory implementations and play measures in Section 2 (paragraphs on strategies,
strategy profiles and objectives), the induced chain of Section 6, the induced-chain input of
Lemma 7.14, and Definition 3.1 and Theorem 3.2 in Section 3. They justify that the solution
notions on finite-memory implementations, used throughout the formalisation, agree with the
paper's notions on behavioural strategies and play measures. They use Lean's zero-based
player indices, so player 1 of the paper is index zero.

The play law uses behavioural strategies on personal histories. A mixed law uses
the same physical game together with the sampled private modes of each implemented
player. The faithful class `G.realisedBoundedProfiles b` uses realisation against
arbitrary behavioural opponents, with at most `b i` modes for player `i`. The
solution transfers compare admissible profiles, deviations and opponents within
this class. The paper uses positive bounds and `ε ≥ 0`. The semantic equivalences
also hold for zero bounds and arbitrary real `ε` because they compare the same
admissibility and payoff inequalities on both sides.
-/

@[expose] public section

namespace FMS.Statements

open MeasureTheory Filter

universe u v w

/-- Section 2, **mixed-profile realisation** (unnumbered). The implementation's samples
“use private randomisation, independent of the game's and other players' randomisation.” Replacing every implementation
in a mixed profile by its canonical behavioural strategy preserves its play law.
The measure on the left projects the sampled private modes away. -/
def mixed_playMeasure_eq_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (p : MixedProfile k A Sig),
    G.mixedPlayMeasure p = G.playMeasure p.toHistoryProfile

/-- Section 2, **canonical realisation** (unnumbered).
“The implementation realises a strategy if, against every profile of the other
players' strategies, it induces the same probability measure on plays as that
strategy.” In particular, each finite implementation realises its canonical
behavioural strategy against arbitrary behavioural opponents. -/
def realises_toHistoryStrategy_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (j : Fin k) (τ : FMStrategy A Sig),
    G.Realises j τ τ.toHistoryStrategy

/-- Sections 2 and 3, **saturation of the bounded behavioural class** (unnumbered). “A
strategy is \emph{based on} $M$ if it has such an implementation.” Thus the strategies based on
at most `b` modes are exactly those agreeing in play law with a canonical
representative of that size, against every behavioural opponent profile. -/
def realisedBounded_iff_playEquivalent_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (j : Fin k) (b : ℕ) (η : HistoryStrategy A Sig),
    η ∈ G.realisedBounded j b ↔
      ∃ τ ∈ boundedStrategies b, G.PlayEquivalentAt j η τ.toHistoryStrategy

/-- Section 2, **replacement in profiles** (unnumbered).
The requirement “against every profile of the other players' strategies” permits
successive replacements. Two behavioural profiles whose entries are play-equivalent
against arbitrary opponents induce the same play measure. -/
def playMeasure_eq_of_playEquivalentAt_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (ρ ρ' : HistoryProfile k A Sig),
    (∀ j, G.PlayEquivalentAt j (ρ j) (ρ' j)) → G.playMeasure ρ = G.playMeasure ρ'

/-- **Expected play payoff equals induced-chain payoff** (unnumbered; the semantic bridge
used in the proof of Lemma 7.14). “Replacing the random rewards on each edge by their
conditional means does not change the expected mean payoff.” The left side integrates the
mean-payoff objective of Section 2 ("Objectives") for the profile's behavioural
representative. The right side uses the induced chain of Section 6. -/
def play_payoff_eq_payoff_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k),
    G.playPayoff σ.toHistoryProfile j = G.payoff σ j

/-- Section 2, "Objectives", **convergence of play averages** (unnumbered).
“Under finite-memory strategy profiles the averages converge almost surely.”
For each player, that limit is their reward liminf on the same play. -/
def play_ae_tendsto_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k),
    ∀ᵐ ω ∂(G.playMeasure σ.toHistoryProfile),
      Tendsto (G.playAverageReward j ω) atTop (nhds (G.LMP j ω))

/-- Section 2, **payoff depends on the play law** (unnumbered). The paper takes the
“derived expected value” under the play law.
Two finite implementation profiles with equal behavioural play laws therefore have
the same induced-chain payoff for each player. -/
def payoff_eq_of_playMeasure_eq_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ σ' : FMProfile k A Sig),
    G.playMeasure σ.toHistoryProfile = G.playMeasure σ'.toHistoryProfile →
      ∀ j, G.payoff σ j = G.payoff σ' j

/-- Section 2, "Objectives", **zero-sum objective on finite-memory plays** (unnumbered).
The paper defines `𝒪₂ = −𝒪₁` on every play. It says that for finite-memory profiles “the averages converge almost surely,”
so the mean payoff of negated rewards agrees with this objective. In Lean,
`G.IsZeroSum` imposes the stage reward identity on transitions of positive
probability. Under the play law of a finite-memory profile, the zero-sum objective
then equals the mean-payoff objective for the stored rewards almost surely. -/
def play_zero_sum_objectives_ae_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game 2 S A Sig), G.IsZeroSum →
    ∀ σ : FMProfile 2 A Sig,
      ∀ᵐ ω ∂(G.playMeasure σ.toHistoryProfile),
        ∀ j, G.zeroSumObjectives j ω = G.LMP j ω

/-- Section 2, "Objectives", **zero-sum objective expectation** (unnumbered). With
finite-memory profiles, the paper identifies player 2's objective expectation with “the
expected mean payoff for the rewards $-\colour_i[1]$.” The expected play
objectives for both players agree with their induced-chain payoffs. -/
def play_zero_sum_expectedObjective_eq_payoff_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game 2 S A Sig), G.IsZeroSum →
    ∀ (σ : FMProfile 2 A Sig) (j : Fin 2),
      G.playExpectedObjective (G.zeroSumObjectives j) σ.toHistoryProfile = G.payoff σ j

/-- **Bounded Nash transfer at a profile** (Definition 3.1 and the bounded class
$\BSB{\vec{b}}$ of Section 3). “any unilateral deviation by a player $j$ that yields
another profile in $\adstrat$ can at most increase their expected payoff by $\eps$.”
For a bounded implementation profile, transfer this condition to its canonical
behavioural profile with respect to the faithful class `𝓑(𝐛)`. -/
def isEpsNashBounded_iff_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (b : Fin k → ℕ) (ε : ℝ) (σ : FMProfile k A Sig),
    σ ∈ boundedProfiles b →
      (G.IsEpsNashBounded b ε σ ↔
        G.IsEpsNashPlay G.LMP (G.realisedBoundedProfiles b) ε σ.toHistoryProfile)

/-- **Existence of a bounded Nash equilibrium** (Theorem 3.2, item 1). The decision
problem asks “whether an $\eps$-Nash equilibrium exists with respect to $\BSB{\vec{b}}$.” Its yes-instances coincide under the
two solution notions, with faithful admissibility on the play side. -/
def exists_isEpsNashBounded_iff_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (b : Fin k → ℕ) (ε : ℝ),
    (∃ σ, G.IsEpsNashBounded b ε σ) ↔
      ∃ ρ, G.IsEpsNashPlay G.LMP (G.realisedBoundedProfiles b) ε ρ

/-- **Bounded zero-sum Nash transfer at a profile** (Definition 3.1, with the zero-sum
objectives of Section 2, "Objectives"). Apply bounded Nash transfer with the
paper's zero-sum objectives `𝒪₂ = −𝒪₁`. The admissible class on the play side is
the faithful `𝓑(𝐛)`. -/
def isEpsNashBounded_iff_zeroSumPlay_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game 2 S A Sig), G.IsZeroSum →
    ∀ (b : Fin 2 → ℕ) (ε : ℝ) (σ : FMProfile 2 A Sig),
      σ ∈ boundedProfiles b →
        (G.IsEpsNashBounded b ε σ ↔
          G.IsEpsNashPlay G.zeroSumObjectives (G.realisedBoundedProfiles b) ε σ.toHistoryProfile)

/-- **Existence of a bounded zero-sum Nash equilibrium** (Theorem 3.2, item 1, with the
zero-sum objectives of Section 2, "Objectives"). Existence of a bounded implementation
equilibrium is equivalent to existence of an equilibrium for the zero-sum play
objectives with faithful bounded admissibility. -/
def exists_isEpsNashBounded_iff_zeroSumPlay_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game 2 S A Sig), G.IsZeroSum →
    ∀ (b : Fin 2 → ℕ) (ε : ℝ),
      (∃ σ, G.IsEpsNashBounded b ε σ) ↔
        ∃ ρ, G.IsEpsNashPlay G.zeroSumObjectives (G.realisedBoundedProfiles b) ε ρ

/-- **Bounded threshold transfer at a strategy** (Definition 3.1 and the bounded class
$\BSB{\vec{b}}$ of Section 3). The paper requires
some admissible opponent and `inf E[𝒪₁] ≥ θ - ε` over admissible opponents.
Transfer both clauses for a bounded implementation of player 1. This comparison
uses player 1's objective, so it also holds beyond the zero-sum case. -/
def epsAchievesWrt_bounded_iff_play_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game 2 S A Sig) (b : Fin 2 → ℕ) (ε θ : ℝ) (τ : FMStrategy A Sig),
    τ ∈ boundedStrategies (b 0) →
      (G.EpsAchievesWrt (boundedProfiles b) ε θ τ ↔
        G.EpsAchievesPlay (G.LMP 0) (G.realisedBoundedProfiles b) ε θ τ.toHistoryStrategy)

/-- **Existence of a bounded threshold witness** (Theorem 3.2, item 2). Existence of an `ε`-achieving bounded implementation
is equivalent to existence of an `ε`-achieving strategy against the paper's
bounded class. Both sides include the admissible-opponent clause of Definition 3.1.
The comparison of player 1's objective also holds beyond zero-sum games. -/
def exists_epsAchievesWrt_bounded_iff_play_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game 2 S A Sig) (b : Fin 2 → ℕ) (ε θ : ℝ),
    (∃ τ, G.EpsAchievesWrt (boundedProfiles b) ε θ τ) ↔
      ∃ η, G.EpsAchievesPlay (G.LMP 0) (G.realisedBoundedProfiles b) ε θ η

end FMS.Statements

end
