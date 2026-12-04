module

public import FMS.Defs.Reachability

/-!
# Values and solutions for bounded-horizon reachability

**Statements of paper results must carry `G.IsAbsorbedWithin n`.** The definitions
take an explicit horizon `n` and evaluate reaching the target within `n` rounds.
An absorption proof identifies this with the paper's eventual reachability objective.

The one-player supremum and the two-player sup-inf and inf-sup follow
Sections 2 and 4.2. Each player has a separate
class of behavioural strategies. Use `Set.univ` for unrestricted play and
`HistoryStrategy.memoryless` for the one-mode class, including the two mixed choices
of classes in Lemma 4.2. Value definitions use real suprema and infima of payoff
sets. The classes should be nonempty when using them as game values. For unrestricted
play the objective depends on a finite table of behavioural distributions, which can
still range over real probabilities. Equality of the two unrestricted values is the
minimax step used in §4.2.

The multiplayer payoff may be a reachability indicator or its negative, so that the
two-player zero-sum case can use opposite objectives on the very same target.
As in `Defs/Solution.lean`, admissibility is a set of profiles, ε-achieving keeps a
nonempty set of admissible opponents and states a guarantee against every such opponent,
and ε ≥ 0 belongs to statements that use these definitions.
-/

@[expose] public section

namespace FMS

/-- The reachability indicator, or its negative for the minimising player in a zero-sum game. -/
inductive ReachabilityObjective (S : Type*)
  | reach (target : Finset S)
  | negReach (target : Finset S)

namespace ReachabilityGame

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]

/-- Expected value of a reachability objective. -/
noncomputable def payoff (G : ReachabilityGame k S A Sig) (obj : ReachabilityObjective S)
    (n : ℕ) (σ : HistoryProfile k A Sig) : ℝ :=
  match obj with
  | .reach T => G.reachProb T n σ
  | .negReach T => -G.reachProb T n σ

variable (T : Finset S) (n : ℕ)

theorem reachProb_image_subset_Icc (G : ReachabilityGame k S A Sig) {ι : Type*}
    (profiles : ι → HistoryProfile k A Sig) (C : Set ι) :
    ((fun i => G.reachProb T n (profiles i)) '' C) ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨i, _, rfl⟩
  exact G.reachProb_mem_Icc T (profiles i) n

theorem reachProb_image_bddAbove (G : ReachabilityGame k S A Sig) {ι : Type*}
    (profiles : ι → HistoryProfile k A Sig) (C : Set ι) :
    BddAbove ((fun i => G.reachProb T n (profiles i)) '' C) :=
  ⟨1, fun _ hx => (G.reachProb_image_subset_Icc T n profiles C hx).2⟩

theorem reachProb_image_bddBelow (G : ReachabilityGame k S A Sig) {ι : Type*}
    (profiles : ι → HistoryProfile k A Sig) (C : Set ι) :
    BddBelow ((fun i => G.reachProb T n (profiles i)) '' C) :=
  ⟨0, fun _ hx => (G.reachProb_image_subset_Icc T n profiles C hx).1⟩

/-- One-player value with respect to the given strategy class.
Statements using this as a game value must assume `C.Nonempty`. For
`HistoryStrategy.memoryless`, use `[Nonempty A]` and `HistoryStrategy.memoryless_nonempty`.
An empty class yields the real supremum of the empty set, which is 0. -/
noncomputable def value (G : ReachabilityGame 1 S A Sig) (C : Set (HistoryStrategy A Sig)) : ℝ :=
  sSup ((fun σ => G.reachProb T n ![σ]) '' C)

/-- One-player ε-optimality with respect to the given strategy class. -/
def IsEpsOptimalWrt (G : ReachabilityGame 1 S A Sig) (C : Set (HistoryStrategy A Sig))
    (ε : ℝ) (σ : HistoryStrategy A Sig) : Prop :=
  σ ∈ C ∧ G.value T n C - G.reachProb T n ![σ] ≤ ε

/-- Best guarantee for the maximiser (player 0) against the minimiser (player 1).
Statements using this as a game value must assume `C₁.Nonempty` and `C₂.Nonempty`.
For `HistoryStrategy.memoryless`, use `[Nonempty A]` and
`HistoryStrategy.memoryless_nonempty`. An empty class yields 0 by the real
supremum and infimum conventions. -/
noncomputable def lowerValue (G : ReachabilityGame 2 S A Sig)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) : ℝ :=
  sSup ((fun σ => sInf ((fun π => G.reachProb T n ![σ, π]) '' C₂)) '' C₁)

/-- Best upper bound the minimiser (player 1) can enforce against the maximiser (player 0).
Statements using this as a game value must assume `C₁.Nonempty` and `C₂.Nonempty`.
For `HistoryStrategy.memoryless`, use `[Nonempty A]` and
`HistoryStrategy.memoryless_nonempty`. An empty class yields 0 by the real
supremum and infimum conventions. -/
noncomputable def upperValue (G : ReachabilityGame 2 S A Sig)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) : ℝ :=
  sInf ((fun π => sSup ((fun σ => G.reachProb T n ![σ, π]) '' C₁)) '' C₂)

/-- ε-Nash equilibrium with respect to a set of admissible profiles (Definition 3.1). -/
def IsEpsNashWrt (G : ReachabilityGame k S A Sig) (obj : Fin k → ReachabilityObjective S)
    (n : ℕ) (Adm : Set (HistoryProfile k A Sig)) (ε : ℝ) (σ : HistoryProfile k A Sig) : Prop :=
  σ ∈ Adm ∧ ∀ σ' ∈ Adm, ∀ j, (∀ i, i ≠ j → σ' i = σ i) →
    G.payoff (obj j) n σ' ≤ G.payoff (obj j) n σ + ε

/-- Player 0 ε-achieves θ with respect to a set of admissible profiles (Definition 3.1). -/
def EpsAchievesWrt (G : ReachabilityGame 2 S A Sig) (T : Finset S) (n : ℕ)
    (Adm : Set (HistoryProfile 2 A Sig)) (ε θ : ℝ) (σ : HistoryStrategy A Sig) : Prop :=
  (∃ π, ![σ, π] ∈ Adm) ∧ ∀ π, ![σ, π] ∈ Adm → θ - ε ≤ G.reachProb T n ![σ, π]

end ReachabilityGame

end FMS

end
