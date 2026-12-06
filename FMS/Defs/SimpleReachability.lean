module

public import FMS.Defs.Reachability
public import FMS.Defs.Game

/-!
# Simple reachability arenas

The strengthened lower bounds in the paper use turn-based arenas with a
single uniform initial choice of power-of-two size. The signals emitted by
that choice are determined by its successor state, and all subsequent
transitions are Dirac.

The reward-free ReachabilityGame definition captures the signal and state
conditions. The corresponding Game predicate also constrains the rewards.
Neither predicate asserts a zero-sum objective, which is supplied separately
when a two-player reachability game is evaluated.

Theorems 3.4 and 3.5 and Corollary 3.6 use these arena predicates.
-/

@[expose] public section

namespace FMS.ReachabilityGame

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]

/-- In every state at most one player's action affects the transition. -/
def IsTurnBased (G : ReachabilityGame k S A Sig) : Prop :=
  ∀ s, ∃ j : Fin k, ∀ a a', a j = a' j → G.trans s a = G.trans s a'

/-- A positive-probability edge of the arena's support graph. -/
def SimpleSupportEdge (G : ReachabilityGame k S A Sig) (s s' : S) : Prop :=
  ∃ a o, 0 < G.trans s a o ∧ o.2 = s'

/-- The signal/state part of the strengthened simple-game conditions. -/
def IsSimpleArena [DecidableEq S] [DecidableEq Sig]
    (G : ReachabilityGame k S A Sig) : Prop :=
  (k = 1 ∨ k = 2) ∧ G.IsTurnBased ∧
  (∀ s, Relation.TransGen (SimpleSupportEdge G) s s → G.IsAbsorbing s) ∧
  (∃ (U : Finset S) (i : ℕ) (signal : S → Fin k → Sig),
    U.card = 2 ^ i ∧
    ∀ a o, G.trans G.s₀ a o =
      if o.2 ∈ U ∧ o.1 = signal o.2 then 1 / (U.card : ℝ) else 0) ∧
  (∀ s, s ≠ G.s₀ → ∀ a, (G.trans s a).IsDirac)

end FMS.ReachabilityGame

namespace FMS.Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]

/-- A positive-probability edge of the game's support graph. -/
def SimpleSupportEdge (G : Game k S A Sig) (s s' : S) : Prop :=
  ∃ a o, 0 < G.trans s a o ∧ o.2.2 = s'

/-- The state is absorbing if every supported outcome returns to it. -/
def SimpleAbsorbing (G : Game k S A Sig) (s : S) : Prop :=
  ∀ a o, 0 < G.trans s a o → o.2.2 = s

/-- The transition conditions for a simple game, including initial rewards. -/
def IsSimpleArena [DecidableEq S] [DecidableEq Sig]
    (G : Game k S A Sig) : Prop :=
  (k = 1 ∨ k = 2) ∧ G.IsTurnBased ∧
  (∀ s, Relation.TransGen (SimpleSupportEdge G) s s → SimpleAbsorbing G s) ∧
  (∃ (U : Finset S) (i : ℕ) (reward : S → Fin k → G.rewards)
      (signal : S → Fin k → Sig),
    U.card = 2 ^ i ∧
    ∀ a o, G.trans G.s₀ a o =
      if o.2.2 ∈ U ∧ o.1 = reward o.2.2 ∧ o.2.1 = signal o.2.2 then
        1 / (U.card : ℝ) else 0) ∧
  (∀ s, s ≠ G.s₀ → ∀ a, (G.trans s a).IsDirac)

end FMS.Game

end
