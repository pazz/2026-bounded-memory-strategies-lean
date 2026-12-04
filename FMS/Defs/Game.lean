module

public import FMS.Defs.Distr
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Fintype.Pi

/-!
# Partial-information games with signals

Paper, Section 2, paragraph "Partial-information Games":

> A `k`-player game is given by finite sets of states `S`, actions `A`, signals `𝕊`, rewards
> `C ⊆ ℚ`, a transition function `Δ : S × A^k → 𝒟(C^k × 𝕊^k × S)` that maps the current state
> and action vector to a probability distribution over triples describing rewards, next
> signals, and the next state, and an initial state `s₀ ∈ S` and initial signal vector
> `𝐬₀ ∈ 𝕊^k`.

## Design choices

* States, actions and signals are type parameters `S A Sig` with `Fintype` instances (the
  paper's finite sets). Players are `Fin k`; vectors `X^k` are functions `Fin k → X`, and the
  paper's `𝐚[j]` is `a j`. **Player indices are 0-based**: the paper's player `1` is
  `(0 : Fin k)`, player `2` is `1`.
* The finite reward set `C ⊆ ℚ` is a field `rewards : Finset ℚ`; reward vectors are
  `Fin k → rewards` (elements of the subtype, i.e. rationals in `C`). Rewards are rational as
  in the paper; they are cast to `ℝ` when building the induced chain.
* Transition probabilities are real (`FMS.Distr`), since §7 compares and perturbs them as
  reals. That the input is given in floating-point (ANR) notation is a property of inputs
  used in §7, not of the model.
-/

@[expose] public section

namespace FMS

/-- A `k`-player partial-information game with states `S`, actions `A` and signals `Sig`
(Section 2). -/
structure Game (k : ℕ) (S A Sig : Type*) [Fintype S] [Fintype A] [Fintype Sig] where
  /-- The finite set `C ⊆ ℚ` of rewards. -/
  rewards : Finset ℚ
  /-- The transition function `Δ : S × A^k → 𝒟(C^k × 𝕊^k × S)`: from the current state and
  action vector, a distribution over (reward vector, next signal vector, next state). -/
  trans : S → (Fin k → A) → Distr ((Fin k → rewards) × (Fin k → Sig) × S)
  /-- The initial state `s₀`. -/
  s₀ : S
  /-- The initial signal vector `𝐬₀`. -/
  sig₀ : Fin k → Sig

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  (G : Game k S A Sig)

/-- *Turn-based* (as opposed to concurrent): "for every state `s ∈ S` there is some player `j`
so that `Δ(s,𝐚) = Δ(s,𝐚')` whenever `𝐚[j] = 𝐚'[j]`." -/
def IsTurnBased : Prop :=
  ∀ s, ∃ j : Fin k, ∀ a a' : Fin k → A, a j = a' j → G.trans s a = G.trans s a'

/-- *Perfect information* (Section 2): at every stage `i > 0`,
every player receives the previous action and reward vectors and the current state.

The decoder maps every signal emitted by a positive-probability transition to this triple.
It is injective on the set of those signals, so these signals encode exactly the triple
up to renaming. Signals used only initially, or never emitted, are outside that set. -/
def IsPerfectInformation : Prop :=
  ∃ dec : Sig → (Fin k → A) × (Fin k → G.rewards) × S,
    Set.InjOn dec {x | ∃ s a c t s' j, 0 < G.trans s a (c, t, s') ∧ t j = x} ∧
    ∀ s a c t s', 0 < G.trans s a (c, t, s') → ∀ j, dec (t j) = (a, c, s')

/-- Two-player *zero-sum* mean-payoff game: player `2`'s rewards are the negation of player
`1`'s on every outcome with positive probability. (The paper says that in this case only
player 1's rewards are specified and `𝒪₂ = -𝒪₁`; here both are stored and constrained.) -/
def IsZeroSum (G : Game 2 S A Sig) : Prop :=
  ∀ s a c t s', 0 < G.trans s a (c, t, s') → ((c 1 : ℚ)) = -((c 0 : ℚ))

end Game

end FMS

end
