module

public import FMS.Defs.ApproxSearch
public import FMS.Defs.Applications.RewardInput

/-!
# Threshold searches for one player of a zero-sum game (Corollary 8.7(2))

Paper, proof of Corollary 8.7(2). After rescaling (`GameInput.memorylessInput`), the proof
obtains a binary value estimate `z` with `|z - val(G')| < δ` from Corollary 8.6 and runs the
candidate/oracle steps of Theorem 3.3 for the requested player only:

> The oracle evaluates Player 1's payoff with one-sided upper error below `δ`. Put
> `T₋ = z - E + 3δ` and `T₊ = z + E - 3δ`. We reject the maximising candidate if the estimate is
> below `T₋`, and the minimising candidate if it exceeds `T₊ + δ`.

`ApproxSearch.AchieveRejects` hard-codes the threshold `θ - 7ε/3` and the maximiser, so this file
gives the two one-sided tests with an explicit threshold on player 1's estimate
(`eval ![σ, π] 0`). The estimates come from an evaluator implementing `ApproxSearch.UpperPayoff`
at tolerance `3δ` (one-sided error `[w, w + δ)`).

* `MaxRejects eval b θ u' σ`: some `u'`-bit represented `π ∈ 𝓑₂(𝐛)` has estimate `< θ`;
  used with `θ = memorylessLower z ε`.
* `MinRejects eval b θ u' π`: some `u'`-bit represented `σ ∈ 𝓑₁(𝐛)` has estimate `> θ`;
  used with `θ = memorylessUpper z ε = T₊ + δ`.

The acceptance relations add the representation of the guess and, as in
`ApproxSearch.AchieveAccepts`, an admissible opponent.
-/

@[expose] public section

namespace FMS.ApproxSearch

variable {A Sig : Type} [Fintype A]
variable (eval : Evaluator 2 A Sig) (b : Fin 2 → ℕ) (θ : ℚ)

/-- Rejection of a maximising (player 1) candidate: some represented opponent pushes the
estimate below `θ`. -/
def MaxRejects (u' : ℕ) (σ : FMStrategy A Sig) : Prop :=
  ∃ π : FMStrategy A Sig, π.IsUBitRepresented u' (b 1) ∧ eval ![σ, π] 0 < θ

/-- Acceptance of a maximising candidate. -/
def MaxAccepts (u u' : ℕ) (σ : FMStrategy A Sig) : Prop :=
  σ.IsUBitRepresented u (b 0) ∧ (∃ π : FMStrategy A Sig, π ∈ boundedStrategies (b 1)) ∧
    ¬ MaxRejects eval b θ u' σ

/-- Rejection of a minimising (player 2) candidate: some represented opponent pushes player 1's
estimate above `θ`. -/
def MinRejects (u' : ℕ) (π : FMStrategy A Sig) : Prop :=
  ∃ σ : FMStrategy A Sig, σ.IsUBitRepresented u' (b 0) ∧ θ < eval ![σ, π] 0

/-- Acceptance of a minimising candidate. -/
def MinAccepts (u u' : ℕ) (π : FMStrategy A Sig) : Prop :=
  π.IsUBitRepresented u (b 1) ∧ (∃ σ : FMStrategy A Sig, σ ∈ boundedStrategies (b 0)) ∧
    ¬ MinRejects eval b θ u' π

end FMS.ApproxSearch

namespace FMS.FOR.ExFOR.GameInput

/-- Corollary 8.7(2): the scaled target tolerance `E = ε / (4 max 1 ε)`. -/
def memorylessTarget (ε : ℚ) : ℚ := ε / memorylessScale ε

/-- Corollary 8.7(2): `δ = E/16`. -/
def memorylessDelta (ε : ℚ) : ℚ := memorylessTarget ε / 16

/-- Corollary 8.7(2): the maximiser's rejection threshold `T₋ = z - E + 3δ`. -/
def memorylessLower (z ε : ℚ) : ℚ := z - memorylessTarget ε + 3 * memorylessDelta ε

/-- Corollary 8.7(2): the minimiser's rejection threshold `T₊ + δ = z + E - 2δ`. -/
def memorylessUpper (z ε : ℚ) : ℚ := z + memorylessTarget ε - 2 * memorylessDelta ε

end FMS.FOR.ExFOR.GameInput

end
