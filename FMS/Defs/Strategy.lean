module

public import FMS.Defs.Game

/-!
# Finite-memory strategies and the classes `𝓑ᵢ(𝐛)`

Paper, Section 2, paragraph "Plays and Strategies":

> A memory implementation consists of a set `M` of memory modes, an initial mode `m₀ ∈ M`, and
> functions `σ_act : M × 𝕊 → 𝒟(A)`, `σ_up : M × 𝕊 × A → 𝒟(M)`. At stage `t`, in mode `mₜ` with
> current signal `sₜ`, the implementation samples an action `aₜ` according to `σ_act(mₜ,sₜ)`
> and then samples the next mode `mₜ₊₁` according to `σ_up(mₜ,sₜ,aₜ)`. […]
> A strategy is called *finite-memory* if it is based on a finite memory set `M` and
> *memoryless* if it is based on a singleton set `M`. A strategy is *discrete* (also *pure*
> or *deterministic*) if all its choices are Dirac.

and Section 3 (after Definition 3.1):

> Write `𝓑ᵢ(𝐛)` for the set of player `i` strategies that are based on a set `M` of size
> `|M| ≤ 𝐛[i]` and let `𝓑(𝐛)` be all strategy profiles wherein each player `i` uses a strategy
> in `𝓑ᵢ(𝐛)`.

## Design choices

* **Strategies are identified with their finite memory implementations.** The paper defines a
  strategy as a function on personal histories `(𝕊 × A)^* × 𝕊 → 𝒟(A)` and calls it
  finite-memory if some finite implementation *realises* it (same play measure against every
  profile). We formalise only implementations, `FMStrategy A Sig`; their semantics is the
  induced Markov chain (`FMS.Defs.Induced`), not a play measure. Two
  implementations of the same history strategy are different terms here. Every notion in
  `FMS.Defs.Solution` is invariant under this identification as long as outcomes only depend
  on the realised strategy, which is part of the semantics bridge (see
  `FMS.Hypotheses`).
* **Memory type is bundled.** `FMStrategy` carries its memory type `Mem : Type` with `Fintype`
  and `DecidableEq` instances, so that `𝓑ᵢ(𝐛) = {τ | |τ.Mem| ≤ 𝐛[i]}` is literal, and a profile
  is a plain function `Fin k → FMStrategy A Sig` (players may use different memory types, and a
  unilateral deviation is `Function.update σ j τ`). The price: `FMStrategy A Sig : Type 1`.
  §6 works with memory `Fin (𝐛[i])`; that every strategy in `𝓑ᵢ(𝐛)` has an equivalent
  one on `Fin (𝐛[i])` (relabel and pad with unreachable modes) is a lemma for the task that
  needs it.
* Memory updates are **action-dependent**, `M × 𝕊 × A → 𝒟(M)`, as in the paper.
-/

@[expose] public section

namespace FMS

universe u v

/-- A finite-memory strategy (memory implementation) over actions `A` and signals `Sig`:
memory modes `Mem` (a finite type), an initial mode `m₀`, the action choice
`act : Mem → Sig → 𝒟(A)` (`σ_act`) and the action-dependent memory update
`up : Mem → Sig → A → 𝒟(Mem)` (`σ_up`). -/
structure FMStrategy (A : Type u) (Sig : Type v) [Fintype A] where
  /-- The set `M` of memory modes. -/
  Mem : Type
  [instFintype : Fintype Mem]
  [instDecEq : DecidableEq Mem]
  /-- The initial memory mode `m₀`. -/
  m₀ : Mem
  /-- `σ_act : M × 𝕊 → 𝒟(A)`. -/
  act : Mem → Sig → Distr A
  /-- `σ_up : M × 𝕊 × A → 𝒟(M)`. -/
  up : Mem → Sig → A → Distr Mem

attribute [instance] FMStrategy.instFintype FMStrategy.instDecEq

namespace FMStrategy

variable {A : Type u} {Sig : Type v} [Fintype A]

/-- *Memoryless*: based on a singleton memory set. -/
def IsMemoryless (τ : FMStrategy A Sig) : Prop := Fintype.card τ.Mem = 1

/-- *Discrete* (pure): all choices are Dirac. For an implementation we require both the action
choices and the memory updates to be Dirac. This is a sufficient condition for the realised
strategy to be discrete in the paper's sense ("all its choices are Dirac", i.e. the realised
strategy `(Sig × A)* × Sig → 𝒟(A)` is Dirac on every history). It is also necessary up to
re-implementation on the same memory set: if a strategy based on `M` is discrete, replace each
random update by any mode in its support; by induction the mode reached is in the support of
the original mode distribution after that history, and a mixture is Dirac only if every
component with positive weight is the same Dirac, so the realised strategy is unchanged. Hence
discrete strategies in `𝓑ᵢ(b)` are exactly those with an `IsDiscrete` implementation with at
most `b` modes. Finite memory alone does not imply discreteness: finite-memory strategies may
randomise. (The derandomisation lemma needs the
realised-strategy semantics.) -/
def IsDiscrete (τ : FMStrategy A Sig) : Prop :=
  (∀ m s, (τ.act m s).IsDirac) ∧ (∀ m s a, (τ.up m s a).IsDirac)

end FMStrategy

/-- A profile of finite-memory strategies for `k` players, `σ = (σ[j])_{j ≤ k}`. -/
abbrev FMProfile (k : ℕ) (A : Type u) (Sig : Type v) [Fintype A] := Fin k → FMStrategy A Sig

/-- `𝓑ᵢ(𝐛)` for a single bound `b = 𝐛[i]`: strategies based on a memory set of size `≤ b`.
(Strategies do not depend on the player index, so the class only depends on `𝐛[i]`.) -/
def boundedStrategies {A : Type u} {Sig : Type v} [Fintype A] (b : ℕ) :
    Set (FMStrategy A Sig) :=
  {τ | Fintype.card τ.Mem ≤ b}

/-- `𝓑(𝐛)`: profiles in which each player `i` uses a strategy in `𝓑ᵢ(𝐛)`. -/
def boundedProfiles {k : ℕ} {A : Type u} {Sig : Type v} [Fintype A] (b : Fin k → ℕ) :
    Set (FMProfile k A Sig) :=
  {σ | ∀ i, σ i ∈ boundedStrategies (b i)}

end FMS

end
