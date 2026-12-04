module

public import FMS.Defs.ExFOR

/-!
# The memoryless-optimality sentence of Corollary 8.7(1)

Paper, proof of Corollary 8.7(1):

> the discounted-game optimality equations and convergence of their normalised values as the
> discount rate tends to zero [HKMT2011] give a polynomial-size, fixed-block FOR formula
> defining `val(G)`. We encode input constants as in Appendix A and conjoin
> `∀π' ∈ 𝓑₂(1): 𝔼^{σ,π'}[𝒪₁] ≥ val(G) - ε` and `∀σ' ∈ 𝓑₁(1): 𝔼^{σ',π}[𝒪₁] ≤ val(G) + ε`,
> for existential memoryless strategies `σ, π`, using the payoff relation of §6.

`GameInput.memorylessOptimalSentence G ε` (two players) is the prenex sentence

```
∃ c x₀ x₁ v  ∀ η x₁' y w x₀' y' w'  ∃ λ₀  ∀ λ  ∃ v_λ p q.
  𝒞(c) ∧ Strat₁(x₀) ∧ Strat₂(x₁)
  ∧ (Strat₂(x₁') ∧ Φ₁(x₀,x₁'; y, w) → v - ε ≤ y)
  ∧ (Strat₁(x₀') ∧ Φ₁(x₀',x₁; y', w') → y' ≤ v + ε)
  ∧ (0 < η → 0 < λ₀ ∧ (0 < λ < λ₀ ∧ λ < 1 → Shapley_λ(v_λ, p, q) ∧ |v_λ(s₀) - v| < η))
```

with memory bound one for all strategy coordinates (`Strat` and `Φ` of §6 with `b = (1,1)`;
a one-mode strategy of the encoded game is a memoryless `FMStrategy`, reading the current signal),
`Φ₁` the payoff equations of Lemma 6.3 for player 1 (`0 : Fin 2`), and the value conjunct:

* `Shapley_λ(v_λ, p, q)`: for every state `x`, `p x` and `q x` are distributions on actions and
  `∑_{a₀} p x a₀ · M_x(a₀, a₁) ≥ v_λ(x)` for every pure `a₁`,
  `∑_{a₁} q x a₁ · M_x(a₀, a₁) ≤ v_λ(x)` for every pure `a₀`, where
  `M_x(a₀,a₁) = ∑_t prob_t · (λ · r_t + (1 - λ) · v_λ(target_t))` over the entries `t` of the
  row `(x, (a₀,a₁))`, `prob_t` the normalised probability coordinate of `𝒞` and `r_t` player 1's
  reward literal. This is `ObservedGame.IsDiscountFixedPoint` with discount weight `λ` (Shapley's
  equations for the normalised `λ`-discounted game); for `λ ∈ (0,1)` its solution `v_λ` is
  unique [S1953], so the existential `v_λ` is the discounted value. The guard caps `λ < 1`
  so the clause never speaks about weights outside the discounted range.
* the limit clause says `v = lim_{λ→0⁺} v_λ(s₀)`, which is the ordinary mean-payoff value of
  the game [MN1981] (the HKMT2011 characterisation cited by the paper).

The number block of `𝒞` is `![ε]`. The prefix has five blocks; the paper's "fixed-block" and
the PSPACE / exponential-time claims use Basu–Pollack–Roy for a fixed number of blocks.

**Reading choices.** Value equations range over the encoded states `Fin states`, and the
discounted matrices use the expected one-step reward of player 1, as in the paper. The
strategy checks use one-mode profiles of the encoded game, which are the memoryless strategies
of Section 2 (reading `(a_{i-1}, c_{i-1}, s_i)`); the paper's
argument that memoryless opponents suffice (Puterman) is a proof obligation.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

namespace GameInput

variable {states actions signals rewards entries : ℕ}
variable (G : GameInput 2 states actions signals rewards entries)

/-- Width of the innermost existential block: `v_λ`, `p`, `q`. -/
abbrev shapleyWidth (states actions : ℕ) : ℕ := states + (states * actions + states * actions)

/-- Shapley's equations at discount weight `λ` for the value coordinates `vlam` and the saddle
rows `p` (player 1) and `q` (player 2), with the input constants `c`. -/
def shapleyConstraints {n : ℕ} {extra : ℕ} (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) (lam : Fin n) (vlam : Fin states → Fin n)
    (p q : Fin states → Fin actions → Fin n) : QFMatrix n :=
  let entryTerms (coef : Fin n) (x : Fin states) (a : Fin 2 → Fin actions) :
      List (ℚ × List (Fin n)) :=
    (G.row x a).flatMap fun t =>
      let o := G.entry t
      let prob := c (G.probIndex numbers t)
      let r := c (G.rewardIndex numbers (o.reward 0))
      let next := vlam o.target
      [(1, [coef, prob, lam, r]), (1, [coef, prob, next]), (-1, [coef, prob, lam, next])]
  allOf (List.ofFn fun x : Fin states =>
    allOf [
      stochasticRow true (p x),
      stochasticRow true (q x),
      allOf (List.ofFn fun a₁ : Fin actions =>
        le (var (vlam x)) ⟨(List.finRange actions).flatMap fun a₀ => entryTerms (p x a₀) x ![a₀, a₁]⟩),
      allOf (List.ofFn fun a₀ : Fin actions =>
        le ⟨(List.finRange actions).flatMap fun a₁ => entryTerms (q x a₁) x ![a₀, a₁]⟩ (var (vlam x)))])

/-- The number block `![ε]` of the constants `𝒞`. -/
abbrev valueNumbers (ε : InputNumber) : Fin 1 → InputNumber := ![ε]

/-- Width of a one-mode strategy block. -/
abbrev oneStratWidth (actions signals : ℕ) : ℕ := stratWidth signals 1 actions

/-- Width of the witness block of Lemma 6.3 with memory bound one. -/
abbrev oneWitnessWidth (states signals : ℕ) : ℕ :=
  witnessWidth (stateCount (states := states) (signals := signals) fun _ : Fin 2 => 1)

/-- First existential block: constants, `x₀`, `x₁`, `v`. -/
def valueExWidth (ε : InputNumber) : ℕ :=
  G.constantWidth (valueNumbers ε) +
    (oneStratWidth actions signals + (oneStratWidth actions signals + 1))

/-- First universal block: `η`, then the two test slots `(x₁', y, w)` and `(x₀', y', w')`. -/
abbrev valueUnivWidth (states actions signals : ℕ) : ℕ :=
  1 + ((oneStratWidth actions signals + (1 + oneWitnessWidth states signals)) +
    (oneStratWidth actions signals + (1 + oneWitnessWidth states signals)))

/-- Player 1's strategy coordinate `j` (`x₀`) in the first block. -/
def valueStrat₀Coord (ε : InputNumber) (j : Fin (oneStratWidth actions signals)) :
    Fin (G.valueExWidth ε) :=
  Fin.natAdd _ (Fin.castAdd _ j)

/-- Player 2's strategy coordinate `j` (`x₁`) in the first block. -/
def valueStrat₁Coord (ε : InputNumber) (j : Fin (oneStratWidth actions signals)) :
    Fin (G.valueExWidth ε) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd 1 j))

/-- The value coordinate `v` in the first block. -/
def valueCoord (ε : InputNumber) : Fin (G.valueExWidth ε) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (0 : Fin 1)))

/-- The matrix of the memoryless-optimality sentence, over the five blocks
`E₁ + (U₁ + (1 + (1 + E₅)))` (module docstring). -/
def memorylessOptimalMatrix (ε : InputNumber) :
    QFMatrix (G.valueExWidth ε + (valueUnivWidth states actions signals +
      (1 + (1 + shapleyWidth states actions)))) :=
  let one : Fin 2 → ℕ := fun _ => 1
  let hone : ∀ i, 0 < one i := fun _ => Nat.one_pos
  let numbers := valueNumbers ε
  let S := oneStratWidth actions signals
  let W := oneWitnessWidth states signals
  let E₁ := G.valueExWidth ε
  let U₁ := valueUnivWidth states actions signals
  let E₅ := shapleyWidth states actions
  let n := E₁ + (U₁ + (1 + (1 + E₅)))
  let e₁ (j : Fin E₁) : Fin n := Fin.castAdd _ j
  let u₁ (j : Fin U₁) : Fin n := Fin.natAdd E₁ (Fin.castAdd _ j)
  let lam₀ : Fin n := Fin.natAdd E₁ (Fin.natAdd U₁ (Fin.castAdd _ (0 : Fin 1)))
  let lam : Fin n := Fin.natAdd E₁ (Fin.natAdd U₁ (Fin.natAdd 1 (Fin.castAdd _ (0 : Fin 1))))
  let e₅ (j : Fin E₅) : Fin n := Fin.natAdd E₁ (Fin.natAdd U₁ (Fin.natAdd 1 (Fin.natAdd 1 j)))
  let c j := e₁ (Fin.castAdd _ j)
  let x₀ j := e₁ (G.valueStrat₀Coord ε j)
  let x₁ j := e₁ (G.valueStrat₁Coord ε j)
  let v := e₁ (G.valueCoord ε)
  let η := u₁ (Fin.castAdd _ (0 : Fin 1))
  let slot₁ (j : Fin (S + (1 + W))) := u₁ (Fin.natAdd 1 (Fin.castAdd _ j))
  let slot₀ (j : Fin (S + (1 + W))) := u₁ (Fin.natAdd 1 (Fin.natAdd _ j))
  let x₁' j := slot₁ (Fin.castAdd _ j)
  let y := slot₁ (Fin.natAdd S (Fin.castAdd W (0 : Fin 1)))
  let w j := slot₁ (Fin.natAdd S (Fin.natAdd 1 j))
  let x₀' j := slot₀ (Fin.castAdd _ j)
  let y' := slot₀ (Fin.natAdd S (Fin.castAdd W (0 : Fin 1)))
  let w' j := slot₀ (Fin.natAdd S (Fin.natAdd 1 j))
  let vlam x := e₅ (Fin.castAdd _ x)
  let p x a := e₅ (Fin.natAdd states (Fin.castAdd _ (finProdFinEquiv (x, a))))
  let q x a := e₅ (Fin.natAdd states (Fin.natAdd _ (finProdFinEquiv (x, a))))
  let eps := c (G.extraIndex numbers 0)
  let profile (s₀ s₁ : Fin S → Fin n) :
      (i : Fin 2) → Fin (stratWidth signals (one i) actions) → Fin n :=
    Fin.cases s₀ (fun i => Fin.cases s₁ (fun j => Fin.elim0 j) i)
  allOf [
    (G.constantMatrix numbers).relabel c,
    (strat signals 1 actions).relabel x₀,
    (strat signals 1 actions).relabel x₁,
    .imp (.conj ((strat signals 1 actions).relabel x₁')
        (G.payoffConstraints numbers one hone 0 (profile x₀ x₁') y w c))
      (le (sum [var v, monomial (-1) [eps]]) (var y)),
    .imp (.conj ((strat signals 1 actions).relabel x₀')
        (G.payoffConstraints numbers one hone 0 (profile x₀' x₁) y' w' c))
      (le (var y') (sum [var v, var eps])),
    .imp (lt (constant 0) (var η))
      (.conj (lt (constant 0) (var lam₀))
        (.imp (allOf [lt (constant 0) (var lam), lt (var lam) (var lam₀), lt (var lam) (constant 1)])
          (allOf [
            G.shapleyConstraints numbers c lam vlam p q,
            lt (sum [var (vlam G.initial), monomial (-1) [v]]) (var η),
            lt (sum [var v, monomial (-1) [vlam G.initial]]) (var η)])))]

/-- The companion formula: the sentence without its first existential block. Its free
variables are the first block; `valueStrat₀Coord`, `valueStrat₁Coord` and `valueCoord` locate
the two memoryless strategies and the value. -/
def memorylessOptimalCompanion (ε : InputNumber) : Formula (0 + G.valueExWidth ε) :=
  .block .all (valueUnivWidth states actions signals)
    (.block .ex 1 (.block .all 1 (.block .ex (shapleyWidth states actions)
      (.matrix ((G.memorylessOptimalMatrix ε).relabel (Fin.cast (by omega)))))))

/-- The memoryless-optimality sentence of Corollary 8.7(1) (module docstring). Apply
`Sentence.clearDenominators` for integer coefficients. -/
def memorylessOptimalSentence (ε : InputNumber) : Sentence :=
  .block .ex (G.valueExWidth ε) (G.memorylessOptimalCompanion ε)

/-- A first-block coordinate as a variable of the companion formula. -/
def valueCompanionCoord (ε : InputNumber) (j : Fin (G.valueExWidth ε)) :
    Fin (0 + G.valueExWidth ε) :=
  Fin.cast (by omega) j

end GameInput

end FMS.FOR.ExFOR

end
