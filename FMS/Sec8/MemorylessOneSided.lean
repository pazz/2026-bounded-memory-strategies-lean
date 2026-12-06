module

public import FMS.Sec8.MemorylessSwap
public import FMS.Sec7.BestResponse
public import FMS.Defs.Applications.OneSidedSearch

/-!
# The one-sided threshold searches of Corollary 8.7(2)

the proof of Corollary 8.7(2). For a represented two-player zero-sum game, memory bound
one, an evaluator with one-sided upper error below `δ` on pairs of a `u`-bit candidate and a
`u'`-bit opponent (`hev`), and a binary threshold `θ`:

* `max_sound`: an accepted maximising candidate keeps player 1's payoff at least `θ - 2δ`
  against every memory-one opponent (Lemma 7.6, part 2, threshold `θ - 2δ`, error `δ`);
* `max_complete`: a memory-one strategy guaranteeing `θ + δ` gives an accepted candidate
  (Lemma 7.5, threshold `θ + 2δ`, error `δ`);
* `min_sound`: an accepted minimising candidate keeps player 1's payoff at most `θ + δ`
  (Lemma 7.6, part 1, threshold `θ + δ`);
* `min_complete`: a memory-one strategy of player 2 keeping the payoff at most `θ - 2δ` gives an
  accepted candidate (`small_candidates_min`, threshold `θ - 3δ`).

The precision premises are those of Lemmas 7.5 and 7.6 for the stated binary thresholds.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS FMS.FOR.ExFOR

variable {states actions signals rewards entries : ℕ}

theorem update_pair_one (a b c : FMStrategy (Fin actions) (Fin signals)) :
    Function.update ![a, b] 1 c = ![a, c] := by
  funext i; fin_cases i <;> rfl

theorem update_pair_zero (a b c : FMStrategy (Fin actions) (Fin signals)) :
    Function.update ![a, b] 0 c = ![c, b] := by
  funext i; fin_cases i <;> rfl

theorem pair_bounded {a b : FMStrategy (Fin actions) (Fin signals)}
    (ha : a ∈ boundedStrategies 1) (hb : b ∈ boundedStrategies 1) :
    ![a, b] ∈ boundedProfiles (fun _ : Fin 2 => 1) := by
  intro i; fin_cases i
  · exact ha
  · exact hb

/-- An accepted maximising candidate guarantees `θ - 2δ` against memory-one opponents. -/
theorem max_sound {c6 e6 : ℕ} (h6 : ∀ (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (u : ℕ) (i j : Fin 2) (σ : FMProfile 2 (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → (∃ q, θ = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile 2 (Fin actions) (Fin signals)) (l : Fin 2),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.payoff ρ l + θ.value) →
      0 < ε → ε < 1 →
        ∀ u' : ℕ, c6 * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e6 ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < game.payoff (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ t - ε < game.payoff (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), game.payoff (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ game.payoff (Function.update σ i τ) j < t + ε))
    {G : GameInput 2 states actions signals rewards entries}
    {game : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q)
    {eval : ApproxSearch.Evaluator 2 (Fin actions) (Fin signals)} {u u' : ℕ} {δ θ : ℚ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hu' : c6 * (G.inputSize (fun _ => 1) ![InputNumber.binary (θ - 2 * δ)] + u +
      ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ + 1) ^ e6 ≤ u')
    (hev : ∀ σ π : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u 1 →
      π.IsUBitRepresented u' 1 → (eval ![σ, π] 0 : ℝ) < game.payoff ![σ, π] 0 + δ)
    {σ : FMStrategy (Fin actions) (Fin signals)}
    (hacc : ApproxSearch.MaxAccepts eval (fun _ => 1) θ u u' σ) :
    ∀ π ∈ boundedStrategies 1, ((θ - 2 * δ : ℚ) : ℝ) ≤ game.payoff ![σ, π] 0 := by
  obtain ⟨hσ, -, hnot⟩ := hacc
  intro π hπ
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτ, hτpay⟩ := (h6 G game (fun _ => 1) u 1 0 ![σ, π]
    (InputNumber.binary (θ - 2 * δ)) ((θ - 2 * δ : ℚ) : ℝ) δ hv hRep hrew ⟨_, rfl⟩
    (fun l hl => by
      fin_cases l
      · simpa using hσ
      · exact absurd rfl hl)
    (Or.inl rfl) (by exact_mod_cast hδ) (by exact_mod_cast hδ1) u' hu').2
    ⟨π, hπ, by rw [update_pair_one]; exact hlt⟩
  rw [update_pair_one] at hτpay
  apply hnot
  refine ⟨τ, hτ, ?_⟩
  have := hev σ τ hσ hτ
  have : (eval ![σ, τ] 0 : ℝ) < θ := by push_cast at hτpay; linarith
  exact_mod_cast this

/-- A memory-one strategy guaranteeing `θ + δ` gives an accepted maximising candidate. -/
theorem max_complete {c5 e5 : ℕ} (h5 : ∀ (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      G.Valid → G.Represents game → game.IsZeroSum →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, θ = InputNumber.binary q) → (∃ q, ε = InputNumber.binary q) →
      0 < ε.value →
        ∀ u : ℕ, c5 * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e5 ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
              game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u (b 0) ∧
                game.EpsAchievesWrt (boundedProfiles b) (2 * (ε.value : ℝ)) (θ.value : ℝ) τ)
    {G : GameInput 2 states actions signals rewards entries}
    {game : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hzs : game.IsZeroSum)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q)
    {eval : ApproxSearch.Evaluator 2 (Fin actions) (Fin signals)} {u u' : ℕ} {δ θ : ℚ}
    (hδ : 0 < δ)
    (hu : c5 * (G.inputSize (fun _ => 1) (decisionNumbers (InputNumber.binary (θ + 2 * δ))
      (InputNumber.binary δ)) + 1) ^ e5 ≤ u)
    (hev : ∀ σ π : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u 1 →
      π.IsUBitRepresented u' 1 → game.payoff ![σ, π] 0 ≤ (eval ![σ, π] 0 : ℝ))
    {σ₀ : FMStrategy (Fin actions) (Fin signals)} (hσ₀ : σ₀ ∈ boundedStrategies 1)
    (hge : ∀ π ∈ boundedStrategies 1, ((θ + δ : ℚ) : ℝ) ≤ game.payoff ![σ₀, π] 0) :
    ∃ σ, ApproxSearch.MaxAccepts eval (fun _ => 1) θ u u' σ := by
  obtain ⟨σ, hσ, hach⟩ := h5 G game (fun _ => 1) (InputNumber.binary (θ + 2 * δ))
    (InputNumber.binary δ) hv hRep hzs hrew ⟨_, rfl⟩ ⟨_, rfl⟩ hδ u hu
    ⟨σ₀, ⟨σ₀, pair_bounded hσ₀ hσ₀⟩, fun π hπ => by
      have := hge π (hπ 1)
      simp only [InputNumber.value]
      push_cast at this ⊢
      linarith⟩
  refine ⟨σ, hσ, ⟨σ, hσ.1⟩, ?_⟩
  rintro ⟨π, hπ, hlt⟩
  have h1 := hach.2 π (pair_bounded hσ.1 hπ.1)
  have h2 := hev σ π hσ hπ
  have h3 : (eval ![σ, π] 0 : ℝ) < θ := by exact_mod_cast hlt
  simp only [InputNumber.value] at h1
  push_cast at h1
  linarith

/-- An accepted minimising candidate keeps player 1's payoff at most `θ + δ` against
memory-one opponents. -/
theorem min_sound {c6 e6 : ℕ} (h6 : ∀ (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (u : ℕ) (i j : Fin 2) (σ : FMProfile 2 (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → (∃ q, θ = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile 2 (Fin actions) (Fin signals)) (l : Fin 2),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.payoff ρ l + θ.value) →
      0 < ε → ε < 1 →
        ∀ u' : ℕ, c6 * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e6 ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < game.payoff (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ t - ε < game.payoff (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), game.payoff (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ game.payoff (Function.update σ i τ) j < t + ε))
    {G : GameInput 2 states actions signals rewards entries}
    {game : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q)
    {eval : ApproxSearch.Evaluator 2 (Fin actions) (Fin signals)} {u u' : ℕ} {δ θ : ℚ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hu' : c6 * (G.inputSize (fun _ => 1) ![InputNumber.binary (θ + δ)] + u +
      ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ + 1) ^ e6 ≤ u')
    (hev : ∀ σ π : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u' 1 →
      π.IsUBitRepresented u 1 → game.payoff ![σ, π] 0 ≤ (eval ![σ, π] 0 : ℝ))
    {π : FMStrategy (Fin actions) (Fin signals)}
    (hacc : ApproxSearch.MinAccepts eval (fun _ => 1) θ u u' π) :
    ∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π] 0 ≤ ((θ + δ : ℚ) : ℝ) := by
  obtain ⟨hπ, -, hnot⟩ := hacc
  intro σ hσ
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτ, hτpay⟩ := (h6 G game (fun _ => 1) u 0 0 ![σ, π]
    (InputNumber.binary (θ + δ)) ((θ + δ : ℚ) : ℝ) δ hv hRep hrew ⟨_, rfl⟩
    (fun l hl => by
      fin_cases l
      · exact absurd rfl hl
      · simpa using hπ)
    (Or.inl rfl) (by exact_mod_cast hδ) (by exact_mod_cast hδ1) u' hu').1
    ⟨σ, hσ, by rw [update_pair_zero]; exact hlt⟩
  rw [update_pair_zero] at hτpay
  apply hnot
  refine ⟨τ, hτ, ?_⟩
  have := hev τ π hτ hπ
  have : (θ : ℝ) < eval ![τ, π] 0 := by push_cast at hτpay; linarith
  exact_mod_cast this

/-- A memory-one strategy of player 2 keeping player 1's payoff at most `θ - 2δ` gives an
accepted minimising candidate. -/
theorem min_complete {c5 e5 : ℕ} (h5 : ∀ (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (θ ε : ℚ),
      G.Valid → G.Represents game → game.IsZeroSum →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
      ∀ u : ℕ, c5 * (G.inputSize (fun _ => 1)
          (decisionNumbers (InputNumber.binary (-θ)) (InputNumber.binary ε)) + 1) ^ e5 ≤ u →
        ∀ π₀ ∈ boundedStrategies 1,
          (∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π₀] 0 ≤ θ + ε) →
          ∃ π : FMStrategy (Fin actions) (Fin signals), π.IsUBitRepresented u 1 ∧
            ∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π] 0 ≤ θ + 2 * ε)
    {G : GameInput 2 states actions signals rewards entries}
    {game : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hzs : game.IsZeroSum)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q)
    {eval : ApproxSearch.Evaluator 2 (Fin actions) (Fin signals)} {u u' : ℕ} {δ θ : ℚ}
    (hδ : 0 < δ)
    (hu : c5 * (G.inputSize (fun _ => 1) (decisionNumbers (InputNumber.binary (-(θ - 3 * δ)))
      (InputNumber.binary δ)) + 1) ^ e5 ≤ u)
    (hev : ∀ σ π : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u' 1 →
      π.IsUBitRepresented u 1 → (eval ![σ, π] 0 : ℝ) < game.payoff ![σ, π] 0 + δ)
    {π₀ : FMStrategy (Fin actions) (Fin signals)} (hπ₀ : π₀ ∈ boundedStrategies 1)
    (hle : ∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π₀] 0 ≤ ((θ - 2 * δ : ℚ) : ℝ)) :
    ∃ π, ApproxSearch.MinAccepts eval (fun _ => 1) θ u u' π := by
  obtain ⟨π, hπ, hach⟩ := h5 G game (θ - 3 * δ) δ hv hRep hzs hrew hδ u hu π₀ hπ₀
    (fun σ hσ => by
      have := hle σ hσ
      push_cast at this ⊢
      linarith)
  refine ⟨π, hπ, ⟨π, hπ.1⟩, ?_⟩
  rintro ⟨σ, hσ, hgt⟩
  have h1 := hach σ hσ.1
  have h2 := hev σ π hσ hπ
  have h3 : (θ : ℝ) < eval ![σ, π] 0 := by exact_mod_cast hgt
  push_cast at h1
  linarith

end FMS.Sec8.ZeroSum

end
