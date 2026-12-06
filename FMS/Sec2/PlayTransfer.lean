module

public import FMS.Sec2.PlayReward

/-!
# Transfer of bounded solution notions to play semantics

The implementation-based notions `IsEpsNashBounded` and `EpsAchievesWrt (boundedProfiles b)`
agree with the play-based notions `IsEpsNashPlay` and `EpsAchievesPlay` relative to the
faithful bounded class `realisedBoundedProfiles b`.

The ingredients are: expected objectives of a finite-memory profile's representative are its
induced-chain payoffs (`play_payoff_eq_payoff`, and its zero-sum version); every faithful
bounded strategy is play-equivalent to a canonical bounded one
(`mem_realisedBounded_iff`); and coordinatewise play-equivalent profiles have equal play
measures (`playMeasure_eq_of_playEquivalentAt`). The Nash transfer is proved once for any
objective family whose expectations under finite-memory profiles are the payoffs.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS

open MeasureTheory

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

theorem playExpectedObjective_congr (obj : (ℕ → G.Step) → ℝ) {ρ ρ' : HistoryProfile k A Sig}
    (h : G.playMeasure ρ = G.playMeasure ρ') :
    G.playExpectedObjective obj ρ = G.playExpectedObjective obj ρ' := by
  unfold playExpectedObjective; rw [h]

theorem toHistoryProfile_update (σ : FMProfile k A Sig) (j : Fin k) (τ : FMStrategy A Sig) :
    FMProfile.toHistoryProfile (Function.update σ j τ) =
      Function.update σ.toHistoryProfile j τ.toHistoryStrategy := by
  funext i
  by_cases h : i = j
  · subst h; simp [FMProfile.toHistoryProfile]
  · simp [FMProfile.toHistoryProfile, Function.update_of_ne h]

/-- A behavioural profile that agrees with `ρ` off `j`. -/
theorem eq_update_of_agree {ρ ρ' : HistoryProfile k A Sig} {j : Fin k}
    (h : ∀ i, i ≠ j → ρ' i = ρ i) : ρ' = Function.update ρ j (ρ' j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi, h i hi]

/-- The Nash condition relative to the faithful class is invariant under coordinatewise
play-equivalence of admissible profiles. -/
theorem isEpsNashPlay_of_playEquivalent (obj : Fin k → (ℕ → G.Step) → ℝ) (b : Fin k → ℕ)
    (ε : ℝ) {ρ ρ₂ : HistoryProfile k A Sig} (hρ₂ : ρ₂ ∈ G.realisedBoundedProfiles b)
    (heq : ∀ i, G.PlayEquivalentAt i (ρ i) (ρ₂ i))
    (h : G.IsEpsNashPlay obj (G.realisedBoundedProfiles b) ε ρ) :
    G.IsEpsNashPlay obj (G.realisedBoundedProfiles b) ε ρ₂ := by
  classical
  refine ⟨hρ₂, fun ρ'' hρ'' j hagree => ?_⟩
  let ρ''' := Function.update ρ j (ρ'' j)
  have hmem : ρ''' ∈ G.realisedBoundedProfiles b := by
    intro i
    by_cases hi : i = j
    · subst hi; simp only [ρ''', Function.update_self]; exact hρ'' i
    · simp only [ρ''', Function.update_of_ne hi]; exact h.1 i
  have hle := h.2 ρ''' hmem j fun i hi => by simp [ρ''', Function.update_of_ne hi]
  have h1 : G.playMeasure ρ''' = G.playMeasure ρ'' := by
    refine G.playMeasure_eq_of_playEquivalentAt _ _ fun i => ?_
    by_cases hi : i = j
    · subst hi; simp only [ρ''', Function.update_self]; exact PlayEquivalentAt.refl G _ _
    · simp only [ρ''', Function.update_of_ne hi]; rw [hagree i hi]; exact heq i
  have h2 : G.playMeasure ρ = G.playMeasure ρ₂ := G.playMeasure_eq_of_playEquivalentAt _ _ heq
  rwa [G.playExpectedObjective_congr _ h1, G.playExpectedObjective_congr _ h2] at hle

variable [DecidableEq S] [DecidableEq Sig]

/-- **Bounded Nash transfer at a profile**, for any objectives whose expectations under
finite-memory profiles are the induced-chain payoffs. -/
theorem isEpsNashBounded_iff_play_of (obj : Fin k → (ℕ → G.Step) → ℝ)
    (hobj : ∀ (σ : FMProfile k A Sig) j,
      G.playExpectedObjective (obj j) σ.toHistoryProfile = G.payoff σ j)
    (b : Fin k → ℕ) (ε : ℝ) {σ : FMProfile k A Sig} (hσ : σ ∈ boundedProfiles b) :
    G.IsEpsNashBounded b ε σ ↔
      G.IsEpsNashPlay obj (G.realisedBoundedProfiles b) ε σ.toHistoryProfile := by
  classical
  constructor
  · intro h
    refine ⟨G.toHistoryProfile_mem_realisedBoundedProfiles hσ, fun ρ' hρ' j hagree => ?_⟩
    obtain ⟨τ', hτ', heq⟩ := (G.mem_realisedBounded_iff j (b j) (ρ' j)).1 (hρ' j)
    let σ' : FMProfile k A Sig := Function.update σ j τ'
    have hσ' : σ' ∈ boundedProfiles b := by
      intro i
      by_cases hi : i = j
      · subst hi; simp only [σ', Function.update_self]; exact hτ'
      · simp only [σ', Function.update_of_ne hi]; exact hσ i
    have hle := h.2 σ' hσ' j fun i hi => by simp [σ', Function.update_of_ne hi]
    have hm : G.playMeasure ρ' = G.playMeasure σ'.toHistoryProfile := by
      rw [Game.eq_update_of_agree hagree, heq, toHistoryProfile_update]
    rw [G.playExpectedObjective_congr _ hm, hobj, hobj]
    exact hle
  · intro h
    refine ⟨hσ, fun σ' hσ' j hagree => ?_⟩
    have := h.2 σ'.toHistoryProfile (G.toHistoryProfile_mem_realisedBoundedProfiles hσ') j
      fun i hi => by simp [FMProfile.toHistoryProfile, hagree i hi]
    rwa [hobj, hobj] at this

/-- **Existence of a bounded Nash equilibrium**, for objectives as in
`isEpsNashBounded_iff_play_of`. -/
theorem exists_isEpsNashBounded_iff_play_of (obj : Fin k → (ℕ → G.Step) → ℝ)
    (hobj : ∀ (σ : FMProfile k A Sig) j,
      G.playExpectedObjective (obj j) σ.toHistoryProfile = G.payoff σ j)
    (b : Fin k → ℕ) (ε : ℝ) :
    (∃ σ, G.IsEpsNashBounded b ε σ) ↔
      ∃ ρ, G.IsEpsNashPlay obj (G.realisedBoundedProfiles b) ε ρ := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ.toHistoryProfile, (G.isEpsNashBounded_iff_play_of obj hobj b ε h.1).1 h⟩
  · rintro ⟨ρ, h⟩
    have hw := fun i => (G.mem_realisedBounded_iff i (b i) (ρ i)).1 (h.1 i)
    choose τ hτ heq using hw
    refine ⟨τ, (G.isEpsNashBounded_iff_play_of obj hobj b ε hτ).2 ?_⟩
    exact G.isEpsNashPlay_of_playEquivalent obj b ε
      (G.toHistoryProfile_mem_realisedBoundedProfiles hτ) heq h

end Game

namespace Game

variable {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game 2 S A Sig)

theorem toHistoryProfile_pair (τ π : FMStrategy A Sig) :
    FMProfile.toHistoryProfile ![τ, π] = ![τ.toHistoryStrategy, π.toHistoryStrategy] := by
  funext i; fin_cases i <;> rfl

theorem pair_mem_boundedProfiles {b : Fin 2 → ℕ} {τ π : FMStrategy A Sig} :
    ![τ, π] ∈ boundedProfiles b ↔ τ ∈ boundedStrategies (b 0) ∧ π ∈ boundedStrategies (b 1) := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · exact h0
    · exact h1

theorem pair_mem_realisedBoundedProfiles {b : Fin 2 → ℕ} {η₀ η₁ : HistoryStrategy A Sig} :
    ![η₀, η₁] ∈ G.realisedBoundedProfiles b ↔
      η₀ ∈ G.realisedBounded 0 (b 0) ∧ η₁ ∈ G.realisedBounded 1 (b 1) := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · exact h0
    · exact h1

theorem playMeasure_pair_congr {η₀ η₀' η₁ η₁' : HistoryStrategy A Sig}
    (h0 : G.PlayEquivalentAt 0 η₀ η₀') (h1 : G.PlayEquivalentAt 1 η₁ η₁') :
    G.playMeasure ![η₀, η₁] = G.playMeasure ![η₀', η₁'] := by
  refine G.playMeasure_eq_of_playEquivalentAt _ _ fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

variable [DecidableEq S] [DecidableEq Sig]

theorem playPayoff_pair (τ π : FMStrategy A Sig) :
    G.playExpectedObjective (G.LMP 0) ![τ.toHistoryStrategy, π.toHistoryStrategy] =
      G.payoff ![τ, π] 0 := by
  rw [← toHistoryProfile_pair]
  exact G.play_payoff_eq_payoff ![τ, π] 0

/-- **Bounded threshold transfer at a strategy.** -/
theorem epsAchievesWrt_bounded_iff_play (b : Fin 2 → ℕ) (ε θ : ℝ) {τ : FMStrategy A Sig}
    (hτ : τ ∈ boundedStrategies (b 0)) :
    G.EpsAchievesWrt (boundedProfiles b) ε θ τ ↔
      G.EpsAchievesPlay (G.LMP 0) (G.realisedBoundedProfiles b) ε θ τ.toHistoryStrategy := by
  have hτr := G.toHistoryStrategy_mem_realisedBounded 0 hτ
  constructor
  · rintro ⟨⟨π, hπ⟩, hall⟩
    refine ⟨⟨π.toHistoryStrategy, (G.pair_mem_realisedBoundedProfiles).2 ⟨hτr,
      G.toHistoryStrategy_mem_realisedBounded 1 (pair_mem_boundedProfiles.1 hπ).2⟩⟩,
      fun η hη => ?_⟩
    obtain ⟨π', hπ', heq⟩ :=
      (G.mem_realisedBounded_iff 1 (b 1) η).1 ((G.pair_mem_realisedBoundedProfiles).1 hη).2
    rw [G.playExpectedObjective_congr _ (G.playMeasure_pair_congr
      (PlayEquivalentAt.refl G 0 _) heq), playPayoff_pair]
    exact hall π' (pair_mem_boundedProfiles.2 ⟨hτ, hπ'⟩)
  · rintro ⟨⟨η, hη⟩, hall⟩
    obtain ⟨π, hπ, -⟩ :=
      (G.mem_realisedBounded_iff 1 (b 1) η).1 ((G.pair_mem_realisedBoundedProfiles).1 hη).2
    refine ⟨⟨π, pair_mem_boundedProfiles.2 ⟨hτ, hπ⟩⟩, fun π' hπ' => ?_⟩
    rw [← playPayoff_pair]
    exact hall _ ((G.pair_mem_realisedBoundedProfiles).2 ⟨hτr,
      G.toHistoryStrategy_mem_realisedBounded 1 (pair_mem_boundedProfiles.1 hπ').2⟩)

/-- **Existence of a bounded threshold witness.** -/
theorem exists_epsAchievesWrt_bounded_iff_play (b : Fin 2 → ℕ) (ε θ : ℝ) :
    (∃ τ, G.EpsAchievesWrt (boundedProfiles b) ε θ τ) ↔
      ∃ η, G.EpsAchievesPlay (G.LMP 0) (G.realisedBoundedProfiles b) ε θ η := by
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨π, hπ⟩ := h.1
    exact ⟨_, (G.epsAchievesWrt_bounded_iff_play b ε θ (pair_mem_boundedProfiles.1 hπ).1).1 h⟩
  · rintro ⟨η, ⟨η', hη'⟩, hall⟩
    obtain ⟨hη0, hη'1⟩ := (G.pair_mem_realisedBoundedProfiles).1 hη'
    obtain ⟨τ, hτ, heq⟩ := (G.mem_realisedBounded_iff 0 (b 0) η).1 hη0
    have hτr := G.toHistoryStrategy_mem_realisedBounded 0 hτ
    refine ⟨τ, (G.epsAchievesWrt_bounded_iff_play b ε θ hτ).2
      ⟨⟨η', (G.pair_mem_realisedBoundedProfiles).2 ⟨hτr, hη'1⟩⟩, fun η'' hη'' => ?_⟩⟩
    have h1 := ((G.pair_mem_realisedBoundedProfiles).1 hη'').2
    rw [← G.playExpectedObjective_congr _ (G.playMeasure_pair_congr heq
      (PlayEquivalentAt.refl G 1 η''))]
    exact hall η'' ((G.pair_mem_realisedBoundedProfiles).2 ⟨hη0, h1⟩)

end Game

namespace Sec2

theorem isEpsNashBounded_iff_play : Statements.isEpsNashBounded_iff_play_stmt :=
  fun G b ε _ hσ => G.isEpsNashBounded_iff_play_of G.LMP
    (fun σ j => G.play_payoff_eq_payoff σ j) b ε hσ

theorem exists_isEpsNashBounded_iff_play : Statements.exists_isEpsNashBounded_iff_play_stmt :=
  fun G b ε => G.exists_isEpsNashBounded_iff_play_of G.LMP
    (fun σ j => G.play_payoff_eq_payoff σ j) b ε

theorem isEpsNashBounded_iff_zeroSumPlay : Statements.isEpsNashBounded_iff_zeroSumPlay_stmt :=
  fun G hG b ε _ hσ => G.isEpsNashBounded_iff_play_of G.zeroSumObjectives
    (fun σ j => Game.play_zero_sum_expectedObjective_eq_payoff G hG σ j) b ε hσ

theorem exists_isEpsNashBounded_iff_zeroSumPlay :
    Statements.exists_isEpsNashBounded_iff_zeroSumPlay_stmt :=
  fun G hG b ε => G.exists_isEpsNashBounded_iff_play_of G.zeroSumObjectives
    (fun σ j => Game.play_zero_sum_expectedObjective_eq_payoff G hG σ j) b ε

theorem epsAchievesWrt_bounded_iff_play : Statements.epsAchievesWrt_bounded_iff_play_stmt :=
  fun G b ε θ _ hτ => G.epsAchievesWrt_bounded_iff_play b ε θ hτ

theorem exists_epsAchievesWrt_bounded_iff_play :
    Statements.exists_epsAchievesWrt_bounded_iff_play_stmt :=
  fun G b ε θ => G.exists_epsAchievesWrt_bounded_iff_play b ε θ

end Sec2

end FMS

end
