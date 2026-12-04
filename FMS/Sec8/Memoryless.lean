module

public import FMS.Sec8.MDPMin
public import FMS.Sec8.Public
public import FMS.Sec8.ZeroSumValue

/-!
# Memoryless opponents suffice (Corollary 8.7)

The proof of Corollary 8.7(1): "If we fix a memoryless strategy, the opponent faces a fully
observed mean-payoff MDP, recording the state and current public signal. It has a memoryless
optimal response [Put1994], so guarantees against memoryless opponents also hold against
arbitrary strategies."

For a two-player game whose signals reveal the public state (`SignalRevealsPublicObservation`):

* `guarantee_min`: if a memoryless `σ` guarantees at least `c` against every memoryless
  opponent, it guarantees `c` against every behavioural opponent (the opponent's MDP is a
  minimisation of the expected liminf average, `MDP.exists_min_response`);
* `guarantee_max`: symmetrically for a memoryless player 2 (`exists_dirac_response`).

The public game is `game.asObserved`; a memoryless strategy reads its own signal, which is a
function of the public state; the deterministic stationary response on public states is
realised by a memoryless strategy through the decoder of `SignalRevealsPublicObservation`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open MeasureTheory ProbabilityTheory Filter
open FMS.ObservedGame

open Classical in
/-- Minimiser version of `exists_dirac_response`. -/
theorem exists_dirac_response_min (hP : Hypotheses.FiniteAverageMDP) {k : ℕ} {X L : Type}
    {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
    (G : ObservedGame k X A L) (P : Stationary X A) (i : Fin k) [Nonempty (A i)]
    (r : L → ℝ) (x : X) :
    ∃ d : X → A i, ∀ q : Policy X A L i,
      G.expected (Function.update (stationaryProfile P) i fun _ y => Distr.dirac (d y)) x
          (meanObjective r) ≤
        G.expected (Function.update (stationaryProfile P) i q) x (meanObjective r) := by
  classical
  obtain ⟨d, hd⟩ := MDP.exists_min_response hP (G.response P i) (fun lab => r lab.2)
  refine ⟨d, fun q => ?_⟩
  rw [← G.expected_response i P q x r, ← G.expected_response i P _ x r]
  exact hd _ x

variable {S A Sig : Type} [Fintype S] [Fintype A] [Fintype Sig] (game : Game 2 S A Sig)

/-- The play payoff of player 1 in the public game. -/
theorem playPayoff_eq_obs [Nonempty game.Step] (ρ : HistoryProfile 2 A Sig) :
    game.playPayoff ρ 0 = game.asObserved.expected (game.toProfile ρ) game.asObserved.start
      (meanObjective fun l => ((l 0 : ℚ) : ℝ)) := by
  rw [Game.playPayoff, game.playExpectedObjective_eq_obs ρ _ (game.measurable_LMP 0)]
  unfold expected
  refine integral_congr_ae ?_
  filter_upwards [ae_some game.asObserved (game.toProfile ρ)] with ω hω
  simp only [Function.comp_apply, Game.LMP, meanObjective]
  congr 1; funext N
  unfold Game.playAverageReward
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨⟨a, l⟩, hal⟩ := hω t
  simp only [rewardAt, hal, Option.map_some, Option.getD_some]
  rw [Game.playOfTrace, game.recOfNode_of_eq hal]
  rfl

/-- Signals decode the public state along reachable prefixes. -/
theorem decS_reach (decS : Fin 2 → Sig → S × (Fin 2 → Sig))
    (hS0 : ∀ i, decS i (game.sig₀ i) = (game.s₀, game.sig₀))
    (hS : ∀ s a c t y, 0 < game.trans s a (c, t, y) → ∀ i, decS i (t i) = (y, t))
    (i : Fin 2) (n : ℕ) (ω : Game.OTrace game) (hr : game.Reach n ω) :
    decS i ((ω n).1.2 i) = (ω n).1 := by
  cases n with
  | zero => rw [hr.1]; exact hS0 i
  | succ n =>
    obtain ⟨a, l, -, hpos⟩ := hr.2 n (by omega)
    exact hS _ _ _ _ _ hpos i

/-- The memoryless strategy playing the Dirac row `d` of the decoded public state. -/
noncomputable def diracMemoryless (decS : Sig → S × (Fin 2 → Sig)) (d : S × (Fin 2 → Sig) → A) :
    FMStrategy A Sig := by
  classical
  exact { Mem := Unit, m₀ := (), act := fun _ s => Distr.dirac (d (decS s)),
          up := fun _ _ _ => Distr.dirac () }

theorem diracMemoryless_isMemoryless (decS : Sig → S × (Fin 2 → Sig))
    (d : S × (Fin 2 → Sig) → A) : (diracMemoryless decS d).IsMemoryless := by
  change Fintype.card Unit = 1; rfl

theorem stationary_of_memoryless (σ : FMStrategy A Sig) (hσ : σ.IsMemoryless) (i : Fin 2) :
    game.toPolicy i σ.toHistoryStrategy = fun _ x => σ.act σ.m₀ (x.2 i) := by
  funext h x
  simp only [Game.toPolicy, FMStrategy.toHistoryStrategy_eq_of_memoryless σ hσ]

/-- **Memoryless opponents suffice for player 1's guarantee.** -/
theorem guarantee_min (hP : Hypotheses.FiniteAverageMDP) (hSR : game.SignalRevealsPublicObservation)
    [Nonempty A] (σ : FMStrategy A Sig) (hσ : σ.IsMemoryless) (c : ℝ)
    (h : ∀ η : FMStrategy A Sig, η.IsMemoryless →
      c ≤ game.playPayoff ![σ.toHistoryStrategy, η.toHistoryStrategy] 0) :
    ∀ η : HistoryStrategy A Sig, c ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0 := by
  classical
  have : Nonempty game.Step := ⟨((fun _ => Classical.arbitrary A),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr
      (game.trans game.s₀ fun _ => Classical.arbitrary A)))⟩
  obtain ⟨decS, hS0, hS⟩ := hSR
  obtain ⟨P, hPdef⟩ : ∃ P : Stationary (S × (Fin 2 → Sig)) (fun _ : Fin 2 => A),
      P = fun i x => σ.act σ.m₀ (x.2 i) := ⟨_, rfl⟩
  have hprof : ∀ q : Game.OPolicy game 1,
      (![game.toPolicy 0 σ.toHistoryStrategy, q] : Game.OProfile game) =
        Function.update (stationaryProfile P) 1 q := by
    intro q; funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Function.update_of_ne (by decide), stationary_of_memoryless game σ hσ, hPdef]
      rfl
    · simp
  obtain ⟨d, hd⟩ := exists_dirac_response_min hP game.asObserved P 1 (fun l => ((l 0 : ℚ) : ℝ)) game.asObserved.start
  obtain ⟨ηd, hηdef⟩ : ∃ ηd, ηd = diracMemoryless (decS 1) d := ⟨_, rfl⟩
  have hηm : ηd.IsMemoryless := hηdef ▸ diracMemoryless_isMemoryless _ _
  have hlaw : game.asObserved.playLaw (Function.update (stationaryProfile P) 1
        (game.toPolicy 1 ηd.toHistoryStrategy)) game.asObserved.start =
      game.asObserved.playLaw (Function.update (stationaryProfile P) 1
        fun _ y => Distr.dirac (d y)) game.asObserved.start := by
    refine game.playLaw_congr _ _ fun n ω hr i => ?_
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self]
      rw [stationary_of_memoryless game ηd hηm, hηdef]
      change Distr.dirac (d (decS 1 ((ω n).1.2 1))) = Distr.dirac (d (ω n).1)
      rw [decS_reach game decS hS0 hS 1 n ω hr]
  have hηd : game.playPayoff ![σ.toHistoryStrategy, ηd.toHistoryStrategy] 0 =
      game.asObserved.expected (Function.update (stationaryProfile P) 1
        fun _ y => Distr.dirac (d y)) game.asObserved.start
        (meanObjective fun l => ((l 0 : ℚ) : ℝ)) := by
    rw [playPayoff_eq_obs, game.toProfile_pair, hprof]
    unfold expected
    rw [hlaw]
  intro η
  have h1 := h ηd hηm
  rw [hηd] at h1
  refine h1.trans ?_
  rw [playPayoff_eq_obs, game.toProfile_pair, hprof]
  exact hd _

/-- **Memoryless opponents suffice for player 2's guarantee.** -/
theorem guarantee_max (hP : Hypotheses.FiniteAverageMDP) (hSR : game.SignalRevealsPublicObservation)
    [Nonempty A] (π : FMStrategy A Sig) (hπ : π.IsMemoryless) (c : ℝ)
    (h : ∀ τ : FMStrategy A Sig, τ.IsMemoryless →
      game.playPayoff ![τ.toHistoryStrategy, π.toHistoryStrategy] 0 ≤ c) :
    ∀ τ : HistoryStrategy A Sig, game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ c := by
  classical
  have : Nonempty game.Step := ⟨((fun _ => Classical.arbitrary A),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr
      (game.trans game.s₀ fun _ => Classical.arbitrary A)))⟩
  obtain ⟨decS, hS0, hS⟩ := hSR
  obtain ⟨P, hPdef⟩ : ∃ P : Stationary (S × (Fin 2 → Sig)) (fun _ : Fin 2 => A),
      P = fun i x => π.act π.m₀ (x.2 i) := ⟨_, rfl⟩
  have hprof : ∀ q : Game.OPolicy game 0,
      (![q, game.toPolicy 1 π.toHistoryStrategy] : Game.OProfile game) =
        Function.update (stationaryProfile P) 0 q := by
    intro q; funext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Function.update_of_ne (by decide), stationary_of_memoryless game π hπ, hPdef]
      rfl
  obtain ⟨d, hd⟩ := FMS.Sec8.exists_dirac_response hP game.asObserved P 0 (fun l => ((l 0 : ℚ) : ℝ)) game.asObserved.start
  obtain ⟨τd, hτdef⟩ : ∃ τd, τd = diracMemoryless (decS 0) d := ⟨_, rfl⟩
  have hτm : τd.IsMemoryless := hτdef ▸ diracMemoryless_isMemoryless _ _
  have hlaw : game.asObserved.playLaw (Function.update (stationaryProfile P) 0
        (game.toPolicy 0 τd.toHistoryStrategy)) game.asObserved.start =
      game.asObserved.playLaw (Function.update (stationaryProfile P) 0
        fun _ y => Distr.dirac (d y)) game.asObserved.start := by
    refine game.playLaw_congr _ _ fun n ω hr i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self]
      rw [stationary_of_memoryless game τd hτm, hτdef]
      change Distr.dirac (d (decS 0 ((ω n).1.2 0))) = Distr.dirac (d (ω n).1)
      rw [decS_reach game decS hS0 hS 0 n ω hr]
    · rfl
  have hτd : game.playPayoff ![τd.toHistoryStrategy, π.toHistoryStrategy] 0 =
      game.asObserved.expected (Function.update (stationaryProfile P) 0
        fun _ y => Distr.dirac (d y)) game.asObserved.start
        (meanObjective fun l => ((l 0 : ℚ) : ℝ)) := by
    rw [playPayoff_eq_obs, game.toProfile_pair, hprof]
    unfold expected
    rw [hlaw]
  intro τ
  have h1 := h τd hτm
  rw [hτd] at h1
  refine le_trans ?_ h1
  rw [playPayoff_eq_obs, game.toProfile_pair, hprof]
  exact hd _

/-! ### Memory bound one versus all strategies -/

section Bounded

variable {states actions signals : ℕ} (g : Game 2 (Fin states) (Fin actions) (Fin signals))

theorem isMemoryless_of_bounded {τ : FMStrategy (Fin actions) (Fin signals)}
    (h : τ ∈ boundedStrategies 1) : τ.IsMemoryless := by
  have h1 : Fintype.card τ.Mem ≤ 1 := h
  have h2 : 0 < Fintype.card τ.Mem := Fintype.card_pos_iff.2 ⟨τ.m₀⟩
  change Fintype.card τ.Mem = 1
  omega

theorem payoff_pair (a b : FMStrategy (Fin actions) (Fin signals)) :
    g.payoff ![a, b] 0 = g.playPayoff ![a.toHistoryStrategy, b.toHistoryStrategy] 0 := by
  rw [← g.play_payoff_eq_payoff]
  congr 1
  funext i; fin_cases i <;> rfl

/-- **Player 1's guarantee**: against memory-one opponents iff against all strategies. -/
theorem guarantee_min_iff (hP : Hypotheses.FiniteAverageMDP)
    (hSR : g.SignalRevealsPublicObservation) (hact : 0 < actions)
    (σ : FMStrategy (Fin actions) (Fin signals)) (hσ : σ.IsMemoryless) (c : ℝ) :
    (∀ π ∈ boundedStrategies 1, c ≤ g.payoff ![σ, π] 0) ↔
      ∀ η : HistoryStrategy (Fin actions) (Fin signals),
        c ≤ g.playPayoff ![σ.toHistoryStrategy, η] 0 := by
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  constructor
  · intro h
    refine guarantee_min g hP hSR σ hσ c fun η hη => ?_
    rw [← payoff_pair]
    exact h η (by change Fintype.card η.Mem ≤ 1; rw [hη])
  · intro h π _
    rw [payoff_pair]
    exact h _

/-- **Player 2's guarantee**: against memory-one opponents iff against all strategies. -/
theorem guarantee_max_iff (hP : Hypotheses.FiniteAverageMDP)
    (hSR : g.SignalRevealsPublicObservation) (hact : 0 < actions)
    (π : FMStrategy (Fin actions) (Fin signals)) (hπ : π.IsMemoryless) (c : ℝ) :
    (∀ σ ∈ boundedStrategies 1, g.payoff ![σ, π] 0 ≤ c) ↔
      ∀ τ : HistoryStrategy (Fin actions) (Fin signals),
        g.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ c := by
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  constructor
  · intro h
    refine guarantee_max g hP hSR π hπ c fun τ hτ => ?_
    rw [← payoff_pair]
    exact h τ (by change Fintype.card τ.Mem ≤ 1; rw [hτ])
  · intro h σ _
    rw [payoff_pair]
    exact h _

end Bounded

end FMS.Sec8.ZeroSum

end
