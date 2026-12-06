module

public import FMS.Sec8.ZeroSumFresh
public import FMS.Sec8.ZeroSumBits
public import FMS.Sec7.Final
public import FMS.Sec2.PlayReward
public import FMS.Statements.Sec8.ZeroSumComplexity

/-!
# Corollary 8.6: approximating the value of a zero-sum perfect-information game

`corollary_8_6`. The proof follows the paper.

* **Discounted game.** `h` is the game represented by `H = G.discountInputFresh Q`, the
  absorbing table with a fresh initial signal. Its payoff under a profile `ρ` is the
  expected `λ`-discounted reward in `game` of the read profile `encProfile ρ`
  (`discount_playPayoff_fresh`, `FMS/Sec8/ZeroSumFresh.lean`, which reduces to the absorbing game
  with the original alphabet, `FMS/Sec8/ZeroSumDiscount.lean`).
* **Shapley.** Optimal stationary strategies of the `λ`-discounted public game are memoryless
  strategies of `h`: the fresh code is answered with the stationary action at the initial public
  state, and under perfect information every transition signal reveals the next state and the
  signal vector (`exists_decS_of_perfectInformation`): `discounted_saddle_fresh`. Hence `h` has a
  `0`-equilibrium in `𝓑(1)` and the payoff of every `δ`-equilibrium in `𝓑(1)` is within `δ` of
  the discounted value `valD` (`nash_facts_fresh`). The versions without the fresh code
  (`discounted_saddle`, `nash_facts`) assume `SignalRevealsPublicObservation` and serve the
  nested run of Corollary 8.7.
* **Gillette.** `|val(G) - valD| ≤ 2^(-(L+4))` for the chosen `Q` (`gillette_bound`, with the
  bridge `value_eq_valM'` from behavioural strategies to the public game, which needs only
  perfect information).
* **Search.** Lemma 7.15 on `H` at tolerance `δ/3` with memory bound one, and the evaluator's
  one-sided error `δ/9`; the output is rounded down to `⌈log₂(1/δ)⌉` fractional bits.

The Gillette constant `C` is only known under the hypothesis `GilletteDiscountRate`; the
constant `cQ` of the statement is chosen by cases on that hypothesis (if it fails, the claim is
vacuous).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open MeasureTheory ProbabilityTheory Filter
open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec7

/-! ### Almost sure facts about public games -/

section ObsAE

open scoped FMS.ObservedGame

variable {k : ℕ} {X L : Type*} {A : Fin k → Type*} [Fintype X] [∀ i, Fintype (A i)] [Fintype L]

/-- Almost surely every node after time zero records a completed stage. -/
theorem ae_some (G : ObservedGame k X A L) (p : Profile X A L) :
    ∀ᵐ ω ∂G.playLaw p G.start, ∀ t, ∃ al, (ω (t + 1)).2 = some al := by
  classical
  rw [G.playLaw_eq]
  filter_upwards [FMS.Sec8.Traj.ae_good (Distr.dirac ((G.start, none) : Node X A L))
    (G.stageD p) (G.historyKernel p) (G.historyKernel_eq p)] with ω hω t
  have h := (hω (t + 1)).2 t (by omega)
  rw [G.stageD_frestrictLe] at h
  rcases hs : (ω (t + 1)).2 with _ | al
  · exfalso
    have e : ω (t + 1) = ((ω (t + 1)).1, none) := Prod.ext rfl hs
    rw [e, G.next_none] at h
    exact lt_irrefl _ h
  · exact ⟨al, rfl⟩

theorem abs_discountedObjective_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (r : L → ℝ)
    (ω : Trace X A L) : |discountedObjective lam r ω| ≤ rBound r := by
  have hg := (hasSum_weights h0 h1).mul_right (rBound r)
  rw [one_mul] at hg
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (f := fun t => lam * (1 - lam) ^ t * rewardAt r ω t) hg fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg h0 h1 t)]
  exact mul_le_mul_of_nonneg_left (abs_rewardAt_le r ω t) (weight_nonneg h0 h1 t)

theorem abs_expected_le' (G : ObservedGame k X A L) (p : Profile X A L) (x : X)
    (O : Trace X A L → ℝ) (B : ℝ) (hB : ∀ ω, |O ω| ≤ B) : |G.expected p x O| ≤ B := by
  unfold expected
  have h := norm_integral_le_of_norm_le_const (μ := G.playLaw p x) (f := O) (C := B)
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  simpa [Real.norm_eq_abs] using h

end ObsAE

section Saddle

variable {X U L : Type*} [Fintype X] [Fintype U] [Fintype L] [Nonempty U]

/-- A saddle pair with error zero determines the lower value. -/
theorem lowerValue_eq_of_saddle (G : ObservedGame 2 X (fun _ => U) L)
    (obj : Trace X (fun _ : Fin 2 => U) L → ℝ) (x : X) (v : ℝ)
    (p : Profile X (fun _ : Fin 2 => U) L) (hs : G.IsSaddle obj x v 0 p) (B : ℝ)
    (hB : ∀ ω, |obj ω| ≤ B) : G.lowerValue obj x = v := by
  classical
  have hE : ∀ (q : Policy X (fun _ : Fin 2 => U) L 0) (q' : Policy X (fun _ : Fin 2 => U) L 1),
      |G.expected ![q, q'] x obj| ≤ B := fun q q' => abs_expected_le' G _ x obj B hB
  have : Nonempty (Policy X (fun _ : Fin 2 => U) L 1) :=
    ⟨fun _ _ => Distr.dirac (Classical.arbitrary U)⟩
  have : Nonempty (Policy X (fun _ : Fin 2 => U) L 0) :=
    ⟨fun _ _ => Distr.dirac (Classical.arbitrary U)⟩
  have bb : ∀ q : Policy X (fun _ : Fin 2 => U) L 0,
      BddBelow (Set.range fun q' => G.expected ![q, q'] x obj) :=
    fun q => ⟨-B, by rintro _ ⟨q', rfl⟩; exact (abs_le.1 (hE q q')).1⟩
  have ba : BddAbove (Set.range fun q : Policy X (fun _ : Fin 2 => U) L 0 =>
      ⨅ q', G.expected ![q, q'] x obj) :=
    ⟨B, by
      rintro _ ⟨q, rfl⟩
      exact (ciInf_le (bb q) (Classical.arbitrary _)).trans (abs_le.1 (hE _ _)).2⟩
  unfold lowerValue
  apply le_antisymm
  · refine ciSup_le fun q => (ciInf_le (bb q) (p 1)).trans ?_
    have := hs.2 q
    linarith
  · refine le_ciSup_of_le ba (p 0) (le_ciInf fun q' => ?_)
    have := hs.1 q'
    linarith

end Saddle

/-! ### Semantics of the public game -/

section Semantic

variable {states actions signals : ℕ} (game : Game 2 (Fin states) (Fin actions) (Fin signals))

/-- The lower `λ`-discounted value of the public game. -/
noncomputable def valD (lam : ℝ) : ℝ :=
  game.asObserved.lowerValue (discountedObjective lam (r0 game)) game.asObserved.start

/-- The lower mean-payoff value of the public game. -/
noncomputable def valM : ℝ :=
  game.asObserved.lowerValue (meanObjective (r0 game)) game.asObserved.start

/-- The value of the statement: the lower value over behavioural strategies. -/
noncomputable def value : ℝ :=
  ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
    ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playPayoff ![τ, η] 0

/-- Under perfect information a transition signal of either player reveals the next state and
the whole signal vector: the decoded triples of the two players' signals agree, and the decoder
is injective on transition signals, so both players receive the same signal. -/
theorem exists_decS_of_perfectInformation {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A]
    [Fintype Sig] (G : Game k S A Sig) (hPI : G.IsPerfectInformation) :
    ∃ decS : Fin k → Sig → S × (Fin k → Sig),
      ∀ s a c t y, 0 < G.trans s a (c, t, y) → ∀ i, decS i (t i) = (y, t) := by
  obtain ⟨dec, hinj, hdec⟩ := hPI
  refine ⟨fun _ x => ((dec x).2.2, fun _ => x), fun s a c t y hpos i => ?_⟩
  have ht : ∀ j, t i = t j := fun j =>
    hinj ⟨s, a, c, t, y, i, hpos, rfl⟩ ⟨s, a, c, t, y, j, hpos, rfl⟩
      (by rw [hdec _ _ _ _ _ hpos i, hdec _ _ _ _ _ hpos j])
  refine Prod.ext ?_ (funext ht)
  change (dec (t i)).2.2 = y
  rw [hdec _ _ _ _ _ hpos i]

/-- The lower value over behavioural strategies is the lower mean-payoff value of the public
game (perfect information suffices: only transition signals are decoded). -/
theorem value_eq_valM' (hPI : game.IsPerfectInformation) (hact : 0 < actions) :
    value game = valM game := by
  classical
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  have : Nonempty game.Step := ⟨((fun _ => ⟨0, hact⟩),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr (game.trans game.s₀ fun _ => ⟨0, hact⟩)))⟩
  obtain ⟨B, hB⟩ := game.exists_abs_LMP_le 0
  obtain ⟨decS, hS⟩ := exists_decS_of_perfectInformation game hPI
  obtain ⟨decP, -, hP⟩ := hPI
  have h1 := game.obs_lowerValue_eq_of_decode decS hS decP
    (fun s a c t s' h j => hP s a c t s' h j) (game.LMP 0) (game.measurable_LMP 0) B hB
  unfold value valM
  simp only [Game.playPayoff]
  rw [h1]
  unfold lowerValue
  congr 1; funext p; congr 1; funext q
  unfold expected
  refine integral_congr_ae ?_
  filter_upwards [ae_some game.asObserved ![p, q]] with ω hω
  simp only [Function.comp_apply, Game.LMP, meanObjective]
  congr 1; funext N
  unfold Game.playAverageReward
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨⟨a, l⟩, hal⟩ := hω t
  simp only [rewardAt, hal, Option.map_some, Option.getD_some, r0]
  rw [Game.playOfTrace, game.recOfNode_of_eq hal]
  rfl

/-- `value_eq_valM'` in the form used by Corollary 8.7. -/
theorem value_eq_valM (hPI : game.IsPerfectInformation)
    (_hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) :
    value game = valM game :=
  value_eq_valM' game hPI hact

/-- **Shapley.** Optimal stationary strategies of the discounted public game, read as
memoryless strategies of `game`. -/
theorem discounted_saddle (hSh : Hypotheses.ShapleyDiscounted)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) (lam : ℝ) (h0 : 0 < lam)
    (h1 : lam < 1) :
    ∃ σs πs : FMStrategy (Fin actions) (Fin signals), σs.IsMemoryless ∧ πs.IsMemoryless ∧
      (∀ τ, game.playExpectedObjective (discPlay game lam 0) ![τ, πs.toHistoryStrategy] ≤
        valD game lam) ∧
      (∀ η, valD game lam ≤
        game.playExpectedObjective (discPlay game lam 0) ![σs.toHistoryStrategy, η]) := by
  classical
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  have : Nonempty game.Step := ⟨((fun _ => ⟨0, hact⟩),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr (game.trans game.s₀ fun _ => ⟨0, hact⟩)))⟩
  set O := game.asObserved with hO
  obtain ⟨v, -, -, P, hP⟩ := hSh.value_and_stationary (Fin states × (Fin 2 → Fin signals))
    (Fin actions) (Fin 2 → game.rewards) O (r0 game) lam h0 h1
  obtain ⟨decS, hS0, hS⟩ := hSR
  have hval : valD game lam = v O.start :=
    lowerValue_eq_of_saddle O _ O.start (v O.start) _ (hP O.start) _
      (abs_discountedObjective_le h0 h1 (r0 game))
  -- the memoryless strategies
  let mk (i : Fin 2) : FMStrategy (Fin actions) (Fin signals) :=
    { Mem := Unit, m₀ := (), act := fun _ s => P i (decS i s), up := fun _ _ _ => Distr.dirac () }
  have hmk : ∀ i, (mk i).IsMemoryless := fun i => by
    change Fintype.card Unit = 1; rfl
  have hhist : ∀ i, (mk i).toHistoryStrategy = fun _ s => P i (decS i s) := fun i => by
    rw [FMStrategy.toHistoryStrategy_eq_of_memoryless _ (hmk i)]
  -- agreement on reachable prefixes
  have hreach : ∀ i n (ω : Game.OTrace game), game.Reach n ω → decS i ((ω n).1.2 i) = (ω n).1 := by
    intro i n ω hr
    cases n with
    | zero => rw [hr.1]; exact hS0 i
    | succ n =>
      obtain ⟨a, l, -, hpos⟩ := hr.2 n (by omega)
      exact hS _ _ _ _ _ hpos i
  -- the objectives agree almost surely
  have hobj : ∀ p : Game.OProfile game,
      O.expected p O.start (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected p O.start (discountedObjective lam (r0 game)) := by
    intro p
    unfold expected
    refine integral_congr_ae ?_
    filter_upwards [ae_some O p] with ω hω
    simp only [Function.comp_apply, discPlay, discountedObjective]
    refine tsum_congr fun t => ?_
    obtain ⟨⟨a, l⟩, hal⟩ := hω t
    simp only [rewardAt, hal, Option.map_some, Option.getD_some, r0]
    rw [Game.playOfTrace, game.recOfNode_of_eq hal]
    rfl
  have hmeas := measurable_discPlay game h0 h1 0
  refine ⟨mk 0, mk 1, hmk 0, hmk 1, fun τ => ?_, fun η => ?_⟩
  · rw [hval, game.playExpectedObjective_eq_obs _ _ hmeas, game.toProfile_pair, hhist]
    have hcongr : O.playLaw ![game.toPolicy 0 τ, game.toPolicy 1 fun _ s => P 1 (decS 1 s)]
        O.start = O.playLaw ![game.toPolicy 0 τ, fun _ => P 1] O.start := by
      refine game.playLaw_congr _ _ fun n ω hr i => ?_
      fin_cases i
      · rfl
      · change P 1 (decS 1 ((ω n).1.2 1)) = P 1 (ω n).1
        rw [hreach 1 n ω hr]
    have e1 : O.expected ![game.toPolicy 0 τ, game.toPolicy 1 fun _ s => P 1 (decS 1 s)] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected ![game.toPolicy 0 τ, fun _ => P 1] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) := by
      unfold expected; rw [hcongr]
    rw [e1, hobj]
    have := (hP O.start).2 (game.toPolicy 0 τ)
    rw [add_zero] at this
    exact this
  · rw [hval, game.playExpectedObjective_eq_obs _ _ hmeas, game.toProfile_pair, hhist]
    have hcongr : O.playLaw ![game.toPolicy 0 fun _ s => P 0 (decS 0 s), game.toPolicy 1 η]
        O.start = O.playLaw ![fun _ => P 0, game.toPolicy 1 η] O.start := by
      refine game.playLaw_congr _ _ fun n ω hr i => ?_
      fin_cases i
      · change P 0 (decS 0 ((ω n).1.2 0)) = P 0 (ω n).1
        rw [hreach 0 n ω hr]
      · rfl
    have e1 : O.expected ![game.toPolicy 0 fun _ s => P 0 (decS 0 s), game.toPolicy 1 η] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected ![fun _ => P 0, game.toPolicy 1 η] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) := by
      unfold expected; rw [hcongr]
    rw [e1, hobj]
    have := (hP O.start).1 (game.toPolicy 1 η)
    rw [sub_zero] at this
    exact this

/-- **Shapley, fresh initial signal.** Optimal stationary strategies of the discounted public
game, read as memoryless strategies over the alphabet `Fin (signals + 1)` of the absorbing game
of Corollary 8.6: the reserved code `Fin.last signals` is answered with the stationary action at
the initial public state, every other code is decoded by perfect information. Read back on the
histories of `game` (`encStrat`), they play the stationary strategy at every reachable stage. -/
theorem discounted_saddle_fresh (hSh : Hypotheses.ShapleyDiscounted)
    (hPI : game.IsPerfectInformation) (hact : 0 < actions) (lam : ℝ) (h0 : 0 < lam)
    (h1 : lam < 1) :
    ∃ σs πs : FMStrategy (Fin actions) (Fin (signals + 1)), σs.IsMemoryless ∧ πs.IsMemoryless ∧
      (∀ τ, game.playExpectedObjective (discPlay game lam 0)
        ![τ, encStrat πs.toHistoryStrategy] ≤ valD game lam) ∧
      (∀ η, valD game lam ≤
        game.playExpectedObjective (discPlay game lam 0) ![encStrat σs.toHistoryStrategy, η]) := by
  classical
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  have : Nonempty game.Step := ⟨((fun _ => ⟨0, hact⟩),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr (game.trans game.s₀ fun _ => ⟨0, hact⟩)))⟩
  set O := game.asObserved with hO
  obtain ⟨v, -, -, P, hP⟩ := hSh.value_and_stationary (Fin states × (Fin 2 → Fin signals))
    (Fin actions) (Fin 2 → game.rewards) O (r0 game) lam h0 h1
  obtain ⟨decS, hS⟩ := exists_decS_of_perfectInformation game hPI
  have hval : valD game lam = v O.start :=
    lowerValue_eq_of_saddle O _ O.start (v O.start) _ (hP O.start) _
      (abs_discountedObjective_le h0 h1 (r0 game))
  -- the memoryless strategies over the fresh alphabet
  let act (i : Fin 2) (s : Fin (signals + 1)) : Distr (Fin actions) :=
    if hs : s = Fin.last signals then P i O.start else P i (decS i (s.castPred hs))
  let mk (i : Fin 2) : FMStrategy (Fin actions) (Fin (signals + 1)) :=
    { Mem := Unit, m₀ := (), act := fun _ s => act i s, up := fun _ _ _ => Distr.dirac () }
  have hmk : ∀ i, (mk i).IsMemoryless := fun i => by
    change Fintype.card Unit = 1; rfl
  have hhist : ∀ i, encStrat (mk i).toHistoryStrategy =
      fun p x => if p = [] then P i O.start else P i (decS i x) := fun i => by
    rw [FMStrategy.toHistoryStrategy_eq_of_memoryless _ (hmk i)]
    funext p x
    change act i (encSig p x) = _
    by_cases hp : p = []
    · simp [act, encSig, hp]
    · simp [act, encSig, hp, Fin.castSucc_ne_last]
  -- agreement on reachable prefixes
  have hreach : ∀ i n (ω : Game.OTrace game), game.Reach n ω →
      (if game.pers i (pastOf n ω) = [] then P i O.start else P i (decS i ((ω n).1.2 i))) =
        P i (ω n).1 := by
    intro i n ω hr
    have hlen : (game.pers i (pastOf n ω)).length = n := by
      rw [Game.pers, List.length_map, game.length_pastOf hr]
    cases n with
    | zero =>
      rw [ite_eq_left (List.eq_nil_of_length_eq_zero hlen), hr.1]
    | succ n =>
      rw [ite_eq_right (fun e => by rw [e] at hlen; exact Nat.succ_ne_zero n hlen.symm)]
      obtain ⟨a, l, -, hpos⟩ := hr.2 n (by omega)
      rw [hS _ _ _ _ _ hpos i]
  -- the objectives agree almost surely
  have hobj : ∀ p : Game.OProfile game,
      O.expected p O.start (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected p O.start (discountedObjective lam (r0 game)) := by
    intro p
    unfold expected
    refine integral_congr_ae ?_
    filter_upwards [ae_some O p] with ω hω
    simp only [Function.comp_apply, discPlay, discountedObjective]
    refine tsum_congr fun t => ?_
    obtain ⟨⟨a, l⟩, hal⟩ := hω t
    simp only [rewardAt, hal, Option.map_some, Option.getD_some, r0]
    rw [Game.playOfTrace, game.recOfNode_of_eq hal]
    rfl
  have hmeas := measurable_discPlay game h0 h1 0
  refine ⟨mk 0, mk 1, hmk 0, hmk 1, fun τ => ?_, fun η => ?_⟩
  · rw [hval, game.playExpectedObjective_eq_obs _ _ hmeas, game.toProfile_pair, hhist]
    have hcongr : O.playLaw ![game.toPolicy 0 τ, game.toPolicy 1
        fun p x => if p = [] then P 1 O.start else P 1 (decS 1 x)] O.start =
        O.playLaw ![game.toPolicy 0 τ, fun _ => P 1] O.start := by
      refine game.playLaw_congr _ _ fun n ω hr i => ?_
      fin_cases i
      · rfl
      · exact hreach 1 n ω hr
    have e1 : O.expected ![game.toPolicy 0 τ, game.toPolicy 1
        fun p x => if p = [] then P 1 O.start else P 1 (decS 1 x)] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected ![game.toPolicy 0 τ, fun _ => P 1] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) := by
      unfold expected; rw [hcongr]
    rw [e1, hobj]
    have := (hP O.start).2 (game.toPolicy 0 τ)
    rw [add_zero] at this
    exact this
  · rw [hval, game.playExpectedObjective_eq_obs _ _ hmeas, game.toProfile_pair, hhist]
    have hcongr : O.playLaw ![game.toPolicy 0
        (fun p x => if p = [] then P 0 O.start else P 0 (decS 0 x)), game.toPolicy 1 η]
        O.start = O.playLaw ![fun _ => P 0, game.toPolicy 1 η] O.start := by
      refine game.playLaw_congr _ _ fun n ω hr i => ?_
      fin_cases i
      · exact hreach 0 n ω hr
      · rfl
    have e1 : O.expected ![game.toPolicy 0
        (fun p x => if p = [] then P 0 O.start else P 0 (decS 0 x)), game.toPolicy 1 η] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) =
        O.expected ![fun _ => P 0, game.toPolicy 1 η] O.start
        (discPlay game lam 0 ∘ game.playOfTrace) := by
      unfold expected; rw [hcongr]
    rw [e1, hobj]
    have := (hP O.start).1 (game.toPolicy 1 η)
    rw [sub_zero] at this
    exact this

/-- The discounted rewards of the two players are opposite in expectation. -/
theorem discPlay_zero_sum (hZS : game.IsZeroSum) (lam : ℝ) (_h0 : 0 < lam) (_h1 : lam < 1)
    (ρ : HistoryProfile 2 (Fin actions) (Fin signals)) :
    game.playExpectedObjective (discPlay game lam 1) ρ =
      -game.playExpectedObjective (discPlay game lam 0) ρ := by
  unfold Game.playExpectedObjective
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_trans_pos game ρ] with ω hω
  unfold discPlay
  rw [← tsum_neg]
  refine tsum_congr fun t => ?_
  have := hZS _ _ _ _ _ (hω t)
  rw [show (((ω t).reward 1 : ℚ) : ℝ) = (((-((ω t).reward 0 : ℚ)) : ℚ) : ℝ) by rw [this]]
  push_cast; ring

/-- The expected discounted reward is bounded by any bound on the rewards. -/
theorem abs_discPlay_expected_le (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (ρ : HistoryProfile 2 (Fin actions) (Fin signals)) (B : ℝ)
    (hB : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ B) :
    |game.playExpectedObjective (discPlay game lam 0) ρ| ≤ B := by
  unfold Game.playExpectedObjective
  have h := norm_integral_le_of_norm_le_const (μ := game.playMeasure ρ)
    (f := discPlay game lam 0) (C := B)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_discPlay_le game h0 h1 0 B hB ω)
  simpa [Real.norm_eq_abs] using h

/-- **Gillette rate** (HKMT2012, Prop. 22) for the public game. -/
theorem gillette_bound {rewards entries : ℕ}
    (G : GameInput 2 states actions signals rewards entries) (hG : Hypotheses.GilletteDiscountRate)
    (hv : G.Valid) (hRep : G.Represents game) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q)
    (hact : 0 < actions) (lam : ℝ) (j : ℕ) (hj : 0 < j) (h0 : 0 < lam) (h1 : lam < 1)
    (hlam : lam ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ (zsTau G.gameSize *
      (max 2 actions) ^ (hG.rate.choose * (states * signals ^ 2) ^ 2))) :
    |valM game - valD game lam| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  obtain ⟨-, hC⟩ := hG.rate.choose_spec
  have hcard : Fintype.card (Fin states × (Fin 2 → Fin signals)) = states * signals ^ 2 := by
    simp [Fintype.card_prod]
  have := hC (Fin states × (Fin 2 → Fin signals)) (Fin actions) (Fin 2 → game.rewards)
    game.asObserved (r0 game) (zsTau G.gameSize) (max 2 actions) j (by unfold zsTau; positivity)
    (le_max_left _ _) (by simp) hj (hasExpandedBits game G hv hRep hrew) lam h0 h1
    (by rw [hcard]; exact hlam) game.asObserved.start
  exact this

end Semantic

/-! ### The absorbing game and its equilibria -/

section Nash

variable {states actions signals rewards entries : ℕ}

theorem hazard_pos_real (Q : ℕ) : (0 : ℝ) < ((discountHazard Q : ℚ) : ℝ) :=
  Rat.cast_pos.mpr (discountHazard_pos Q)

theorem hazard_lt_one_real (Q : ℕ) : ((discountHazard Q : ℚ) : ℝ) < 1 := by
  have : ((discountHazard Q : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr (discountHazard_lt_one Q)
  simpa using this

theorem memoryless_bounded {τ : FMStrategy (Fin actions) (Fin signals)} (h : τ.IsMemoryless) :
    τ ∈ boundedStrategies 1 := by
  change Fintype.card τ.Mem ≤ 1
  rw [h]

theorem toHistoryProfile_pair (a b : FMStrategy (Fin actions) (Fin signals)) :
    FMProfile.toHistoryProfile ![a, b] = ![a.toHistoryStrategy, b.toHistoryStrategy] := by
  funext i; fin_cases i <;> rfl

theorem profile_eq_pair (σ : FMProfile 2 (Fin actions) (Fin signals)) : σ = ![σ 0, σ 1] := by
  funext i; fin_cases i <;> rfl

/-- **Equilibria of the absorbing game.** `h` has a `0`-equilibrium in `𝓑(1)`, and the payoff
of player 1 under every `δ`-equilibrium in `𝓑(1)` is within `δ` of the discounted value. -/
theorem nash_facts (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (h : Game 2 (Fin (states + entries)) (Fin actions) (Fin signals)) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH : (G.discountInput Q).Represents h)
    (hZS : game.IsZeroSum) (hSh : Hypotheses.ShapleyDiscounted)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) :
    (∃ σ, h.IsEpsNashBounded (fun _ => 1) 0 σ) ∧
    ∀ σ (δ : ℝ), h.IsEpsNashBounded (fun _ => 1) δ σ →
      |h.payoff σ 0 - valD game (discountHazard Q)| ≤ δ := by
  set lam : ℝ := (discountHazard Q : ℝ) with hlam
  have h0 : 0 < lam := hazard_pos_real Q
  have h1 : lam < 1 := hazard_lt_one_real Q
  set F : FMProfile 2 (Fin actions) (Fin signals) → ℝ := fun σ =>
    game.playExpectedObjective (discPlay game lam 0) σ.toHistoryProfile with hF
  have hpay0 : ∀ σ, h.payoff σ 0 = F σ := fun σ => by
    rw [← h.play_payoff_eq_payoff σ 0, discount_playPayoff G game h Q hv hRep hH]
  have hpay1 : ∀ σ, h.payoff σ 1 = -F σ := fun σ => by
    rw [← h.play_payoff_eq_payoff σ 1, discount_playPayoff G game h Q hv hRep hH,
      discPlay_zero_sum game hZS lam h0 h1]
  obtain ⟨σs, πs, hσs, hπs, hup, hlo⟩ := discounted_saddle game hSh hSR hact lam h0 h1
  have hFup : ∀ a, F ![a, πs] ≤ valD game lam := fun a => by
    simp only [hF, toHistoryProfile_pair]; exact hup _
  have hFlo : ∀ b, valD game lam ≤ F ![σs, b] := fun b => by
    simp only [hF, toHistoryProfile_pair]; exact hlo _
  refine ⟨⟨![σs, πs], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact memoryless_bounded hσs
    · exact memoryless_bounded hπs
  · intro σ' _ j hj
    fin_cases j
    · have e1 : σ' 1 = πs := hj 1 (by decide)
      change h.payoff σ' 0 ≤ h.payoff ![σs, πs] 0 + 0
      rw [profile_eq_pair σ', e1, hpay0, hpay0, add_zero]
      exact (hFup _).trans (hFlo _)
    · have e0 : σ' 0 = σs := hj 0 (by decide)
      change h.payoff σ' 1 ≤ h.payoff ![σs, πs] 1 + 0
      rw [profile_eq_pair σ', e0, hpay1, hpay1, add_zero, neg_le_neg_iff]
      exact (hFup _).trans (hFlo _)
  · intro σ δ hσ
    have hd1 := hσ.2 (Function.update σ 1 πs) (fun i => by
      by_cases hi : i = 1
      · subst hi; rw [Function.update_self]; exact memoryless_bounded hπs
      · rw [Function.update_of_ne hi]; exact hσ.1 i) 1
      (fun i hi => Function.update_of_ne hi _ _)
    have hd0 := hσ.2 (Function.update σ 0 σs) (fun i => by
      by_cases hi : i = 0
      · subst hi; rw [Function.update_self]; exact memoryless_bounded hσs
      · rw [Function.update_of_ne hi]; exact hσ.1 i) 0
      (fun i hi => Function.update_of_ne hi _ _)
    have u1 : Function.update σ 1 πs = ![σ 0, πs] := by
      funext i; fin_cases i <;> rfl
    have u0 : Function.update σ 0 σs = ![σs, σ 1] := by
      funext i; fin_cases i <;> rfl
    rw [u1, hpay1, hpay1] at hd1
    rw [u0, hpay0, hpay0] at hd0
    have a1 := hFup (σ 0)
    have a0 := hFlo (σ 1)
    rw [hpay0, abs_le]
    constructor <;> linarith

/-- **Equilibria of the absorbing game with a fresh initial signal** (Corollary 8.6). -/
theorem nash_facts_fresh (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (h : Game 2 (Fin (states + entries)) (Fin actions) (Fin (signals + 1))) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH : (G.discountInputFresh Q).Represents h)
    (hZS : game.IsZeroSum) (hSh : Hypotheses.ShapleyDiscounted)
    (hPI : game.IsPerfectInformation) (hact : 0 < actions) :
    (∃ σ, h.IsEpsNashBounded (fun _ => 1) 0 σ) ∧
    ∀ σ (δ : ℝ), h.IsEpsNashBounded (fun _ => 1) δ σ →
      |h.payoff σ 0 - valD game (discountHazard Q)| ≤ δ := by
  set lam : ℝ := (discountHazard Q : ℝ) with hlam
  have h0 : 0 < lam := hazard_pos_real Q
  have h1 : lam < 1 := hazard_lt_one_real Q
  set F : FMProfile 2 (Fin actions) (Fin (signals + 1)) → ℝ := fun σ =>
    game.playExpectedObjective (discPlay game lam 0) (encProfile σ.toHistoryProfile) with hF
  have hpay0 : ∀ σ, h.payoff σ 0 = F σ := fun σ => by
    rw [← h.play_payoff_eq_payoff σ 0, discount_playPayoff_fresh G game h Q hv hRep hH]
  have hpay1 : ∀ σ, h.payoff σ 1 = -F σ := fun σ => by
    rw [← h.play_payoff_eq_payoff σ 1, discount_playPayoff_fresh G game h Q hv hRep hH,
      discPlay_zero_sum game hZS lam h0 h1]
  obtain ⟨σs, πs, hσs, hπs, hup, hlo⟩ := discounted_saddle_fresh game hSh hPI hact lam h0 h1
  have hFup : ∀ a, F ![a, πs] ≤ valD game lam := fun a => by
    simp only [hF, toHistoryProfile_pair, encProfile_pair]; exact hup _
  have hFlo : ∀ b, valD game lam ≤ F ![σs, b] := fun b => by
    simp only [hF, toHistoryProfile_pair, encProfile_pair]; exact hlo _
  refine ⟨⟨![σs, πs], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact memoryless_bounded hσs
    · exact memoryless_bounded hπs
  · intro σ' _ j hj
    fin_cases j
    · have e1 : σ' 1 = πs := hj 1 (by decide)
      change h.payoff σ' 0 ≤ h.payoff ![σs, πs] 0 + 0
      rw [profile_eq_pair σ', e1, hpay0, hpay0, add_zero]
      exact (hFup _).trans (hFlo _)
    · have e0 : σ' 0 = σs := hj 0 (by decide)
      change h.payoff σ' 1 ≤ h.payoff ![σs, πs] 1 + 0
      rw [profile_eq_pair σ', e0, hpay1, hpay1, add_zero, neg_le_neg_iff]
      exact (hFup _).trans (hFlo _)
  · intro σ δ hσ
    have hd1 := hσ.2 (Function.update σ 1 πs) (fun i => by
      by_cases hi : i = 1
      · subst hi; rw [Function.update_self]; exact memoryless_bounded hπs
      · rw [Function.update_of_ne hi]; exact hσ.1 i) 1
      (fun i hi => Function.update_of_ne hi _ _)
    have hd0 := hσ.2 (Function.update σ 0 σs) (fun i => by
      by_cases hi : i = 0
      · subst hi; rw [Function.update_self]; exact memoryless_bounded hσs
      · rw [Function.update_of_ne hi]; exact hσ.1 i) 0
      (fun i hi => Function.update_of_ne hi _ _)
    have u1 : Function.update σ 1 πs = ![σ 0, πs] := by
      funext i; fin_cases i <;> rfl
    have u0 : Function.update σ 0 σs = ![σs, σ 1] := by
      funext i; fin_cases i <;> rfl
    rw [u1, hpay1, hpay1] at hd1
    rw [u0, hpay0, hpay0] at hd0
    have a1 := hFup (σ 0)
    have a0 := hFlo (σ 1)
    rw [hpay0, abs_le]
    constructor <;> linarith

end Nash

/-! ### Numerics -/

section Numerics

variable {states actions signals rewards entries : ℕ}

theorem entries_pos (G : GameInput 2 states actions signals rewards entries) (hv : G.Valid)
    (hact : 0 < actions) : 0 < entries := by
  rcases Nat.eq_zero_or_pos entries with he | he
  · subst he
    have := hv.2.1 G.initial (fun _ => ⟨0, hact⟩)
    simp [rowMass, row] at this
  · exact he

theorem zeroSumDelta_pos {ε : ℚ} (hε : 0 < ε) : 0 < zeroSumDelta ε := by
  unfold zeroSumDelta; positivity

theorem zeroSumDelta_le {ε : ℚ} : zeroSumDelta ε ≤ ε / 8 := by
  unfold zeroSumDelta
  have := min_le_left ε 1
  linarith

theorem zeroSumDelta_le_one {ε : ℚ} : zeroSumDelta ε ≤ 1 / 8 := by
  unfold zeroSumDelta
  have := min_le_right ε 1
  linarith

/-- `δ ≥ 2^(-(ℓ+3))` for `ℓ` at least the encoding length of `ε`. -/
theorem zeroSumDelta_ge {ε : ℚ} (hε : 0 < ε) {ℓ : ℕ} (hℓ : (InputNumber.binary ε).bitSize ≤ ℓ) :
    (2 : ℚ) ^ (-((ℓ + 3 : ℕ) : ℤ)) ≤ zeroSumDelta ε := by
  have hden : (ε.den : ℚ) ≤ 2 ^ ℓ := by
    have h1 : ε.den < 2 ^ ε.den.size := Nat.lt_size_self _
    have h2 : ε.den.size ≤ ℓ := by rw [bitSize_binary_eq] at hℓ; omega
    exact_mod_cast (h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2))
  have hnum : (1 : ℚ) ≤ ε.num := by exact_mod_cast Rat.num_pos.mpr hε
  have hdpos : (0 : ℚ) < ε.den := by exact_mod_cast ε.den_pos
  have hε' : 1 / (2 : ℚ) ^ ℓ ≤ ε := by
    calc 1 / (2 : ℚ) ^ ℓ ≤ 1 / ε.den := one_div_le_one_div_of_le hdpos hden
      _ ≤ ε.num / ε.den := div_le_div_of_nonneg_right hnum hdpos.le
      _ = ε := Rat.num_div_den ε
  have h1 : 1 / (2 : ℚ) ^ ℓ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hm : 1 / (2 : ℚ) ^ ℓ ≤ min ε 1 := le_min hε' h1
  have e : (2 : ℚ) ^ (-((ℓ + 3 : ℕ) : ℤ)) = 1 / (2 : ℚ) ^ ℓ / 8 := by
    rw [zpow_neg, zpow_natCast, pow_add]; norm_num; ring
  rw [e, zeroSumDelta]
  linarith

/-- `valueOutputBits δ ≤ ℓ + 3`. -/
theorem valueOutputBits_le {ε : ℚ} (hε : 0 < ε) {ℓ : ℕ}
    (hℓ : (InputNumber.binary ε).bitSize ≤ ℓ) : valueOutputBits (zeroSumDelta ε) ≤ ℓ + 3 := by
  apply ceilLog₂_le
  have h := zeroSumDelta_ge hε hℓ
  have hp := zeroSumDelta_pos hε
  rw [one_div, inv_le_comm₀ hp (by positivity), ← zpow_natCast, ← zpow_neg]
  exact h

theorem bitSize_delta_div_three {ε : ℚ} (_hε : 0 < ε) :
    (InputNumber.binary (zeroSumDelta ε / 3)).bitSize ≤ (InputNumber.binary ε).bitSize + 8 := by
  unfold zeroSumDelta
  rcases le_total ε 1 with h | h
  · rw [min_eq_left h]
    have hb := bitSize_binary_le_of_eq (q := ε / 8 / 3) ε.num (24 * ε.den)
      (by have := ε.den_ne_zero; omega)
      (by conv_lhs => rw [← Rat.num_div_den ε]
          push_cast; ring)
      (A := ε.num.natAbs.size) (B := ε.den.size + 5) (natAbs_num_lt ε)
      (by
        have := Nat.lt_size_self ε.den
        rw [pow_add]
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        have : (24 : ℤ).natAbs = 24 := rfl
        rw [this]; omega)
    rw [bitSize_binary_eq] at hb ⊢
    rw [bitSize_binary_eq]
    omega
  · rw [min_eq_right h]
    have hb := bitSize_binary_le_of_eq (q := (1 : ℚ) / 8 / 3) 1 24 (by norm_num) (by norm_num)
      (A := 1) (B := 5) (by norm_num) (by norm_num)
    omega

/-- Every reward of the represented game is bounded by `2^gameSize`. -/
theorem abs_reward_le (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (hRep : G.Represents game)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    ∀ q ∈ game.rewards, |(q : ℝ)| ≤ 2 ^ G.gameSize := by
  intro q hq
  obtain ⟨r, hr⟩ := (hRep.2.2.1 q).1 hq
  obtain ⟨q', hq'⟩ := hrew r
  have hv : (G.reward r).value = q' := by rw [hq']; rfl
  have hsz := G.reward_bitSize_le_gameSize r
  rw [hq', bitSize_binary_eq] at hsz
  have hlt : q'.num.natAbs < 2 ^ G.gameSize :=
    (natAbs_num_lt q').trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have habs : |q'| ≤ q'.num.natAbs := by
    have hdpos : (0 : ℚ) < q'.den := by exact_mod_cast q'.den_pos
    calc |q'| = |(q'.num : ℚ)| / q'.den := by
          conv_lhs => rw [← Rat.num_div_den q']
          rw [abs_div, abs_of_pos hdpos]
      _ ≤ |(q'.num : ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q'.den_pos)
      _ = q'.num.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have : |q'| ≤ (2 : ℚ) ^ G.gameSize := habs.trans (by exact_mod_cast hlt.le)
  rw [← hr, hv]
  have := (Rat.cast_le (K := ℝ)).mpr this
  push_cast at this
  exact this

/-- The output length: rounding a value of magnitude at most `2^ℓ + 1` to `t` bits. -/
theorem bitSize_valueOutput_le {δ w : ℚ} {ℓ : ℕ} (hw : |w| ≤ 2 ^ ℓ + 1) :
    (valueOutput δ w).bitSize ≤ ℓ + 2 * valueOutputBits δ + 4 := by
  set t := valueOutputBits δ
  change 2 + (⌊w * (2 : ℚ) ^ t⌋).natAbs.size + t ≤ _
  have hx : |w * (2 : ℚ) ^ t| ≤ (2 ^ ℓ + 1) * 2 ^ t := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ t)]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hfl : |((⌊w * (2 : ℚ) ^ t⌋ : ℤ) : ℚ)| ≤ (2 ^ ℓ + 1) * 2 ^ t + 1 := by
    have h1 := Int.floor_le (w * (2 : ℚ) ^ t)
    have h2 := Int.lt_floor_add_one (w * (2 : ℚ) ^ t)
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have hlt : (⌊w * (2 : ℚ) ^ t⌋).natAbs < 2 ^ (ℓ + t + 2) := by
    have : ((⌊w * (2 : ℚ) ^ t⌋).natAbs : ℚ) < 2 ^ (ℓ + t + 2) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      refine hfl.trans_lt ?_
      have h2 : (1 : ℚ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℚ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
      rw [pow_add, pow_add]
      nlinarith
    exact_mod_cast this
  have := Nat.size_le.mpr hlt
  omega

/-- The discount hazard meets a threshold `2^(-j·N)` once `j·N ≤ 2^Q`. -/
theorem hazard_le {Q j N : ℕ} (h : j * N ≤ 2 ^ Q) :
    ((discountHazard Q : ℚ) : ℝ) ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ N := by
  have h1 : ((discountHazard Q : ℚ) : ℝ) ≤ ((discountWeight Q : ℚ) : ℝ) := by
    exact_mod_cast discountHazard_le_weight Q
  refine h1.trans ?_
  rw [discountWeight, Rat.cast_zpow, Rat.cast_ofNat, ← zpow_natCast, ← zpow_mul]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have : ((j * N : ℕ) : ℤ) ≤ ((2 ^ Q : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this ⊢
  linarith

end Numerics

/-- The payoff of the absorbing game is bounded by any bound on the rewards. -/
theorem abs_payoff_le {states actions signals rewards entries : ℕ}
    (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (h : Game 2 (Fin (states + entries)) (Fin actions) (Fin signals)) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH : (G.discountInput Q).Represents h)
    (σ : FMProfile 2 (Fin actions) (Fin signals)) (B : ℝ)
    (hB : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ B) : |h.payoff σ 0| ≤ B := by
  rw [← h.play_payoff_eq_payoff σ 0, discount_playPayoff G game h Q hv hRep hH]
  exact abs_discPlay_expected_le game _ (hazard_pos_real Q) (hazard_lt_one_real Q) _ B hB

/-- The payoff of the absorbing game with a fresh initial signal is bounded by any bound on the
rewards. -/
theorem abs_payoff_le_fresh {states actions signals rewards entries : ℕ}
    (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (h : Game 2 (Fin (states + entries)) (Fin actions) (Fin (signals + 1))) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH : (G.discountInputFresh Q).Represents h)
    (σ : FMProfile 2 (Fin actions) (Fin (signals + 1))) (B : ℝ)
    (hB : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ B) : |h.payoff σ 0| ≤ B := by
  rw [← h.play_payoff_eq_payoff σ 0, discount_playPayoff_fresh G game h Q hv hRep hH]
  exact abs_discPlay_expected_le game _ (hazard_pos_real Q) (hazard_lt_one_real Q) _ B hB

/-! ### Polynomial arithmetic for the constants -/

theorem pow_le_two_pow_mul (m a : ℕ) : m ^ a ≤ 2 ^ (m * a) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le a

/-- The exponent budget: `j + g + 3 + m·C·n² ≤ (C+16)(L+1)^7`. -/
theorem exponent_budget {L g m C n : ℕ} (hg : g ≤ L) (hm : m ≤ L + 2) (hn : n ≤ L ^ 6) :
    (L + 4) + (g + 3) + m * (C * n) ≤ (C + 16) * (L + 1) ^ 7 := by
  have h1 : L + 1 ≤ (L + 1) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h2 : (L + 2) * L ^ 6 ≤ (L + 1) ^ 7 := by
    have : L ^ 6 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) _
    have h3 : (L + 1) ^ 7 = (L + 1) ^ 6 * (L + 1) := by ring
    have h4 : L ^ 6 * (L + 2) ≤ (L + 1) ^ 6 * (L + 1) := by
      have h5 : L ^ 6 * (L + 2) = L ^ 6 * (L + 1) + L ^ 6 := by ring
      have h6 : (L + 1) ^ 6 = L ^ 6 + ((L + 1) ^ 6 - L ^ 6) := by omega
      have h7 : L ^ 6 ≤ ((L + 1) ^ 6 - L ^ 6) * (L + 1) := by
        have : L ^ 6 + L ^ 5 ≤ (L + 1) ^ 6 := by
          have : (L + 1) ^ 6 = L ^ 6 + 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 + 15 * L ^ 2 +
              6 * L + 1 := by ring
          omega
        have h8 : L ^ 5 ≤ (L + 1) ^ 6 - L ^ 6 := by omega
        calc L ^ 6 = L ^ 5 * L := by ring
          _ ≤ L ^ 5 * (L + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := Nat.mul_le_mul_right _ h8
      calc L ^ 6 * (L + 2) = L ^ 6 * (L + 1) + L ^ 6 := h5
        _ ≤ L ^ 6 * (L + 1) + ((L + 1) ^ 6 - L ^ 6) * (L + 1) := by omega
        _ = (L ^ 6 + ((L + 1) ^ 6 - L ^ 6)) * (L + 1) := by ring
        _ = _ := by rw [← h6]
    rw [h3, mul_comm]; exact h4
  have h9 : m * (C * n) ≤ C * (L + 1) ^ 7 := by
    calc m * (C * n) = C * (m * n) := by ring
      _ ≤ C * ((L + 2) * L ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hn)
      _ ≤ C * (L + 1) ^ 7 := Nat.mul_le_mul_left _ h2
  have h10 : (L + 4) + (g + 3) ≤ 16 * (L + 1) ^ 7 := by omega
  calc (L + 4) + (g + 3) + m * (C * n) ≤ 16 * (L + 1) ^ 7 + C * (L + 1) ^ 7 := by omega
    _ = (C + 16) * (L + 1) ^ 7 := by ring

/-- `x ≤ K y^a` gives `c x^e ≤ c K^e y^(a e)`. -/
theorem poly_compose {x y K a c e : ℕ} (h : x ≤ K * y ^ a) :
    c * x ^ e ≤ c * K ^ e * y ^ (a * e) := by
  calc c * x ^ e ≤ c * (K * y ^ a) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = c * K ^ e * y ^ (a * e) := by rw [mul_pow, ← pow_mul]; ring

/-! ### Corollary 8.6 -/

/-- **Corollary 8.6** -/
theorem corollary_8_6 (hQE : Hypotheses.QuantifierEliminationBound)
    (hSP : Hypotheses.SamplePointBound) : Statements.corollary_8_6_stmt := by
  classical
  obtain ⟨c7, e7, h7⟩ := Sec7.lemma_7_15_nash hQE hSP 2
  let C : ℕ := if hG : Hypotheses.GilletteDiscountRate then hG.rate.choose else 0
  set cQ : ℕ := C + 16 with hcQ
  set K : ℕ := 1024 * (cQ + 2) ^ 6 + 1024 with hK
  set c : ℕ := 100 + c7 * (K + 1) ^ e7 with hc
  set e : ℕ := 42 * e7 + 7 with he
  refine ⟨cQ, 7, c, e, ?_⟩
  intro states actions signals rewards entries G game ε one L δ Q H u u' val
  have hone : one = fun _ => 1 := rfl
  have hLdef : L = G.inputSize one ![InputNumber.binary ε] := rfl
  have hQdef : Q = cQ * (L + 1) ^ 7 := rfl
  have hudef : u = c * (L + 1) ^ e := rfl
  have hu'def : u' = c * (L + u + 1) ^ e := rfl
  have hδdef : δ = zeroSumDelta ε := rfl
  have hHdef : H = G.discountInputFresh Q := rfl
  have hvaldef : val = value game := rfl
  clear_value val u' u H Q δ L
  subst hHdef
  have hsum1 : (List.ofFn fun i : Fin 2 => 1 + one i).sum = 4 := by
    rw [hone]; simp [List.ofFn_succ]
  have hLsplit : L = G.gameSize + 4 + (InputNumber.binary ε).bitSize := by
    rw [hLdef, inputSize_single, hsum1]
  have hgs := le_gameSize G
  have hgsL : G.gameSize ≤ L := by omega
  have hεL : (InputNumber.binary ε).bitSize ≤ L := by omega
  have hprecL : G.precision ≤ L := by
    have : G.precision ≤ G.gameSize := by unfold GameInput.gameSize; omega
    omega
  have hstL : states ≤ L := by
    have : states ≤ G.gameSize := by unfold GameInput.gameSize; omega
    omega
  have hL1 : L + 1 ≤ (L + 1) ^ 7 := Nat.le_self_pow (by norm_num) _
  have hQL : L + 1 ≤ Q := by
    rw [hQdef]; calc L + 1 ≤ (L + 1) ^ 7 := hL1
      _ ≤ cQ * (L + 1) ^ 7 := Nat.le_mul_of_pos_left _ (by omega)
  have hprec : G.precision ≤ 2 ^ Q + 1 := by
    have := Nat.lt_two_pow_self (n := Q); omega
  have hc100 : 100 ≤ c := by omega
  have hu1 : 1 ≤ u := by
    have : 0 < c * (L + 1) ^ e := Nat.mul_pos (by omega) (by positivity)
    omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ e := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  set Y := L + u' + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hYe : 100 * Y ^ 7 ≤ c * Y ^ e :=
    Nat.mul_le_mul hc100 (Nat.pow_le_pow_right hY1 (by omega))
  have hY6 : Y ^ 6 ≤ Y ^ 7 := Nat.pow_le_pow_right hY1 (by omega)
  have hYY : Y ≤ Y ^ 6 := Nat.le_self_pow (by omega) _
  have hsum := strategyBits_sum_le actions (signals + 1) one u Y (by omega) (by omega)
    (fun i => by rw [hone]; omega) (by omega) (by omega) hY1
  have hsum' := strategyBits_sum_le actions (signals + 1) one u' Y (by omega) (by omega)
    (fun i => by rw [hone]; omega) (by omega) (by omega) hY1
  have hLe : L + 1 ≤ (L + 1) ^ e := Nat.le_self_pow (by omega) _
  have hcLe : 100 * (L + 1) ≤ c * (L + 1) ^ e := Nat.mul_le_mul hc100 hLe
  refine ⟨hprec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have h := fun i => exists_encoding_fits (hσ i) (le_refl u)
    choose enc hfit using h
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.profileBits
    have hb := fun i => ApproxSearch.bitSize_le_strategyBits (enc i) (hσ i).1 (hfit i)
    simp only [Fintype.card_fin] at hb
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    omega
  · intro i τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.deviationBits
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simp only [Fintype.card_fin] at hb
    have := Finset.single_le_sum
      (f := fun i => ApproxSearch.strategyBits actions (signals + 1) (one i) u')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · unfold ApproxSearch.profileBits
    omega
  · unfold ApproxSearch.deviationBits
    have : (2 : ℕ).size = 2 := by decide
    omega
  · rcases lt_or_ge 0 ε with hε0 | hε0
    · have : valueOutputBits δ ≤ L + 3 := hδdef ▸ valueOutputBits_le hε0 hεL
      omega
    · have hz : valueOutputBits δ = 0 := by
        have hδ0 : zeroSumDelta ε ≤ 0 := by
          unfold zeroSumDelta; have := min_le_left ε 1; linarith
        have h1 : 1 / zeroSumDelta ε ≤ 1 := by
          rw [one_div]; exact (inv_nonpos.2 hδ0).trans (by norm_num)
        rw [hδdef]
        unfold valueOutputBits ApproxPrecision.ceilLog₂
        simp only [h1, ↓reduceIte]
      omega
  · intro hSh _hMN hG hv hanr hRep hPI hZS hrew hact hε
    have hent := entries_pos G hv hact
    have hHv := valid_discountInputFresh G Q hv
    have hHanr := hasANR_discountInputFresh G Q hanr hprec hent
    obtain ⟨h, hH⟩ := (G.discountInputFresh Q).exists_represents hHv
    have hrewH : ∀ r, ∃ q, (G.discountInputFresh Q).reward r = InputNumber.binary q := hrew
    have hδ0 : 0 < δ := hδdef ▸ zeroSumDelta_pos hε
    have hδ1 : δ ≤ 1 / 8 := hδdef ▸ zeroSumDelta_le_one
    have hδε : δ ≤ ε / 8 := hδdef ▸ zeroSumDelta_le
    have hδlow : (2 : ℚ) ^ (-((L + 3 : ℕ) : ℤ)) ≤ δ := hδdef ▸ zeroSumDelta_ge hε hεL
    have hδ3 : 0 < δ / 3 := by positivity
    have hδ3' : δ / 3 < 1 / 2 := by linarith
    -- the input length of `H`
    set LH := (G.discountInputFresh Q).inputSize one ![InputNumber.binary (δ / 3)] with hLH
    have hLHle : LH + 1 ≤ K * (L + 1) ^ 42 := by
      have e1 : LH = (G.discountInputFresh Q).gameSize + 4 + (InputNumber.binary (δ / 3)).bitSize := by
        rw [hLH, inputSize_single, hsum1]
      have e2 := gameSize_discountInputFresh_le' G Q
      have e3 := hδdef ▸ bitSize_delta_div_three hε
      have e4 : G.gameSize + Q + 1 ≤ (cQ + 2) * (L + 1) ^ 7 := by
        have : (cQ + 2) * (L + 1) ^ 7 = cQ * (L + 1) ^ 7 + 2 * (L + 1) ^ 7 := by ring
        rw [hQdef]; omega
      have e5 : (G.gameSize + Q + 1) ^ 6 ≤ (cQ + 2) ^ 6 * (L + 1) ^ 42 := by
        calc (G.gameSize + Q + 1) ^ 6 ≤ ((cQ + 2) * (L + 1) ^ 7) ^ 6 := Nat.pow_le_pow_left e4 _
          _ = (cQ + 2) ^ 6 * (L + 1) ^ 42 := by rw [mul_pow, ← pow_mul]
      have e6 : L + 1 ≤ (L + 1) ^ 42 := Nat.le_self_pow (by norm_num) _
      have e7 : K * (L + 1) ^ 42 = 1024 * ((cQ + 2) ^ 6 * (L + 1) ^ 42) + 1024 * (L + 1) ^ 42 := by
        rw [hK]; generalize (L + 1) ^ 42 = X; ring
      rw [e7]
      omega
    have hu7 : c7 * (LH + 1) ^ e7 ≤ u := by
      have := poly_compose (c := c7) (e := e7) hLHle
      rw [hudef]
      calc c7 * (LH + 1) ^ e7 ≤ c7 * K ^ e7 * (L + 1) ^ (42 * e7) := this
        _ ≤ c7 * (K + 1) ^ e7 * (L + 1) ^ (42 * e7) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) le_rfl
        _ ≤ c * (L + 1) ^ e := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    have hu'7 : c7 * (LH + u + 1) ^ e7 ≤ u' := by
      have hx : LH + u + 1 ≤ (K + 1) * (L + u + 1) ^ 42 := by
        have h1 : (L + 1) ^ 42 ≤ (L + u + 1) ^ 42 := Nat.pow_le_pow_left (by omega) _
        have h2 : u ≤ (L + u + 1) ^ 42 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_left K h1
        have h4 : (K + 1) * (L + u + 1) ^ 42 = K * (L + u + 1) ^ 42 + (L + u + 1) ^ 42 :=
          add_one_mul _ _
        omega
      have := poly_compose (c := c7) (e := e7) hx
      rw [hu'def]
      calc c7 * (LH + u + 1) ^ e7 ≤ c7 * (K + 1) ^ e7 * (L + u + 1) ^ (42 * e7) := this
        _ ≤ c * (L + u + 1) ^ e :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨hex, hall⟩ := h7 (states + entries) actions (signals + 1) rewards _ (G.discountInputFresh Q) h one (δ / 3) u u'
      hHv hHanr hH hrewH hδ3 hδ3' hu7 hu'7
    -- semantics
    obtain ⟨⟨σ0, hσ0⟩, hNE⟩ := nash_facts_fresh G game h Q hv hRep hH hZS hSh hPI hact
    set lam : ℝ := ((discountHazard Q : ℚ) : ℝ) with hlam
    have hl0 : 0 < lam := hazard_pos_real Q
    have hl1 : lam < 1 := hazard_lt_one_real Q
    have hgill : |valM game - valD game lam| ≤ (2 : ℝ) ^ (-((L + 4 : ℕ) : ℤ)) := by
      refine gillette_bound game G hG hv hRep hrew hact lam (L + 4) (by omega) hl0 hl1 ?_
      refine hazard_le ?_
      have hCdef : hG.rate.choose = C := by simp [C, hG]
      rw [hCdef]
      set m := max 2 actions with hm
      set n := (states * signals ^ 2) ^ 2 with hn
      have hmL : m ≤ L + 2 := by rw [hm]; omega
      have hsg : signals ≤ L := by omega
      have hnL : n ≤ L ^ 6 := by
        rw [hn]
        calc (states * signals ^ 2) ^ 2 ≤ (L * L ^ 2) ^ 2 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul hstL (Nat.pow_le_pow_left hsg _)) _
          _ = L ^ 6 := by ring
      have hb := exponent_budget (C := C) hgsL hmL hnL
      calc (L + 4) * (zsTau G.gameSize * m ^ (C * n))
          ≤ 2 ^ (L + 4) * (2 ^ (G.gameSize + 3) * 2 ^ (m * (C * n))) :=
            Nat.mul_le_mul (Nat.lt_two_pow_self).le
              (Nat.mul_le_mul le_rfl (pow_le_two_pow_mul m _))
        _ = 2 ^ ((L + 4) + (G.gameSize + 3) + m * (C * n)) := by rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by rw [hQdef]; exact hb)
    have hveq : val = valM game := hvaldef.trans (value_eq_valM' game hPI hact)
    have hBrew := abs_reward_le G game hRep hrew
    refine ⟨h, hH, hex, fun eval heval => ⟨?_, fun σ hacc => ?_⟩⟩
    · refine (hall eval heval).2 ⟨σ0, hσ0.1, fun σ' h' j hj => ?_⟩
      have := hσ0.2 σ' h' j hj
      have : (0 : ℝ) ≤ ((δ / 3 : ℚ) : ℝ) := by exact_mod_cast hδ3.le
      linarith
    · have hNEσ := (hall eval heval).1 σ hacc
      have hw := hNE σ _ hNEσ
      have hup := heval σ 0 (fun i => Or.inl (hacc.1 i))
      have hsound := Sec7.approx_evaluator_sound 2 _ actions (signals + 1) rewards _ (G.discountInputFresh Q) h (δ / 3)
        (max u u') σ 0 (eval σ 0) hHv hHanr hH hrewH hδ3 hδ3' hup
      set w := eval σ 0 with hwdef
      set t := valueOutputBits δ with htdef
      have hfl := floorTo_value t w
      have ht : 1 / (2 : ℚ) ^ t ≤ δ := by
        have h1 := le_two_pow_ceilLog₂ (1 / δ)
        change 1 / δ ≤ 2 ^ t at h1
        have h2 := (div_le_iff₀ hδ0).mp h1
        rw [div_le_iff₀ (by positivity)]
        linarith
      have htL : t ≤ L + 3 := by rw [htdef, hδdef]; exact valueOutputBits_le hε hεL
      have hP := abs_payoff_le_fresh G game h Q hv hRep hH σ _ hBrew
      have hgL : (2 : ℝ) ^ G.gameSize ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hgsL
      constructor
      · apply le_trans (bitSize_valueOutput_le (ℓ := L) ?_)
        · omega
        · have h1 : |(w : ℝ)| ≤ 2 ^ L + 1 := by
            have := hsound.1; have := hsound.2
            have : ((δ / 3 : ℚ) : ℝ) / 3 ≤ 1 := by
              have : ((δ / 3 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (by linarith : δ / 3 ≤ 1)
              linarith
            rw [abs_le] at hP ⊢
            constructor <;> linarith
          exact_mod_cast h1
      · -- the error budget
        have e1 : ((valueOutput δ w).value : ℝ) ≤ w := by exact_mod_cast hfl.1
        have e2 : (w : ℝ) - δ < (valueOutput δ w).value := by
          have : w - δ < (valueOutput δ w).value := by
            have := hfl.2
            change w - 1 / 2 ^ t < (valueOutput δ w).value at this
            linarith
          exact_mod_cast this
        have e3 : (2 : ℝ) ^ (-((L + 4 : ℕ) : ℤ)) ≤ δ / 2 := by
          have : (2 : ℝ) ^ (-((L + 3 : ℕ) : ℤ)) ≤ δ := by
            have := (Rat.cast_le (K := ℝ)).mpr hδlow
            push_cast at this
            exact this
          have h2 : (2 : ℝ) ^ (-((L + 4 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((L + 3 : ℕ) : ℤ)) / 2 := by
            rw [eq_div_iff (by norm_num), show -((L + 4 : ℕ) : ℤ) = -((L + 3 : ℕ) : ℤ) - 1 by
              push_cast; ring, zpow_sub₀ (by norm_num), zpow_one, div_mul_cancel₀ _ (by norm_num)]
          rw [h2]; linarith
        have e4 : (δ : ℝ) ≤ ε / 8 := by exact_mod_cast hδε
        have hw' : |h.payoff σ 0 - valD game lam| ≤ δ := by
          have : (3 : ℝ) * ((δ / 3 : ℚ) : ℝ) = δ := by push_cast; ring
          rw [← this]; exact hw
        have hs1 := hsound.1
        have hs2 := hsound.2
        have hδ3c : ((δ / 3 : ℚ) : ℝ) / 3 = (δ : ℝ) / 9 := by push_cast; ring
        rw [hδ3c] at hs2
        rw [hveq]
        rw [abs_le] at hgill hw'
        rw [abs_lt]
        have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
        constructor <;> linarith

end FMS.Sec8.ZeroSum

end
