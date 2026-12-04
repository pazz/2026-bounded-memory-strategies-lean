module

public import FMS.Sec8.Memoryless
public import FMS.Sec8.Tail
public import FMS.Defs.Applications.Discount

/-!
# Corollary 8.8: the two semantic steps

the proof of Corollary 8.8, for a two-player perfect-information game whose signals reveal
the public observation (`SignalRevealsPublicObservation`), with the liminf objective of player 1
on plays (`liminfObj`).

* `guarantee_min_liminf` ("Fixing `σ` yields a finite MDP for player 2 ... Pure memoryless
  strategies are optimal in it [CH2008]"): if a memoryless `σ` guarantees `c` against every
  memoryless opponent, it guarantees `c` against every behavioural opponent. Player 2's response
  MDP maximises the expected limsup of `-r`, and `Hypotheses.FiniteLimsupMDP` gives a pure
  stationary optimum, realised by a memoryless strategy through the signal decoder.
* `exists_memoryless_near_value` ("By [Sec1998, Theorem 4.16], player 1 has a memoryless strategy
  that guarantees `val(G) - ε`"): Secchi's theorem is stated for the minimiser of a limsup of
  state rewards. We apply it to the public game with the players swapped
  (`ObservedGame.swapPlayers`) and the state reward `-r`, read from the current signal through the
  perfect-information decoder (the signal reveals the last reward vector). Its upper value is at
  most `-val(G)` (`upperValue_swap_le`), so the stationary witness, read as a memoryless strategy
  of player 1, guarantees `val(G) - ε` against every behavioural strategy of player 2.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Liminf

open MeasureTheory ProbabilityTheory Filter
open FMS.ObservedGame

/-! ### Real liminf and limsup of bounded sequences -/

theorem liminf_eq_neg_limsup_neg {u : ℕ → ℝ} {B : ℝ} (hB : ∀ t, |u t| ≤ B) :
    liminf u atTop = -limsup (fun t => -u t) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun t => -u t) :=
    isBoundedUnder_of ⟨B, fun t => by have := (abs_le.1 (hB t)).1; show -u t ≤ B; linarith⟩
  have hc : IsCoboundedUnder (· ≤ ·) atTop (fun t => -u t) :=
    (isBoundedUnder_of ⟨-B, fun t => by have := (abs_le.1 (hB t)).2; show -B ≤ -u t; linarith⟩ :
      IsBoundedUnder (· ≥ ·) atTop (fun t => -u t)).isCoboundedUnder_le
  have h := Antitone.map_limsup_of_continuousAt (F := atTop) (f := fun x : ℝ => -x)
    (fun x y hxy => neg_le_neg hxy) (fun t => -u t) continuous_neg.continuousAt hb hc
  simp only [Function.comp_def, neg_neg] at h
  rw [h]

theorem abs_liminf_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ t, |u t| ≤ B) : |liminf u atTop| ≤ B := by
  have hb : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of ⟨B, fun t => (abs_le.1 (hB t)).2⟩
  have hb' : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of ⟨-B, fun t => (abs_le.1 (hB t)).1⟩
  rw [abs_le]
  constructor
  · exact le_liminf_of_le hb.isCoboundedUnder_ge (Eventually.of_forall fun t => (abs_le.1 (hB t)).1)
  · exact (liminf_le_limsup hb hb').trans
      (limsup_le_of_le hb'.isCoboundedUnder_le (Eventually.of_forall fun t => (abs_le.1 (hB t)).2))

/-! ### The objective -/

variable {S A Sig : Type} [Fintype S] [Fintype A] [Fintype Sig] (game : Game 2 S A Sig)

/-- Player 1's liminf objective on plays. -/
noncomputable def liminfObj : (ℕ → game.Step) → ℝ :=
  fun ω => liminf (fun t => (((ω t).reward 0 : ℚ) : ℝ)) atTop

theorem measurable_liminfObj : Measurable (liminfObj game) :=
  Measurable.liminf fun t => measurable_rewardAt game 0 t

/-- Player 1's reward on a label of the public game. -/
def r0 : (Fin 2 → game.rewards) → ℝ := fun l => ((l 0 : ℚ) : ℝ)

/-- A bound on all rewards. -/
noncomputable def rB : ℝ := ∑ q ∈ game.rewards, |(q : ℝ)|

theorem abs_reward_le (q : game.rewards) : |((q : ℚ) : ℝ)| ≤ rB game := by
  unfold rB
  exact Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) q.2

theorem abs_liminfObj_le (ω : ℕ → game.Step) : |liminfObj game ω| ≤ rB game :=
  abs_liminf_le fun _ => abs_reward_le game _

theorem abs_rewardAt_r0_le {L' : Type} (g : L' → Fin 2 → game.rewards) {X : Type} {U : Fin 2 → Type}
    [∀ i, Fintype (U i)] (ω : Trace X U L') (t : ℕ) :
    |rewardAt (fun l => r0 game (g l)) ω t| ≤ rB game := by
  unfold rewardAt
  rcases (ω (t + 1)).2 with _ | ⟨a, l⟩
  · simp only [Option.map_none, Option.getD_none, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact abs_reward_le game _

/-- The liminf objective in the public game. -/
theorem playObj_eq_obs [Nonempty game.Step] (ρ : HistoryProfile 2 A Sig) :
    game.playExpectedObjective (liminfObj game) ρ =
      game.asObserved.expected (game.toProfile ρ) game.asObserved.start
        (liminfObjective (r0 game)) := by
  rw [game.playExpectedObjective_eq_obs ρ _ (measurable_liminfObj game)]
  unfold expected
  refine integral_congr_ae ?_
  filter_upwards [ZeroSum.ae_some game.asObserved (game.toProfile ρ)] with ω hω
  simp only [Function.comp_apply, liminfObj, liminfObjective]
  congr 1; funext t
  obtain ⟨⟨a, l⟩, hal⟩ := hω t
  simp only [rewardAt, hal, Option.map_some, Option.getD_some]
  rw [Game.playOfTrace, game.recOfNode_of_eq hal]
  rfl

/-! ### Player 2's response MDP -/

/-- Player 1's liminf objective in the response MDP of player 2 is minus the limsup of `-r`. -/
theorem expected_response_liminf {X : Type} [Fintype X] {L : Type} [Fintype L]
    (G : ObservedGame 2 X (fun _ => A) L) (P : Stationary X (fun _ : Fin 2 => A))
    (q : Policy X (fun _ : Fin 2 => A) L 1) (x : X) (r : L → ℝ) {B : ℝ}
    (hB : ∀ l, |r l| ≤ B) (hB0 : 0 ≤ B) :
    G.expected (Function.update (stationaryProfile P) 1 q) x (liminfObjective r) =
      -(G.response P 1).expected (respPolicy 1 q) x
        (limsupObjective fun lab : (Fin 2 → A) × L => -r lab.2) := by
  rw [G.expected_response_comp 1 P q x (liminfObjective r)
    (Measurable.liminf fun t => ObservedGame.measurable_rewardAt r t)]
  unfold expected
  rw [← integral_neg]
  congr 1
  funext ω
  simp only [liminfObjective, limsupObjective]
  have hrw : ∀ t, rewardAt r (fun t => respNode (A := fun _ : Fin 2 => A) 1 (ω t)) t =
      -rewardAt (fun lab : (Fin 2 → A) × L => -r lab.2) ω t := by
    intro t
    rw [rewardAt_respNode]
    unfold rewardAt
    rcases (ω (t + 1)).2 with _ | al <;> simp
  rw [show rewardAt r (fun t => respNode (A := fun _ : Fin 2 => A) 1 (ω t)) =
    fun t => -rewardAt (fun lab : (Fin 2 → A) × L => -r lab.2) ω t from funext hrw]
  have hb : ∀ t, |-rewardAt (fun lab : (Fin 2 → A) × L => -r lab.2) ω t| ≤ B := by
    intro t
    rw [abs_neg]
    unfold rewardAt
    rcases (ω (t + 1)).2 with _ | al
    · simpa using hB0
    · simpa using hB al.2.2
  rw [liminf_eq_neg_limsup_neg hb]
  simp only [neg_neg]

open Classical in
/-- **Memoryless opponents suffice for the liminf guarantee** (CH2008). -/
theorem guarantee_min_liminf (hL : Hypotheses.FiniteLimsupMDP)
    (hSR : game.SignalRevealsPublicObservation) [Nonempty A] (σ : FMStrategy A Sig)
    (hσ : σ.IsMemoryless) (c : ℝ)
    (h : ∀ η : FMStrategy A Sig, η.IsMemoryless →
      c ≤ game.playExpectedObjective (liminfObj game) ![σ.toHistoryStrategy, η.toHistoryStrategy]) :
    ∀ η : HistoryStrategy A Sig,
      c ≤ game.playExpectedObjective (liminfObj game) ![σ.toHistoryStrategy, η] := by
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
      rw [Function.update_of_ne (by decide), ZeroSum.stationary_of_memoryless game σ hσ, hPdef]
      rfl
    · simp
  have hB0 : 0 ≤ rB game := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ l, |r0 game l| ≤ rB game := fun l => abs_reward_le game _
  obtain ⟨d, hd⟩ := hL.optimal (S × (Fin 2 → Sig)) A ((Fin 2 → A) × (Fin 2 → game.rewards))
    (game.asObserved.response P 1) (fun lab => -r0 game lab.2)
  set qd : Game.OPolicy game 1 := fun _ y => Distr.dirac (d y) with hqd
  obtain ⟨ηd, hηdef⟩ : ∃ ηd, ηd = ZeroSum.diracMemoryless (decS 1) d := ⟨_, rfl⟩
  have hηm : ηd.IsMemoryless := hηdef ▸ ZeroSum.diracMemoryless_isMemoryless _ _
  have hlaw : game.asObserved.playLaw (Function.update (stationaryProfile P) 1
        (game.toPolicy 1 ηd.toHistoryStrategy)) game.asObserved.start =
      game.asObserved.playLaw (Function.update (stationaryProfile P) 1 qd)
        game.asObserved.start := by
    refine game.playLaw_congr _ _ fun n ω hr i => ?_
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self]
      rw [ZeroSum.stationary_of_memoryless game ηd hηm, hηdef]
      change Distr.dirac (d (decS 1 ((ω n).1.2 1))) = Distr.dirac (d (ω n).1)
      rw [ZeroSum.decS_reach game decS hS0 hS 1 n ω hr]
  have hkey : ∀ q : Game.OPolicy game 1,
      game.asObserved.expected (Function.update (stationaryProfile P) 1 q) game.asObserved.start
          (liminfObjective (r0 game)) =
        -(game.asObserved.response P 1).expected (respPolicy 1 q) game.asObserved.start
          (limsupObjective fun lab => -r0 game lab.2) :=
    fun q => expected_response_liminf game.asObserved P q _ (r0 game) hB hB0
  have hηd : game.playExpectedObjective (liminfObj game)
        ![σ.toHistoryStrategy, ηd.toHistoryStrategy] =
      game.asObserved.expected (Function.update (stationaryProfile P) 1 qd)
        game.asObserved.start (liminfObjective (r0 game)) := by
    rw [playObj_eq_obs, game.toProfile_pair, hprof]
    unfold expected
    rw [hlaw]
  intro η
  have h1 := h ηd hηm
  rw [hηd] at h1
  refine h1.trans ?_
  rw [playObj_eq_obs, game.toProfile_pair, hprof, hkey, hkey]
  have h2 := hd game.asObserved.start (respPolicy 1 (game.toPolicy 1 η))
  have e : respPolicy 1 qd = stationaryProfile (fun _ s => Distr.dirac (d s)) := rfl
  rw [e]
  linarith

end FMS.Sec8.Liminf

end
