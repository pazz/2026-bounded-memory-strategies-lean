module

public import FMS.Sec8.LiminfMDP

/-!
# Corollary 8.8: Secchi's stationary strategies

The proof of Corollary 8.8: "By [Sec1998, Theorem 4.16], player 1 has a memoryless strategy
that guarantees `val(G) - ε/4 ≥ θ - ε/4` against all player 2 strategies."

`Hypotheses.SecchiStationaryLimsup` is stated for the second player of a fully observed game who
minimises the expected limsup of a state reward. We apply it to the public game `game.asObserved`
with the players swapped (`ObservedGame.swapPlayers`) and the state reward
`rH (s, t) = -c[0]`, where `c` is the reward vector that the perfect-information decoder reads
from the signal `t 0`. On almost every play the state at time `t + 1` carries the reward of
stage `t`, so the limsup of `rH` is minus the liminf of player 1's rewards.

* `playLaw_swap`: the play law of the swapped game is the image of the play law of the original
  game under swapping the action vectors, with the policies read through the swap.
* `upperValue_swap_le`: the upper value of the swapped game is at most `-val(G)`.
* `exists_memoryless_near_value`: a memoryless strategy of player 1 guaranteeing `val(G) - ε`
  against every behavioural strategy of player 2.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Liminf

open MeasureTheory ProbabilityTheory Filter
open FMS.ObservedGame

/-! ### Swapping the players of a public game -/

section Swap

variable {X U L : Type} [Fintype X] [Fintype U] [Fintype L]

/-- The action vector with the two players exchanged. -/
def swapA (a : Fin 2 → U) : Fin 2 → U := fun i => a i.rev

@[simp] theorem swapA_swapA (a : Fin 2 → U) : swapA (swapA a) = a := by
  funext i; simp [swapA]

/-- A node with the action vector swapped. -/
def swapNode (nd : Node X (fun _ : Fin 2 => U) L) : Node X (fun _ : Fin 2 => U) L :=
  (nd.1, nd.2.map fun al => (swapA al.1, al.2))

/-- A past with the action vectors swapped. -/
def swapPast (h : Past X (fun _ : Fin 2 => U) L) : Past X (fun _ : Fin 2 => U) L :=
  h.map fun e => (e.1, swapA e.2.1, e.2.2)

@[simp] theorem swapPast_swapPast (h : Past X (fun _ : Fin 2 => U) L) :
    swapPast (swapPast h) = h := by
  unfold swapPast
  rw [List.map_map]
  conv_rhs => rw [← List.map_id h]
  refine List.map_congr_left fun e _ => ?_
  simp

/-- A policy read through the swap. -/
def swapPol {i : Fin 2} (j : Fin 2) (q : Policy X (fun _ : Fin 2 => U) L i) :
    Policy X (fun _ : Fin 2 => U) L j := fun h x => q (swapPast h) x

@[simp] theorem swapPol_swapPol {i : Fin 2} (j l : Fin 2) (q : Policy X (fun _ : Fin 2 => U) L i) :
    swapPol l (swapPol j q) = q := by
  funext h x; simp [swapPol]

theorem pastOf_swapNode (n : ℕ) (ω : Trace X (fun _ : Fin 2 => U) L) :
    pastOf n (fun t => swapNode (ω t)) = swapPast (pastOf n ω) := by
  unfold pastOf swapPast
  rw [List.map_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  simp only [swapNode]
  rcases (ω (t + 1)).2 with _ | ⟨a, l⟩ <;> rfl

variable (G : ObservedGame 2 X (fun _ => U) L)

open Classical in
theorem next_swap (p : Policy X (fun _ : Fin 2 => U) L 0) (q : Policy X (fun _ : Fin 2 => U) L 1)
    (h : Past X (fun _ : Fin 2 => U) L) (x : X) :
    (G.next ![swapPol 0 q, swapPol 1 p] h x).image swapNode =
      G.swapPlayers.next ![p, q] (swapPast h) x := by
  ext z
  simp only [next, Distr.image_mix, Distr.image_image, Distr.mix_apply]
  refine Fintype.sum_equiv (Equiv.mk swapA swapA (fun a => swapA_swapA a) (fun a => swapA_swapA a))
    _ _ fun a => ?_
  simp only [Equiv.coe_fn_mk, Distr.independent_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, swapPol]
  have e0 : swapA a 0 = a 1 := rfl
  have e1 : swapA a 1 = a 0 := rfl
  rw [e0, e1]
  have ht : G.swapPlayers.trans x (swapA a) = G.trans x a := by
    change G.trans x (fun i => swapA a i.rev) = G.trans x a
    congr 1
    funext i; simp [swapA]
  rw [ht, mul_comm (q _ _ _)]
  rfl

open Classical in
/-- **Play laws of the swapped game.** -/
theorem playLaw_swap (p : Policy X (fun _ : Fin 2 => U) L 0)
    (q : Policy X (fun _ : Fin 2 => U) L 1) (x : X) :
    (G.playLaw ![swapPol 0 q, swapPol 1 p] x).map (fun ω t => swapNode (ω t)) =
      G.swapPlayers.playLaw ![p, q] x := by
  rw [playLaw_eq, playLaw_eq]
  refine FMS.Sec8.Traj.map_trajMeasure_of_nodewise _ (G.stageD _) _ (G.historyKernel_eq _) _
    (G.swapPlayers.stageD _) _ (G.swapPlayers.historyKernel_eq _) _ (fun y => ?_)
    (fun n ω _ y => ?_)
  · rw [Finset.sum_eq_single ((x, none))]
    · simp [swapNode, Distr.dirac, eq_comm]
    · intro b _ hb; simp [Distr.dirac, hb]
    · simp
  · have e1 := G.stageD_frestrictLe (![swapPol 0 q, swapPol 1 p]) n ω
    have e2 := G.swapPlayers.stageD_frestrictLe ![p, q] n (fun t => swapNode (ω t))
    change _ = G.swapPlayers.stageD _ n (Preorder.frestrictLe n fun t => swapNode (ω t)) y
    rw [e1, e2, pastOf_swapNode, ← next_swap, Distr.image_apply]
    rfl

theorem measurable_swapTrace :
    Measurable (fun (ω : Trace X (fun _ : Fin 2 => U) L) t => swapNode (ω t)) :=
  measurable_pi_iff.2 fun t => (measurable_of_countable swapNode).comp (measurable_pi_apply t)

/-- **Expectations in the swapped game.** -/
theorem expected_swap (p : Policy X (fun _ : Fin 2 => U) L 0)
    (q : Policy X (fun _ : Fin 2 => U) L 1) (x : X)
    (F : Trace X (fun _ : Fin 2 => U) L → ℝ) (hF : Measurable F) :
    G.swapPlayers.expected ![p, q] x F =
      G.expected ![swapPol 0 q, swapPol 1 p] x (fun ω => F fun t => swapNode (ω t)) := by
  unfold expected
  rw [← playLaw_swap, integral_map measurable_swapTrace.aemeasurable hF.aestronglyMeasurable]

end Swap

/-! ### Secchi's theorem on the swapped public game -/

section Secchi

variable {S A Sig : Type} [Fintype S] [Fintype A] [Fintype Sig] (game : Game 2 S A Sig)

/-- The state reward of the swapped game: minus player 1's reward, read from the signal. -/
noncomputable def rH (decP : Sig → (Fin 2 → A) × (Fin 2 → game.rewards) × S) :
    S × (Fin 2 → Sig) → ℝ :=
  fun x => -(((decP (x.2 0)).2.1 0 : ℚ) : ℝ)

theorem ae_reach (p : Game.OProfile game) :
    ∀ᵐ ω ∂game.asObserved.playLaw p game.asObserved.start, ∀ n, game.Reach n ω := by
  classical
  rw [game.asObserved.playLaw_eq]
  filter_upwards [FMS.Sec8.Traj.ae_good _
    (game.asObserved.stageD p) (game.asObserved.historyKernel p)
    (game.asObserved.historyKernel_eq p)] with ω hω n
  exact game.reach_of_good p (by convert hω n)

theorem limsup_rH_eq [Nonempty game.Step] (decP : Sig → (Fin 2 → A) × (Fin 2 → game.rewards) × S)
    (hP : ∀ s a c t s', 0 < game.trans s a (c, t, s') → ∀ j, decP (t j) = (a, c, s'))
    (ω : Game.OTrace game) (hr : ∀ n, game.Reach n ω) :
    limsupStateObjective (rH game decP) (fun t => swapNode (ω t)) =
      -liminfObj game (game.playOfTrace ω) := by
  unfold limsupStateObjective liminfObj
  have hseq : ∀ t, rH game decP (swapNode (ω (t + 1))).1 =
      -(((game.playOfTrace ω t).reward 0 : ℚ) : ℝ) := by
    intro t
    obtain ⟨a, l, hal, hpos⟩ := (hr (t + 1)).2 t (by omega)
    have hd := hP _ _ _ _ _ hpos 0
    change -(((decP ((ω (t + 1)).1.2 0)).2.1 0 : ℚ) : ℝ) = _
    rw [hd, Game.playOfTrace, game.recOfNode_of_eq hal]
    rfl
  rw [← Filter.limsup_nat_add _ 1]
  simp only [hseq]
  rw [liminf_eq_neg_limsup_neg (B := rB game) fun t => abs_reward_le game _]
  simp only [neg_neg]

/-- A memoryless strategy playing the row `d` of the decoded public state. -/
noncomputable def statMemoryless (decS : Sig → S × (Fin 2 → Sig))
    (d : S × (Fin 2 → Sig) → Distr A) : FMStrategy A Sig :=
  { Mem := Unit, m₀ := (), act := fun _ s => d (decS s), up := fun _ _ _ => Distr.dirac () }

theorem statMemoryless_isMemoryless (decS : Sig → S × (Fin 2 → Sig))
    (d : S × (Fin 2 → Sig) → Distr A) : (statMemoryless decS d).IsMemoryless := by
  change Fintype.card Unit = 1; rfl

/-- **Secchi's stationary strategy**, read as a memoryless strategy of player 1. -/
theorem exists_memoryless_near_value (hSec : Hypotheses.SecchiStationaryLimsup)
    (hPI : game.IsPerfectInformation) (hSR : game.SignalRevealsPublicObservation) [Nonempty A]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : FMStrategy A Sig, σ.IsMemoryless ∧ ∀ η : HistoryStrategy A Sig,
      (⨆ τ : HistoryStrategy A Sig, ⨅ η : HistoryStrategy A Sig,
          game.playExpectedObjective (liminfObj game) ![τ, η]) - ε ≤
        game.playExpectedObjective (liminfObj game) ![σ.toHistoryStrategy, η] := by
  classical
  have : Nonempty game.Step := ⟨((fun _ => Classical.arbitrary A),
    Classical.choice (FMS.Sec8.Traj.nonempty_of_distr
      (game.trans game.s₀ fun _ => Classical.arbitrary A)))⟩
  have hval := game.obs_lowerValue_eq hPI hSR (liminfObj game) (measurable_liminfObj game)
    (rB game) (abs_liminfObj_le game)
  obtain ⟨decP, -, hP⟩ := hPI
  obtain ⟨decS, hS0, hS⟩ := hSR
  set G0 := game.asObserved with hG0
  set H := G0.swapPlayers with hH
  set x0 := G0.start with hx0
  set O : Game.OTrace game → ℝ := liminfObj game ∘ game.playOfTrace with hO
  set F : Game.OTrace game → ℝ := limsupStateObjective (rH game decP) with hFdef
  have : ∀ i, Nonempty (Game.OPolicy game i) := fun i =>
    ⟨fun _ _ => Distr.dirac (Classical.arbitrary A)⟩
  have hFm : Measurable F :=
    Measurable.limsup fun t => (measurable_of_countable (fun nd : Game.ONode game =>
      rH game decP nd.1)).comp (measurable_pi_apply t)
  have hOB : ∀ (p : Game.OProfile game), |G0.expected p x0 O| ≤ rB game :=
    fun p => game.abs_expected_le p O (rB game) fun ω => abs_liminfObj_le game _
  have hexpH : ∀ (p : Game.OPolicy game 0) (q : Game.OPolicy game 1),
      H.expected ![p, q] x0 F = -G0.expected ![swapPol 0 q, swapPol 1 p] x0 O := by
    intro p q
    rw [expected_swap G0 p q x0 F hFm]
    unfold expected
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_reach game ![swapPol 0 q, swapPol 1 p]] with ω hω
    exact limsup_rH_eq game decP (fun s a c t s' h j => hP s a c t s' h j) ω hω
  have hHB : ∀ (p : Game.OPolicy game 0) (q : Game.OPolicy game 1),
      |H.expected ![p, q] x0 F| ≤ rB game := by
    intro p q; rw [hexpH, abs_neg]; exact hOB _
  -- the upper value of the swapped game
  have hU : H.upperValue F x0 ≤ -G0.lowerValue O x0 := by
    have key : ∀ p0 : Game.OPolicy game 0,
        ⨅ q1 : Game.OPolicy game 1, G0.expected ![p0, q1] x0 O ≤ -H.upperValue F x0 := by
      intro p0
      have bP : BddBelow (Set.range fun q1 : Game.OPolicy game 1 => G0.expected ![p0, q1] x0 O) :=
        ⟨-rB game, by rintro _ ⟨q1, rfl⟩; exact (abs_le.1 (hOB _)).1⟩
      have bS : ∀ q : Game.OPolicy game 1,
          BddAbove (Set.range fun p : Game.OPolicy game 0 => H.expected ![p, q] x0 F) :=
        fun q => ⟨rB game, by rintro _ ⟨p, rfl⟩; exact (abs_le.1 (hHB _ _)).2⟩
      have bI : BddBelow (Set.range fun q : Game.OPolicy game 1 =>
          ⨆ p : Game.OPolicy game 0, H.expected ![p, q] x0 F) :=
        ⟨-rB game, by
          rintro _ ⟨q, rfl⟩
          exact (abs_le.1 (hHB (Classical.arbitrary _) q)).1.trans
            (le_ciSup (bS q) (Classical.arbitrary _))⟩
      have h1 : H.upperValue F x0 ≤ ⨆ p : Game.OPolicy game 0, H.expected ![p, swapPol 1 p0] x0 F :=
        ciInf_le bI _
      have h2 : ⨆ p : Game.OPolicy game 0, H.expected ![p, swapPol 1 p0] x0 F ≤
          -⨅ q1 : Game.OPolicy game 1, G0.expected ![p0, q1] x0 O := by
        refine ciSup_le fun p => ?_
        rw [hexpH, swapPol_swapPol]
        exact neg_le_neg (ciInf_le bP _)
      linarith
    have := ciSup_le key
    unfold lowerValue
    linarith
  obtain ⟨d, hd⟩ := hSec.optimal (S × (Fin 2 → Sig)) A (Fin 2 → game.rewards) H (rH game decP) x0
    ε hε
  refine ⟨statMemoryless (decS 0) d, statMemoryless_isMemoryless _ _, fun η => ?_⟩
  have hσm := statMemoryless_isMemoryless (decS 0) d
  rw [game.playExpectedObjective_eq_obs _ _ (measurable_liminfObj game), game.toProfile_pair]
  have hlaw : G0.playLaw ![game.toPolicy 0 (statMemoryless (decS 0) d).toHistoryStrategy,
        game.toPolicy 1 η] x0 = G0.playLaw ![fun _ => d, game.toPolicy 1 η] x0 := by
    refine game.playLaw_congr _ _ fun n ω hr i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [ZeroSum.stationary_of_memoryless game _ hσm]
      change d (decS 0 ((ω n).1.2 0)) = d (ω n).1
      rw [ZeroSum.decS_reach game decS hS0 hS 0 n ω hr]
    · rfl
  have e1 : G0.expected ![game.toPolicy 0 (statMemoryless (decS 0) d).toHistoryStrategy,
      game.toPolicy 1 η] x0 O = G0.expected ![fun _ => d, game.toPolicy 1 η] x0 O := by
    unfold expected; rw [hlaw]
  have e2 := hexpH (swapPol 0 (game.toPolicy 1 η)) (fun _ => d)
  rw [swapPol_swapPol] at e2
  have e3 : (swapPol (i := 1) 0 (fun _ => d) : Game.OPolicy game 0) =
      (fun _ => d : Game.OPolicy game 0) := by
    funext h x; rfl
  rw [e3] at e2
  have h4 := hd (swapPol 0 (game.toPolicy 1 η))
  rw [hval]
  change G0.lowerValue O x0 - ε ≤ G0.expected _ x0 O
  rw [e1]
  linarith

end Secchi

end FMS.Sec8.Liminf

end
