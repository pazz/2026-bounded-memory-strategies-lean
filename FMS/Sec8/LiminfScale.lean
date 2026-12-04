module

public import FMS.Sec8.HistoryObserved
public import FMS.Sec8.TailChain
public import FMS.Sec8.Tail
public import FMS.Defs.Applications.RewardInput
public import FMS.Defs.Applications.TailSearch

/-!
# Corollary 8.8: the rescaled game

The proof of Corollary 8.8 rescales the rewards by `x ↦ (x - r_min)/c`. On the semantic
side the rescaled game is `mapGame game f`: every reward vector of every outcome is mapped by
`f`, nothing else changes.

* `represents_mapGame`: for injective `f`, `G.mapRewards f` represents `mapGame game f` when
  `G` represents `game`.
* `tailPayoff_mapGame`: the induced chains have the same transitions and the same BSCCs, and
  the labels of a BSCC are mapped by `f`, so a tail payoff of the mapped game is a tail payoff of
  the original game with transformed component values.
* `liminfPayoff_mapGame`: for `f x = (x - m)/c` with `c > 0` the liminf payoff of the mapped game
  is `(liminfPayoff - m)/c`, since the reach probabilities of the BSCCs sum to one
  (`tailPayoff_one`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Liminf

open FMS MeasureTheory Filter

variable {k : ℕ} {S A Sig : Type} [Fintype S] [Fintype A] [Fintype Sig]

/-- A reward vector mapped by `f`. -/
def mapVec (game : Game k S A Sig) (f : ℚ → ℚ) (c : Fin k → game.rewards) :
    Fin k → (game.rewards.image f) :=
  fun i => ⟨f (c i), Finset.mem_image_of_mem f (c i).2⟩

/-- The game with every reward mapped by `f`. -/
noncomputable abbrev mapGame (game : Game k S A Sig) (f : ℚ → ℚ) : Game k S A Sig where
  rewards := game.rewards.image f
  trans s a := (game.trans s a).image fun o => (mapVec game f o.1, o.2.1, o.2.2)
  s₀ := game.s₀
  sig₀ := game.sig₀

variable (game : Game k S A Sig) {f : ℚ → ℚ}

theorem mapVec_injective (hf : Function.Injective f) : Function.Injective (mapVec game f) := by
  intro c c' h
  funext i
  have := congrArg (fun v => ((v i : (game.rewards.image f)) : ℚ)) h
  exact Subtype.ext (hf this)

theorem mapVec_surjective : Function.Surjective (mapVec game f) := by
  intro c'
  have h : ∀ i, ∃ q : game.rewards, f q = (c' i : ℚ) := fun i => by
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 (c' i).2
    exact ⟨⟨q, hq⟩, e⟩
  choose c hc using h
  exact ⟨c, funext fun i => Subtype.ext (hc i)⟩

theorem mapGame_trans_apply (hf : Function.Injective f) (s : S) (a : Fin k → A)
    (c : Fin k → game.rewards) (t : Fin k → Sig) (y : S) :
    (mapGame game f).trans s a (mapVec game f c, t, y) = game.trans s a (c, t, y) := by
  change ((game.trans s a).image fun o => (mapVec game f o.1, o.2.1, o.2.2))
    ((fun o : (Fin k → game.rewards) × (Fin k → Sig) × S => (mapVec game f o.1, o.2.1, o.2.2))
      (c, t, y)) = _
  refine HistObs.image_apply_of_injective _ ?_ _
  rintro ⟨c1, t1, y1⟩ ⟨c2, t2, y2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [mapVec_injective game hf h1, h2, h3]

section Represents

open FMS.FOR.ExFOR

variable {states actions signals rewards entries : ℕ}

theorem represents_mapGame (G : GameInput k states actions signals rewards entries)
    {g : Game k (Fin states) (Fin actions) (Fin signals)} (hRep : G.Represents g)
    {f : ℚ → ℚ} (hf : Function.Injective f) :
    (G.mapRewards f).Represents (mapGame g f) := by
  obtain ⟨h0, h1, h2, h3⟩ := hRep
  refine ⟨h0, h1, fun q => ?_, fun v a c' s w => ?_⟩
  · simp only [Finset.mem_image, GameInput.mapRewards_reward_value]
    constructor
    · rintro ⟨q0, hq0, rfl⟩
      obtain ⟨r, hr⟩ := (h2 q0).1 hq0
      exact ⟨r, by rw [hr]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, (h2 _).2 ⟨r, rfl⟩, rfl⟩
  · obtain ⟨c, rfl⟩ := mapVec_surjective g (f := f) c'
    rw [mapGame_trans_apply g hf, h3]
    rw [GameInput.mapRewards_probability]
    congr 3
    refine List.filter_congr fun t _ => ?_
    simp only [mapVec, GameInput.mapRewards_reward_value, GameInput.mapRewards_entry, hf.eq_iff]

theorem foldl_min_le {ι : Type*} (h : ι → ℚ) (l : List ι) (init : ℚ) :
    l.foldl (fun m r => min m (h r)) init ≤ init ∧
      ∀ r ∈ l, l.foldl (fun m r => min m (h r)) init ≤ h r := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (min init (h x))
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), h2⟩

theorem le_foldl_max {ι : Type*} (h : ι → ℚ) (l : List ι) (init : ℚ) :
    init ≤ l.foldl (fun m r => max m (h r)) init ∧
      ∀ r ∈ l, h r ≤ l.foldl (fun m r => max m (h r)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max init (h x))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

theorem minRewardValue_le (G : GameInput k states actions signals rewards entries)
    (r : Fin rewards) : G.minRewardValue ≤ (G.reward r).value := by
  unfold GameInput.minRewardValue
  rw [dif_pos (Fin.pos r)]
  exact (foldl_min_le _ _ _).2 r (List.mem_finRange r)

theorem le_maxRewardValue (G : GameInput k states actions signals rewards entries)
    (r : Fin rewards) : (G.reward r).value ≤ G.maxRewardValue := by
  unfold GameInput.maxRewardValue
  rw [dif_pos (Fin.pos r)]
  exact (le_foldl_max _ _ _).2 r (List.mem_finRange r)

/-- The rescaled rewards lie in `[0, 1]`. -/
theorem liminfMap_mem (G : GameInput k states actions signals rewards entries) {ε : ℚ}
    (hε : 0 < ε) (r : Fin rewards) :
    0 ≤ G.liminfMap ε (G.reward r).value ∧ G.liminfMap ε (G.reward r).value ≤ 1 := by
  have hc := G.liminfScale_pos hε
  have h1 := minRewardValue_le G r
  have h2 := le_maxRewardValue G r
  have h3 : G.maxRewardValue - G.minRewardValue ≤ G.liminfScale ε := le_max_left _ _
  unfold GameInput.liminfMap
  refine ⟨div_nonneg (by linarith) hc.le, ?_⟩
  rw [div_le_one hc]
  linarith

theorem abs_mapGame_rewards_le (G : GameInput k states actions signals rewards entries)
    {g : Game k (Fin states) (Fin actions) (Fin signals)} (hRep : G.Represents g) {ε : ℚ}
    (hε : 0 < ε) : ∀ q ∈ (mapGame g (G.liminfMap ε)).rewards, |q| ≤ 1 := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨r, rfl⟩ := (hRep.2.2.1 q0).1 hq0
  obtain ⟨h0, h1⟩ := liminfMap_mem G hε r
  rw [abs_le]; constructor <;> linarith

end Represents

section Induced

variable [DecidableEq S] [DecidableEq Sig] (σ : FMProfile k A Sig)

theorem inducedProb_mapGame (hf : Function.Injective f) (X Y : game.InducedState σ) :
    (mapGame game f).inducedProb σ X Y = game.inducedProb σ X Y := by
  unfold Game.inducedProb
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Fintype.sum_bijective (mapVec game f)
    ⟨mapVec_injective game hf, mapVec_surjective game⟩ _ _ fun c => ?_).symm
  rw [mapGame_trans_apply game hf]

theorem labelledMass_mapGame (hf : Function.Injective f) (x y : game.InducedState σ)
    (c : Fin k → game.rewards) :
    (mapGame game f).labelledMass σ x y (mapVec game f c) = game.labelledMass σ x y c := by
  unfold Game.labelledMass
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mapGame_trans_apply game hf]

theorem componentLabels_mapGame (hf : Function.Injective f) (C : Set (game.InducedState σ)) :
    (mapGame game f).componentLabels σ C = (game.componentLabels σ C).image (mapVec game f) := by
  classical
  ext r'
  obtain ⟨c, rfl⟩ := mapVec_surjective game (f := f) r'
  refine Iff.trans ?_ (mapVec_injective game hf).mem_finset_image.symm
  have hmem : ∀ (g : Game k S A Sig) (C : Set (g.InducedState σ)) r,
      r ∈ g.componentLabels σ C ↔ ∃ x ∈ C, ∃ y ∈ C, 0 < g.labelledMass σ x y r := by
    intro g C r; simp [Game.componentLabels]
  refine ((hmem _ _ _).trans ?_).trans (hmem game C c).symm
  exact exists_congr fun x => and_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl
    (iff_of_eq (congrArg (0 < ·) (labelledMass_mapGame game σ hf x y c))))

theorem isBSCC_congr {T : Type*} [Fintype T] [DecidableEq T] {M M' : MarkovChain T}
    (hP : M.P = M'.P) (C : Set T) : M.IsBSCC C ↔ M'.IsBSCC C := by
  have hE : M.Edge = M'.Edge := by funext i j; simp [MarkovChain.Edge, hP]
  unfold MarkovChain.IsBSCC MarkovChain.Reachable
  rw [hE]

/-- The labels of a BSCC are nonempty. -/
theorem componentLabels_nonempty (j : Fin k) {C : Set (game.InducedState σ)}
    (hC : (game.inducedChain σ j).IsBSCC C) : (game.componentLabels σ C).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hC.1
  have hrow := game.inducedProb_row_sum σ x
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, game.inducedProb σ x y ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hrow
    exact zero_ne_one hrow
  have hy' : 0 < game.inducedProb σ x y := lt_of_le_of_ne (game.inducedProb_nonneg σ x y) (Ne.symm hy)
  have hyC : y ∈ C := hC.2.1 x hx y hy'
  have hsum : game.inducedProb σ x y = ∑ c, game.labelledMass σ x y c := by
    unfold Game.inducedProb Game.labelledMass
    rw [Finset.sum_comm]
  obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.univ, game.labelledMass σ x y c ≠ 0 := by
    by_contra h
    push Not at h
    rw [hsum, Finset.sum_eq_zero h] at hy
    exact hy rfl
  refine ⟨c, ?_⟩
  simp only [Game.componentLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, y, hyC, lt_of_le_of_ne (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Game.jointProb_nonneg σ _ _ _ _) ((game.trans _ _).nonneg _)) (Ne.symm hc)⟩

/-- **Tail payoffs of the mapped game.** -/
theorem tailPayoff_mapGame (hf : Function.Injective f) (j : Fin k)
    (cv : Finset (Fin k → game.rewards) → ℝ) (cv' : Finset (Fin k → (mapGame game f).rewards) → ℝ)
    (hcv : ∀ l, l.Nonempty → cv' (l.image (mapVec game f)) = cv l) :
    (mapGame game f).tailPayoff σ j cv' = game.tailPayoff σ j cv := by
  have hP : ((mapGame game f).inducedChain σ j).P = (game.inducedChain σ j).P := by
    funext X Y; exact inducedProb_mapGame game σ hf X Y
  have hB := isBSCC_congr hP
  have hchain : (mapGame game f).tailChain σ j cv' = game.tailChain σ j cv := by
    unfold Game.tailChain
    dsimp only
    congr 1
    · funext x y
      have hEdge : ((mapGame game f).inducedChain σ j).Edge x y ↔ (game.inducedChain σ j).Edge x y := by
        simp only [MarkovChain.Edge, hP]
      by_cases h : (game.inducedChain σ j).Edge x y ∧
          ∃ C, (game.inducedChain σ j).IsBSCC C ∧ x ∈ C ∧ y ∈ C
      · have h' : ((mapGame game f).inducedChain σ j).Edge x y ∧
            ∃ C, ((mapGame game f).inducedChain σ j).IsBSCC C ∧ x ∈ C ∧ y ∈ C := by
          obtain ⟨he, C, hC, hx, hy⟩ := h
          exact ⟨hEdge.2 he, C, (hB C).2 hC, hx, hy⟩
        rw [dif_pos h']
        erw [dif_pos h]
        have s1 := Classical.choose_spec h'.2
        have s2 := Classical.choose_spec h.2
        have e : Classical.choose h'.2 = Classical.choose h.2 :=
          (game.inducedChain σ j).eq_of_isBSCC_of_mem ((hB _).1 s1.1) s2.1 s1.2.1 s2.2.1
        rw [e, componentLabels_mapGame game σ hf]
        exact hcv _ (componentLabels_nonempty game σ j s2.1)
      · have h' : ¬ (((mapGame game f).inducedChain σ j).Edge x y ∧
            ∃ C, ((mapGame game f).inducedChain σ j).IsBSCC C ∧ x ∈ C ∧ y ∈ C) := by
          rintro ⟨he, C, hC, hx, hy⟩
          exact h ⟨hEdge.1 he, C, (hB C).1 hC, hx, hy⟩
        rw [dif_neg h']
        erw [dif_neg h]
    · funext x y
      change (if 0 < (mapGame game f).inducedProb σ x y then (1 : ℝ) else 0) =
        if 0 < game.inducedProb σ x y then 1 else 0
      exact congrArg (fun p => if 0 < p then (1 : ℝ) else 0) (inducedProb_mapGame game σ hf x y)
  unfold Game.tailPayoff
  rw [hchain]
  rfl

/-- The reach probabilities of the BSCCs sum to one. -/
theorem tailPayoff_one (j : Fin k) : game.tailPayoff σ j (fun _ => 1) = 1 := by
  have h := game.playExpectedObjective_eq_tailPayoff σ j (fun _ => 1) (fun _ => 1)
    measurable_const (fun _ _ _ _ _ => rfl)
  rw [← h]
  unfold Game.playExpectedObjective
  simp

/-- A tail payoff is affine in the component values. -/
theorem tailPayoff_affine (j : Fin k) (cv : Finset (Fin k → game.rewards) → ℝ) (m c : ℝ) :
    game.tailPayoff σ j (fun l => (cv l - m) / c) = (game.tailPayoff σ j cv - m) / c := by
  have h1 := tailPayoff_one game σ j
  rw [Game.tailPayoff_eq_tailValue] at h1 ⊢
  rw [Game.tailPayoff_eq_tailValue]
  unfold Game.tailValue at h1 ⊢
  simp only [mul_one] at h1
  have hm : m = m * ∑ C : (game.inducedChain σ j).BSCC,
      (game.inducedChain σ j).reachProb (game.initState σ) C.val := by rw [h1, mul_one]
  conv_rhs => rw [hm]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ => ?_
  ring

/-- **Liminf payoffs of the rescaled game.** -/
theorem liminfPayoff_mapGame {m c : ℚ} (hc : 0 < c) (hfdef : ∀ x, f x = (x - m) / c)
    (j : Fin k) :
    (mapGame game f).liminfPayoff σ j = (game.liminfPayoff σ j - m) / c := by
  have hf : Function.Injective f := by
    intro x y h
    rw [hfdef, hfdef, div_left_inj₀ hc.ne'] at h
    linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  unfold Game.liminfPayoff
  rw [tailPayoff_mapGame game σ hf j (fun l =>
      (sInf ((fun r : Fin k → game.rewards => ((r j : ℚ) : ℝ)) '' ↑l) - m) / c) _ ?_]
  · exact tailPayoff_affine game σ j _ _ _
  intro l hl
  set g : ℝ → ℝ := fun x => (x - m) / c with hg
  have hgm : Monotone g := fun x y h => by
    simp only [hg]; exact div_le_div_of_nonneg_right (by linarith) hcR.le
  have himg : (fun r' : Fin k → (mapGame game f).rewards => ((r' j : ℚ) : ℝ)) ''
      ((l.image (mapVec game f) : Finset (Fin k → (mapGame game f).rewards)) :
        Set (Fin k → (mapGame game f).rewards)) =
      g '' ((fun r : Fin k → game.rewards => ((r j : ℚ) : ℝ)) '' ↑l) := by
    rw [Finset.coe_image, Set.image_image, Set.image_image]
    refine Set.image_congr fun r _ => ?_
    simp only [hg, mapVec, hfdef]
    push_cast; rfl
  rw [himg]
  have hT : ((fun r : Fin k → game.rewards => ((r j : ℚ) : ℝ)) '' ↑l).Nonempty :=
    (Finset.coe_nonempty.2 hl).image _
  refine (hgm.map_csInf_of_continuousAt ?_ hT ?_).symm
  · exact (by fun_prop : Continuous g).continuousAt
  · exact ((l.finite_toSet).image _).bddBelow

end Induced

end FMS.Sec8.Liminf

end
