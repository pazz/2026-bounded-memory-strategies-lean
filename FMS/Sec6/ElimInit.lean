module

public import FMS.Sec6.ElimSteps

/-!
# The first snapshot of the §6 elimination system

The transition probabilities and reward masses of the induced chain, rewritten as sums over the
explicit outcome table of a represented game.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR.ExFOR

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}

theorem sum_filter_ofFn {m : ℕ} (q : Fin m → Bool) (f : Fin m → ℝ) :
    (((List.ofFn id).filter q).map f).sum = ∑ t, if q t then f t else 0 := by
  rw [sum_filter_map, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The reward vector of a table entry, as a vector of the game's rewards. -/
def entryRewards (hRep : G.Represents game) (t : Fin entries) : Fin k → game.rewards :=
  fun i => ⟨(G.reward ((G.entry t).reward i)).value, (hRep.2.2.1 _).mpr ⟨_, rfl⟩⟩

theorem trans_eq_table (hRep : G.Represents game) (v : Fin states) (a : Fin k → Fin actions)
    (c : Fin k → game.rewards) (s' : Fin k → Fin signals) (v' : Fin states) :
    game.trans v a (c, s', v') = ∑ t, if (G.entry t).source = v ∧ (G.entry t).action = a ∧
      (G.entry t).signal = s' ∧ (G.entry t).target = v' ∧ entryRewards hRep t = c
      then (G.probability t : ℝ) else 0 := by
  rw [hRep.2.2.2, GameInput.row, List.filter_filter]
  push_cast
  rw [List.map_map, sum_filter_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : entryRewards hRep t = c ↔
      ∀ i, (G.reward ((G.entry t).reward i)).value = (c i : ℚ) := by
    constructor
    · rintro rfl i; rfl
    · intro h; funext i; exact Subtype.ext (h i)
  simp only [hc, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  congr 1
  apply propext; tauto

/-- The single-term collapse used for both induced sums. -/
theorem sum_sum_table (hRep : G.Represents game) (t : Fin entries) (v : Fin states)
    (s' : Fin k → Fin signals) (v' : Fin states) (F : (Fin k → Fin actions) → (Fin k → game.rewards) → ℝ) :
    ∑ a, ∑ c, F a c * (if (G.entry t).source = v ∧ (G.entry t).action = a ∧
      (G.entry t).signal = s' ∧ (G.entry t).target = v' ∧ entryRewards hRep t = c
      then (G.probability t : ℝ) else 0) =
    if (G.entry t).source = v ∧ (G.entry t).target = v' ∧ (G.entry t).signal = s' then
      F (G.entry t).action (entryRewards hRep t) * G.probability t else 0 := by
  by_cases hP : (G.entry t).source = v ∧ (G.entry t).target = v' ∧ (G.entry t).signal = s'
  · rw [if_pos hP, Finset.sum_eq_single (G.entry t).action, Finset.sum_eq_single (entryRewards hRep t)]
    · rw [if_pos ⟨hP.1, rfl, hP.2.2, hP.2.1, rfl⟩]
    · intro c _ hc; rw [if_neg (fun h => hc h.2.2.2.2.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h => ha h.2.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (fun h => hP ⟨h.1, h.2.2.2.1, h.2.2.1⟩), mul_zero]

theorem inducedProb_eq_table (hRep : G.Represents game)
    (σ : FMProfile k (Fin actions) (Fin signals)) (X Y : Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals)) :
    game.inducedProb σ X Y = ∑ t, if (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 then
      (G.probability t : ℝ) * Game.jointProb σ X.2.1 X.2.2 (G.entry t).action Y.2.1 else 0 := by
  show ∑ a : Fin k → Fin actions, ∑ c : Fin k → game.rewards,
    Game.jointProb σ X.2.1 X.2.2 a Y.2.1 * game.trans X.1 a (c, Y.2.2, Y.1) = _
  simp only [trans_eq_table hRep, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_sum_table hRep t X.1 Y.2.2 Y.1 (fun a _ => Game.jointProb σ X.2.1 X.2.2 a Y.2.1)]
  split_ifs <;> ring

theorem inducedRewardMass_eq_table (hRep : G.Represents game)
    (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) (X Y : Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals)) :
    game.inducedRewardMass σ j X Y = ∑ t, if (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 then
      ((G.reward ((G.entry t).reward j)).value : ℝ) *
        ((G.probability t : ℝ) * Game.jointProb σ X.2.1 X.2.2 (G.entry t).action Y.2.1) else 0 := by
  show ∑ a : Fin k → Fin actions, ∑ c : Fin k → game.rewards,
    ((c j : ℚ) : ℝ) * Game.jointProb σ X.2.1 X.2.2 a Y.2.1 * game.trans X.1 a (c, Y.2.2, Y.1) = _
  simp only [trans_eq_table hRep, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_sum_table hRep t X.1 Y.2.2 Y.1
    (fun a c => ((c j : ℚ) : ℝ) * Game.jointProb σ X.2.1 X.2.2 a Y.2.1)]
  split_ifs
  · simp only [entryRewards]; ring
  · rfl

theorem prod_flatten_pairs {n : ℕ} {m : ℕ} (V : Fin n → ℝ) (f g : Fin m → Fin n) :
    (((List.ofFn fun i => [f i, g i]).flatten).map V).prod = ∏ i, V (f i) * V (g i) := by
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  simp

section Snapshot0

variable {extra n : ℕ} (numbers : Fin extra → InputNumber) {b : Fin k → ℕ} (hb : ∀ i, 0 < b i)
  {xv : Fin (profileWidth signals actions b) → ℝ}
  (hx : (stratProfile signals actions b).realize xv)
  (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
  (c : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)

theorem initProb_eq (hRep : G.Represents game)
    (hxV : ∀ i j, V (x i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (X Y : GameInput.ChainState k states signals b) :
    ((GameInput.initOutcomes G b hb (G.stateIndex b hb (G.stateCount_pos b hb) X)
      (G.stateIndex b hb (G.stateCount_pos b hb) Y)).map fun t =>
      ((GameInput.initFactors G numbers b hb x c (G.stateIndex b hb (G.stateCount_pos b hb) X)
        (G.stateIndex b hb (G.stateCount_pos b hb) Y) t).map V).prod).sum =
    game.inducedProb (decodeProfileAssignment xv hx) X Y := by
  refine Eq.trans ?_ (inducedProb_eq_table hRep (decodeProfileAssignment xv hx) X Y).symm
  simp only [GameInput.initOutcomes, GameInput.initFactors, Equiv.symm_apply_apply,
    List.map_cons, List.prod_cons, hcV, prod_flatten_pairs, hxV]
  rw [sum_filter_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl

theorem initReward_eq (hRep : G.Represents game)
    (hxV : ∀ i j, V (x i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (c (G.rewardIndex numbers r)) = (G.reward r).value)
    (player : Fin k) (X Y : GameInput.ChainState k states signals b) :
    ((GameInput.initOutcomes G b hb (G.stateIndex b hb (G.stateCount_pos b hb) X)
      (G.stateIndex b hb (G.stateCount_pos b hb) Y)).map fun t =>
      V (c (G.rewardIndex numbers ((G.entry t).reward player))) *
      ((GameInput.initFactors G numbers b hb x c (G.stateIndex b hb (G.stateCount_pos b hb) X)
        (G.stateIndex b hb (G.stateCount_pos b hb) Y) t).map V).prod).sum =
    game.inducedRewardMass (decodeProfileAssignment xv hx) player X Y := by
  refine Eq.trans ?_
    (inducedRewardMass_eq_table hRep (decodeProfileAssignment xv hx) player X Y).symm
  simp only [GameInput.initOutcomes, GameInput.initFactors, Equiv.symm_apply_apply,
    List.map_cons, List.prod_cons, hcV, hrV, prod_flatten_pairs, hxV]
  rw [sum_filter_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl


theorem _root_.FMS.Game.inducedRewardMass_eq_zero {S A Sig : Type*} [Fintype S] [Fintype A]
    [Fintype Sig] (g : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k) (X Y : g.InducedState σ)
    (h : g.inducedProb σ X Y = 0) : g.inducedRewardMass σ j X Y = 0 := by
  unfold Game.inducedProb at h
  unfold Game.inducedRewardMass
  have hnn (a : Fin k → A) (c : Fin k → g.rewards) :
      0 ≤ Game.jointProb σ X.2.1 X.2.2 a Y.2.1 * g.trans X.1 a (c, Y.2.2, Y.1) :=
    mul_nonneg (Game.jointProb_nonneg σ _ _ _ _) ((g.trans _ _).nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun c _ => hnn a c] at h
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hnn a c).mp (h a (Finset.mem_univ _)) c
    (Finset.mem_univ _)
  rw [mul_assoc, h', mul_zero]

end Snapshot0

section Inv0

variable {extra n : ℕ} (numbers : Fin extra → InputNumber) {b : Fin k → ℕ} (hb : ∀ i, 0 < b i)
  (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
  (c : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)

/-- The first-snapshot probability polynomial, evaluated. -/
def initP (src dst : Fin (GameInput.stateCount (states := states) (signals := signals) b)) : ℝ :=
  ((GameInput.initOutcomes G b hb src dst).map fun t =>
    ((GameInput.initFactors G numbers b hb x c src dst t).map V).prod).sum

/-- The first-snapshot reward-mass polynomial, evaluated. -/
def initR (player : Fin k)
    (src dst : Fin (GameInput.stateCount (states := states) (signals := signals) b)) : ℝ :=
  ((GameInput.initOutcomes G b hb src dst).map fun t =>
    V (c (G.rewardIndex numbers ((G.entry t).reward player))) *
      ((GameInput.initFactors G numbers b hb x c src dst t).map V).prod).sum

variable {xv : Fin (profileWidth signals actions b) → ℝ}
  (hx : (stratProfile signals actions b).realize xv)

/-- The numbering of the induced states of the decoded profile by snapshot indices. -/
noncomputable def initIndex :
    Fin (GameInput.stateCount (states := states) (signals := signals) b) ≃
      game.InducedState (decodeProfileAssignment xv hx) :=
  (G.stateIndex b hb (G.stateCount_pos b hb)).symm

theorem stateIndex_initIndex (u : Fin (GameInput.stateCount (states := states) (signals := signals) b)) :
    G.stateIndex b hb (G.stateCount_pos b hb) (initIndex hb hx (G := G) (game := game) u) = u :=
  Equiv.apply_symm_apply _ u

/-- **First snapshot, soundness**: the first snapshot is the induced chain. -/
theorem init_inv (hRep : G.Represents game)
    (hxV : ∀ i j, V (x i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (c (G.rewardIndex numbers r)) = (G.reward r).value)
    (player : Fin k) {B : SnapVal (GameInput.stateCount (states := states) (signals := signals) b)}
    (hB : GameInput.InitSpec b B (initP numbers hb x c V (G := G))
      (initR numbers hb x c V player (G := G))) :
    Inv (initIndex hb hx (G := G) (game := game)) B
      (game.inducedChain (decodeProfileAssignment xv hx) player)
      (GameInput.stateCount (states := states) (signals := signals) b)
      (G.stateCount_pos b hb) := by
  set I := initIndex hb hx (G := G) (game := game)
  have hP (u v : Fin (GameInput.stateCount (states := states) (signals := signals) b)) :
      game.inducedProb (decodeProfileAssignment xv hx) (I u) (I v) = B.p u v := by
    rw [(hB u).2 v |>.1]
    have := initProb_eq numbers hb hx x c V hRep hxV hcV (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this.symm
  have hR (u v : Fin (GameInput.stateCount (states := states) (signals := signals) b)) :
      game.inducedRewardMass (decodeProfileAssignment xv hx) player (I u) (I v) =
        B.r u v * B.p u v := by
    rw [((hB u).2 v).2.2.2.1]
    have := initReward_eq numbers hb hx x c V hRep hxV hcV hrV player (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this.symm
  refine
    { e01 := fun u => Or.inr (hB u).1
      pe_deleted := fun u v huv => by
        rcases huv with h' | h' <;> rw [(hB _).1] at h' <;> norm_num at h'
      pe_iff := fun u v _ _ => by
        rcases ((hB u).2 v).2.1 with h' | h'
        · exact Or.inl ⟨h'.2, h'.1⟩
        · exact Or.inr ⟨h'.2, h'.1⟩
      row := fun u v _ => by rw [if_pos (hB v).1]; exact hP u v
      label := fun u v _ _ hp => ⟨?_, ?_⟩
      start := (hB _).1
      below := fun u _ => (hB u).1
      absorbing := fun u _ hu _ => absurd u.isLt (not_lt.mpr hu) }
  · change game.inducedRewardMass _ player _ _ / game.inducedProb _ _ _ = _
    rw [hR, hP, mul_div_cancel_right₀ _ hp.ne']
  · change (if 0 < game.inducedProb _ _ _ then (1 : ℝ) else 0) = _
    rw [hP, if_pos hp, ((hB u).2 v).2.2.1]

include hx in
/-- **First snapshot, completeness**: the values of the induced chain satisfy the
first-snapshot equations. -/
theorem init_complete (hRep : G.Represents game)
    (hxV : ∀ i j, V (x i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (c (G.rewardIndex numbers r)) = (G.reward r).value) (player : Fin k) :
    GameInput.InitSpec b
      { e := fun _ => 1
        pe := fun u v => if 0 < initP numbers hb x c V u v (G := G) then 1 else 0
        p := initP numbers hb x c V (G := G)
        r := fun u v => initR numbers hb x c V player u v (G := G) /
          initP numbers hb x c V u v (G := G)
        d := fun _ _ => 1 }
      (initP numbers hb x c V (G := G)) (initR numbers hb x c V player (G := G)) := by
  set I := initIndex hb hx (G := G) (game := game)
  have hP (u v) : initP numbers hb x c V u v (G := G) =
      game.inducedProb (decodeProfileAssignment xv hx) (I u) (I v) := by
    have := initProb_eq numbers hb hx x c V hRep hxV hcV (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this
  have hR (u v) : initR numbers hb x c V player u v (G := G) =
      game.inducedRewardMass (decodeProfileAssignment xv hx) player (I u) (I v) := by
    have := initReward_eq numbers hb hx x c V hRep hxV hcV hrV player (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this
  intro u
  refine ⟨rfl, fun v => ⟨rfl, ?_, rfl, ?_, ?_⟩⟩
  · rcases (game.inducedProb_nonneg _ (I u) (I v)).lt_or_eq with h' | h'
    · rw [← hP] at h'; exact Or.inl ⟨h', by simp only [if_pos h']⟩
    · rw [← hP] at h'; exact Or.inr ⟨h'.symm, by simp only [← h', lt_irrefl, ite_false]⟩
  · dsimp only
    by_cases h' : initP numbers hb x c V u v (G := G) = 0
    · rw [h', mul_zero, hR]
      rw [hP] at h'
      exact (game.inducedRewardMass_eq_zero _ player _ _ h').symm
    · exact div_mul_cancel₀ _ h'
  · intro h'; dsimp only at h' ⊢; rw [h', div_zero]

end Inv0

end FMS.Sec6

end
