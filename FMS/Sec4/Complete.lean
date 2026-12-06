module

public import FMS.Statements.Sec4.Complete
public import FMS.Sec2.PlayTransfer

/-!
# Corollary 3.6 and the reachability → mean-payoff bridge

Proofs of the statements in `FMS/Statements/Sec4/Complete.lean`, following
the proof of Corollary 3.6 in the paper.

* Bridge, play level: on almost every play of `G.toZeroSumMeanPayoff T` every stage has
  positive transition probability; then the state is absorbed by stage `n` and the rewards of
  player `j` are eventually constant, equal to the signed target indicator at stage `n`, so the
  liminf average is that indicator. Its expectation is computed by a martingale argument on the
  play measure: the stage-`m` continuation value `W m` (one if the target was hit before `m`,
  otherwise `reachFrom (n - m)` at the current state, pasts and signals) has the same integral
  for every `m ≤ n` (one-step property of the trajectory measure), `W 0 = reachProb` and
  `W n` is the hit indicator.
* Bridge, induced chain: `Game.play_payoff_eq_payoff`.
* Bridge, one-mode `ε`-achieving: one-mode implementations and memoryless behavioural
  strategies correspond (`HistoryStrategy.bounded_one_eq_memoryless`).
* Corollary 3.6: the decision argument of the proof (`corollary_3_6_search`,
  from the one-mode bridge and the definition of the lower value), and membership
  (`corollary_3_6_of`): the search of Theorem 3.3(2) on the translated game
  is an acceptance predicate with the two guarantees, so the decision argument applies.

**INTERMEDIATE.** `corollary_3_6_of` takes the frozen Theorem 3.3(2),
`theorem_3_3_achieve_stmt`, as a premise: on `main` Theorem 3.3 is only available as
`FMS.Sec7.theorem_3_3_achieve_of`, from Lemmas 7.13/7.14. Once those are proved,
`corollary_3_6` is `corollary_3_6_of theorem_3_3_achieve`.
-/

@[expose] public section

namespace FMS.Sec4

open Statements ReachabilityGame

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace CompleteAux

set_option linter.unusedSectionVars false

/-! ### One-step property of the play measure -/

/-- The one-step property of a trajectory measure for an arbitrary function of the prefix
through `n` and the next coordinate. -/
theorem integral_succ_trajMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) (F : ((i : Iic n) → X) × X → ℝ) :
    ∫ ω, F (Preorder.frestrictLe n ω, ω (n + 1))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ ω, ∫ y, F (Preorder.frestrictLe n ω, y) ∂(κ n (Preorder.frestrictLe n ω))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X) (μ₀ := μ₀) (κ := κ) (a := n)
  have h1 : ∫ ω, F (Preorder.frestrictLe n ω, ω (n + 1))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ p, F p ∂((Kernel.trajMeasure (X := fun _ => X) μ₀ κ).map
        (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map (by fun_prop) (measurable_of_countable F).aestronglyMeasurable]
  rw [h1, ← key, Measure.integral_compProd Integrable.of_finite]
  rw [integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]

/-- `Φ` depends only on the stages `0, …, t` of a play. -/
def DepOn (G : Game k S A Sig) (t : ℕ) (Φ : (ℕ → G.Step) → ℝ) : Prop :=
  ∀ ω ω' : ℕ → G.Step, (∀ i ≤ t, ω i = ω' i) → Φ ω = Φ ω'

theorem DepOn.eq_comp {G : Game k S A Sig} {t : ℕ} {Φ : (ℕ → G.Step) → ℝ}
    (h : DepOn G t Φ) :
    Φ = (fun z => Φ (Game.extendHist z)) ∘ Preorder.frestrictLe t := by
  funext ω
  refine h _ _ fun i hi => ?_
  simp only [Game.extendHist_of_le _ hi]
  rfl

theorem DepOn.integrable {G : Game k S A Sig} {t : ℕ} {Φ : (ℕ → G.Step) → ℝ}
    (h : DepOn G t Φ) (μ : Measure (ℕ → G.Step)) [IsFiniteMeasure μ] : Integrable Φ μ := by
  rw [h.eq_comp]
  exact Integrable.of_finite.comp_measurable (by fun_prop)

/-- **One-step property of the play measure**: integrating a function of the stages
`0, …, t` against the play measure, the stage `t` can be integrated out against its
conditional law. -/
theorem integral_step (G : Game k S A Sig) (ρ : HistoryProfile k A Sig) (t : ℕ)
    (Φ : (ℕ → G.Step) → ℝ) (hΦ : DepOn G t Φ) :
    ∫ ω, Φ ω ∂G.playMeasure ρ = ∫ ω, ∑ y, G.stepDistr ρ (G.playState ω t) (G.playSig ω t)
      (G.playPast ω t) y * Φ (Function.update ω t y) ∂G.playMeasure ρ := by
  cases t with
  | zero =>
    have h1 : ∀ ω, Φ ω = Φ (fun _ => ω 0) := fun ω => hΦ _ _ fun i hi => by
      rw [Nat.le_zero.1 hi]
    have h2 : ∀ ω y, Φ (Function.update ω 0 y) = Φ (fun _ => y) := fun ω y =>
      hΦ _ _ fun i hi => by rw [Nat.le_zero.1 hi, Function.update_self]
    have h3 : ∀ ω, G.playPast ω 0 = fun _ => [] := fun ω => funext fun _ => rfl
    calc ∫ ω, Φ ω ∂G.playMeasure ρ = ∫ ω, (fun x => Φ (fun _ => x)) (ω 0) ∂G.playMeasure ρ := by
          congr 1 with ω; exact h1 ω
      _ = ∑ y, G.stepDistr ρ G.s₀ G.sig₀ (fun _ => []) y * Φ (fun _ => y) := by
          rw [Game.playMeasure]
          exact (Traj.integral_comp_zero_trajMeasure _ _ (fun x => Φ fun _ => x)).trans
            (Traj.integral_toPMF _ _)
      _ = _ := by
          simp only [h2, h3, Game.playState, Game.playSig]
          rw [integral_const, probReal_univ, one_smul]
  | succ m =>
    let F : ((i : Iic m) → G.Step) × G.Step → ℝ := fun p =>
      Φ (Function.update (Game.extendHist p.1) (m + 1) p.2)
    have hF : ∀ ω, Φ ω = F (Preorder.frestrictLe m ω, ω (m + 1)) := fun ω =>
      hΦ _ _ fun i hi => by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [Function.update_self]
        · rw [Function.update_of_ne (by omega), Game.extendHist_of_le _ (by omega)]
          rfl
    have hF' : ∀ ω y, F (Preorder.frestrictLe m ω, y) = Φ (Function.update ω (m + 1) y) :=
      fun ω y => hΦ _ _ fun i hi => by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Game.extendHist_of_le _ (by omega)]
          rfl
    calc ∫ ω, Φ ω ∂G.playMeasure ρ =
          ∫ ω, F (Preorder.frestrictLe m ω, ω (m + 1)) ∂G.playMeasure ρ := by
          congr 1 with ω; exact hF ω
      _ = ∫ ω, ∫ y, F (Preorder.frestrictLe m ω, y) ∂(G.stageKernel ρ m
            (Preorder.frestrictLe m ω)) ∂G.playMeasure ρ :=
          integral_succ_trajMeasure _ _ m F
      _ = _ := by
          congr 1 with ω
          change ∫ y, _ ∂((G.stepDistr ρ _ _ _).toPMF.toMeasure) = _
          rw [Traj.integral_toPMF]
          have hagree : ∀ i < m + 1, Game.extendHist (Preorder.frestrictLe m ω) i = ω i :=
            fun i hi => by
              rw [Game.extendHist_of_le _ (Nat.lt_succ_iff.1 hi)]
              rfl
          rw [G.playState_congr hagree, G.playSig_congr hagree, G.playPast_congr hagree]
          simp only [hF']

theorem stageTrans_nonneg (G : Game k S A Sig) (ω : ℕ → G.Step) (t : ℕ) :
    0 ≤ G.stageTrans ω t :=
  (G.trans _ _).nonneg _

/-- Almost every play has positive transition probability at every stage. -/
theorem ae_stageTrans_pos (G : Game k S A Sig) (ρ : HistoryProfile k A Sig) :
    ∀ᵐ ω ∂G.playMeasure ρ, ∀ t, 0 < G.stageTrans ω t := by
  rw [ae_all_iff]
  intro t
  classical
  let Φ : (ℕ → G.Step) → ℝ := fun ω => if G.stageTrans ω t = 0 then 1 else 0
  have hdep : DepOn G t Φ := fun ω ω' h => by
    have hs : G.stageTrans ω t = G.stageTrans ω' t := by
      unfold Game.stageTrans
      rw [G.playState_congr (fun i hi => h i hi.le), h t le_rfl]
    simp only [Φ, hs]
  have hzero : ∫ ω, Φ ω ∂G.playMeasure ρ = 0 := by
    rw [integral_step G ρ t Φ hdep]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω => Finset.sum_eq_zero fun y _ => ?_)
    have hst : G.stageTrans (Function.update ω t y) t =
        G.trans (G.playState ω t) y.act (y.reward, y.sig, y.state) := by
      unfold Game.stageTrans
      rw [G.playState_congr (n := t) (ω' := ω)
        (fun i hi => Function.update_of_ne hi.ne _ _), Function.update_self]
    simp only [Φ, hst, Game.stepDistr_apply]
    split_ifs with h0 <;> simp [h0]
  have hae : Φ =ᵐ[G.playMeasure ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => by simp only [Φ, Pi.zero_apply]; split_ifs <;> norm_num)
      (hdep.integrable _)).1 hzero
  filter_upwards [hae] with ω hω
  simp only [Φ, Pi.zero_apply] at hω
  split_ifs at hω with h0
  · norm_num at hω
  · exact lt_of_le_of_ne (stageTrans_nonneg G ω t) (Ne.symm h0)

/-! ### The hit probability on the play measure -/

variable [DecidableEq S] (G' : ReachabilityGame k S A Sig) (obj : Fin k → ReachabilityObjective S)
  (T : Finset S) (ρ : HistoryProfile k A Sig) (n : ℕ)

theorem toMeanPayoff_trans_apply (s : S) (a : Fin k → A)
    (o : (Fin k → reachabilityRewards) × (Fin k → Sig) × S) :
    (G'.toMeanPayoff obj).trans s a o =
      if o.1 = (fun j => (obj j).stateReward o.2.2) then G'.trans s a o.2 else 0 := rfl

open Classical in
/-- The continuation value at stage `m`: one if the target was hit before `m`, otherwise the
probability of hitting it in the remaining `n - m` rounds from the current data. -/
noncomputable def W (m : ℕ) (ω : ℕ → (G'.toMeanPayoff obj).Step) : ℝ :=
  if ∃ i < m, (G'.toMeanPayoff obj).playState ω i ∈ T then 1 else
    G'.reachFrom T ρ (n - m) ((G'.toMeanPayoff obj).playState ω m)
      ((G'.toMeanPayoff obj).playPast ω m) ((G'.toMeanPayoff obj).playSig ω m)

theorem W_zero (ω : ℕ → (G'.toMeanPayoff obj).Step) :
    W G' obj T ρ n 0 ω = G'.reachProb T n ρ := by
  have h3 : (G'.toMeanPayoff obj).playPast ω 0 = fun _ => [] := funext fun _ => rfl
  simp only [W, Nat.not_lt_zero, false_and, exists_false, ite_false, Nat.sub_zero, h3]
  rfl

theorem W_depOn (m : ℕ) : DepOn (G'.toMeanPayoff obj) m (W G' obj T ρ n (m + 1)) :=
  fun ω ω' h => by
    have h' : ∀ i < m + 1, ω i = ω' i := fun i hi => h i (Nat.lt_succ_iff.1 hi)
    have hs : ∀ i ≤ m + 1, (G'.toMeanPayoff obj).playState ω i =
        (G'.toMeanPayoff obj).playState ω' i :=
      fun i hi => (G'.toMeanPayoff obj).playState_congr fun j hj => h' j (by omega)
    simp only [W, (G'.toMeanPayoff obj).playPast_congr h', (G'.toMeanPayoff obj).playSig_congr h',
      hs (m + 1) le_rfl]
    congr 1
    exact propext ⟨fun ⟨i, hi, hT⟩ => ⟨i, hi, hs i hi.le ▸ hT⟩,
      fun ⟨i, hi, hT⟩ => ⟨i, hi, (hs i hi.le).symm ▸ hT⟩⟩

theorem sum_step (f : (G'.toMeanPayoff obj).Step → ℝ) :
    ∑ y, f y = ∑ a, ∑ c, ∑ t, ∑ s', f (a, c, t, s') := by
  let g : (Fin k → A) × (Fin k → reachabilityRewards) × (Fin k → Sig) × S → ℝ := f
  change ∑ y, g y = ∑ a, ∑ c, ∑ t, ∑ s', g (a, c, t, s')
  simp only [Fintype.sum_prod_type]

theorem W_step (m : ℕ) (hm : m + 1 ≤ n) (ω : ℕ → (G'.toMeanPayoff obj).Step) :
    ∑ y, (G'.toMeanPayoff obj).stepDistr ρ ((G'.toMeanPayoff obj).playState ω m)
      ((G'.toMeanPayoff obj).playSig ω m) ((G'.toMeanPayoff obj).playPast ω m) y *
        W G' obj T ρ n (m + 1) (Function.update ω m y) = W G' obj T ρ n m ω := by
  have hs : ∀ y, ∀ i ≤ m, (G'.toMeanPayoff obj).playState (Function.update ω m y) i = (G'.toMeanPayoff obj).playState ω i :=
    fun y i hi => (G'.toMeanPayoff obj).playState_congr fun j hj => Function.update_of_ne (by omega) _ _
  have hS1 : ∀ y, (G'.toMeanPayoff obj).playState (Function.update ω m y) (m + 1) = y.state := fun y => by
    simp only [Game.playState, Function.update_self]
  have hSig1 : ∀ y, (G'.toMeanPayoff obj).playSig (Function.update ω m y) (m + 1) = y.sig := fun y => by
    simp only [Game.playSig, Function.update_self]
  have hP1 : ∀ y, (G'.toMeanPayoff obj).playPast (Function.update ω m y) (m + 1) =
      fun j => (G'.toMeanPayoff obj).playPast ω m j ++ [((G'.toMeanPayoff obj).playSig ω m j, y.act j)] := fun y => by
    funext j
    have hlt : ∀ i < m, Function.update ω m y i = ω i :=
      fun i hi => Function.update_of_ne hi.ne _ _
    simp only [Game.playPast, Function.update_self, (G'.toMeanPayoff obj).playPast_congr hlt, (G'.toMeanPayoff obj).playSig_congr hlt]
  obtain ⟨K, hK⟩ : ∃ K, n - m = K + 1 := ⟨n - (m + 1), by omega⟩
  have hK' : n - (m + 1) = K := by omega
  have hhit : ∀ y, (∃ i < m + 1, (G'.toMeanPayoff obj).playState (Function.update ω m y) i ∈ T) ↔
      (∃ i < m, (G'.toMeanPayoff obj).playState ω i ∈ T) ∨ (G'.toMeanPayoff obj).playState ω m ∈ T := fun y => by
    constructor
    · rintro ⟨i, hi, hT⟩
      rw [hs y i (by omega)] at hT
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, hT⟩
      · exact Or.inr hT
    · rintro (⟨i, hi, hT⟩ | hT)
      · exact ⟨i, by omega, (hs y i hi.le).symm ▸ hT⟩
      · exact ⟨m, by omega, (hs y m le_rfl).symm ▸ hT⟩
  have hone : ∑ y, (G'.toMeanPayoff obj).stepDistr ρ ((G'.toMeanPayoff obj).playState ω m) ((G'.toMeanPayoff obj).playSig ω m) ((G'.toMeanPayoff obj).playPast ω m) y = 1 :=
    ((G'.toMeanPayoff obj).stepDistr ρ _ _ _).sum_eq_one
  by_cases hA : (∃ i < m, (G'.toMeanPayoff obj).playState ω i ∈ T) ∨ (G'.toMeanPayoff obj).playState ω m ∈ T
  · have hW1 : ∀ y, W G' obj T ρ n (m + 1) (Function.update ω m y) = 1 := fun y => by
      simp only [W]; rw [ite_eq_left ((hhit y).2 hA)]
    simp only [hW1, mul_one, hone]
    rcases hA with hA | hA
    · simp only [W]; rw [ite_eq_left hA]
    · simp only [W]
      split_ifs
      · rfl
      · rw [hK, ReachabilityGame.reachFrom, ite_eq_left hA]
  · have hW1 : ∀ y, W G' obj T ρ n (m + 1) (Function.update ω m y) =
        G'.reachFrom T ρ K y.state (fun j => (G'.toMeanPayoff obj).playPast ω m j ++ [((G'.toMeanPayoff obj).playSig ω m j, y.act j)])
          y.sig := fun y => by
      simp only [W]
      rw [ite_eq_right (fun h => hA ((hhit y).1 h)), hS1, hSig1, hP1, hK']
    have hA1 : ¬ ∃ i < m, (G'.toMeanPayoff obj).playState ω i ∈ T := fun h => hA (Or.inl h)
    have hA2 : (G'.toMeanPayoff obj).playState ω m ∉ T := fun h => hA (Or.inr h)
    simp only [hW1]
    simp only [W]
    rw [ite_eq_right hA1, hK, ReachabilityGame.reachFrom, ite_eq_right hA2]
    rw [sum_step]
    refine Finset.sum_congr rfl fun a _ => ?_
    generalize (G'.toMeanPayoff obj).playState ω m = s0 at hA2 ⊢
    generalize (G'.toMeanPayoff obj).playSig ω m = Sg
    generalize (G'.toMeanPayoff obj).playPast ω m = P
    simp only [Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← toMeanPayoff_sum_reward G' obj s0 a t s', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc]
    rfl

theorem integral_W (m : ℕ) (hm : m ≤ n) :
    ∫ ω, W G' obj T ρ n m ω ∂(G'.toMeanPayoff obj).playMeasure ρ = G'.reachProb T n ρ := by
  induction m with
  | zero => simp only [W_zero, integral_const, probReal_univ, one_smul]
  | succ m ih =>
    rw [integral_step _ ρ m _ (W_depOn G' obj T ρ n m)]
    simp only [W_step G' obj T ρ n m hm]
    exact ih (by omega)

theorem W_n (ω : ℕ → (G'.toMeanPayoff obj).Step) :
    W G' obj T ρ n n ω =
      if ∃ i ≤ n, (G'.toMeanPayoff obj).playState ω i ∈ T then 1 else 0 := by
  simp only [W, Nat.sub_self, ReachabilityGame.reachFrom]
  by_cases h1 : ∃ i < n, (G'.toMeanPayoff obj).playState ω i ∈ T
  · rw [ite_eq_left h1, ite_eq_left (let ⟨i, hi, hT⟩ := h1; ⟨i, hi.le, hT⟩)]
  · rw [ite_eq_right h1]
    by_cases h2 : (G'.toMeanPayoff obj).playState ω n ∈ T
    · rw [ite_eq_left h2, ite_eq_left ⟨n, le_rfl, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right]
      rintro ⟨i, hi, hT⟩
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact h1 ⟨i, hi, hT⟩
      · exact h2 hT

/-! ### The mean payoff of a play with positive stages -/

theorem pos_trans (ω : ℕ → (G'.toMeanPayoff obj).Step) (t : ℕ)
    (hpos : 0 < (G'.toMeanPayoff obj).stageTrans ω t) :
    (ω t).reward = (fun j => (obj j).stateReward (ω t).state) ∧
      0 < G'.trans ((G'.toMeanPayoff obj).playState ω t) (ω t).act ((ω t).sig, (ω t).state) := by
  have h := lt_of_lt_of_eq hpos (toMeanPayoff_trans_apply G' obj
    ((G'.toMeanPayoff obj).playState ω t) (ω t).act ((ω t).reward, (ω t).sig, (ω t).state))
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · exact (lt_irrefl 0 h).elim

theorem LMP_of_pos (hn : G'.IsAbsorbedWithin n) (ω : ℕ → (G'.toMeanPayoff obj).Step)
    (hpos : ∀ t, 0 < (G'.toMeanPayoff obj).stageTrans ω t) (j : Fin k) :
    (G'.toMeanPayoff obj).LMP j ω =
      (((obj j).stateReward ((G'.toMeanPayoff obj).playState ω n) : ℚ) : ℝ) := by
  have hpos' : ∀ t, (ω t).reward = (fun j => (obj j).stateReward (ω t).state) ∧
      0 < G'.trans ((G'.toMeanPayoff obj).playState ω t) (ω t).act ((ω t).sig, (ω t).state) := fun t => by
    have h := lt_of_lt_of_eq (hpos t) (toMeanPayoff_trans_apply G' obj
      ((G'.toMeanPayoff obj).playState ω t) (ω t).act ((ω t).reward, (ω t).sig, (ω t).state))
    split_ifs at h with hc
    · exact ⟨hc, h⟩
    · exact (lt_irrefl 0 h).elim
  have habs : ∀ t ≤ n, G'.AbsorbedFrom (n - t) ((G'.toMeanPayoff obj).playState ω t) := by
    intro t
    induction t with
    | zero => intro _; exact hn
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      rw [show n - t = (n - (t + 1)) + 1 by omega] at h
      exact h _ _ (hpos' t).2
  have hconst : ∀ i ≥ n, (G'.toMeanPayoff obj).playState ω i = (G'.toMeanPayoff obj).playState ω n := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hab : G'.IsAbsorbing ((G'.toMeanPayoff obj).playState ω n) := by
        have := habs n le_rfl
        rwa [Nat.sub_self] at this
      have h := (hpos' i).2
      rw [ih] at h
      exact hab _ _ h
  set c : ℝ := (((obj j).stateReward ((G'.toMeanPayoff obj).playState ω n) : ℚ) : ℝ)
  have hr : Tendsto (fun i => ((((ω i).reward j : ℚ) : ℝ))) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun i hi => ?_⟩)
    show c = (((ω i).reward j : ℚ) : ℝ)
    rw [(hpos' i).1]
    change c = (((obj j).stateReward ((G'.toMeanPayoff obj).playState ω (i + 1)) : ℚ) : ℝ)
    rw [hconst (i + 1) (by omega)]
  have hav : (G'.toMeanPayoff obj).playAverageReward j ω =
      fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ range N, ((((ω i).reward j : ℚ) : ℝ)) := by
    funext N
    rw [Game.playAverageReward, div_eq_inv_mul]
  unfold Game.LMP
  rw [hav]
  exact hr.cesaro.liminf_eq

end CompleteAux

theorem toZeroSumMeanPayoff_playPayoff_eq_reachProb :
    Statements.toZeroSumMeanPayoff_playPayoff_eq_reachProb_stmt := by
  intro S A Sig _ _ _ _ G T n hn ρ
  let G' := G.absorbTarget T
  let obj : Fin 2 → ReachabilityObjective S := ![.reach T, .negReach T]
  have hn' : G'.IsAbsorbedWithin n := G.absorbTarget_isAbsorbedWithin T n hn
  let hit : (ℕ → (G'.toMeanPayoff obj).Step) → ℝ := fun ω =>
    if (G'.toMeanPayoff obj).playState ω n ∈ T then 1 else 0
  have hint : ∫ ω, hit ω ∂(G'.toMeanPayoff obj).playMeasure ρ = G.reachProb T n ρ := by
    rw [← G.absorbTarget_reachProb T n ρ, ← CompleteAux.integral_W G' obj T ρ n n le_rfl]
    refine integral_congr_ae ?_
    filter_upwards [CompleteAux.ae_stageTrans_pos _ ρ] with ω hpos
    rw [CompleteAux.W_n]
    have hstay : ∀ i, (G'.toMeanPayoff obj).playState ω i ∈ T →
        ∀ m ≥ i, (G'.toMeanPayoff obj).playState ω m ∈ T := by
      intro i hT m hm
      induction m, hm using Nat.le_induction with
      | base => exact hT
      | succ m _ ih =>
        have h := (CompleteAux.pos_trans G' obj ω m (hpos m)).2
        have := G.absorbTarget_isAbsorbing T _ ih _ _ h
        change (ω m).state ∈ T
        rw [show (ω m).state = (G'.toMeanPayoff obj).playState ω m from this]
        exact ih
    simp only [hit]
    congr 1
    exact propext ⟨fun h => ⟨n, le_rfl, h⟩, fun ⟨i, hi, hT⟩ => hstay i hT n hi⟩
  have hLMP : ∀ j, ∀ᵐ ω ∂(G'.toMeanPayoff obj).playMeasure ρ, (G'.toMeanPayoff obj).LMP j ω =
      (((obj j).stateReward ((G'.toMeanPayoff obj).playState ω n) : ℚ) : ℝ) := fun j => by
    filter_upwards [CompleteAux.ae_stageTrans_pos _ ρ] with ω hpos
    exact CompleteAux.LMP_of_pos G' obj n hn' ω hpos j
  constructor
  · change ∫ ω, (G'.toMeanPayoff obj).LMP 0 ω ∂(G'.toMeanPayoff obj).playMeasure ρ = _
    rw [← hint]
    refine integral_congr_ae ?_
    filter_upwards [hLMP 0] with ω h
    rw [h]
    simp only [hit, obj]
    split_ifs with hT <;> simp [ReachabilityObjective.stateReward, hT]
  · change ∫ ω, (G'.toMeanPayoff obj).LMP 1 ω ∂(G'.toMeanPayoff obj).playMeasure ρ = _
    rw [← hint, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hLMP 1] with ω h
    rw [h]
    simp only [hit, obj]
    split_ifs with hT <;> simp [ReachabilityObjective.stateReward, hT]

theorem toZeroSumMeanPayoff_payoff_eq_reachProb :
    Statements.toZeroSumMeanPayoff_payoff_eq_reachProb_stmt := by
  intro S A Sig _ _ _ _ _ G T n hn σ
  rw [← Game.play_payoff_eq_payoff, ← Game.play_payoff_eq_payoff]
  exact toZeroSumMeanPayoff_playPayoff_eq_reachProb G T n hn _

namespace CompleteAux

theorem mem_memoryless_iff {A Sig : Type*} [Fintype A] (π : HistoryStrategy A Sig) :
    π ∈ HistoryStrategy.memoryless ↔
      ∃ τ : FMStrategy A Sig, τ ∈ boundedStrategies 1 ∧ τ.toHistoryStrategy = π := by
  rw [← HistoryStrategy.bounded_one_eq_memoryless]
  rfl

theorem pair_mem_historyProfiles {A Sig : Type*} [Fintype A]
    {C₀ C₁ : Set (HistoryStrategy A Sig)} {η₀ η₁ : HistoryStrategy A Sig} :
    ![η₀, η₁] ∈ historyProfiles ![C₀, C₁] ↔ η₀ ∈ C₀ ∧ η₁ ∈ C₁ := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · exact h0
    · exact h1

end CompleteAux

theorem toZeroSumMeanPayoff_epsAchieves_iff :
    Statements.toZeroSumMeanPayoff_epsAchieves_iff_stmt := by
  intro S A Sig _ _ _ _ _ G T n hn ε θ σ hσ
  have hσm : σ.toHistoryStrategy ∈ HistoryStrategy.memoryless :=
    (CompleteAux.mem_memoryless_iff _).2 ⟨σ, hσ, rfl⟩
  have hpay : ∀ π : FMStrategy A Sig, (G.toZeroSumMeanPayoff T).payoff ![σ, π] 0 =
      G.reachProb T n ![σ.toHistoryStrategy, π.toHistoryStrategy] := fun π => by
    rw [(toZeroSumMeanPayoff_payoff_eq_reachProb G T n hn ![σ, π]).1, Game.toHistoryProfile_pair]
  constructor
  · rintro ⟨⟨π, hπ⟩, hall⟩
    refine ⟨⟨π.toHistoryStrategy, CompleteAux.pair_mem_historyProfiles.2
      ⟨hσm, (CompleteAux.mem_memoryless_iff _).2
        ⟨π, (Game.pair_mem_boundedProfiles.1 hπ).2, rfl⟩⟩⟩, fun π' hπ' => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ :=
      (CompleteAux.mem_memoryless_iff _).1 (CompleteAux.pair_mem_historyProfiles.1 hπ').2
    rw [← hpay]
    exact hall τ (Game.pair_mem_boundedProfiles.2 ⟨hσ, hτ⟩)
  · rintro ⟨⟨π, hπ⟩, hall⟩
    obtain ⟨τ, hτ, -⟩ :=
      (CompleteAux.mem_memoryless_iff _).1 (CompleteAux.pair_mem_historyProfiles.1 hπ).2
    refine ⟨⟨τ, Game.pair_mem_boundedProfiles.2 ⟨hσ, hτ⟩⟩, fun π' hπ' => ?_⟩
    rw [hpay]
    exact hall _ (CompleteAux.pair_mem_historyProfiles.2 ⟨hσm,
      (CompleteAux.mem_memoryless_iff _).2 ⟨π', (Game.pair_mem_boundedProfiles.1 hπ').2, rfl⟩⟩)

theorem corollary_3_6_search :
    Statements.corollary_3_6_search_stmt := by
  intro S A Sig _ _ _ _ _ G T l u _ hl0 hlu hu1 N hN V ε hprom Acc hsound hcomp
  let M : Set (HistoryStrategy A Sig) := HistoryStrategy.memoryless
  let f : HistoryStrategy A Sig → ℝ := fun σ =>
    sInf ((fun π => G.reachProb T N ![σ, π]) '' M)
  have hV : V = sSup (f '' M) := rfl
  have hf_le : ∀ σ, f σ ≤ 1 := fun σ => by
    by_cases hne : ((fun π => G.reachProb T N ![σ, π]) '' M).Nonempty
    · obtain ⟨_, ⟨π, hπ, rfl⟩⟩ := hne
      exact (csInf_le (G.reachProb_image_bddBelow T N (fun π => ![σ, π]) M) ⟨π, hπ, rfl⟩).trans
        (G.reachProb_mem_Icc T _ N).2
    · show sInf ((fun π => G.reachProb T N ![σ, π]) '' M) ≤ 1
      rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
      norm_num
  have hbdd : BddAbove (f '' M) := ⟨1, by rintro _ ⟨σ, _, rfl⟩; exact hf_le σ⟩
  have hε : (ε : ℝ) = ((u : ℝ) - l) / 2 := by simp [ε]
  have hlu' : (l : ℝ) < u := by exact_mod_cast hlu
  have hl0' : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  constructor
  · rintro ⟨σ, hσ⟩
    have h := hsound σ hσ
    have hσ1 : σ ∈ boundedStrategies 1 := (Game.pair_mem_boundedProfiles.1 h.1.choose_spec).1
    obtain ⟨⟨π, hπ⟩, hall⟩ := (toZeroSumMeanPayoff_epsAchieves_iff G T N hN _ _ σ hσ1).1 h
    have hσM : σ.toHistoryStrategy ∈ M := (CompleteAux.pair_mem_historyProfiles.1 hπ).1
    have hinf : (u : ℝ) - ε ≤ f σ.toHistoryStrategy :=
      le_csInf ⟨_, π, (CompleteAux.pair_mem_historyProfiles.1 hπ).2, rfl⟩ (by
        rintro _ ⟨π', hπ', rfl⟩
        exact hall π' (CompleteAux.pair_mem_historyProfiles.2 ⟨hσM, hπ'⟩))
    have hfV : f σ.toHistoryStrategy ≤ V := hV ▸ le_csSup hbdd ⟨_, hσM, rfl⟩
    by_contra hlt
    exact hprom ⟨by linarith, lt_of_not_ge hlt⟩
  · intro hVu
    apply hcomp
    have hε0 : (0 : ℝ) < ε := by rw [hε]; linarith
    have hne : (f '' M).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [hV, h, Real.sSup_empty] at hVu
      linarith
    obtain ⟨_, ⟨σ', hσ'M, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hne (show (u : ℝ) - ε / 6 < sSup (f '' M) by rw [← hV]; linarith)
    obtain ⟨τ, hτ, rfl⟩ := (CompleteAux.mem_memoryless_iff _).1 hσ'M
    refine ⟨ε / 6, by positivity, by linarith, τ,
      (toZeroSumMeanPayoff_epsAchieves_iff G T N hN _ _ τ hτ).2
        ⟨⟨τ.toHistoryStrategy, CompleteAux.pair_mem_historyProfiles.2 ⟨hσ'M, hσ'M⟩⟩,
          fun π hπ => ?_⟩⟩
    exact (hlt.trans_le (csInf_le (G.reachProb_image_bddBelow T N _ M)
      ⟨π, (CompleteAux.pair_mem_historyProfiles.1 hπ).2, rfl⟩)).le

/-- **INTERMEDIATE**: Corollary 3.6 (membership) from Theorem 3.3(2). -/
theorem corollary_3_6_of (h33 : Statements.theorem_3_3_achieve_stmt) :
    Statements.corollary_3_6_stmt := by
  obtain ⟨c, e, h⟩ := h33
  refine ⟨c, e, ?_⟩
  intro states actions signals rewards entries G T R l u b ε L bits bits' s Rs δ
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries R
    (G.toZeroSumMeanPayoff T) b u ε
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hac hl0 hlu hu1 hV hA hRep hrew N hN V hprom
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨gs, hgs, hex, hall⟩ := h5 hV hA hRep (G.toZeroSumMeanPayoff_isZeroSum T) hrew hε
  refine ⟨gs, hgs, hex, fun eval he => ?_⟩
  obtain ⟨hs, hc⟩ := hall eval he
  exact corollary_3_6_search G T l u hac hl0 hlu hu1 N hN hprom _ hs hc

end FMS.Sec4

end
