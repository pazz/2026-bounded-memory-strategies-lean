module

public import FMS.Defs.ReachabilitySolution
public import FMS.Defs.Induced
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Reachability as mean payoff

The reduction games in §4.2 have an absorbing target. Attach its indicator, or the
negative indicator for the minimising player, as a reward determined by the destination
state. Once the state is absorbed the reward is constant, with a value of zero on
non-target states. Any finite prefix of rewards disappears in the mean payoff.

The translation keeps states, actions, signals and transition probabilities. Both
games can therefore use the same finite-memory implementations, including one-mode
implementations. Reward values are carried in the outcome's reward component and
are not added to the signals. For a common target, `absorbTarget` makes it absorbing
before the reward translation and preserves the finite-horizon hit probability. It emits
the initial signal vector after a hit, when the reachability outcome is already settled.
Destination indicators may pay once on entry to a target, which contributes only a
finite prefix alongside its absorbing rewards.
-/

@[expose] public section

namespace FMS

/-- The fixed reward alphabet for signed reachability indicators. -/
def reachabilityRewards : Finset ℚ := {-1, 0, 1}

namespace ReachabilityObjective

/-- The signed indicator of the target at the destination state. -/
def stateReward {S : Type*} [DecidableEq S] (obj : ReachabilityObjective S) (s : S) :
    reachabilityRewards :=
  match obj with
  | .reach T => if s ∈ T then ⟨1, by simp [reachabilityRewards]⟩
    else ⟨0, by simp [reachabilityRewards]⟩
  | .negReach T => if s ∈ T then ⟨-1, by simp [reachabilityRewards]⟩
    else ⟨0, by simp [reachabilityRewards]⟩

end ReachabilityObjective

namespace ReachabilityGame

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]

/-- Stop at the first visit to the common target. On the target, the state stays put
and the initial signal vector is emitted. The signal/state kernel before the hit is unchanged. -/
noncomputable def absorbTarget (G : ReachabilityGame k S A Sig) (T : Finset S) :
    ReachabilityGame k S A Sig := by
  classical
  exact { G with trans := fun s a =>
    if s ∈ T then Distr.dirac (G.sig₀, s) else G.trans s a }

theorem absorbTarget_isAbsorbing (G : ReachabilityGame k S A Sig) (T : Finset S) (s : S)
    (hs : s ∈ T) : (G.absorbTarget T).IsAbsorbing s := by
  intro a o ho
  classical
  by_cases h : o = (G.sig₀, s)
  · exact congrArg Prod.snd h
  · simp [absorbTarget, hs, Distr.dirac, h] at ho

theorem absorbTarget_absorbedFrom (G : ReachabilityGame k S A Sig) (T : Finset S)
    (n : ℕ) (s : S) (h : G.AbsorbedFrom n s) : (G.absorbTarget T).AbsorbedFrom n s := by
  have stays {s} (hs : (G.absorbTarget T).IsAbsorbing s) (m : ℕ) :
      (G.absorbTarget T).AbsorbedFrom m s := by
    induction m with
    | zero => exact hs
    | succ m ih =>
      intro a o ho
      rw [hs a o ho]
      exact ih
  induction n generalizing s with
  | zero =>
    by_cases hs : s ∈ T
    · exact G.absorbTarget_isAbsorbing T s hs
    · intro a o ho
      exact h a o (by simpa [absorbTarget, hs] using ho)
  | succ n ih =>
    by_cases hs : s ∈ T
    · exact stays (G.absorbTarget_isAbsorbing T s hs) (n + 1)
    · intro a o ho
      exact ih o.2 (h a o (by simpa [absorbTarget, hs] using ho))

theorem absorbTarget_isAbsorbedWithin (G : ReachabilityGame k S A Sig) (T : Finset S)
    (n : ℕ) (h : G.IsAbsorbedWithin n) : (G.absorbTarget T).IsAbsorbedWithin n :=
  G.absorbTarget_absorbedFrom T n G.s₀ h

theorem absorbTarget_reachFrom (G : ReachabilityGame k S A Sig) (T : Finset S)
    (σ : HistoryProfile k A Sig) (n : ℕ) (s : S) (h : Fin k → PersonalPast A Sig)
    (t : Fin k → Sig) : (G.absorbTarget T).reachFrom T σ n s h t = G.reachFrom T σ n s h t := by
  induction n generalizing s h t with
  | zero => rfl
  | succ n ih =>
    by_cases hs : s ∈ T
    · simp [reachFrom, hs]
    · simp only [reachFrom, hs, ite_false, ih]
      simp [absorbTarget, hs]

/-- Stopping at the target preserves its probability of being hit under every behavioural
profile and at every horizon. -/
@[simp] theorem absorbTarget_reachProb (G : ReachabilityGame k S A Sig) (T : Finset S)
    (n : ℕ) (σ : HistoryProfile k A Sig) :
    (G.absorbTarget T).reachProb T n σ = G.reachProb T n σ :=
  G.absorbTarget_reachFrom T σ n _ _ _

/-- Attach a deterministic vector of signed target indicators to each successor, preserving
the signal/state kernel and the initial conditions. -/
noncomputable def toMeanPayoff (G : ReachabilityGame k S A Sig)
    (obj : Fin k → ReachabilityObjective S) : Game k S A Sig where
  rewards := reachabilityRewards
  trans s a :=
    { prob := fun o => if o.1 = (fun j => (obj j).stateReward o.2.2) then G.trans s a o.2 else 0
      nonneg := fun o => by split_ifs <;> [exact (G.trans s a).nonneg o.2; exact le_rfl]
      sum_eq_one := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simpa using (G.trans s a).sum_eq_one }
  s₀ := G.s₀
  sig₀ := G.sig₀

variable (G : ReachabilityGame k S A Sig) (obj : Fin k → ReachabilityObjective S)

/-- Forgetting the reward recovers the original signal/state distribution. -/
@[simp] theorem toMeanPayoff_sum_reward (s : S) (a : Fin k → A) (t : Fin k → Sig) (y : S) :
    (∑ c : Fin k → (G.toMeanPayoff obj).rewards, (G.toMeanPayoff obj).trans s a (c, t, y)) =
      G.trans s a (t, y) := by
  change (∑ c : Fin k → reachabilityRewards, (G.toMeanPayoff obj).trans s a (c, t, y)) = _
  classical
  simp [toMeanPayoff]

/-- Opposite objectives on the same target yield a zero-sum mean-payoff game. -/
theorem toMeanPayoff_isZeroSum (G : ReachabilityGame 2 S A Sig) (T : Finset S) :
    (G.toMeanPayoff ![.reach T, .negReach T]).IsZeroSum := by
  intro s a c t y h
  simp only [toMeanPayoff] at h
  split_ifs at h with hc
  · subst c
    by_cases hy : y ∈ T <;> simp [ReachabilityObjective.stateReward, hy]
  · exact (lt_irrefl 0 h).elim

/-- The two-player reachability translation used in the completeness reduction. -/
noncomputable def toZeroSumMeanPayoff (G : ReachabilityGame 2 S A Sig) (T : Finset S) :
    Game 2 S A Sig :=
  (G.absorbTarget T).toMeanPayoff ![.reach T, .negReach T]

theorem toZeroSumMeanPayoff_isZeroSum (G : ReachabilityGame 2 S A Sig) (T : Finset S) :
    (G.toZeroSumMeanPayoff T).IsZeroSum :=
  (G.absorbTarget T).toMeanPayoff_isZeroSum T

variable (σ : FMProfile k A Sig)

/-- The induced transition probabilities are the original signal/state probabilities mixed
over the common action and memory updates. -/
theorem toMeanPayoff_inducedProb (X Y : (G.toMeanPayoff obj).InducedState σ) :
    (G.toMeanPayoff obj).inducedProb σ X Y =
      ∑ a : Fin k → A, Game.jointProb σ X.2.1 X.2.2 a Y.2.1 * G.trans X.1 a (Y.2.2, Y.1) := by
  simp only [Game.inducedProb, ← Finset.mul_sum, toMeanPayoff_sum_reward]

/-- Every positive induced transition projects to a positive outcome of the arena. -/
theorem exists_outcome_of_inducedProb_pos {X Y : (G.toMeanPayoff obj).InducedState σ}
    (h : 0 < (G.toMeanPayoff obj).inducedProb σ X Y) :
    ∃ a : Fin k → A, 0 < G.trans X.1 a (Y.2.2, Y.1) := by
  rw [toMeanPayoff_inducedProb] at h
  obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg fun a _ =>
    mul_nonneg (Game.jointProb_nonneg σ _ _ _ _) ((G.trans X.1 a).nonneg (Y.2.2, Y.1))).mp h
  exact ⟨a, pos_of_mul_pos_right ha (Game.jointProb_nonneg σ _ _ _ _)⟩

/-- At the arena's absorption bound, any supported induced run has an absorbing
arena-state coordinate. Its memory and signal coordinates can continue to move. -/
theorem toMeanPayoff_absorbing_at (n : ℕ) (ω : ℕ → (G.toMeanPayoff obj).InducedState σ)
    (hn : G.AbsorbedFrom n (ω 0).1)
    (hstep : ∀ m, 0 < (G.toMeanPayoff obj).inducedProb σ (ω m) (ω (m + 1))) :
    G.IsAbsorbing (ω n).1 := by
  induction n generalizing ω with
  | zero => exact hn
  | succ n ih =>
    obtain ⟨a, ha⟩ := G.exists_outcome_of_inducedProb_pos obj σ (hstep 0)
    exact ih (fun m => ω (m + 1)) (hn a ((ω 1).2.2, (ω 1).1) ha) (fun m => hstep (m + 1))

/-- In the arena stopped on the target, the terminal state's membership records a hit
at any time through the absorption bound. -/
theorem absorbTarget_mem_iff_hit (T : Finset S) (n : ℕ)
    (ω : ℕ → ((G.absorbTarget T).toMeanPayoff obj).InducedState σ)
    (hstep : ∀ m, 0 < ((G.absorbTarget T).toMeanPayoff obj).inducedProb σ (ω m) (ω (m + 1))) :
    (ω n).1 ∈ T ↔ ∃ m ≤ n, (ω m).1 ∈ T := by
  refine ⟨fun ht => ⟨n, le_rfl, ht⟩, ?_⟩
  rintro ⟨m, hmn, hm⟩
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    obtain ⟨a, ha⟩ := (G.absorbTarget T).exists_outcome_of_inducedProb_pos obj σ (hstep n)
    have hsame := G.absorbTarget_isAbsorbing T (ω n).1 ih a
      ((ω (n + 1)).2.2, (ω (n + 1)).1) ha
    change (ω (n + 1)).1 = (ω n).1 at hsame
    rw [hsame]
    exact ih

variable [DecidableEq Sig]

/-- Conditioning on an induced edge retains its deterministic destination reward. -/
theorem toMeanPayoff_inducedReward (j : Fin k) {X Y : (G.toMeanPayoff obj).InducedState σ}
    (h : 0 < (G.toMeanPayoff obj).inducedProb σ X Y) :
    ((G.toMeanPayoff obj).inducedChain σ j).r X Y =
      (((obj j).stateReward Y.1 : ℚ) : ℝ) := by
  let c₀ : Fin k → reachabilityRewards := fun i => (obj i).stateReward Y.1
  change (G.toMeanPayoff obj).inducedRewardMass σ j X Y /
    (G.toMeanPayoff obj).inducedProb σ X Y = _
  have hMass : (G.toMeanPayoff obj).inducedRewardMass σ j X Y =
      ((c₀ j : ℚ) : ℝ) * (G.toMeanPayoff obj).inducedProb σ X Y := by
    rw [toMeanPayoff_inducedProb, Finset.mul_sum]
    unfold Game.inducedRewardMass
    apply Finset.sum_congr rfl
    intro a _
    classical
    change (∑ c : Fin k → reachabilityRewards, ((c j : ℚ) : ℝ) *
      Game.jointProb σ X.2.1 X.2.2 a Y.2.1 *
        (if c = c₀ then G.trans X.1 a (Y.2.2, Y.1) else 0)) = _
    rw [Finset.sum_eq_single c₀]
    · simp [mul_assoc]
    · intro c _ hc
      simp [hc]
    · simp
  rw [hMass, mul_div_cancel_right₀ _ h.ne']

/-- After the absorption bound the supported run pays the same signed target indicator
at every step, even when the strategy continues to update its memory. -/
theorem toMeanPayoff_reward_after_absorption (j : Fin k) (n : ℕ)
    (ω : ℕ → (G.toMeanPayoff obj).InducedState σ)
    (hn : G.AbsorbedFrom n (ω 0).1)
    (hstep : ∀ m, 0 < (G.toMeanPayoff obj).inducedProb σ (ω m) (ω (m + 1)))
    (m : ℕ) (hm : n ≤ m) :
    ((G.toMeanPayoff obj).inducedChain σ j).r (ω m) (ω (m + 1)) =
      (((obj j).stateReward (ω n).1 : ℚ) : ℝ) := by
  have habs := G.toMeanPayoff_absorbing_at obj σ n ω hn hstep
  have hstate : ∀ p ≥ n, (ω p).1 = (ω n).1 := by
    intro p hp
    induction p, hp using Nat.le_induction with
    | base => rfl
    | succ p _ ih =>
      obtain ⟨a, ha⟩ := G.exists_outcome_of_inducedProb_pos obj σ (hstep p)
      rw [ih] at ha
      exact habs a ((ω (p + 1)).2.2, (ω (p + 1)).1) ha
  rw [G.toMeanPayoff_inducedReward obj σ j (hstep m), hstate (m + 1) (by omega)]


open Filter in
open scoped Topology in
/-- The mean-payoff ratio on a supported run is the signed indicator of its state
at the absorption bound. -/
theorem toMeanPayoff_MPR_of_absorption (j : Fin k) (n : ℕ)
    (ω : ℕ → (G.toMeanPayoff obj).InducedState σ)
    (hn : G.AbsorbedFrom n (ω 0).1)
    (hstep : ∀ m, 0 < (G.toMeanPayoff obj).inducedProb σ (ω m) (ω (m + 1))) :
    ((G.toMeanPayoff obj).inducedChain σ j).MPR ω =
      (((obj j).stateReward (ω n).1 : ℚ) : ℝ) := by
  let M := (G.toMeanPayoff obj).inducedChain σ j
  let c : ℝ := ((obj j).stateReward (ω n).1 : ℚ)
  have hr : Tendsto (fun m => M.r (ω m) (ω (m + 1))) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm =>
      (G.toMeanPayoff_reward_after_absorption obj σ j n ω hn hstep m hm).symm⟩)
  have hd (m : ℕ) : M.cumDuration ω m = m := by
    simp only [MarkovChain.cumDuration]
    have hone (i : ℕ) : M.d (ω i) (ω (i + 1)) = 1 :=
      (G.toMeanPayoff obj).inducedChain_d_of_pos σ j (hstep i)
    simp [hone]
  have ht : Tendsto (fun m => M.cumReward ω m / M.cumDuration ω m) atTop (𝓝 c) := by
    simpa only [hd, MarkovChain.cumReward, div_eq_inv_mul] using hr.cesaro
  exact ht.liminf_eq

/-- On every supported run from the initial state, player 0's mean payoff in the translated
zero-sum game equals the indicator of a target hit through the original absorption bound. -/
theorem toZeroSumMeanPayoff_MPR_eq_hit (G : ReachabilityGame 2 S A Sig) (T : Finset S)
    (σ : FMProfile 2 A Sig) (n : ℕ) (hn : G.IsAbsorbedWithin n)
    (ω : ℕ → (G.toZeroSumMeanPayoff T).InducedState σ)
    (hstart : ω 0 = (G.toZeroSumMeanPayoff T).initState σ)
    (hstep : ∀ m, 0 < (G.toZeroSumMeanPayoff T).inducedProb σ (ω m) (ω (m + 1))) :
    ((G.toZeroSumMeanPayoff T).inducedChain σ 0).MPR ω =
      if ∃ m ≤ n, (ω m).1 ∈ T then 1 else 0 := by
  classical
  let G' := G.absorbTarget T
  let obj : Fin 2 → ReachabilityObjective S := ![.reach T, .negReach T]
  have hbound : G'.AbsorbedFrom n (ω 0).1 := by
    rw [hstart]
    exact G.absorbTarget_isAbsorbedWithin T n hn
  have hMPR := G'.toMeanPayoff_MPR_of_absorption obj σ 0 n ω hbound hstep
  change ((G.toZeroSumMeanPayoff T).inducedChain σ 0).MPR ω = _ at hMPR
  rw [hMPR]
  have hhit := G.absorbTarget_mem_iff_hit obj σ T n ω hstep
  by_cases ht : (ω n).1 ∈ T
  · simp [obj, ReachabilityObjective.stateReward, ht, hhit.mp ht]
  · have hno : ¬ ∃ m ≤ n, (ω m).1 ∈ T := fun h => ht (hhit.mpr h)
    rw [ite_eq_right hno]
    simp [obj, ReachabilityObjective.stateReward, ht]

end ReachabilityGame

end FMS

end
