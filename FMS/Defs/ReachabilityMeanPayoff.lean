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

end ReachabilityGame

end FMS

end
