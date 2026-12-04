module

public import FMS.Defs.Induced
public import FMS.Defs.Reachability

/-!
# Plays and realisation in games with private signals

The "Plays and Strategies", "Strategy profiles, Probability measures", and "Objectives"
paragraphs of Section 2 define probability measures and objectives on
plays. Each coordinate of a play here contains the action vector followed by the entire
joint outcome of the game transition. The current state and signals come from the
previous coordinate, or from the game at stage zero. Personal histories retain only a
player's own signals and actions.

A mixed profile can use private-memory implementations for some players and behavioural
strategies for others. Its trajectories retain the memory vector after each recorded stage.
Projecting away that vector gives the measure used to define realisation. The faithful
bounded classes in Section 3 quantify over realisation against arbitrary
behavioural opponents.

Each play stage has unit duration. A zero-sum objective is the negative of player 1's
liminf for player 2, even for strategies whose averages need not converge. A bridge to
the existing induced-chain payoff and solution notions is a separate result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace FMS

/-- The canonical behavioural representative of a finite implementation profile. -/
noncomputable def FMProfile.toHistoryProfile {k : ℕ} {A Sig : Type*} [Fintype A]
    (σ : FMProfile k A Sig) : HistoryProfile k A Sig :=
  fun i => (σ i).toHistoryStrategy

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

/-- A stage records actions and the transition's rewards, next signals and next state. -/
def Step : Type _ := (Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S

instance : Fintype G.Step :=
  inferInstanceAs (Fintype ((Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S))

instance : MeasurableSpace G.Step := ⊤

instance : MeasurableSingletonClass G.Step := ⟨fun _ => trivial⟩

namespace Step

variable {G}

def act (x : G.Step) : Fin k → A := x.1
def reward (x : G.Step) : Fin k → G.rewards := x.2.1
def sig (x : G.Step) : Fin k → Sig := x.2.2.1
def state (x : G.Step) : S := x.2.2.2

end Step

/-- Current signals at the start of stage `n`. -/
def playSig (ω : ℕ → G.Step) : ℕ → Fin k → Sig
  | 0 => G.sig₀
  | n + 1 => (ω n).sig

/-- Current game state at the start of stage `n`. -/
def playState (ω : ℕ → G.Step) : ℕ → S
  | 0 => G.s₀
  | n + 1 => (ω n).state

/-- Each player's completed personal history before stage `n`. -/
def playPast (ω : ℕ → G.Step) : ℕ → Fin k → PersonalPast A Sig
  | 0, _ => []
  | n + 1, j => playPast ω n j ++ [(G.playSig ω n j, (ω n).act j)]

/-- Extend a nonempty prefix by repeating its last entry. -/
def extendHist {X : Type*} {n : ℕ} (x : Finset.Iic n → X) (i : ℕ) : X :=
  x ⟨min i n, Finset.mem_Iic.2 (min_le_right i n)⟩

/-- One stage under a behavioural profile and the current game and history data. -/
noncomputable def stepDistr (ρ : HistoryProfile k A Sig) (v : S) (s : Fin k → Sig)
    (h : Fin k → PersonalPast A Sig) : Distr G.Step where
  prob x := ReachabilityGame.jointAction ρ h s x.act * G.trans v x.act (x.reward, x.sig, x.state)
  nonneg x := mul_nonneg ((ReachabilityGame.jointAction ρ h s).nonneg _)
    ((G.trans v x.act).nonneg _)
  sum_eq_one := by
    change (∑ x : (Fin k → A) × ((Fin k → G.rewards) × (Fin k → Sig) × S),
        ReachabilityGame.jointAction ρ h s x.1 * G.trans v x.1 x.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
    exact (ReachabilityGame.jointAction ρ h s).sum_eq_one

/-- The conditional law of stage `n+1` on prefixes through stage `n`. -/
noncomputable def stageKernel (ρ : HistoryProfile k A Sig) (n : ℕ) :
    Kernel (Finset.Iic n → G.Step) G.Step :=
  Kernel.ofFunOfCountable fun x =>
    let ω := extendHist x
    (G.stepDistr ρ (G.playState ω (n + 1)) (G.playSig ω (n + 1))
      (G.playPast ω (n + 1))).toPMF.toMeasure

instance (ρ : HistoryProfile k A Sig) (n : ℕ) : IsMarkovKernel (G.stageKernel ρ n) :=
  ⟨fun x => by
    change IsProbabilityMeasure (Distr.toPMF _).toMeasure
    infer_instance⟩

/-- Ionescu–Tulcea law of the infinite play from the game's fixed start. -/
noncomputable def playMeasure (ρ : HistoryProfile k A Sig) : Measure (ℕ → G.Step) :=
  Kernel.trajMeasure (X := fun _ => G.Step)
    (G.stepDistr ρ G.s₀ G.sig₀ (fun _ => [])).toPMF.toMeasure (G.stageKernel ρ)

instance (ρ : HistoryProfile k A Sig) : IsProbabilityMeasure (G.playMeasure ρ) := by
  unfold playMeasure
  infer_instance

/-- The first `N` rewards averaged with one unit of time per stage. -/
noncomputable def playAverageReward (j : Fin k) (ω : ℕ → G.Step) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, (((ω i).reward j : ℚ) : ℝ)) / N

/-- The mean-payoff objective for the rewards received by player `j`. -/
noncomputable def LMP (j : Fin k) (ω : ℕ → G.Step) : ℝ :=
  liminf (G.playAverageReward j ω) atTop

theorem measurable_LMP (j : Fin k) : Measurable (G.LMP j) := by
  apply Measurable.liminf
  intro N
  apply Measurable.div _ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_of_countable (fun x : G.Step => ((x.reward j : ℚ) : ℝ))).comp
    (measurable_pi_apply i)

private noncomputable def rewardBound : ℝ := ∑ r ∈ G.rewards, |(r : ℝ)|

private theorem abs_playAverageReward_le (j : Fin k) (ω : ℕ → G.Step) (N : ℕ) :
    |G.playAverageReward j ω N| ≤ G.rewardBound := by
  by_cases hN : N = 0
  · subst N
    simpa [playAverageReward, rewardBound] using
      (Finset.sum_nonneg (s := G.rewards) fun r _ => abs_nonneg (r : ℝ))
  rw [playAverageReward, abs_div, abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
  calc
    _ ≤ ∑ i ∈ Finset.range N, |(((ω i).reward j : ℚ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, G.rewardBound := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun r : ℚ => |(r : ℝ)|)
        (fun r _ => abs_nonneg (r : ℝ)) ((ω i).reward j).property
    _ = G.rewardBound * N := by simp [mul_comm]

/-- The finite reward set bounds the mean-payoff objective uniformly on plays. -/
theorem exists_abs_LMP_le (j : Fin k) : ∃ B : ℝ, ∀ ω, |G.LMP j ω| ≤ B := by
  refine ⟨G.rewardBound, fun ω => abs_le.mpr ?_⟩
  have h := fun N => abs_le.mp (G.abs_playAverageReward_le j ω N)
  have hlo : ∀ᶠ N in atTop, -G.rewardBound ≤ G.playAverageReward j ω N :=
    Eventually.of_forall fun N => (h N).1
  have hhi : ∀ᶠ N in atTop, G.playAverageReward j ω N ≤ G.rewardBound :=
    Eventually.of_forall fun N => (h N).2
  exact ⟨le_liminf_of_le (isBoundedUnder_of_eventually_le hhi).isCoboundedUnder_ge hlo,
    liminf_le_of_frequently_le hhi.frequently (isBoundedUnder_of_eventually_ge hlo)⟩

theorem integrable_LMP (ρ : HistoryProfile k A Sig) (j : Fin k) :
    Integrable (G.LMP j) (G.playMeasure ρ) := by
  obtain ⟨B, hB⟩ := G.exists_abs_LMP_le j
  exact Integrable.of_bound (G.measurable_LMP j).aestronglyMeasurable B
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)

/-- The objective integral, interpreted as an expectation when the objective is integrable. -/
noncomputable def playExpectedObjective (obj : (ℕ → G.Step) → ℝ)
    (ρ : HistoryProfile k A Sig) : ℝ :=
  ∫ ω, obj ω ∂(G.playMeasure ρ)

/-- Expected mean payoff for player `j`'s stored rewards. -/
noncomputable def playPayoff (ρ : HistoryProfile k A Sig) (j : Fin k) : ℝ :=
  G.playExpectedObjective (G.LMP j) ρ

/-- Unilateral deviations in the admissible set give at most an `ε` gain. -/
def IsEpsNashPlay (obj : Fin k → (ℕ → G.Step) → ℝ)
    (Adm : Set (HistoryProfile k A Sig)) (ε : ℝ) (ρ : HistoryProfile k A Sig) : Prop :=
  ρ ∈ Adm ∧ ∀ ρ' ∈ Adm, ∀ j, (∀ i, i ≠ j → ρ' i = ρ i) →
    G.playExpectedObjective (obj j) ρ' ≤ G.playExpectedObjective (obj j) ρ + ε

/-- The paper's zero-sum objectives, with player 1 at index zero. -/
noncomputable def zeroSumObjectives (G : Game 2 S A Sig) : Fin 2 → (ℕ → G.Step) → ℝ :=
  ![G.LMP 0, fun ω => -G.LMP 0 ω]

theorem integrable_zeroSumObjectives (G : Game 2 S A Sig) (ρ : HistoryProfile 2 A Sig)
    (j : Fin 2) : Integrable (G.zeroSumObjectives j) (G.playMeasure ρ) := by
  fin_cases j
  · exact G.integrable_LMP ρ 0
  · exact (G.integrable_LMP ρ 0).neg

/-- Player 1 has an admissible opponent and guarantees at least `θ - ε` against every such
opponent under the supplied objective. -/
def EpsAchievesPlay (G : Game 2 S A Sig) (obj : (ℕ → G.Step) → ℝ)
    (Adm : Set (HistoryProfile 2 A Sig)) (ε θ : ℝ) (τ : HistoryStrategy A Sig) : Prop :=
  (∃ η, ![τ, η] ∈ Adm) ∧ ∀ η, ![τ, η] ∈ Adm →
    θ - ε ≤ G.playExpectedObjective obj ![τ, η]

end Game

/-- One entry of a profile in which some players use private-memory implementations. -/
abbrev MixedStrategy (A Sig : Type*) [Fintype A] := FMStrategy A Sig ⊕ HistoryStrategy A Sig

abbrev MixedProfile (k : ℕ) (A Sig : Type*) [Fintype A] := Fin k → MixedStrategy A Sig

namespace MixedStrategy

variable {A Sig : Type*} [Fintype A]

/-- Behavioural entries carry singleton memory. -/
def Mem (q : MixedStrategy A Sig) : Type :=
  match q with
  | .inl τ => τ.Mem
  | .inr _ => Unit

instance (q : MixedStrategy A Sig) : Fintype q.Mem := by
  cases q with
  | inl τ => exact τ.instFintype
  | inr _ => exact inferInstanceAs (Fintype Unit)

def initMemory (q : MixedStrategy A Sig) : q.Mem :=
  match q with
  | .inl τ => τ.m₀
  | .inr _ => ()

def act (q : MixedStrategy A Sig) : q.Mem → PersonalPast A Sig → Sig → Distr A :=
  match q with
  | .inl τ => fun m _ => τ.act m
  | .inr η => fun _ => η

noncomputable def up (q : MixedStrategy A Sig) : q.Mem → Sig → A → Distr q.Mem :=
  match q with
  | .inl τ => τ.up
  | .inr _ => fun _ _ _ => (Distr.dirac () : Distr Unit)

end MixedStrategy

/-- Replace implementation entries by their canonical behavioural representatives. -/
noncomputable def MixedProfile.toHistoryProfile {k : ℕ} {A Sig : Type*} [Fintype A]
    (p : MixedProfile k A Sig) : HistoryProfile k A Sig :=
  fun i => match p i with
  | .inl τ => τ.toHistoryStrategy
  | .inr η => η

/-- Use an implementation at `j` and behavioural strategies at every other index. -/
def mixedAt {k : ℕ} {A Sig : Type*} [Fintype A] (j : Fin k) (τ : FMStrategy A Sig)
    (ρ : HistoryProfile k A Sig) : MixedProfile k A Sig :=
  fun i => if i = j then .inl τ else .inr (ρ i)

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

/-- A stage record with each player's private memory after that stage. -/
def MixedStep (p : MixedProfile k A Sig) : Type _ := G.Step × ((i : Fin k) → (p i).Mem)

instance (p : MixedProfile k A Sig) : Fintype (G.MixedStep p) :=
  inferInstanceAs (Fintype (G.Step × ((i : Fin k) → (p i).Mem)))

instance (p : MixedProfile k A Sig) : MeasurableSpace (G.MixedStep p) := ⊤

instance (p : MixedProfile k A Sig) : MeasurableSingletonClass (G.MixedStep p) :=
  ⟨fun _ => trivial⟩

/-- Conditional stage law, including the action-dependent private memory updates.
Players' choices are independent given their incoming memories and histories. -/
noncomputable def mixedStepDistr (p : MixedProfile k A Sig) (v : S) (s : Fin k → Sig)
    (h : Fin k → PersonalPast A Sig) (m : (i : Fin k) → (p i).Mem) : Distr (G.MixedStep p) where
  prob x := (∏ i, (p i).act (m i) (h i) (s i) (x.1.act i) *
    (p i).up (m i) (s i) (x.1.act i) (x.2 i)) *
    G.trans v x.1.act (x.1.reward, x.1.sig, x.1.state)
  nonneg x := mul_nonneg
    (Finset.prod_nonneg fun i _ =>
      mul_nonneg (((p i).act (m i) (h i) (s i)).nonneg _)
        (((p i).up (m i) (s i) (x.1.act i)).nonneg _))
    ((G.trans v x.1.act).nonneg _)
  sum_eq_one := by
    have sum_next_mem (a : Fin k → A) :
        (∑ m' : (i : Fin k) → (p i).Mem, ∏ i,
          (p i).act (m i) (h i) (s i) (a i) * (p i).up (m i) (s i) (a i) (m' i)) =
        ∏ i, (p i).act (m i) (h i) (s i) (a i) := by
      rw [← Fintype.prod_sum (fun i m' =>
        (p i).act (m i) (h i) (s i) (a i) * (p i).up (m i) (s i) (a i) m')]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
    change (∑ x : ((Fin k → A) × ((Fin k → G.rewards) × (Fin k → Sig) × S)) ×
        ((i : Fin k) → (p i).Mem),
      (∏ i, (p i).act (m i) (h i) (s i) (x.1.1 i) *
        (p i).up (m i) (s i) (x.1.1 i) (x.2 i)) * G.trans v x.1.1 x.1.2) = 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, sum_next_mem, ← Finset.mul_sum, Distr.sum_eq_one, mul_one]
    rw [← Fintype.prod_sum (fun i a => (p i).act (m i) (h i) (s i) a)]
    exact Finset.prod_eq_one fun i _ => ((p i).act (m i) (h i) (s i)).sum_eq_one

/-- The next-stage kernel reads incoming memory from the last record of the prefix. -/
noncomputable def mixedStageKernel (p : MixedProfile k A Sig) (n : ℕ) :
    Kernel (Finset.Iic n → G.MixedStep p) (G.MixedStep p) :=
  Kernel.ofFunOfCountable fun x =>
    let ω : ℕ → G.Step := fun i => (extendHist x i).1
    let m := (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2
    (G.mixedStepDistr p (G.playState ω (n + 1)) (G.playSig ω (n + 1))
      (G.playPast ω (n + 1)) m).toPMF.toMeasure

instance (p : MixedProfile k A Sig) (n : ℕ) : IsMarkovKernel (G.mixedStageKernel p n) :=
  ⟨fun x => by
    change IsProbabilityMeasure (Distr.toPMF _).toMeasure
    infer_instance⟩

/-- The trajectory of the play together with the private memories. -/
noncomputable def mixedMeasure (p : MixedProfile k A Sig) : Measure (ℕ → G.MixedStep p) :=
  Kernel.trajMeasure (X := fun _ => G.MixedStep p)
    (G.mixedStepDistr p G.s₀ G.sig₀ (fun _ => []) (fun i => (p i).initMemory)).toPMF.toMeasure
    (G.mixedStageKernel p)

instance (p : MixedProfile k A Sig) : IsProbabilityMeasure (G.mixedMeasure p) := by
  unfold mixedMeasure
  infer_instance

/-- Forget the private memories from each record. -/
def mixedPlay (p : MixedProfile k A Sig) (ω : ℕ → G.MixedStep p) : ℕ → G.Step :=
  fun n => (ω n).1

theorem measurable_mixedPlay (p : MixedProfile k A Sig) : Measurable (G.mixedPlay p) :=
  Measurable.of_eval fun n =>
    (measurable_of_countable (fun x : G.MixedStep p => (x.1 : G.Step))).comp
      (measurable_pi_apply n)

/-- The play measure of a mixed profile. -/
noncomputable def mixedPlayMeasure (p : MixedProfile k A Sig) : Measure (ℕ → G.Step) :=
  (G.mixedMeasure p).map (G.mixedPlay p)

instance (p : MixedProfile k A Sig) : IsProbabilityMeasure (G.mixedPlayMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff (G.measurable_mixedPlay p).aemeasurable).2 inferInstance

/-- An implementation realises a strategy when both induce the same play measure
against every behavioural profile of the other players. -/
def Realises (j : Fin k) (τ : FMStrategy A Sig) (η : HistoryStrategy A Sig) : Prop :=
  ∀ ρ : HistoryProfile k A Sig,
    G.mixedPlayMeasure (mixedAt j τ ρ) = G.playMeasure (Function.update ρ j η)

/-- Two strategies at player `j` induce the same play measure against all behavioural opponents. -/
def PlayEquivalentAt (j : Fin k) (η η' : HistoryStrategy A Sig) : Prop :=
  ∀ ρ : HistoryProfile k A Sig,
    G.playMeasure (Function.update ρ j η) = G.playMeasure (Function.update ρ j η')

/-- The paper's bounded behavioural class for player `j` in this game. -/
def realisedBounded (j : Fin k) (b : ℕ) : Set (HistoryStrategy A Sig) :=
  {η | ∃ τ ∈ boundedStrategies b, G.Realises j τ η}

/-- The paper's admissible profiles under the vector of memory bounds. -/
def realisedBoundedProfiles (b : Fin k → ℕ) : Set (HistoryProfile k A Sig) :=
  historyProfiles fun i => G.realisedBounded i (b i)

end Game

end FMS

end
