module

public import FMS.Sec2.PlayTraj
public import FMS.Statements.PlayMeasure

/-!
# Mixed-profile realisation

The play law of a mixed profile (implementations for some players, behavioural strategies
for the others) equals the play law of its behavioural representative
(`mixed_playMeasure_eq`). The proof computes cylinder masses on both sides.

* On the mixed side, the mass of a play prefix `y₀ … yₙ` together with memory vector `m`
  after stage `n` is `(∏_{t ≤ n} Δₜ) · ∏ᵢ wtᵢ(pastᵢ, mᵢ)` (`integral_mixedCyl`), where
  `wt` is the implementation's memory weight (`FMStrategy.memoryWeights`) for implemented
  players and the likelihood of the own actions for behavioural players.
* On the behavioural side the mass of the prefix is `(∏_{t ≤ n} Δₜ) · ∏ᵢ likᵢ(pastᵢ)`
  (`integral_playCyl`).
* Summing over `m` replaces each weight by its total, which is the likelihood under the
  canonical behavioural representative (`sum_wt`, from `memoryWeights_sum_append`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS

open MeasureTheory ProbabilityTheory Finset

/-! ### Likelihoods and memory weights -/

namespace HistoryStrategy

variable {A Sig : Type*} [Fintype A]

/-- Likelihood of the own actions in `h` after the completed history `acc`. -/
noncomputable def lik (η : HistoryStrategy A Sig) : PersonalPast A Sig → PersonalPast A Sig → ℝ
  | _, [] => 1
  | acc, (s, a) :: h => η acc s a * lik η (acc ++ [(s, a)]) h

theorem lik_append (η : HistoryStrategy A Sig) (acc h : PersonalPast A Sig) (s : Sig) (a : A) :
    lik η acc (h ++ [(s, a)]) = lik η acc h * η (acc ++ h) s a := by
  induction h generalizing acc with
  | nil => simp [lik]
  | cons sa h ih =>
    obtain ⟨s', a'⟩ := sa
    simp only [List.cons_append, lik, ih, List.append_assoc, List.nil_append]
    ring

end HistoryStrategy

namespace MixedStrategy

variable {A Sig : Type*} [Fintype A]

/-- The behavioural strategy of one entry of a mixed profile. -/
noncomputable def toHist : MixedStrategy A Sig → HistoryStrategy A Sig
  | .inl τ => τ.toHistoryStrategy
  | .inr η => η

/-- Joint weight of the final memory and the own actions of a completed history. -/
noncomputable def wt : (q : MixedStrategy A Sig) → PersonalPast A Sig → q.Mem → ℝ
  | .inl τ, h => τ.memoryWeights h
  | .inr η, h => fun _ => HistoryStrategy.lik η [] h

theorem memoryWeightsFrom_append (τ : FMStrategy A Sig) (h : PersonalPast A Sig) (s : Sig)
    (a : A) (w : τ.Mem → ℝ) :
    τ.memoryWeightsFrom (h ++ [(s, a)]) w =
      fun m' => ∑ m, τ.memoryWeightsFrom h w m * τ.act m s a * τ.up m s a m' := by
  induction h generalizing w with
  | nil => rfl
  | cons sa h ih => exact ih _

theorem wt_append (q : MixedStrategy A Sig) (h : PersonalPast A Sig) (s : Sig) (a : A)
    (m : q.Mem) :
    q.wt (h ++ [(s, a)]) m = ∑ m', q.wt h m' * (q.act m' h s a * q.up m' s a m) := by
  cases q with
  | inl τ =>
    change τ.memoryWeightsFrom (h ++ [(s, a)]) _ m = ∑ m', τ.memoryWeights h m' * _
    rw [memoryWeightsFrom_append]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [FMStrategy.memoryWeights, act, up]
    ring
  | inr η =>
    change HistoryStrategy.lik η [] (h ++ [(s, a)]) =
      ∑ _m' : Unit, HistoryStrategy.lik η [] h * (η h s a * (Distr.dirac () : Distr Unit) m)
    rw [HistoryStrategy.lik_append]
    simp [Distr.dirac]

theorem wt_nil_sum (q : MixedStrategy A Sig) (f : q.Mem → ℝ) :
    ∑ m, q.wt [] m * f m = f q.initMemory := by
  cases q with
  | inl τ =>
    change ∑ m : τ.Mem, (Distr.dirac τ.m₀ : Distr τ.Mem) m * f m = f τ.m₀
    rw [Finset.sum_eq_single τ.m₀ (fun b _ hb => by simp [Distr.dirac, hb]) (by simp)]
    simp [Distr.dirac]
  | inr η =>
    change ∑ m : Unit, HistoryStrategy.lik η [] [] * f m = f ()
    simp only [HistoryStrategy.lik, one_mul]
    exact Finset.sum_singleton (fun m : Unit => f m) ()

theorem wt_nil_init (q : MixedStrategy A Sig) : q.wt [] q.initMemory = 1 := by
  cases q with
  | inl τ => simp [wt, FMStrategy.memoryWeights, FMStrategy.memoryWeightsFrom, Distr.dirac,
      initMemory]
  | inr η => simp [wt, HistoryStrategy.lik]

theorem wt_nil_of_ne (q : MixedStrategy A Sig) {m : q.Mem} (hm : m ≠ q.initMemory) :
    q.wt [] m = 0 := by
  cases q with
  | inl τ =>
    change (Distr.dirac τ.m₀ : Distr τ.Mem) m = 0
    simp only [Distr.dirac]
    exact if_neg hm
  | inr η => exact absurd rfl hm

theorem sum_wt (q : MixedStrategy A Sig) (h : PersonalPast A Sig) :
    ∑ m, q.wt h m = HistoryStrategy.lik q.toHist [] h := by
  cases q with
  | inl τ =>
    change ∑ m, τ.memoryWeights h m = HistoryStrategy.lik τ.toHistoryStrategy [] h
    induction h using List.reverseRecOn with
    | nil => simp [FMStrategy.memoryWeights, FMStrategy.memoryWeightsFrom, Distr.dirac,
        HistoryStrategy.lik]
    | append_singleton h sa ih =>
      obtain ⟨s, a⟩ := sa
      rw [FMStrategy.memoryWeights_sum_append, ih, HistoryStrategy.lik_append, List.nil_append]
  | inr η =>
    change ∑ _m : Unit, HistoryStrategy.lik η [] h = HistoryStrategy.lik η [] h
    simp

end MixedStrategy

theorem MixedProfile.toHistoryProfile_apply {k : ℕ} {A Sig : Type*} [Fintype A]
    (p : MixedProfile k A Sig) (i : Fin k) : p.toHistoryProfile i = (p i).toHist := by
  unfold MixedProfile.toHistoryProfile MixedStrategy.toHist
  cases p i <;> rfl

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

/-! ### Dependence of the play data on prefixes -/

theorem playState_congr {ω ω' : ℕ → G.Step} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    G.playState ω n = G.playState ω' n := by
  cases n with
  | zero => rfl
  | succ n => simp only [playState, h n (Nat.lt_succ_self n)]

theorem playSig_congr {ω ω' : ℕ → G.Step} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    G.playSig ω n = G.playSig ω' n := by
  cases n with
  | zero => rfl
  | succ n => simp only [playSig, h n (Nat.lt_succ_self n)]

theorem playPast_congr {ω ω' : ℕ → G.Step} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    G.playPast ω n = G.playPast ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [playPast, ih (fun i hi => h i (by omega)),
      G.playSig_congr (fun i hi => h i (by omega)) (n := n), h n (Nat.lt_succ_self n)]

theorem extendHist_of_le {X : Type*} {n : ℕ} (x : Finset.Iic n → X) {i : ℕ} (hi : i ≤ n) :
    extendHist x i = x ⟨i, Finset.mem_Iic.2 hi⟩ := by
  simp [extendHist, min_eq_left hi]

/-- The transition probability of stage `t` of the play `y`. -/
noncomputable def stageTrans (y : ℕ → G.Step) (t : ℕ) : ℝ :=
  G.trans (G.playState y t) (y t).act ((y t).reward, (y t).sig, (y t).state)

/-! ### Cylinder masses of the mixed measure -/

variable (p : MixedProfile k A Sig)

/-- A stage record together with the memory after it. -/
def mixedPt (x : G.Step) (m : (i : Fin k) → (p i).Mem) : G.MixedStep p := (x, m)

/-- Play prefix `y₀ … yₙ` with memory `m` after stage `n`. -/
def mixedCyl (n : ℕ) (y : ℕ → G.Step) (m : (i : Fin k) → (p i).Mem) :
    Set (ℕ → G.MixedStep p) :=
  {ω | (∀ i ≤ n, (ω i).1 = y i) ∧ (ω n).2 = m}

/-- The predicted mass of `mixedCyl`. -/
noncomputable def mixedCylMass (n : ℕ) (y : ℕ → G.Step) (m : (i : Fin k) → (p i).Mem) : ℝ :=
  (∏ t ∈ range (n + 1), G.stageTrans y t) * ∏ i, (p i).wt (G.playPast y (n + 1) i) (m i)

theorem measurableSet_of_dep {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {s : Set (ℕ → X)} (n : ℕ)
    (h : ∀ ω ω' : ℕ → X, (∀ i ≤ n, ω i = ω' i) → (ω ∈ s ↔ ω' ∈ s)) : MeasurableSet s := by
  have : s = Preorder.frestrictLe n ⁻¹'
      {z | ∃ ω ∈ s, Preorder.frestrictLe n ω = z} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    refine ⟨fun hω => ⟨ω, hω, rfl⟩, fun ⟨ω', hω', he⟩ => (h ω' ω fun i hi => ?_).1 hω'⟩
    have := congrFun he ⟨i, Finset.mem_Iic.2 hi⟩
    simpa [Preorder.frestrictLe] using this
  rw [this]
  exact Preorder.measurable_frestrictLe n (Set.Countable.measurableSet (Set.to_countable _))

theorem measurableSet_mixedCyl (n : ℕ) (y : ℕ → G.Step) (m : (i : Fin k) → (p i).Mem) :
    MeasurableSet (G.mixedCyl p n y m) :=
  measurableSet_of_dep n fun ω ω' h => by
    simp only [mixedCyl, Set.mem_setOf_eq]
    rw [h n le_rfl]
    exact and_congr_left' (forall₂_congr fun i hi => by rw [h i hi])

/-- One step of the mixed process, against the prior weights of all memory vectors. -/
theorem sum_wt_mul_mixedStepDistr (v : S) (s : Fin k → Sig) (h : Fin k → PersonalPast A Sig)
    (x : G.Step) (m : (i : Fin k) → (p i).Mem) :
    ∑ m' : (i : Fin k) → (p i).Mem, (∏ i, (p i).wt (h i) (m' i)) *
        G.mixedStepDistr p v s h m' (x, m) =
      (∏ i, (p i).wt (h i ++ [(s i, x.act i)]) (m i)) *
        G.trans v x.act (x.reward, x.sig, x.state) := by
  change ∑ m' : (i : Fin k) → (p i).Mem, (∏ i, (p i).wt (h i) (m' i)) *
      ((∏ i, (p i).act (m' i) (h i) (s i) (x.act i) * (p i).up (m' i) (s i) (x.act i) (m i)) *
        G.trans v x.act (x.reward, x.sig, x.state)) = _
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_sum (fun i (mi : (p i).Mem) =>
    (p i).wt (h i) mi * ((p i).act mi (h i) (s i) (x.act i) * (p i).up mi (s i) (x.act i) (m i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MixedStrategy.wt_append]

theorem integral_mixedCyl (y : ℕ → G.Step) :
    ∀ n (m : (i : Fin k) → (p i).Mem),
      ∫ ω, (G.mixedCyl p n y m).indicator 1 ω ∂(G.mixedMeasure p) = G.mixedCylMass p n y m := by
  intro n
  induction n with
  | zero =>
    intro m
    have hset : {ω : ℕ → G.MixedStep p | ω 0 ∈ ({G.mixedPt p (y 0) m} : Set _)} =
        G.mixedCyl p 0 y m := by
      ext ω
      simp only [mixedCyl, Set.mem_setOf_eq, Nat.le_zero, forall_eq, mixedPt]
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
    have hind : (G.mixedCyl p 0 y m).indicator (1 : (ℕ → G.MixedStep p) → ℝ) =
        fun ω => ({G.mixedPt p (y 0) m} : Set _).indicator (1 : G.MixedStep p → ℝ)
          (ω 0) := by
      rw [← hset]; rfl
    rw [hind, mixedMeasure]
    beta_reduce
    rw [Traj.integral_comp_zero_trajMeasure, Traj.integral_indicator_singleton]
    have := G.sum_wt_mul_mixedStepDistr p G.s₀ G.sig₀ (fun _ => []) (y 0) m
    rw [Finset.sum_eq_single (fun i => (p i).initMemory) (fun m' _ hm' => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hm'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) ((p i).wt_nil_of_ne hi), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at this
    simp only [MixedStrategy.wt_nil_init, Finset.prod_const_one, one_mul] at this
    rw [mixedCylMass, Finset.prod_range_one, mul_comm]
    exact this
  | succ n ih =>
    intro m
    let f : ((i : Finset.Iic n) → G.MixedStep p) → ℝ :=
      ({z | ∀ i : Finset.Iic n, (z i).1 = y i}).indicator 1
    let g : G.MixedStep p → ℝ := ({G.mixedPt p (y (n + 1)) m} : Set _).indicator 1
    let Kc : ((i : Fin k) → (p i).Mem) → ℝ := fun m' =>
      G.mixedStepDistr p (G.playState y (n + 1)) (G.playSig y (n + 1)) (G.playPast y (n + 1)) m'
        (G.mixedPt p (y (n + 1)) m)
    have hfr (ω : ℕ → G.MixedStep p) :
        Preorder.frestrictLe n ω ∈ {z : (i : Finset.Iic n) → G.MixedStep p |
          ∀ i : Finset.Iic n, (z i).1 = y i} ↔ ∀ i ≤ n, (ω i).1 = y i := by
      simp only [Set.mem_setOf_eq, Preorder.frestrictLe, Finset.restrict, Subtype.forall,
        Finset.mem_Iic]
    have hsplit (ω : ℕ → G.MixedStep p) : (G.mixedCyl p (n + 1) y m).indicator 1 ω =
        f (Preorder.frestrictLe n ω) * g (ω (n + 1)) := by
      have e : ω ∈ G.mixedCyl p (n + 1) y m ↔
          (∀ i ≤ n, (ω i).1 = y i) ∧ ω (n + 1) = G.mixedPt p (y (n + 1)) m := by
        simp only [mixedCyl, Set.mem_setOf_eq, mixedPt]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun i hi => h1 i (by omega), Prod.ext (h1 _ le_rfl) h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun i hi => ?_, by rw [h2]⟩
          rcases Nat.lt_or_ge i (n + 1) with h | h
          · exact h1 i (by omega)
          · rw [show i = n + 1 by omega, h2]
      simp only [f, g]
      by_cases h1 : ∀ i ≤ n, (ω i).1 = y i
      · by_cases h2 : ω (n + 1) = G.mixedPt p (y (n + 1)) m
        · rw [Set.indicator_of_mem (e.2 ⟨h1, h2⟩), Set.indicator_of_mem ((hfr ω).2 h1),
            Set.indicator_of_mem (Set.mem_singleton_iff.2 h2)]
          simp
        · rw [Set.indicator_of_notMem (fun h => h2 (e.1 h).2),
            Set.indicator_of_notMem (fun h => h2 (Set.mem_singleton_iff.1 h))]
          simp
      · rw [Set.indicator_of_notMem (fun h => h1 (e.1 h).1),
          Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h))]
        simp
    have hpt (ω : ℕ → G.MixedStep p) :
        f (Preorder.frestrictLe n ω) * ∫ x, g x ∂(G.mixedStageKernel p n (Preorder.frestrictLe n ω)) =
          ∑ m', (G.mixedCyl p n y m').indicator 1 ω * Kc m' := by
      change f (Preorder.frestrictLe n ω) * ∫ x, g x ∂((G.mixedStepDistr p _ _ _ _).toPMF.toMeasure) = _
      rw [Traj.integral_indicator_singleton]
      simp only [f]
      by_cases h1 : ∀ i ≤ n, (ω i).1 = y i
      · rw [Set.indicator_of_mem ((hfr ω).2 h1), Pi.one_apply, one_mul,
          Finset.sum_eq_single (ω n).2 (fun m' _ hm' => by
            rw [Set.indicator_of_notMem (fun h : ω ∈ G.mixedCyl p n y m' => hm' h.2.symm), zero_mul])
            (fun h => absurd (Finset.mem_univ _) h),
          Set.indicator_of_mem (show ω ∈ G.mixedCyl p n y (ω n).2 from ⟨h1, rfl⟩),
          Pi.one_apply, one_mul]
        have hagree : ∀ i < n + 1,
            (fun i => (extendHist (Preorder.frestrictLe n ω) i).1) i = y i := by
          intro i hi
          simp only [extendHist_of_le _ (Nat.lt_succ_iff.1 hi), Preorder.frestrictLe,
            Finset.restrict]
          exact h1 i (Nat.lt_succ_iff.1 hi)
        simp only [Kc]
        rw [G.playState_congr hagree, G.playSig_congr hagree, G.playPast_congr hagree]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h)), zero_mul]
        refine (Finset.sum_eq_zero fun m' _ => ?_).symm
        rw [Set.indicator_of_notMem (fun h : ω ∈ G.mixedCyl p n y m' => h1 h.1), zero_mul]
    simp_rw [hsplit]
    rw [mixedMeasure, Traj.integral_mul_succ_trajMeasure]
    simp_rw [hpt]
    change ∫ ω, ∑ m', (G.mixedCyl p n y m').indicator 1 ω * Kc m' ∂(G.mixedMeasure p) = _
    have hint : ∀ m', Integrable (fun ω => (G.mixedCyl p n y m').indicator
        (1 : (ℕ → G.MixedStep p) → ℝ) ω * Kc m') (G.mixedMeasure p) := fun m' =>
      ((integrable_const (1 : ℝ)).indicator (G.measurableSet_mixedCyl p n y m')).mul_const (Kc m')
    rw [integral_finsetSum _ (fun m' _ => hint m')]
    simp_rw [integral_mul_const]
    change ∑ m', (∫ ω, (G.mixedCyl p n y m').indicator 1 ω ∂(G.mixedMeasure p)) * Kc m' = _
    simp_rw [ih]
    have halg := G.sum_wt_mul_mixedStepDistr p (G.playState y (n + 1)) (G.playSig y (n + 1))
      (G.playPast y (n + 1)) (y (n + 1)) m
    simp only [mixedCylMass, Kc, mul_assoc, ← Finset.mul_sum, mixedPt]
    rw [halg, Finset.prod_range_succ _ (n + 1)]
    simp only [playPast, stageTrans]
    ring

/-! ### Cylinder masses of the behavioural play measure -/

/-- The play prefix `y₀ … yₙ`. -/
def playCyl (n : ℕ) (y : ℕ → G.Step) : Set (ℕ → G.Step) := {ω | ∀ i ≤ n, ω i = y i}

/-- The predicted mass of `playCyl`. -/
noncomputable def playCylMass (ρ : HistoryProfile k A Sig) (n : ℕ) (y : ℕ → G.Step) : ℝ :=
  (∏ t ∈ range (n + 1), G.stageTrans y t) *
    ∏ i, HistoryStrategy.lik (ρ i) [] (G.playPast y (n + 1) i)

theorem measurableSet_playCyl (n : ℕ) (y : ℕ → G.Step) : MeasurableSet (G.playCyl n y) :=
  measurableSet_of_dep n fun ω ω' h => by
    simp only [playCyl, Set.mem_setOf_eq]
    exact forall₂_congr fun i hi => by rw [h i hi]

theorem stepDistr_apply (ρ : HistoryProfile k A Sig) (v : S) (s : Fin k → Sig)
    (h : Fin k → PersonalPast A Sig) (x : G.Step) :
    G.stepDistr ρ v s h x =
      (∏ i, ρ i (h i) (s i) (x.act i)) * G.trans v x.act (x.reward, x.sig, x.state) := rfl

theorem integral_playCyl (ρ : HistoryProfile k A Sig) (y : ℕ → G.Step) :
    ∀ n, ∫ ω, (G.playCyl n y).indicator 1 ω ∂(G.playMeasure ρ) = G.playCylMass ρ n y := by
  intro n
  induction n with
  | zero =>
    have hset : {ω : ℕ → G.Step | ω 0 ∈ ({y 0} : Set G.Step)} = G.playCyl 0 y := by
      ext ω
      simp only [playCyl, Set.mem_setOf_eq, Nat.le_zero, forall_eq, Set.mem_singleton_iff]
    have hind : (G.playCyl 0 y).indicator (1 : (ℕ → G.Step) → ℝ) =
        fun ω => ({y 0} : Set G.Step).indicator (1 : G.Step → ℝ) (ω 0) := by
      rw [← hset]; rfl
    rw [hind, playMeasure]
    beta_reduce
    rw [Traj.integral_comp_zero_trajMeasure, Traj.integral_indicator_singleton, stepDistr_apply,
      playCylMass, Finset.prod_range_one]
    simp only [playPast, List.nil_append, stageTrans, playState, playSig]
    simp only [HistoryStrategy.lik, mul_one]
    ring
  | succ n ih =>
    let f : ((i : Finset.Iic n) → G.Step) → ℝ := ({z | ∀ i : Finset.Iic n, z i = y i}).indicator 1
    let g : G.Step → ℝ := ({y (n + 1)} : Set G.Step).indicator 1
    let Kc : ℝ := G.stepDistr ρ (G.playState y (n + 1)) (G.playSig y (n + 1))
      (G.playPast y (n + 1)) (y (n + 1))
    have hfr (ω : ℕ → G.Step) :
        Preorder.frestrictLe n ω ∈ {z : (i : Finset.Iic n) → G.Step | ∀ i : Finset.Iic n, z i = y i}
          ↔ ∀ i ≤ n, ω i = y i := by
      simp only [Set.mem_setOf_eq, Preorder.frestrictLe, Finset.restrict, Subtype.forall,
        Finset.mem_Iic]
    have hsplit (ω : ℕ → G.Step) : (G.playCyl (n + 1) y).indicator 1 ω =
        f (Preorder.frestrictLe n ω) * g (ω (n + 1)) := by
      have e : ω ∈ G.playCyl (n + 1) y ↔ (∀ i ≤ n, ω i = y i) ∧ ω (n + 1) = y (n + 1) := by
        simp only [playCyl, Set.mem_setOf_eq]
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (n + 1) with h | h
          · exact h1 i (by omega)
          · rw [show i = n + 1 by omega, h2]
      simp only [f, g]
      by_cases h1 : ∀ i ≤ n, ω i = y i
      · by_cases h2 : ω (n + 1) = y (n + 1)
        · rw [Set.indicator_of_mem (e.2 ⟨h1, h2⟩), Set.indicator_of_mem ((hfr ω).2 h1),
            Set.indicator_of_mem (Set.mem_singleton_iff.2 h2)]
          simp
        · rw [Set.indicator_of_notMem (fun h => h2 (e.1 h).2),
            Set.indicator_of_notMem (fun h => h2 (Set.mem_singleton_iff.1 h))]
          simp
      · rw [Set.indicator_of_notMem (fun h => h1 (e.1 h).1),
          Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h))]
        simp
    have hpt (ω : ℕ → G.Step) :
        f (Preorder.frestrictLe n ω) * ∫ x, g x ∂(G.stageKernel ρ n (Preorder.frestrictLe n ω)) =
          (G.playCyl n y).indicator 1 ω * Kc := by
      change f (Preorder.frestrictLe n ω) * ∫ x, g x ∂((G.stepDistr ρ _ _ _).toPMF.toMeasure) = _
      rw [Traj.integral_indicator_singleton]
      simp only [f]
      by_cases h1 : ∀ i ≤ n, ω i = y i
      · rw [Set.indicator_of_mem ((hfr ω).2 h1), Set.indicator_of_mem (show ω ∈ G.playCyl n y
          from h1)]
        have hagree : ∀ i < n + 1, extendHist (Preorder.frestrictLe n ω) i = y i := by
          intro i hi
          simp only [extendHist_of_le _ (Nat.lt_succ_iff.1 hi), Preorder.frestrictLe,
            Finset.restrict]
          exact h1 i (Nat.lt_succ_iff.1 hi)
        simp only [Kc, Pi.one_apply, one_mul]
        rw [G.playState_congr hagree, G.playSig_congr hagree, G.playPast_congr hagree]
      · rw [Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h)),
          Set.indicator_of_notMem (fun h : ω ∈ G.playCyl n y => h1 h), zero_mul, zero_mul]
    simp_rw [hsplit]
    rw [playMeasure, Traj.integral_mul_succ_trajMeasure]
    simp_rw [hpt]
    change ∫ ω, (G.playCyl n y).indicator 1 ω * Kc ∂(G.playMeasure ρ) = _
    rw [integral_mul_const, ih]
    simp only [playCylMass, Kc, stepDistr_apply]
    rw [Finset.prod_range_succ _ (n + 1)]
    simp only [playPast, HistoryStrategy.lik_append, List.nil_append, stageTrans,
      Finset.prod_mul_distrib]
    ring

/-! ### Realisation -/

theorem sum_mixedCylMass (n : ℕ) (y : ℕ → G.Step) :
    ∑ m, G.mixedCylMass p n y m = G.playCylMass p.toHistoryProfile n y := by
  simp only [mixedCylMass, playCylMass, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i (mi : (p i).Mem) => (p i).wt (G.playPast y (n + 1) i) mi)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MixedStrategy.sum_wt, MixedProfile.toHistoryProfile_apply]

theorem mixedMeasure_real_playPrefix (n : ℕ) (y : ℕ → G.Step) :
    (G.mixedMeasure p).real {ω | ∀ i ≤ n, (ω i).1 = y i} =
      (G.playMeasure p.toHistoryProfile).real (G.playCyl n y) := by
  have hmS : MeasurableSet {ω : ℕ → G.MixedStep p | ∀ i ≤ n, (ω i).1 = y i} :=
    measurableSet_of_dep n fun ω ω' h => forall₂_congr fun i hi => by rw [h i hi]
  have hind (ω : ℕ → G.MixedStep p) :
      ({ω : ℕ → G.MixedStep p | ∀ i ≤ n, (ω i).1 = y i}).indicator
        (1 : (ℕ → G.MixedStep p) → ℝ) ω =
        ∑ m, (G.mixedCyl p n y m).indicator 1 ω := by
    by_cases h1 : ∀ i ≤ n, (ω i).1 = y i
    · rw [Set.indicator_of_mem (show ω ∈ {ω : ℕ → G.MixedStep p | ∀ i ≤ n, (ω i).1 = y i}
        from h1), Finset.sum_eq_single (ω n).2 (fun m' _ hm' => by
          rw [Set.indicator_of_notMem (fun h : ω ∈ G.mixedCyl p n y m' => hm' h.2.symm)])
          (fun h => absurd (Finset.mem_univ _) h),
        Set.indicator_of_mem (show ω ∈ G.mixedCyl p n y (ω n).2 from ⟨h1, rfl⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : ℕ → G.MixedStep p | ∀ i ≤ n, (ω i).1 = y i}
        from h1)]
      exact (Finset.sum_eq_zero fun m' _ =>
        Set.indicator_of_notMem (fun h : ω ∈ G.mixedCyl p n y m' => h1 h.1) _).symm
  rw [← integral_indicator_one hmS, ← integral_indicator_one (G.measurableSet_playCyl n y),
    integral_playCyl, funext hind]
  beta_reduce
  have hint : ∀ m, Integrable (fun ω => (G.mixedCyl p n y m).indicator
      (1 : (ℕ → G.MixedStep p) → ℝ) ω) (G.mixedMeasure p) := fun m =>
    (integrable_const (1 : ℝ)).indicator (G.measurableSet_mixedCyl p n y m)
  rw [integral_finsetSum _ (fun m _ => hint m)]
  simp_rw [integral_mixedCyl]
  exact G.sum_mixedCylMass p n y

/-- **Mixed-profile realisation**: projecting the memories away from the mixed process gives
the play law of the behavioural representative. -/
theorem mixedPlayMeasure_eq : G.mixedPlayMeasure p = G.playMeasure p.toHistoryProfile := by
  refine Sec6.measure_eq_of_frestrictLe fun a =>
    Measure.ext_of_singleton fun (z : (i : Finset.Iic a) → G.Step) => ?_
  let ybar : ℕ → G.Step := extendHist z
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => G.Step) a) :=
    Preorder.measurable_frestrictLe a
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => G.Step) a ⁻¹' {z} = G.playCyl a ybar := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, playCyl, Set.mem_setOf_eq, ybar]
    constructor
    · rintro rfl i hi; simp [extendHist_of_le _ hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [extendHist_of_le _ (Finset.mem_Iic.1 i.2), Preorder.frestrictLe] using this
  rw [mixedPlayMeasure, Measure.map_map hmeas (G.measurable_mixedPlay p),
    Measure.map_apply (hmeas.comp (G.measurable_mixedPlay p)) (measurableSet_singleton _),
    Measure.map_apply hmeas (measurableSet_singleton _), Set.preimage_comp, hpre]
  have hpre' : G.mixedPlay p ⁻¹' G.playCyl a ybar = {ω | ∀ i ≤ a, (ω i).1 = ybar i} := rfl
  rw [hpre', ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact G.mixedMeasure_real_playPrefix p a ybar

theorem mixedAt_toHistoryProfile (j : Fin k) (τ : FMStrategy A Sig)
    (ρ : HistoryProfile k A Sig) :
    (mixedAt j τ ρ).toHistoryProfile = Function.update ρ j τ.toHistoryStrategy := by
  funext i
  rw [MixedProfile.toHistoryProfile_apply]
  by_cases h : i = j
  · subst h; simp [mixedAt, MixedStrategy.toHist]
  · simp [mixedAt, h, MixedStrategy.toHist]

theorem realises_toHistoryStrategy (j : Fin k) (τ : FMStrategy A Sig) :
    G.Realises j τ τ.toHistoryStrategy := fun ρ => by
  rw [mixedPlayMeasure_eq, mixedAt_toHistoryProfile]

theorem realises_iff (j : Fin k) (τ : FMStrategy A Sig) (η : HistoryStrategy A Sig) :
    G.Realises j τ η ↔ G.PlayEquivalentAt j η τ.toHistoryStrategy := by
  unfold Realises PlayEquivalentAt
  refine forall_congr' fun ρ => ?_
  rw [mixedPlayMeasure_eq, mixedAt_toHistoryProfile, eq_comm]

theorem mem_realisedBounded_iff (j : Fin k) (b : ℕ) (η : HistoryStrategy A Sig) :
    η ∈ G.realisedBounded j b ↔
      ∃ τ ∈ boundedStrategies b, G.PlayEquivalentAt j η τ.toHistoryStrategy := by
  unfold realisedBounded
  simp only [Set.mem_setOf_eq, realises_iff]

theorem toHistoryStrategy_mem_realisedBounded (j : Fin k) {b : ℕ} {τ : FMStrategy A Sig}
    (hτ : τ ∈ boundedStrategies b) : τ.toHistoryStrategy ∈ G.realisedBounded j b :=
  ⟨τ, hτ, G.realises_toHistoryStrategy j τ⟩

theorem toHistoryProfile_mem_realisedBoundedProfiles {b : Fin k → ℕ} {σ : FMProfile k A Sig}
    (hσ : σ ∈ boundedProfiles b) : σ.toHistoryProfile ∈ G.realisedBoundedProfiles b :=
  fun i => G.toHistoryStrategy_mem_realisedBounded i (hσ i)

theorem PlayEquivalentAt.refl (j : Fin k) (η : HistoryStrategy A Sig) :
    G.PlayEquivalentAt j η η := fun _ => rfl

theorem PlayEquivalentAt.symm {j : Fin k} {η η' : HistoryStrategy A Sig}
    (h : G.PlayEquivalentAt j η η') : G.PlayEquivalentAt j η' η := fun ρ => (h ρ).symm

theorem PlayEquivalentAt.trans {j : Fin k} {η η' η'' : HistoryStrategy A Sig}
    (h : G.PlayEquivalentAt j η η') (h' : G.PlayEquivalentAt j η' η'') :
    G.PlayEquivalentAt j η η'' := fun ρ => (h ρ).trans (h' ρ)

/-- **Replacement in profiles**: coordinatewise play-equivalent profiles have the same play
measure. -/
theorem playMeasure_eq_of_playEquivalentAt (ρ ρ' : HistoryProfile k A Sig)
    (h : ∀ j, G.PlayEquivalentAt j (ρ j) (ρ' j)) : G.playMeasure ρ = G.playMeasure ρ' := by
  classical
  let mix : Finset (Fin k) → HistoryProfile k A Sig := fun s i => if i ∈ s then ρ' i else ρ i
  have key : ∀ s, G.playMeasure (mix s) = G.playMeasure ρ := by
    intro s
    induction s using Finset.induction_on with
    | empty => congr 1
    | insert a s ha ih =>
      have h1 : mix (insert a s) = Function.update (mix s) a (ρ' a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [mix]
        · simp [mix, hi]
      have h2 : mix s = Function.update (mix s) a (ρ a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [mix, ha]
        · simp [Function.update_of_ne hi]
      rw [h1, ← (h a) (mix s), ← h2, ih]
  have := key Finset.univ
  have hu : mix Finset.univ = ρ' := by funext i; simp [mix]
  rw [hu] at this
  exact this.symm

end Game

namespace Sec2

theorem mixed_playMeasure_eq : Statements.mixed_playMeasure_eq_stmt :=
  fun G p => G.mixedPlayMeasure_eq p

theorem realises_toHistoryStrategy : Statements.realises_toHistoryStrategy_stmt :=
  fun G j τ => G.realises_toHistoryStrategy j τ

theorem realisedBounded_iff_playEquivalent :
    Statements.realisedBounded_iff_playEquivalent_stmt :=
  fun G j b η => G.mem_realisedBounded_iff j b η

theorem playMeasure_eq_of_playEquivalentAt :
    Statements.playMeasure_eq_of_playEquivalentAt_stmt :=
  fun G ρ ρ' h => G.playMeasure_eq_of_playEquivalentAt ρ ρ' h

end Sec2

end FMS

end
