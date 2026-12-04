module

public import FMS.Sec8.Public
public import FMS.Sec8.Tail

/-!
# §8 stay-in-a-set games (Theorem 8.4 and Corollary 8.3)

**Theorem 8.4** (`theorem_8_4_deviations_stmt`). As in the paper, fix player `i`
and the opponents' public rows. The deviator faces the response MDP (`ObservedGame.response`).
It is then *killed* on leaving its safe set (`ObservedGame.kill`): the state becomes `none`,
and the stage label records whether the stage started alive. The killed play is an adapted
image of the response play (`playLaw_kill`). Its mean payoff for the 0/1 label reward is the
safety indicator almost surely (`ae_mean_killMap`). `Hypotheses.FiniteAverageMDP` then gives
a deterministic stationary optimal deviation, which is a public deviation.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.ObservedGame

open MeasureTheory ProbabilityTheory Finset Filter Topology Classical
open scoped FMS.ObservedGame

variable {X Lb : Type*} {U : Fin 1 → Type*} [Fintype X] [∀ j, Fintype (U j)] [Fintype Lb]
variable (R : ObservedGame 1 X U Lb)

/-- Kill a one-player game on leaving `S`. -/
noncomputable def kill (S : Set X) : ObservedGame 1 (Option X) U (Option Lb) where
  start := some R.start
  trans ox u := match ox with
    | some x => if x ∈ S then (R.trans x u).image (fun ly => (some ly.1, some ly.2))
        else Distr.dirac (none, none)
    | none => Distr.dirac (none, none)

/-- All states before time `t` are in `S`. -/
def alive (S : Set X) (ω : Trace X U Lb) (t : ℕ) : Prop := ∀ s < t, (ω s).1 ∈ S

/-- The killed trace. -/
noncomputable def killMap (S : Set X) (u0 : (j : Fin 1) → U j) (ω : Trace X U Lb) (t : ℕ) :
    Node (Option X) U (Option Lb) :=
  if alive S ω t then (some (ω t).1, (ω t).2.map fun ul => (ul.1, some ul.2))
  else if alive S ω (t - 1) then (none, (ω t).2.map fun ul => (ul.1, none))
  else (none, some (u0, none))

/-- Recover a completed stage of the game from one of the killed game. -/
def unkillEntry : (Option X × ((j : Fin 1) → U j) × Option Lb) →
    Option (X × ((j : Fin 1) → U j) × Lb)
  | (some x, u, some l) => some (x, u, l)
  | _ => none

/-- A policy of the game, run until the kill and then constant. -/
noncomputable def killPolicy (p : Profile X U Lb) (u0 : (j : Fin 1) → U j) :
    Profile (Option X) U (Option Lb) :=
  fun j h ox => match ox with
    | some x => p j (h.filterMap unkillEntry) x
    | none => Distr.dirac (u0 j)

/-- The 0/1 reward: one for a stage that started alive. -/
def killReward (o : Option Lb) : ℝ := if o.isSome then 1 else 0

variable {R}

theorem alive_dep {S : Set X} {t : ℕ} {ω ω' : Trace X U Lb} (h : ∀ i ≤ t, ω i = ω' i) :
    alive S ω t ↔ alive S ω' t :=
  forall₂_congr fun s hs => by rw [h s hs.le]

theorem alive_mono {S : Set X} {ω : Trace X U Lb} {s t : ℕ} (h : alive S ω t) (hst : s ≤ t) :
    alive S ω s := fun r hr => h r (lt_of_lt_of_le hr hst)

theorem alive_succ {S : Set X} {ω : Trace X U Lb} {n : ℕ} :
    alive S ω (n + 1) ↔ alive S ω n ∧ (ω n).1 ∈ S := by
  constructor
  · intro h; exact ⟨alive_mono h n.le_succ, h n n.lt_succ_self⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact h1 s hs
    · exact h2

theorem killMap_dep (S : Set X) (u0 : (j : Fin 1) → U j) (t : ℕ) (ω ω' : Trace X U Lb)
    (h : ∀ i ≤ t, ω i = ω' i) : killMap S u0 ω t = killMap S u0 ω' t := by
  unfold killMap
  rw [h t le_rfl]
  simp only [alive_dep (S := S) (t := t) h,
    alive_dep (S := S) (t := t - 1) fun i hi => h i (hi.trans (Nat.sub_le t 1))]

theorem pastOf_killMap {S : Set X} (u0 : (j : Fin 1) → U j) {ω : Trace X U Lb} {n : ℕ}
    (h : alive S ω n) : (pastOf n (killMap S u0 ω)).filterMap unkillEntry = pastOf n ω := by
  unfold pastOf
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  have h1 : alive S ω (t + 1) := alive_mono h ht'
  have h0 : alive S ω t := alive_mono h ht'.le
  simp only [killMap, h1, h0, ↓reduceIte]
  rcases (ω (t + 1)).2 with _ | ⟨u, l⟩ <;> rfl

theorem killMap_update (S : Set X) (u0 : (j : Fin 1) → U j) (ω : Trace X U Lb) (n : ℕ)
    (z : Node X U Lb) :
    killMap S u0 (Function.update ω (n + 1) z) (n + 1) =
      if alive S ω (n + 1) then (some z.1, z.2.map fun ul => (ul.1, some ul.2))
      else if alive S ω n then (none, z.2.map fun ul => (ul.1, none))
      else (none, some (u0, none)) := by
  have hdep : ∀ m ≤ n + 1, alive S (Function.update ω (n + 1) z) m ↔ alive S ω m :=
    fun m hm => forall₂_congr fun s hs => by
      rw [Function.update_of_ne (by omega)]
  unfold killMap
  rw [hdep (n + 1) le_rfl, show n + 1 - 1 = n by omega, hdep n (by omega), Function.update_self]

theorem kill_stage (S : Set X) (p : Profile X U Lb) (u0 : (j : Fin 1) → U j)
    (ω : Trace X U Lb) (n : ℕ) :
    (R.stageD p n (Preorder.frestrictLe n ω)).image
        (fun z => killMap S u0 (Function.update ω (n + 1) z) (n + 1)) =
      (R.kill S).stageD (killPolicy p u0) n (Preorder.frestrictLe n (killMap S u0 ω)) := by
  rw [R.stageD_frestrictLe, (R.kill S).stageD_frestrictLe]
  simp only [killMap_update]
  by_cases ha : alive S ω (n + 1)
  · have ha' := alive_succ.1 ha
    have hn : (killMap S u0 ω n).1 = some (ω n).1 := by simp [killMap, ha'.1]
    simp only [ha, ↓reduceIte, hn]
    simp only [next, killPolicy, pastOf_killMap u0 ha'.1, kill, ha'.2, ↓reduceIte]
    rw [Distr.image_mix]
    congr 1
    funext u
    rw [Distr.image_image, Distr.image_image]
    rfl
  · by_cases hb : alive S ω n
    · have hS : (ω n).1 ∉ S := fun h => ha (alive_succ.2 ⟨hb, h⟩)
      have hn : (killMap S u0 ω n).1 = some (ω n).1 := by simp [killMap, hb]
      simp only [ha, hb, ↓reduceIte, hn]
      simp only [next, killPolicy, pastOf_killMap u0 hb, kill, hS, ↓reduceIte]
      rw [Distr.image_mix]
      congr 1
      funext u
      rw [Distr.image_image, Distr.image_dirac]
      exact (Distr.image_const (R.trans (ω n).1 u)
        ((none : Option X), some (u, (none : Option Lb))))
    · have hn : (killMap S u0 ω n).1 = none := by
        unfold killMap; split_ifs <;> rfl
      simp only [ha, hb, ↓reduceIte, hn]
      rw [Distr.image_const]
      simp only [next, killPolicy, kill]
      rw [Distr.independent_dirac]
      rw [show ∀ F : ((j : Fin 1) → U j) → Distr (Node (Option X) U (Option Lb)),
          (Distr.dirac u0).mix F = F u0 from fun F => by convert Distr.mix_dirac u0 F]
      rw [Distr.image_dirac]

theorem playLaw_kill (S : Set X) (p : Profile X U Lb) (u0 : (j : Fin 1) → U j) (x : X) :
    (R.playLaw p x).map (killMap S u0) = (R.kill S).playLaw (killPolicy p u0) (some x) := by
  rw [playLaw_eq, playLaw_eq]
  refine FMS.Sec8.Traj.map_trajMeasure_of_adapted _ (R.stageD p) _ (R.historyKernel_eq p) _
    ((R.kill S).stageD (killPolicy p u0)) _ ((R.kill S).historyKernel_eq _) _
    (killMap_dep S u0) (fun y => ?_) (fun n ω _ y => ?_)
  · rw [Finset.sum_eq_single ((x, none))]
    · have : killMap S u0 (fun _ => ((x, none) : Node X U Lb)) 0 = (some x, none) := by
        simp [killMap, alive]
      simp [this, Distr.dirac, eq_comm]
    · intro b _ hb; simp [Distr.dirac, hb]
    · simp
  · rw [← kill_stage, Distr.image_apply]

theorem rewardAt_killMap (S : Set X) (u0 : (j : Fin 1) → U j) (ω : Trace X U Lb) (t : ℕ)
    (hs : (ω (t + 1)).2.isSome) :
    rewardAt killReward (killMap S u0 ω) t = if alive S ω (t + 1) then 1 else 0 := by
  obtain ⟨ul, hul⟩ := Option.isSome_iff_exists.1 hs
  unfold rewardAt killMap
  split_ifs <;> simp [hul, killReward]

theorem ae_mean_killMap (S : Set X) (p : Profile X U Lb) (u0 : (j : Fin 1) → U j) (x : X) :
    ∀ᵐ ω ∂(R.playLaw p x), meanObjective killReward (killMap S u0 ω) = safetyObjective S ω := by
  have hg := FMS.Sec8.Traj.ae_good (Distr.dirac ((x, none) : Node X U Lb)) (R.stageD p) _
    (R.historyKernel_eq p)
  rw [← playLaw_eq] at hg
  filter_upwards [hg] with ω hω
  have hs : ∀ t, (ω (t + 1)).2.isSome := by
    intro t
    have := (hω (t + 1)).2 t t.lt_succ_self
    rw [R.stageD_frestrictLe] at this
    rcases h : (ω (t + 1)).2 with _ | ul
    · rw [show ω (t + 1) = ((ω (t + 1)).1, none) by rw [← h]] at this
      rw [R.next_none] at this
      exact absurd this (lt_irrefl 0)
    · rfl
  unfold safetyObjective meanObjective
  by_cases hall : ∀ t, (ω t).1 ∈ S
  · rw [if_pos hall]
    have h1 : ∀ t, rewardAt killReward (killMap S u0 ω) t = 1 := fun t => by
      rw [rewardAt_killMap S u0 ω t (hs t), if_pos (show alive S ω (t + 1) from fun s _ => hall s)]
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨T, hT⟩ := hall
    have h0 := FMS.Sec8.tendsto_inv_mul_sum_of_eventually_zero
      (fun t => rewardAt killReward (killMap S u0 ω) t) T fun t ht => by
        rw [rewardAt_killMap S u0 ω t (hs t),
          if_neg (show ¬alive S ω (t + 1) from fun h => hT (h T (by omega)))]
    refine Tendsto.liminf_eq (h0.congr fun n => ?_)
    rw [div_eq_inv_mul]

theorem expected_kill (S : Set X) (p : Profile X U Lb) (u0 : (j : Fin 1) → U j) (x : X) :
    (R.kill S).expected (killPolicy p u0) (some x) (meanObjective killReward) =
      R.expected p x (safetyObjective S) := by
  unfold expected
  rw [← playLaw_kill, integral_map (FMS.Sec8.Traj.measurable_of_adapted _ (x, none)
      (killMap_dep S u0)).aemeasurable (measurable_meanObjective _).aestronglyMeasurable]
  exact integral_congr_ae (ae_mean_killMap S p u0 x)

end FMS.ObservedGame

namespace FMS.Sec8

open FMS.Statements FMS.ObservedGame Classical

/-- `Hypotheses.FiniteAverageMDP` for the expected pathwise mean payoff. -/
theorem puterman_mean (hP : Hypotheses.FiniteAverageMDP) {Y V Lb : Type} [Fintype Y]
    [Fintype V] [Nonempty V] [Fintype Lb] (K : ObservedGame 1 Y (fun _ => V) Lb) (r : Lb → ℝ) :
    ∃ d : Y → V, ∀ p y, K.expected p y (meanObjective r) ≤
      K.expected (stationaryProfile fun _ s => Distr.dirac (d s)) y (meanObjective r) := by
  obtain ⟨d, hd⟩ := hP.optimal Y V Lb K r
  exact ⟨d, fun p y => (K.expected_mean_le_expectedAverage p y r).trans
    ((hd y p).trans (K.expected_mean_stationary _ y r).ge)⟩

/-- **Deterministic stationary best responses for safety.** -/
theorem exists_dirac_safety (hP : Hypotheses.FiniteAverageMDP) {k : ℕ} {X L : Type}
    {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
    (G : ObservedGame k X A L) (P : Stationary X A) (i : Fin k) [Nonempty (A i)]
    (S : Set X) (x : X) :
    ∃ d : X → A i, ∀ q : Policy X A L i,
      G.expected (Function.update (stationaryProfile P) i q) x (safetyObjective S) ≤
        G.expected (Function.update (stationaryProfile P) i fun _ y => Distr.dirac (d y)) x
          (safetyObjective S) := by
  set R := G.response P i
  obtain ⟨d, hd⟩ := puterman_mean hP (R.kill S) killReward
  have e : ∀ q : Policy X A L i,
      G.expected (Function.update (stationaryProfile P) i q) x (safetyObjective S) =
        (R.kill S).expected (killPolicy (respPolicy i q) fun _ => d none) (some x)
          (meanObjective killReward) := by
    intro q
    rw [G.expected_response_comp i P q x _ (measurable_safetyObjective S), expected_kill]
    rfl
  refine ⟨fun y => d (some y), fun q => ?_⟩
  rw [e q, e]
  have hk : killPolicy (respPolicy (L := L) i fun _ y => Distr.dirac (d (some y)))
      (fun _ => d none) = stationaryProfile fun _ s => Distr.dirac (d s) := by
    funext j h ox
    cases ox <;> rfl
  rw [hk]
  exact hd _ _

theorem theorem_8_4_deviations : theorem_8_4_deviations_stmt := by
  intro hP k X L A _ _ _ G safe b initial p ε
  constructor
  · intro h i m hm q _
    exact h i m hm q (Set.mem_univ _)
  · intro h i m hm q _
    have : Nonempty (A i × Fin (b i)) :=
      ⟨(Classical.choice (FMS.Sec8.Traj.nonempty_of_distr (p.act i G.start initial)), m)⟩
    obtain ⟨d, hd⟩ := exists_dirac_safety hP (G.withPublicModes b initial) p.paired i
      {y | y.1 ∈ safe i} (G.start, Function.update initial i m)
    refine (hd q).trans ?_
    convert h i m hm _ (dirac_mem_publicDeviations p i d)

end FMS.Sec8

end
