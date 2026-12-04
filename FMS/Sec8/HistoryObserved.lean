module

public import FMS.Sec8.Observed
public import FMS.Sec2.PlayRealise

/-!
# Behavioural strategies of a perfect-information game as policies of its public game

For a game `G` (`FMS.Game`) the public interpretation `G.asObserved` has the states
`S × (Fin k → Sig)` (current state and signal vector) and the reward vector as label.

* `map_shift_trajMeasure`: dropping the first coordinate of a trajectory measure started at a
  Dirac point gives the trajectory measure of the remaining stages.
* `toPolicy`: a behavioural strategy read as a policy (it sees only its own signals and actions).
  `playMeasure_eq_map_obs`: the play measure of a behavioural profile is the image of the play law of
  the policies under `playOfTrace` (drop the initial node, read each node as a stage record).
* `Reach`: the reachable prefixes of the public game (only transition positivity, not the
  profile). `playLaw_congr`: profiles that agree on reachable prefixes have equal play laws.
* `ofPolicy`: under perfect information and `SignalRevealsPublicObservation`, a policy read as a
  behavioural strategy (the public past is decoded from the own signals); `toPolicy (ofPolicy q)`
  agrees with `q` on reachable prefixes.
* `lowerValue_eq`: the lower value over behavioural strategies of any bounded measurable play
  objective equals the lower value of the public game.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.HistObs

open MeasureTheory ProbabilityTheory Finset Filter
open FMS.ObservedGame
open scoped FMS.ObservedGame

/-! ### Shifting a trajectory measure -/

section Shift

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Prepend a point to a sequence. -/
def consT (x₀ : X) (ω : ℕ → X) : ℕ → X
  | 0 => x₀
  | n + 1 => ω n

theorem measurable_shift' : Measurable (fun (ω : ℕ → X) (n : ℕ) => ω (n + 1)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

open Classical in
/-- **Shift.** Dropping the first coordinate of a trajectory measure from a Dirac point gives
the trajectory measure of the remaining stages. -/
theorem map_shift_trajMeasure (x₀ : X) (E : (n : ℕ) → ((i : Iic n) → X) → Distr X)
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n z, κ n z = (E n z).toPMF.toMeasure)
    (E₀' : Distr X) (E' : (n : ℕ) → ((i : Iic n) → X) → Distr X)
    (κ' : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ' n)]
    (hκ' : ∀ n z, κ' n z = (E' n z).toPMF.toMeasure)
    (h0 : ∀ y, E 0 (Preorder.frestrictLe 0 (fun _ => x₀)) y = E₀' y)
    (hstep : ∀ n (ω : ℕ → X) y, E (n + 1) (Preorder.frestrictLe (n + 1) (consT x₀ ω)) y =
      E' n (Preorder.frestrictLe n ω) y) :
    (Kernel.trajMeasure (X := fun _ => X) (Measure.dirac x₀) κ).map (fun ω n => ω (n + 1)) =
      Kernel.trajMeasure (X := fun _ => X) E₀'.toPMF.toMeasure κ' := by
  rw [← Traj.toMeasure_dirac x₀]
  set μ := Kernel.trajMeasure (X := fun _ => X) (Distr.dirac x₀).toPMF.toMeasure κ with hμ
  set ν := Kernel.trajMeasure (X := fun _ => X) E₀'.toPMF.toMeasure κ' with hν
  have h0ae : ∀ᵐ ω ∂μ, ω 0 = x₀ := by
    have hm : (μ.map fun ω => ω 0) = (Distr.dirac x₀).toPMF.toMeasure :=
      Traj.map_zero_trajMeasure _ κ
    have : ∀ᵐ y ∂(μ.map fun ω => ω 0), y = x₀ := by
      rw [hm, Traj.toMeasure_dirac, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable this
  refine FMS.Sec6.measure_eq_of_frestrictLe fun a =>
    Measure.ext_of_singleton fun (z : (i : Finset.Iic a) → X) => ?_
  let xbar : ℕ → X := fun i => if h : i ≤ a then z ⟨i, Finset.mem_Iic.2 h⟩ else x₀
  let w : ℕ → X := consT x₀ xbar
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => X) a) :=
    Preorder.measurable_frestrictLe a
  have hy : ∀ ω : ℕ → X, Preorder.frestrictLe a ω = z ↔ ∀ i ≤ a, ω i = xbar i := by
    intro ω
    constructor
    · rintro rfl i hi; simp [xbar, hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [xbar, Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => X) a ⁻¹' {z} =
      {ω | ∀ i ≤ a, ω i = xbar i} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hy]; rfl
  rw [Measure.map_map hmeas measurable_shift', Measure.map_apply (hmeas.comp measurable_shift')
    (measurableSet_singleton _), Measure.map_apply hmeas (measurableSet_singleton _),
    Set.preimage_comp, hpre]
  have hmT : MeasurableSet {ω : ℕ → X | ∀ i ≤ a, ω i = xbar i} :=
    FMS.Sec6.measurableSet_cyl a xbar
  have hR : ν.real {ω : ℕ → X | ∀ i ≤ a, ω i = xbar i} =
      E₀' (xbar 0) * ∏ i ∈ range a, E' i (Preorder.frestrictLe i xbar) (xbar (i + 1)) := by
    rw [← integral_indicator_one hmT]
    exact Traj.integral_cyl_trajMeasure E₀' E' κ' hκ' xbar a
  have hL : μ.real ((fun ω n => ω (n + 1)) ⁻¹' {ω : ℕ → X | ∀ i ≤ a, ω i = xbar i}) =
      E₀' (xbar 0) * ∏ i ∈ range a, E' i (Preorder.frestrictLe i xbar) (xbar (i + 1)) := by
    have hae : ((fun ω n => ω (n + 1)) ⁻¹' {ω : ℕ → X | ∀ i ≤ a, ω i = xbar i}).indicator
        (1 : (ℕ → X) → ℝ) =ᵐ[μ] ({ω : ℕ → X | ∀ i ≤ a + 1, ω i = w i}).indicator 1 := by
      filter_upwards [h0ae] with ω h0
      have : ω ∈ (fun ω n => ω (n + 1)) ⁻¹' {ω : ℕ → X | ∀ i ≤ a, ω i = xbar i} ↔
          ω ∈ {ω : ℕ → X | ∀ i ≤ a + 1, ω i = w i} := by
        simp only [Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · intro h i hi
          cases i with
          | zero => exact h0
          | succ i => exact h i (by omega)
        · intro h i hi; exact h (i + 1) (by omega)
      by_cases hω : ω ∈ {ω : ℕ → X | ∀ i ≤ a + 1, ω i = w i}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (this.2 hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h => hω (this.1 h))]
    rw [← integral_indicator_one (measurable_shift' hmT), integral_congr_ae hae,
      Traj.integral_cyl_trajMeasure _ E κ hκ w (a + 1), Finset.prod_range_succ']
    have hw0 : w 0 = x₀ := rfl
    have hfr0 : Preorder.frestrictLe 0 w = Preorder.frestrictLe 0 (fun _ => x₀) := by
      funext i
      have : i.1 = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 i.2)
      simp only [Preorder.frestrictLe, Finset.restrict, this]; rfl
    rw [hw0, hfr0, h0]
    simp only [Distr.dirac_apply, if_true, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hstep i xbar (xbar (i + 1))
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real _ = ν.real _
  rw [hL, hR]

end Shift


/-! ### Finite distributions: images under injective maps -/

section DistrImage

open Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem image_apply_of_injective (p : Distr X) {f : X → Y} (hf : Function.Injective f) (x : X) :
    p.image f (f x) = p x := by
  rw [Distr.image_apply, Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hf.ne hb]
  · simp

theorem image_apply_of_notMem (p : Distr X) (f : X → Y) (y : Y) (hy : ∀ x, f x ≠ y) :
    p.image f y = 0 := by
  rw [Distr.image_apply]
  exact Finset.sum_eq_zero fun x _ => by simp [hy x]

end DistrImage

end FMS.Sec8.HistObs

namespace FMS.Game

open MeasureTheory ProbabilityTheory Finset Filter
open FMS.ObservedGame FMS.Sec8.HistObs
open scoped FMS.ObservedGame

/-! ### The public game of a game -/

section Public

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

/-- States of the public game. -/
abbrev OX (G : Game k S A Sig) := S × (Fin k → Sig)
/-- Labels of the public game. -/
abbrev OL (G : Game k S A Sig) := Fin k → G.rewards
/-- Nodes, traces, pasts and policies of the public game. -/
abbrev ONode (G : Game k S A Sig) := Node (k := k) (OX G) (fun _ => A) (OL G)
abbrev OTrace (G : Game k S A Sig) := Trace (k := k) (OX G) (fun _ => A) (OL G)
abbrev OPast (G : Game k S A Sig) := Past (k := k) (OX G) (fun _ => A) (OL G)
abbrev OPolicy (G : Game k S A Sig) (i : Fin k) := Policy (k := k) (OX G) (fun _ => A) (OL G) i
abbrev OProfile (G : Game k S A Sig) := Profile (k := k) (OX G) (fun _ => A) (OL G)

theorem asObserved_trans_apply (x : OX G) (a : Fin k → A) (l : OL G) (s' : S) (t' : Fin k → Sig) :
    G.asObserved.trans x a (l, (s', t')) = G.trans x.1 a (l, t', s') := by
  let F : (Fin k → G.rewards) × (Fin k → Sig) × S → (Fin k → G.rewards) × S × (Fin k → Sig) :=
    fun (r, s, y) => (r, (y, s))
  have hF : Function.Injective F := by
    rintro ⟨r, s, y⟩ ⟨r', s', y'⟩ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3; rfl
  change ((G.trans x.1 a).image F) (F (l, t', s')) = _
  exact image_apply_of_injective (G.trans x.1 a) hF (l, t', s')

open Classical in
theorem next_apply_some (p : OProfile G) (h : OPast G) (x : OX G) (a : Fin k → A) (l : OL G)
    (y : OX G) :
    G.asObserved.next p h x (y, some (a, l)) =
      (∏ i, p i h x (a i)) * G.trans x.1 a (l, y.2, y.1) := by
  unfold next
  rw [Distr.mix_apply, Finset.sum_eq_single a]
  · rw [Distr.independent_apply]
    congr 1
    change ((G.asObserved.trans x a).image fun ly => (ly.2, some (a, ly.1)))
      ((fun ly : OL G × OX G => (ly.2, some (a, ly.1))) (l, y)) = _
    rw [image_apply_of_injective _ (fun u v huv => by
      obtain ⟨l1, y1⟩ := u
      obtain ⟨l2, y2⟩ := v
      simp only [Prod.mk.injEq, Option.some.injEq] at huv
      obtain ⟨h1, -, h2⟩ := huv
      subst h1 h2; rfl)]
    exact G.asObserved_trans_apply x a l y.1 y.2
  · intro b _ hb
    rw [image_apply_of_notMem _ _ _ (fun ly h => by
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact hb h.2.1), mul_zero]
  · simp

open Classical in
theorem next_apply_none (p : OProfile G) (h : OPast G) (x y : OX G) :
    G.asObserved.next p h x (y, none) = 0 := by
  unfold next
  rw [Distr.mix_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [image_apply_of_notMem _ _ _ (fun ly h => by simp at h), mul_zero]

theorem next_pos (p : OProfile G) (h : OPast G) (x : OX G) (nd : ONode G)
    (hpos : 0 < G.asObserved.next p h x nd) :
    ∃ a l, nd.2 = some (a, l) ∧ 0 < G.trans x.1 a (l, nd.1.2, nd.1.1) := by
  obtain ⟨y, o⟩ := nd
  rcases o with _ | ⟨a, l⟩
  · rw [next_apply_none] at hpos; exact absurd hpos (lt_irrefl 0)
  · refine ⟨a, l, rfl, ?_⟩
    rw [next_apply_some] at hpos
    rcases ((G.trans x.1 a).nonneg (l, y.2, y.1)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h0

/-- Reachable prefixes of the public game: the initial node, then transitions of positive
probability. -/
def Reach (n : ℕ) (ω : OTrace G) : Prop :=
  ω 0 = (G.asObserved.start, none) ∧ ∀ t < n, ∃ a l, (ω (t + 1)).2 = some (a, l) ∧
    0 < G.trans (ω t).1.1 a (l, (ω (t + 1)).1.2, (ω (t + 1)).1.1)

theorem reach_of_good [DecidableEq (ONode G)] (p : OProfile G) {n : ℕ} {ω : OTrace G}
    (hg : FMS.Sec8.Traj.Good (Distr.dirac ((G.asObserved.start, none) : ONode G))
      (G.asObserved.stageD p) n ω) : G.Reach n ω := by
  refine ⟨?_, fun t ht => ?_⟩
  · have h0 := hg.1
    rw [Distr.dirac_apply] at h0
    by_contra hne
    rw [if_neg hne] at h0
    exact lt_irrefl 0 h0
  · have h1 := hg.2 t ht
    rw [G.asObserved.stageD_frestrictLe] at h1
    exact G.next_pos p _ _ _ h1

theorem pastOf_succ_of_some {n : ℕ} {ω : OTrace G} {a : Fin k → A} {l : OL G}
    (h : (ω (n + 1)).2 = some (a, l)) :
    pastOf n.succ ω = pastOf n ω ++ [((ω n).1, a, l)] := by
  unfold pastOf
  rw [List.range_succ, List.filterMap_append]
  simp [h]

/-- The personal history of player `i` in a public past. -/
def pers (i : Fin k) (h : OPast G) : PersonalPast A Sig := h.map fun e => (e.1.2 i, e.2.1 i)

/-- A behavioural strategy of player `i` read as a policy of the public game. -/
def toPolicy (i : Fin k) (τ : HistoryStrategy A Sig) : OPolicy G i :=
  fun h x => τ (G.pers i h) (x.2 i)

/-- A behavioural profile read as a policy profile of the public game. -/
def toProfile (ρ : HistoryProfile k A Sig) : OProfile G := fun i => G.toPolicy i (ρ i)

/-- A node read as a stage record (junk on the initial node). -/
noncomputable def recOfNode [Nonempty G.Step] (nd : ONode G) : G.Step :=
  match nd.2 with
  | some (a, l) => show (Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S from
      (a, l, nd.1.2, nd.1.1)
  | none => Classical.arbitrary _

/-- A trace of the public game read as a play: drop the initial node. -/
noncomputable def playOfTrace [Nonempty G.Step] (ν : OTrace G) : ℕ → G.Step :=
  fun n => G.recOfNode (ν (n + 1))

theorem measurable_playOfTrace [Nonempty G.Step] : Measurable (G.playOfTrace) :=
  measurable_pi_iff.2 fun n => (measurable_of_countable (G.recOfNode)).comp
    (measurable_pi_apply (n + 1))

theorem recOfNode_of_eq [Nonempty G.Step] {nd : ONode G} {a : Fin k → A} {l : OL G}
    (hs : nd.2 = some (a, l)) : G.recOfNode nd =
      show (Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S from (a, l, nd.1.2, nd.1.1) := by
  unfold recOfNode; rw [hs]

theorem recOfNode_some [Nonempty G.Step] (y : OX G) (a : Fin k → A) (l : OL G) :
    G.recOfNode ((y, some (a, l)) : ONode G) =
      show (Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S from (a, l, y.2, y.1) := rfl

section Reach

variable [Nonempty G.Step] {m : ℕ} {ν : OTrace G}

theorem playSig_playOfTrace (hr : G.Reach m ν) {j : ℕ} (hj : j ≤ m) :
    G.playSig (G.playOfTrace ν) j = (ν j).1.2 := by
  cases j with
  | zero => rw [hr.1]; rfl
  | succ j =>
    obtain ⟨a, l, hs, -⟩ := hr.2 j (by omega)
    change (G.recOfNode (ν (j + 1))).sig = _
    rw [G.recOfNode_of_eq hs]; rfl

theorem playState_playOfTrace (hr : G.Reach m ν) {j : ℕ} (hj : j ≤ m) :
    G.playState (G.playOfTrace ν) j = (ν j).1.1 := by
  cases j with
  | zero => rw [hr.1]; rfl
  | succ j =>
    obtain ⟨a, l, hs, -⟩ := hr.2 j (by omega)
    change (G.recOfNode (ν (j + 1))).state = _
    rw [G.recOfNode_of_eq hs]; rfl

theorem pers_pastOf (hr : G.Reach m ν) (i : Fin k) {j : ℕ} (hj : j ≤ m) :
    G.pers i (pastOf j ν) = G.playPast (G.playOfTrace ν) j i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a, l, hs, -⟩ := hr.2 j (by omega)
    rw [G.pastOf_succ_of_some hs, Game.playPast, ← ih (by omega), pers, pers, List.map_append,
      G.playSig_playOfTrace hr (by omega : j ≤ m)]
    have hact : (G.playOfTrace ν j).act = a := by
      change (G.recOfNode (ν (j + 1))).act = a
      rw [G.recOfNode_of_eq hs]; rfl
    rw [hact]
    rfl

end Reach

open Classical in
/-- **Fibre identity.** Under `toProfile ρ`, the next node read as a stage record has the law
of the play stage at the corresponding personal histories. -/
theorem sum_next_toProfile [Nonempty G.Step] (ρ : HistoryProfile k A Sig) (h : OPast G)
    (x : OX G) (y : G.Step) :
    ∑ nd : ONode G, (if G.recOfNode nd = y then G.asObserved.next (G.toProfile ρ) h x nd else 0) =
      G.stepDistr ρ x.1 x.2 (fun i => G.pers i h) y := by
  obtain ⟨a, c, t, s⟩ := y
  rw [Finset.sum_eq_single (((s, t), some (a, c)) : ONode G)]
  · rw [if_pos (G.recOfNode_some (s, t) a c), next_apply_some]
    rfl
  · intro nd _ hnd
    obtain ⟨y', o⟩ := nd
    rcases o with _ | ⟨a', l'⟩
    · rw [next_apply_none]; simp
    · rw [if_neg]
      intro heq
      rw [recOfNode_some] at heq
      change ((a', l', y'.2, y'.1) : (Fin k → A) × (Fin k → G.rewards) × (Fin k → Sig) × S) =
        (a, c, t, s) at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3, h4⟩ := heq
      subst h1 h2
      exact hnd (by rw [← h3, ← h4])
  · simp

/-! ### The play measure as an image of the public play law -/

open Classical in
/-- The stage distributions of the public play law after dropping the initial node. -/
noncomputable def shiftD (p : OProfile G) (n : ℕ) (z : (i : Iic n) → ONode G) : Distr (ONode G) :=
  G.asObserved.stageD p (n + 1) (Preorder.frestrictLe (n + 1)
    (consT (G.asObserved.start, none) (FMS.Sec8.Traj.extend n (G.asObserved.start, none) z)))

noncomputable def shiftKernel (p : OProfile G) (n : ℕ) : Kernel ((i : Iic n) → ONode G) (ONode G) :=
  Kernel.ofFunOfCountable fun z => (G.shiftD p n z).toPMF.toMeasure

instance (p : OProfile G) (n : ℕ) : IsMarkovKernel (G.shiftKernel p n) :=
  ⟨fun _ => by simp only [shiftKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩

theorem frestrictLe_consT_extend (x₀ : ONode G) (n : ℕ) (ω : OTrace G) :
    Preorder.frestrictLe (n + 1) (consT x₀ (FMS.Sec8.Traj.extend n x₀ (Preorder.frestrictLe n ω))) =
      Preorder.frestrictLe (n + 1) (consT x₀ ω) := by
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [Preorder.frestrictLe, Finset.restrict]
  cases i with
  | zero => rfl
  | succ i => exact FMS.Sec8.Traj.extend_frestrictLe x₀ ω (by simp at hi; omega)

open Classical in
theorem map_shift_playLaw (p : OProfile G) :
    (G.asObserved.playLaw p G.asObserved.start).map (fun ω n => ω (n + 1)) =
      Kernel.trajMeasure (X := fun _ => ONode G)
        (G.asObserved.next p [] G.asObserved.start).toPMF.toMeasure (G.shiftKernel p) := by
  unfold playLaw
  refine map_shift_trajMeasure _ (G.asObserved.stageD p) _ (G.asObserved.historyKernel_eq p) _
    (G.shiftD p) _ (fun n z => by simp only [shiftKernel, Kernel.ofFunOfCountable, Kernel.coe_mk])
    (fun y => ?_) (fun n ω y => ?_)
  · rw [G.asObserved.stageD_frestrictLe]; rfl
  · simp only [shiftD]
    rw [frestrictLe_consT_extend]

open Classical in
/-- **The play measure of a behavioural profile** is the image of the public play law of its
policies. -/
theorem playMeasure_eq_map_obs [Nonempty G.Step] (ρ : HistoryProfile k A Sig) :
    G.playMeasure ρ =
      (G.asObserved.playLaw (G.toProfile ρ) G.asObserved.start).map G.playOfTrace := by
  have hcomp : G.playOfTrace = (fun ω t => G.recOfNode (ω t)) ∘ (fun ω n => ω (n + 1)) := rfl
  have h1 : Measurable (fun (ω : OTrace G) (t : ℕ) => G.recOfNode (ω t)) :=
    measurable_pi_iff.2 fun t => (measurable_of_countable (G.recOfNode)).comp
      (measurable_pi_apply t)
  rw [hcomp, ← Measure.map_map h1 measurable_shift', map_shift_playLaw]
  symm
  refine FMS.Sec8.Traj.map_trajMeasure_of_nodewise _ (G.shiftD (G.toProfile ρ)) _
    (fun n z => by simp only [shiftKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]) _
    (fun n z => G.stepDistr ρ (G.playState (Game.extendHist z) (n + 1))
      (G.playSig (Game.extendHist z) (n + 1)) (G.playPast (Game.extendHist z) (n + 1))) _
    (fun n z => by simp only [Game.stageKernel, Kernel.ofFunOfCountable, Kernel.coe_mk])
    G.recOfNode (fun y => ?_) (fun n ω hg y => ?_)
  · exact G.sum_next_toProfile ρ [] _ y
  · set ν := consT ((G.asObserved.start, none) : ONode G) ω with hν
    have hD : ∀ t, G.shiftD (G.toProfile ρ) t (Preorder.frestrictLe t ω) =
        G.asObserved.next (G.toProfile ρ) (pastOf (t + 1) ν) (ν (t + 1)).1 := by
      intro t
      simp only [shiftD]
      rw [frestrictLe_consT_extend, G.asObserved.stageD_frestrictLe]
    have hr : G.Reach (n + 1) ν := by
      refine ⟨rfl, fun t ht => ?_⟩
      cases t with
      | zero =>
        have := hg.1
        exact G.next_pos _ [] _ _ this
      | succ t =>
        have := hg.2 t (by omega)
        rw [hD t] at this
        exact G.next_pos _ _ _ _ this
    rw [hD n]
    have hpl : ∀ t ≤ n, Game.extendHist (fun i : Iic n => G.recOfNode (ω i)) t =
        G.playOfTrace ν t := fun t ht => by
      rw [Game.extendHist_of_le _ ht]; rfl
    have e1 : G.playState (Game.extendHist fun i : Iic n => G.recOfNode (ω i)) (n + 1) =
        G.playState (G.playOfTrace ν) (n + 1) :=
      G.playState_congr fun t ht => hpl t (by omega)
    have e2 : G.playSig (Game.extendHist fun i : Iic n => G.recOfNode (ω i)) (n + 1) =
        G.playSig (G.playOfTrace ν) (n + 1) :=
      G.playSig_congr fun t ht => hpl t (by omega)
    have e3 : G.playPast (Game.extendHist fun i : Iic n => G.recOfNode (ω i)) (n + 1) =
        G.playPast (G.playOfTrace ν) (n + 1) :=
      G.playPast_congr fun t ht => hpl t (by omega)
    rw [e1, e2, e3, G.playState_playOfTrace hr le_rfl, G.playSig_playOfTrace hr le_rfl,
      sum_next_toProfile]
    rw [show (fun i => G.pers i (pastOf (n + 1) ν)) = G.playPast (G.playOfTrace ν) (n + 1) from
      funext fun i => G.pers_pastOf hr i le_rfl]

/-- Expectations of play objectives are expectations in the public game. -/
theorem playExpectedObjective_eq_obs [Nonempty G.Step] (ρ : HistoryProfile k A Sig)
    (O : (ℕ → G.Step) → ℝ) (hO : Measurable O) :
    G.playExpectedObjective O ρ =
      G.asObserved.expected (G.toProfile ρ) G.asObserved.start (O ∘ G.playOfTrace) := by
  unfold Game.playExpectedObjective expected
  rw [playMeasure_eq_map_obs, integral_map G.measurable_playOfTrace.aemeasurable
    hO.aestronglyMeasurable]
  rfl

/-! ### Profiles that agree on reachable prefixes -/

/-- Profiles that agree on every reachable prefix have the same public play law. -/
theorem playLaw_congr (p p' : OProfile G)
    (h : ∀ n (ω : OTrace G), G.Reach n ω → ∀ i, p i (pastOf n ω) (ω n).1 = p' i (pastOf n ω) (ω n).1) :
    G.asObserved.playLaw p G.asObserved.start = G.asObserved.playLaw p' G.asObserved.start := by
  classical
  unfold playLaw
  rw [← FMS.Sec8.Traj.toMeasure_dirac]
  let D0 : Distr (ONode G) := Distr.dirac (G.asObserved.start, none)
  have key := FMS.Sec8.Traj.map_trajMeasure_of_nodewise D0
    (G.asObserved.stageD p) (G.asObserved.historyKernel p) (G.asObserved.historyKernel_eq p) D0 (G.asObserved.stageD p')
    (G.asObserved.historyKernel p') (G.asObserved.historyKernel_eq p') id
    (fun y => by
      simp only [id]
      rw [Fintype.sum_eq_single y (fun b hb => by simp [hb]), if_pos rfl])
    (fun n ω hg y => by
      simp only [id]
      rw [Fintype.sum_eq_single y (fun b hb => by simp [hb]), if_pos rfl]
      have hr := G.reach_of_good p hg
      change G.asObserved.stageD p n (Preorder.frestrictLe n ω) y =
        G.asObserved.stageD p' n (Preorder.frestrictLe n ω) y
      rw [G.asObserved.stageD_frestrictLe, G.asObserved.stageD_frestrictLe]
      unfold next
      congr 3
      funext i
      exact h n ω hr i)
  have e : (fun (ω : ℕ → ONode G) t => id (ω t)) = id := rfl
  rw [e, Measure.map_id] at key
  exact key

/-! ### Policies read as behavioural strategies -/

section Decode

variable (decS : Fin k → Sig → S × (Fin k → Sig))
  (decP : Sig → (Fin k → A) × (Fin k → G.rewards) × S)

/-- The `t`-th signal of a personal history followed by the current signal. -/
def sigAt (hp : PersonalPast A Sig) (s : Sig) (t : ℕ) : Sig := (hp.map Prod.fst ++ [s]).getD t s

/-- The state of the public game at stage `t`, decoded from the signals (the initial state is
known). -/
noncomputable def stateAt (i : Fin k) (hp : PersonalPast A Sig) (s : Sig) (t : ℕ) : OX G :=
  if t = 0 then G.asObserved.start else decS i (sigAt hp s t)

/-- The public past decoded from a personal history and the current signal. -/
noncomputable def recon (i : Fin k) (hp : PersonalPast A Sig) (s : Sig) : OPast G :=
  (List.range hp.length).map fun t =>
    (stateAt G decS i hp s t, (decP (sigAt hp s (t + 1))).1, (decP (sigAt hp s (t + 1))).2.1)

/-- A policy of the public game read as a behavioural strategy. -/
noncomputable def ofPolicy (i : Fin k) (q : OPolicy G i) : HistoryStrategy A Sig :=
  fun hp s => q (recon G decS decP i hp s) (stateAt G decS i hp s hp.length)

theorem sigAt_append_of_le (hp : PersonalPast A Sig) (s s' : Sig) (a' : A) {t : ℕ}
    (ht : t ≤ hp.length) : sigAt (hp ++ [(s', a')]) s t = sigAt hp s' t := by
  unfold sigAt
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge t hp.length with h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left (by simpa using h),
      List.getElem?_eq_getElem (by simpa using h)]
    rfl
  · have : t = hp.length := le_antisymm ht h
    subst this
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp

theorem sigAt_length (hp : PersonalPast A Sig) (s : Sig) : sigAt hp s hp.length = s := by
  unfold sigAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem stateAt_append_of_le (i : Fin k) (hp : PersonalPast A Sig) (s s' : Sig) (a' : A)
    {t : ℕ} (ht : t ≤ hp.length) :
    stateAt G decS i (hp ++ [(s', a')]) s t = stateAt G decS i hp s' t := by
  unfold stateAt
  rw [sigAt_append_of_le _ _ _ _ ht]

theorem recon_append (i : Fin k) (hp : PersonalPast A Sig) (s s' : Sig) (a' : A) :
    recon G decS decP i (hp ++ [(s', a')]) s =
      recon G decS decP i hp s' ++
        [(stateAt G decS i hp s' hp.length, (decP s).1, (decP s).2.1)] := by
  unfold recon
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun t ht => ?_
    have ht' := List.mem_range.1 ht
    rw [stateAt_append_of_le _ _ _ _ _ _ _ (by omega), sigAt_append_of_le _ _ _ _ (by omega)]
  · simp only [List.map_cons, List.map_nil]
    rw [stateAt_append_of_le _ _ _ _ _ _ _ le_rfl]
    have : sigAt (hp ++ [(s', a')]) s (hp.length + 1) = s := by
      have := sigAt_length (hp ++ [(s', a')]) s
      simpa using this
    rw [this]

theorem length_pastOf {n : ℕ} {ω : OTrace G} (hr : G.Reach n ω) : (pastOf n ω).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, l, hs, -⟩ := hr.2 n (by omega)
    rw [G.pastOf_succ_of_some hs, List.length_append, ih ⟨hr.1, fun t ht => hr.2 t (by omega)⟩]
    rfl

variable {G decS decP}
variable (hS : ∀ s a c t y, 0 < G.trans s a (c, t, y) → ∀ i, decS i (t i) = (y, t))
  (hP : ∀ s a c t s', 0 < G.trans s a (c, t, s') → ∀ j, decP (t j) = (a, c, s'))

include hS in
theorem stateAt_reach {n : ℕ} {ω : OTrace G} (hr : G.Reach n ω) (i : Fin k) :
    stateAt G decS i (G.pers i (pastOf n ω)) ((ω n).1.2 i) n = (ω n).1 := by
  unfold stateAt
  cases n with
  | zero => rw [if_pos rfl, hr.1]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    have hlen : (G.pers i (pastOf (n + 1) ω)).length = n + 1 := by
      rw [pers, List.length_map, G.length_pastOf hr]
    have := sigAt_length (G.pers i (pastOf (n + 1) ω)) ((ω (n + 1)).1.2 i)
    rw [hlen] at this
    rw [this]
    obtain ⟨a, l, -, hpos⟩ := hr.2 n (by omega)
    exact hS _ _ _ _ _ hpos i

include hS hP in
theorem recon_reach {n : ℕ} {ω : OTrace G} (hr : G.Reach n ω) (i : Fin k) :
    recon G decS decP i (G.pers i (pastOf n ω)) ((ω n).1.2 i) = pastOf n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr' : G.Reach n ω := ⟨hr.1, fun t ht => hr.2 t (by omega)⟩
    obtain ⟨a, l, hs, hpos⟩ := hr.2 n (by omega)
    rw [G.pastOf_succ_of_some hs, pers, List.map_append, List.map_singleton]
    change recon G decS decP i (G.pers i (pastOf n ω) ++ [((ω n).1.2 i, a i)]) _ = _
    have hlen : (G.pers i (pastOf n ω)).length = n := by
      rw [pers, List.length_map, G.length_pastOf hr']
    rw [recon_append, ih hr', hlen, stateAt_reach hS hr' i, hP _ _ _ _ _ hpos i]

include hS hP in
/-- `toPolicy (ofPolicy q)` agrees with `q` on reachable prefixes. -/
theorem toPolicy_ofPolicy {n : ℕ} {ω : OTrace G} (hr : G.Reach n ω) (i : Fin k)
    (q : OPolicy G i) :
    G.toPolicy i (ofPolicy G decS decP i q) (pastOf n ω) (ω n).1 = q (pastOf n ω) (ω n).1 := by
  have hlen : (G.pers i (pastOf n ω)).length = n := by
    rw [pers, List.length_map, G.length_pastOf hr]
  change q (recon G decS decP i (G.pers i (pastOf n ω)) ((ω n).1.2 i))
    (stateAt G decS i (G.pers i (pastOf n ω)) ((ω n).1.2 i) (G.pers i (pastOf n ω)).length) = _
  rw [recon_reach hS hP hr, hlen, stateAt_reach hS hr]

end Decode

end Public

/-! ### Lower values -/

section Value

/-- Transfer of `sup inf` along maps that preserve the payoff up to the relevant agreement. -/
theorem iSup_iInf_transfer {T0 T1 P0 P1 : Type*} [Nonempty T0] [Nonempty T1] [Nonempty P0]
    [Nonempty P1] (F : P0 → P1 → ℝ) (B : ℝ) (hB : ∀ p q, |F p q| ≤ B) (Φ0 : T0 → P0)
    (Φ1 : T1 → P1) (Ψ0 : P0 → T0) (Ψ1 : P1 → T1)
    (h1 : ∀ τ q, F (Φ0 τ) (Φ1 (Ψ1 q)) = F (Φ0 τ) q)
    (h0 : ∀ p η, F (Φ0 (Ψ0 p)) (Φ1 η) = F p (Φ1 η)) :
    ⨆ τ, ⨅ η, F (Φ0 τ) (Φ1 η) = ⨆ p, ⨅ q, F p q := by
  have hlo : ∀ p q, -B ≤ F p q := fun p q => (abs_le.1 (hB p q)).1
  have hhi : ∀ p q, F p q ≤ B := fun p q => (abs_le.1 (hB p q)).2
  have bP : ∀ p, BddBelow (Set.range fun q => F p q) :=
    fun p => ⟨-B, by rintro _ ⟨q, rfl⟩; exact hlo p q⟩
  have bT : ∀ τ, BddBelow (Set.range fun η => F (Φ0 τ) (Φ1 η)) :=
    fun τ => ⟨-B, by rintro _ ⟨η, rfl⟩; exact hlo _ _⟩
  have sP : BddAbove (Set.range fun p => ⨅ q, F p q) :=
    ⟨B, by rintro _ ⟨p, rfl⟩; exact (ciInf_le (bP p) (Classical.arbitrary P1)).trans (hhi _ _)⟩
  have sT : BddAbove (Set.range fun τ => ⨅ η, F (Φ0 τ) (Φ1 η)) :=
    ⟨B, by rintro _ ⟨τ, rfl⟩; exact (ciInf_le (bT τ) (Classical.arbitrary T1)).trans (hhi _ _)⟩
  apply le_antisymm
  · refine ciSup_le fun τ => ?_
    have hle : ⨅ η, F (Φ0 τ) (Φ1 η) ≤ ⨅ q, F (Φ0 τ) q :=
      le_ciInf fun q => (ciInf_le (bT τ) (Ψ1 q)).trans (h1 τ q).le
    exact hle.trans (le_ciSup sP (Φ0 τ))
  · refine ciSup_le fun p => ?_
    have hle : ⨅ q, F p q ≤ ⨅ η, F (Φ0 (Ψ0 p)) (Φ1 η) :=
      le_ciInf fun η => (ciInf_le (bP p) (Φ1 η)).trans (h0 p η).symm.le
    exact hle.trans (le_ciSup sT (Ψ0 p))

end Value

section TwoPlayer

variable {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig] (G : Game 2 S A Sig)

theorem toProfile_pair (τ η : HistoryStrategy A Sig) :
    G.toProfile ![τ, η] = ![G.toPolicy 0 τ, G.toPolicy 1 η] := by
  funext i
  fin_cases i <;> rfl

theorem abs_expected_le (p : OProfile G) (O : OTrace G → ℝ) (B : ℝ) (hB : ∀ ω, |O ω| ≤ B) :
    |G.asObserved.expected p G.asObserved.start O| ≤ B := by
  unfold expected
  have h := norm_integral_le_of_norm_le_const (μ := G.asObserved.playLaw p G.asObserved.start)
    (f := O) (C := B) (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  simpa [Real.norm_eq_abs] using h

/-- **Lower value transfer.** If every transition signal reveals the next public state
(`decS`) and the completed stage (`decP`), the lower value over behavioural strategies of a
bounded measurable play objective equals the lower value of the public game for the objective
read through `playOfTrace`. -/
theorem obs_lowerValue_eq_of_decode [Nonempty A] [Nonempty G.Step]
    (decS : Fin 2 → Sig → S × (Fin 2 → Sig))
    (hS : ∀ s a c t y, 0 < G.trans s a (c, t, y) → ∀ i, decS i (t i) = (y, t))
    (decP : Sig → (Fin 2 → A) × (Fin 2 → G.rewards) × S)
    (hP : ∀ s a c t s', 0 < G.trans s a (c, t, s') → ∀ j, decP (t j) = (a, c, s'))
    (O : (ℕ → G.Step) → ℝ) (hO : Measurable O) (B : ℝ) (hB : ∀ ω, |O ω| ≤ B) :
    ⨆ τ : HistoryStrategy A Sig, ⨅ η : HistoryStrategy A Sig, G.playExpectedObjective O ![τ, η] =
      G.asObserved.lowerValue (O ∘ G.playOfTrace) G.asObserved.start := by
  classical
  haveI : Nonempty (HistoryStrategy A Sig) :=
    ⟨fun _ _ => Distr.dirac (Classical.arbitrary A)⟩
  haveI : Nonempty (OPolicy G 0) := ⟨fun _ _ => Distr.dirac (Classical.arbitrary A)⟩
  haveI : Nonempty (OPolicy G 1) := ⟨fun _ _ => Distr.dirac (Classical.arbitrary A)⟩
  simp_rw [G.playExpectedObjective_eq_obs _ O hO, toProfile_pair]
  unfold lowerValue
  refine iSup_iInf_transfer (fun p q => G.asObserved.expected ![p, q] G.asObserved.start
    (O ∘ G.playOfTrace)) B (fun p q => G.abs_expected_le _ _ B fun ω => hB _) (G.toPolicy 0)
    (G.toPolicy 1) (ofPolicy G decS decP 0) (ofPolicy G decS decP 1) (fun τ q => ?_)
    (fun p η => ?_)
  · simp only [expected]
    rw [G.playLaw_congr _ _ fun n ω hr i => ?_]
    fin_cases i
    · rfl
    · exact toPolicy_ofPolicy hS hP hr 1 q
  · simp only [expected]
    rw [G.playLaw_congr _ _ fun n ω hr i => ?_]
    fin_cases i
    · exact toPolicy_ofPolicy hS hP hr 0 p
    · rfl

/-- `obs_lowerValue_eq_of_decode` under perfect information and signals revealing the public
observation (only their behaviour on transition signals is used). -/
theorem obs_lowerValue_eq [Nonempty A] [Nonempty G.Step] (hPI : G.IsPerfectInformation)
    (hSR : G.SignalRevealsPublicObservation) (O : (ℕ → G.Step) → ℝ) (hO : Measurable O)
    (B : ℝ) (hB : ∀ ω, |O ω| ≤ B) :
    ⨆ τ : HistoryStrategy A Sig, ⨅ η : HistoryStrategy A Sig, G.playExpectedObjective O ![τ, η] =
      G.asObserved.lowerValue (O ∘ G.playOfTrace) G.asObserved.start := by
  obtain ⟨decP, -, hP⟩ := hPI
  obtain ⟨decS, -, hS⟩ := hSR
  exact G.obs_lowerValue_eq_of_decode decS hS decP (fun s a c t s' h j => hP s a c t s' h j) O hO B hB

end TwoPlayer

end FMS.Game

end
