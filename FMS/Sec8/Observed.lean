module

public import FMS.Sec8.Traj
public import FMS.Defs.Applications.Public

/-!
# Fully observed games: play laws as trajectory measures (infrastructure for Section 8)

* Algebra of finite distributions (`Distr.image`, `Distr.mix`, `Distr.independent`).
* `ObservedGame.playLaw_eq`: the play law is the trajectory measure of explicit stage
  distributions `stageD`, so `Traj.map_trajMeasure_of_adapted` applies to it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Distr

open Classical


variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem image_apply (p : Distr X) (f : X → Y) (y : Y) :
    p.image f y = ∑ x, if f x = y then p x else 0 := by
  simp only [image]

theorem mix_apply (p : Distr X) (q : X → Distr Y) (y : Y) :
    p.mix q y = ∑ x, p x * q x y := rfl

theorem dirac_apply [DecidableEq X] (x y : X) : Distr.dirac x y = if y = x then 1 else 0 := rfl

theorem image_mix (p : Distr X) (q : X → Distr Y) (f : Y → Z) :
    (p.mix q).image f = p.mix fun x => (q x).image f := by
  ext z
  simp only [image_apply, mix_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem mix_assoc (p : Distr X) (q : X → Distr Y) (r : Y → Distr Z) :
    (p.mix q).mix r = p.mix fun x => (q x).mix r := by
  ext z
  simp only [mix_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem image_image (p : Distr X) (f : X → Y) (g : Y → Z) :
    (p.image f).image g = p.image (g ∘ f) := by
  ext z
  simp only [image_apply, Function.comp_apply]
  have h : ∀ y, (if g y = z then ∑ x, (if f x = y then p x else 0) else 0) =
      ∑ x, (if f x = y then (if g y = z then p x else 0) else 0) := by
    intro y; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem mix_image (p : Distr X) (f : X → Y) (q : Y → Distr Z) :
    (p.image f).mix q = p.mix (q ∘ f) := by
  ext z
  simp only [mix_apply, image_apply, Function.comp_apply, ite_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem mix_dirac [DecidableEq X] (x : X) (q : X → Distr Y) : (Distr.dirac x).mix q = q x := by
  ext y
  simp [mix_apply, dirac_apply]

theorem image_dirac [DecidableEq X] [DecidableEq Y] (x : X) (f : X → Y) :
    (Distr.dirac x).image f = Distr.dirac (f x) := by
  ext y
  simp only [image_apply, dirac_apply]
  rw [Finset.sum_eq_single x] <;> simp +contextual [eq_comm]

theorem mix_congr (p : Distr X) {q q' : X → Distr Y} (h : ∀ x, 0 < p x → q x = q' x) :
    p.mix q = p.mix q' := by
  ext y
  simp only [mix_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).lt_or_eq with hx | hx
  · rw [h x hx]
  · rw [← hx, zero_mul, zero_mul]

theorem independent_apply {k : ℕ} {A : Fin k → Type*} [∀ i, Fintype (A i)]
    (p : (i : Fin k) → Distr (A i)) (a : (i : Fin k) → A i) :
    Distr.independent p a = ∏ i, p i (a i) := by
  simp only [independent]

theorem mix_independent_fin1 {U Y : Type*} [Fintype U] [Fintype Y] (d : Distr U)
    (F : ((_ : Fin 1) → U) → Distr Y) :
    (Distr.independent (fun _ : Fin 1 => d)).mix F = d.mix fun u => F fun _ => u := by
  ext y
  simp only [mix_apply, independent_apply, Fin.prod_univ_one]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) U) _ _ fun u => ?_
  have : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) U) u) = u := by
    funext j; rw [Subsingleton.elim j default]; rfl
  show _ = d (Equiv.funUnique (Fin 1) U u) * (F fun _ => Equiv.funUnique (Fin 1) U u) y
  rw [this]
  rfl

theorem image_const [DecidableEq Y] (p : Distr X) (c : Y) : p.image (fun _ => c) = Distr.dirac c := by
  ext y
  simp only [image_apply, dirac_apply]
  by_cases h : c = y
  · subst h; simp [p.sum_eq_one]
  · simp [h, Ne.symm h]

theorem mix_dirac_right [DecidableEq Y] (p : Distr X) (f : X → Y) :
    p.mix (fun x => Distr.dirac (f x)) = p.image f := by
  ext y
  simp only [mix_apply, image_apply, dirac_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun x _ => by simp only [eq_comm]

theorem independent_dirac {k : ℕ} {A : Fin k → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [DecidableEq ((i : Fin k) → A i)]
    (u : (i : Fin k) → A i) : Distr.independent (fun j => Distr.dirac (u j)) = Distr.dirac u := by
  ext a
  simp only [independent_apply, dirac_apply]
  change _ = if a = u then (1 : ℝ) else 0
  by_cases h : a = u
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Mixing over the deviator's choice of a Dirac row gives the independent product with its
mixed row. -/
theorem mix_independent_update {k : ℕ} {A : Fin k → Type*} [∀ i, Fintype (A i)]
    (P : (j : Fin k) → Distr (A j)) (i : Fin k) (q : Distr (A i)) :
    q.mix (fun u => Distr.independent (Function.update P i (Distr.dirac u))) =
      Distr.independent (Function.update P i q) := by
  ext a
  simp only [mix_apply, independent_apply]
  have hsplit : ∀ D : Distr (A i), ∏ j, (Function.update P i D j) (a j) =
      D (a i) * ∏ j ∈ Finset.univ.erase i, P j (a j) := by
    intro D
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hsplit, dirac_apply, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (a i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end FMS.Distr

namespace FMS.Sec8

open MeasureTheory Filter Topology

/-- **Fatou's lemma** for uniformly bounded real sequences. -/
theorem integral_liminf_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) (B : ℝ) (hB : ∀ n ω, |f n ω| ≤ B) :
    ∫ ω, liminf (fun n => f n ω) atTop ∂μ ≤ liminf (fun n => ∫ ω, f n ω ∂μ) atTop := by
  have hlo : ∀ n ω, -B ≤ f n ω := fun n ω => (abs_le.1 (hB n ω)).1
  have hhi : ∀ n ω, f n ω ≤ B := fun n ω => (abs_le.1 (hB n ω)).2
  have hbdd : ∀ N ω, BddBelow (Set.range fun i => f (i + N) ω) :=
    fun N ω => ⟨-B, by rintro _ ⟨i, rfl⟩; exact hlo _ _⟩
  let g : ℕ → Ω → ℝ := fun N ω => ⨅ i, f (i + N) ω
  have hg_le : ∀ N ω i, g N ω ≤ f (i + N) ω := fun N ω i => ciInf_le (hbdd N ω) i
  have hg_lo : ∀ N ω, -B ≤ g N ω := fun N ω => le_ciInf fun i => hlo _ _
  have hg_abs : ∀ N ω, |g N ω| ≤ B := fun N ω =>
    abs_le.2 ⟨hg_lo N ω, (hg_le N ω 0).trans (hhi _ _)⟩
  have hg_mono : ∀ ω, Monotone fun N => g N ω := fun ω => monotone_nat_of_le_succ fun N =>
    le_ciInf fun i => by
      have := hg_le N ω (i + 1)
      rwa [show i + 1 + N = i + (N + 1) by ring] at this
  have hg_meas : ∀ N, Measurable (g N) := fun N => Measurable.iInf fun i => hf (i + N)
  -- the tail infima increase to the liminf
  have hg_tend : ∀ ω, Tendsto (fun N => g N ω) atTop (𝓝 (liminf (fun n => f n ω) atTop)) := by
    intro ω
    have hbddA : BddAbove (Set.range fun N => g N ω) :=
      ⟨B, by rintro _ ⟨N, rfl⟩; exact (hg_abs N ω |> abs_le.1).2⟩
    have ht := tendsto_atTop_ciSup (hg_mono ω) hbddA
    convert ht using 2
    have hfbdd : IsBoundedUnder (· ≥ ·) atTop fun n => f n ω :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => hlo n ω)
    have hfcob : IsCoboundedUnder (· ≥ ·) atTop fun n => f n ω :=
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => hhi n ω)).isCoboundedUnder_flip
    refine le_antisymm ?_ (ciSup_le fun N => le_liminf_of_le hfcob ?_)
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have : liminf (fun n => f n ω) atTop ≤ (⨆ N, g N ω) + ε / 2 := by
        refine liminf_le_of_frequently_le ?_ hfbdd
        refine frequently_atTop.2 fun N => ?_
        obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (g N ω) (half_pos hε))
        exact ⟨i + N, by omega, hi.le.trans (by gcongr; exact le_ciSup hbddA N)⟩
      linarith
    · filter_upwards [eventually_ge_atTop N] with n hn
      have := hg_le N ω (n - N)
      rwa [Nat.sub_add_cancel hn] at this
  have hint : Tendsto (fun N => ∫ ω, g N ω ∂μ) atTop
      (𝓝 (∫ ω, liminf (fun n => f n ω) atTop ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) (fun N => (hg_meas N).aestronglyMeasurable)
      (integrable_const B) (fun N => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hg_abs N ω)
      (Eventually.of_forall hg_tend)
  have hfi : ∀ n, Integrable (f n) μ := fun n =>
    Integrable.of_bound (hf n).aestronglyMeasurable B (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hB n ω)
  have hgi : ∀ N, Integrable (g N) μ := fun N =>
    Integrable.of_bound (hg_meas N).aestronglyMeasurable B (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hg_abs N ω)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop fun n => ∫ ω, f n ω ∂μ :=
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => by
      calc ∫ ω, f n ω ∂μ ≤ ∫ _ω, B ∂μ := integral_mono (hfi n) (integrable_const B) (hhi n)
        _ = B := by simp)).isCoboundedUnder_flip
  refine le_of_tendsto' hint fun N => le_liminf_of_le hcob ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine integral_mono (hgi N) (hfi n) fun ω => ?_
  have := hg_le N ω (n - N)
  rwa [Nat.sub_add_cancel hn] at this

end FMS.Sec8

namespace FMS.ObservedGame

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped FMS.ObservedGame

variable {k : ℕ} {X L : Type*} {A : Fin k → Type*}
variable [Fintype X] [∀ i, Fintype (A i)] [Fintype L]
variable (G : ObservedGame k X A L)

/-- The completed stages of the first `n` steps of a trace. -/
def pastOf (n : ℕ) (ω : Trace X A L) : Past X A L :=
  (List.range n).filterMap fun t => (ω (t + 1)).2.map fun al => ((ω t).1, al.1, al.2)

theorem pastOf_congr {n : ℕ} {ω ω' : Trace X A L} (h : ∀ i ≤ n, ω i = ω' i) :
    pastOf n ω = pastOf n ω' := by
  unfold pastOf
  refine List.filterMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  rw [h t ht'.le, h (t + 1) ht']

/-- The stage distribution of the play law after a prefix. -/
noncomputable def stageD (p : Profile X A L) (n : ℕ) (z : (i : Iic n) → Node X A L) :
    Distr (Node X A L) :=
  G.next p (pastOf n (FMS.Sec8.Traj.extend n (G.start, none) z))
    (FMS.Sec8.Traj.extend n (G.start, none) z n).1

theorem historyKernel_eq (p : Profile X A L) (n : ℕ) (z : (i : Iic n) → Node X A L) :
    G.historyKernel p n z = (G.stageD p n z).toPMF.toMeasure := by
  simp only [historyKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
  rfl

theorem stageD_frestrictLe (p : Profile X A L) (n : ℕ) (ω : Trace X A L) :
    G.stageD p n (Preorder.frestrictLe n ω) = G.next p (pastOf n ω) (ω n).1 := by
  unfold stageD
  rw [pastOf_congr fun i hi => FMS.Sec8.Traj.extend_frestrictLe (G.start, none) ω hi,
    FMS.Sec8.Traj.extend_frestrictLe (G.start, none) ω le_rfl]

open Classical in
theorem playLaw_eq (p : Profile X A L) (x : X) :
    G.playLaw p x = Kernel.trajMeasure (X := fun _ => Node X A L)
      (Distr.dirac ((x, none) : Node X A L)).toPMF.toMeasure (G.historyKernel p) := by
  rw [playLaw, FMS.Sec8.Traj.toMeasure_dirac]

theorem measurable_rewardAt (r : L → ℝ) (t : ℕ) :
    Measurable fun ω : Trace X A L => rewardAt r ω t :=
  (measurable_of_countable (fun nd : Node X A L => (nd.2.map fun al => r al.2).getD 0)).comp
    (measurable_pi_apply (t + 1))

/-- Average of the first `n` stage rewards. -/
noncomputable def avgReward (r : L → ℝ) (n : ℕ) (ω : Trace X A L) : ℝ :=
  (∑ t ∈ Finset.range n, rewardAt r ω t) / (n : ℝ)

theorem measurable_avgReward (r : L → ℝ) (n : ℕ) :
    Measurable (avgReward (X := X) (A := A) r n) :=
  (Finset.measurable_sum _ fun t _ => measurable_rewardAt r t).div_const _

theorem measurable_meanObjective (r : L → ℝ) :
    Measurable (meanObjective (X := X) (A := A) r) :=
  Measurable.liminf fun n => measurable_avgReward r n

/-- A bound on `|r|`. -/
noncomputable def rBound (r : L → ℝ) : ℝ := ∑ l, |r l|

theorem abs_le_rBound (r : L → ℝ) (l : L) : |r l| ≤ rBound r :=
  Finset.single_le_sum (f := fun l => |r l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)

theorem abs_rewardAt_le (r : L → ℝ) (ω : Trace X A L) (t : ℕ) :
    |rewardAt r ω t| ≤ rBound r := by
  unfold rewardAt
  rcases (ω (t + 1)).2 with _ | al
  · simp [rBound, Finset.sum_nonneg]
  · exact abs_le_rBound r al.2

theorem abs_avgReward_le (r : L → ℝ) (n : ℕ) (ω : Trace X A L) :
    |avgReward r n ω| ≤ rBound r := by
  unfold avgReward
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rBound, Finset.sum_nonneg]
  · rw [abs_div, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n), div_le_iff₀ (by exact_mod_cast hn)]
    calc |∑ t ∈ Finset.range n, rewardAt r ω t| ≤ ∑ t ∈ Finset.range n, |rewardAt r ω t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range n, rBound r := Finset.sum_le_sum fun t _ => abs_rewardAt_le r ω t
      _ = rBound r * n := by simp [mul_comm]

theorem expected_mean_le_expectedAverage (p : Profile X A L) (x : X) (r : L → ℝ) :
    G.expected p x (meanObjective r) ≤ G.expectedAverage p x r :=
  FMS.Sec8.integral_liminf_le _ (fun n => avgReward r n) (fun n => measurable_avgReward r n)
    (rBound r) (fun n ω => abs_avgReward_le r n ω)

open Classical in
/-- The Markov chain of nodes under a stationary profile. -/
noncomputable def nodeChain (P : Stationary X A) (r : L → ℝ) : MarkovChain (Node X A L) where
  P nd nd' := G.next (stationaryProfile P) [] nd.1 nd'
  r _ nd' := (nd'.2.map fun al => r al.2).getD 0
  d _ _ := 1
  P_nonneg _ _ := Distr.nonneg _ _
  P_row_sum _ := Distr.sum_eq_one _
  d_pos _ _ _ := one_pos

open Classical in
theorem playLaw_stationary (P : Stationary X A) (r : L → ℝ) (x : X) :
    G.playLaw (stationaryProfile P) x = (G.nodeChain P r).runMeasure (x, none) := by
  rw [playLaw, MarkovChain.runMeasure]
  congr 1
  funext n
  ext1 z
  rw [historyKernel_eq]
  simp only [MarkovChain.histKernel, Kernel.comap_apply, MarkovChain.stepKernel,
    Kernel.ofFunOfCountable, Kernel.coe_mk]
  congr 2
  ext nd'
  simp only [stageD, FMS.Sec8.Traj.extend, le_refl, ↓reduceDIte]
  rfl

open Classical in
theorem ae_tendsto_avgReward_stationary (P : Stationary X A) (r : L → ℝ) (x : X) :
    ∀ᵐ ω ∂(G.playLaw (stationaryProfile P) x), ∃ c,
      Tendsto (fun n => avgReward r n ω) atTop (𝓝 c) := by
  rw [G.playLaw_stationary P r x]
  filter_upwards [(G.nodeChain P r).ae_tendsto_avg_edge (x, none) (G.nodeChain P r).r]
    with ω ⟨c, hc⟩
  refine ⟨c, hc.congr fun n => ?_⟩
  rw [avgReward, div_eq_inv_mul]
  rfl

/-- For a stationary profile, the expected pathwise mean payoff is Puterman's expected
average. -/
theorem expected_mean_stationary (P : Stationary X A) (x : X) (r : L → ℝ) :
    G.expected (stationaryProfile P) x (meanObjective r) =
      G.expectedAverage (stationaryProfile P) x r := by
  set μ := G.playLaw (stationaryProfile P) x
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => avgReward r n ω) atTop (𝓝 (meanObjective r ω)) := by
    filter_upwards [G.ae_tendsto_avgReward_stationary P r x] with ω ⟨c, hc⟩
    have : meanObjective r ω = c := hc.liminf_eq
    rw [this]; exact hc
  have hlim : Tendsto (fun n => ∫ ω, avgReward r n ω ∂μ) atTop
      (𝓝 (∫ ω, meanObjective r ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => rBound r)
      (fun n => (measurable_avgReward r n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_avgReward_le r n ω) hae
  unfold expectedAverage expected
  exact hlim.liminf_eq.symm

/-! ### The response MDP -/

section Response

variable (i : Fin k)

/-- Forget the deviator's own action entry of a completed stage of the response MDP. -/
def respPast : (X × ((_ : Fin 1) → A i) × (((j : Fin k) → A j) × L)) →
    (X × ((j : Fin k) → A j) × L) := fun e => (e.1, e.2.2.1, e.2.2.2)

/-- A node of the response MDP read as a node of the game. -/
def respNode : Node (k := 1) X (fun _ => A i) (((j : Fin k) → A j) × L) → Node X A L :=
  fun nd => (nd.1, nd.2.map fun ul => ul.2)

/-- A policy of the game, read as a policy of its response MDP. -/
def respPolicy (q : Policy X A L i) :
    Profile (k := 1) X (fun _ => A i) (((j : Fin k) → A j) × L) :=
  fun _ h x => q (h.map (respPast i)) x

theorem pastOf_respNode (n : ℕ)
    (ω : Trace (k := 1) X (fun _ => A i) (((j : Fin k) → A j) × L)) :
    pastOf n (fun t => respNode i (ω t)) = (pastOf n ω).map (respPast i) := by
  unfold pastOf
  rw [List.map_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  simp only [respNode]
  rcases (ω (t + 1)).2 with _ | ⟨u, al⟩ <;> rfl

open Classical in
theorem next_response (P : Stationary X A) (q : Policy X A L i)
    (h : Past (k := 1) X (fun _ => A i) (((j : Fin k) → A j) × L)) (x : X) :
    ((G.response P i).next (respPolicy i q) h x).image (respNode i) =
      G.next (Function.update (stationaryProfile P) i q) (h.map (respPast i)) x := by
  set h' := h.map (respPast i)
  set K : ((j : Fin k) → A j) → Distr (Node X A L) := fun a =>
    (G.trans x a).image fun ly => (ly.2, some (a, ly.1))
  have hR : ∀ u : (_ : Fin 1) → A i,
      (((G.response P i).trans x u).image fun lz => (lz.2, some (u, lz.1))).image (respNode i) =
        (Distr.independent (Function.update (fun j => P j x) i (Distr.dirac (u 0)))).mix K := by
    intro u
    simp only [response]
    rw [Distr.image_image, Distr.image_mix]
    congr 1
    funext a
    rw [Distr.image_image]
    rfl
  simp only [next]
  rw [Distr.image_mix]
  simp only [hR]
  rw [← Distr.mix_assoc]
  simp only [respPolicy]
  rw [Distr.mix_independent_fin1, Distr.mix_independent_update]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; rfl
  · simp [Function.update_of_ne hj, stationaryProfile]

open Classical in
/-- **Law transfer to the response MDP.** -/
theorem playLaw_response (P : Stationary X A) (q : Policy X A L i) (x : X) :
    ((G.response P i).playLaw (respPolicy i q) x).map (fun ω t => respNode i (ω t)) =
      G.playLaw (Function.update (stationaryProfile P) i q) x := by
  rw [playLaw_eq, playLaw_eq]
  refine FMS.Sec8.Traj.map_trajMeasure_of_nodewise _ ((G.response P i).stageD (respPolicy i q))
    _ ((G.response P i).historyKernel_eq _) _ (G.stageD _) _ (G.historyKernel_eq _) _
    (fun y => ?_) (fun n ω _ y => ?_)
  · rw [Finset.sum_eq_single ((x, none))]
    · simp [respNode, Distr.dirac, eq_comm]
    · intro b _ hb; simp [Distr.dirac, hb]
    · simp
  · have e1 := (G.response P i).stageD_frestrictLe (respPolicy i q) n ω
    have e2 := G.stageD_frestrictLe (Function.update (stationaryProfile P) i q) n
      (fun t => respNode i (ω t))
    change _ = G.stageD _ n (Preorder.frestrictLe n fun t => respNode i (ω t)) y
    rw [e1, e2, pastOf_respNode, ← next_response, Distr.image_apply]
    rfl

theorem rewardAt_respNode (r : L → ℝ)
    (ω : Trace (k := 1) X (fun _ => A i) (((j : Fin k) → A j) × L)) (t : ℕ) :
    rewardAt r (fun t => respNode i (ω t)) t = rewardAt (fun lab => r lab.2) ω t := by
  unfold rewardAt respNode
  simp only [Option.map_map]
  rfl

theorem expected_response (P : Stationary X A) (q : Policy X A L i) (x : X) (r : L → ℝ) :
    (G.response P i).expected (respPolicy i q) x (meanObjective fun lab => r lab.2) =
      G.expected (Function.update (stationaryProfile P) i q) x (meanObjective r) := by
  unfold expected
  rw [← playLaw_response, integral_map (by
      exact (measurable_pi_iff.2 fun t => (measurable_of_countable (respNode i)).comp
        (measurable_pi_apply t)).aemeasurable)
    (measurable_meanObjective r).aestronglyMeasurable]
  congr 1
  funext ω
  simp only [meanObjective, rewardAt_respNode]

/-- **Expectations transfer to the response MDP**, for any measurable objective. -/
theorem expected_response_comp (P : Stationary X A) (q : Policy X A L i) (x : X)
    (obj : Trace X A L → ℝ) (hobj : Measurable obj) :
    G.expected (Function.update (stationaryProfile P) i q) x obj =
      (G.response P i).expected (respPolicy i q) x (fun ω => obj fun t => respNode i (ω t)) := by
  unfold expected
  rw [← playLaw_response, integral_map (by
      exact (measurable_pi_iff.2 fun t => (measurable_of_countable (respNode i)).comp
        (measurable_pi_apply t)).aemeasurable) hobj.aestronglyMeasurable]

end Response

open Classical in
theorem measurable_safetyObjective (S : Set X) :
    Measurable (safetyObjective (A := A) (L := L) S) := by
  unfold safetyObjective
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {ω : Trace X A L | ∀ t, (ω t).1 ∈ S} = ⋂ t, (fun ω : Trace X A L => ω t) ⁻¹' {nd | nd.1 ∈ S} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun t => measurable_pi_apply t trivial

/-- Stage distributions of a game never produce a node without a completed stage. -/
theorem next_none (p : Profile X A L) (h : Past X A L) (x y : X) :
    G.next p h x (y, none) = 0 := by
  classical
  simp only [next, Distr.mix_apply, Distr.image_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_eq_zero fun ly _ => by simp, mul_zero]

end FMS.ObservedGame

end
