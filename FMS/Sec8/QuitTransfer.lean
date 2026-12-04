module

public import FMS.Sec8.StayInSet

/-!
# §8 quitting games: from a periodic equilibrium to public modes (Corollary 8.5)

Before anyone stops, the only information a player gets is the stage number and its own past
private choices. Hence the expected first-stop payoff of player `i` depends only on two
sequences: the probability `a t` that nobody stopped before stage `t`, and the probability
`g t` that, in addition, `i` stops at stage `t` (`integral_cEv`, `tendsto_expected`). The
opponents' stop probabilities are fixed.

A deviation in the public-mode expansion, possibly with random private mode choices, therefore
has the same payoff as the original-game deviation that stops at stage `t` with probability
`g t / a t` (a Kuhn-type argument specialised to quitting games). The honest players advance
their modes deterministically modulo the period.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Quit

open MeasureTheory ProbabilityTheory Finset Filter FMS.ObservedGame Topology
open scoped FMS.ObservedGame

variable {k : ℕ}

/-! ### First-stop payoff of a sequence of stop sets -/

/-- The payoff of the first nonempty stop set, and zero if there is none. -/
noncomputable def Ob (r : QuitRewards k) (i : Fin k) (s : ℕ → Finset (Fin k)) : ℝ := by
  classical
  exact if h : ∃ t, (s t).Nonempty then r ⟨s (Nat.find h), Nat.find_spec h⟩ i else 0

theorem objective_eq_Ob (r : QuitRewards k) (i : Fin k)
    (ω : Trace (Finset (Fin k)) (fun _ : Fin k => Bool) Unit) :
    QuitRewards.objective r i ω = Ob r i (fun t => (ω t).1) := rfl

/-- Forget the stop sets after time `T`. -/
def trunc (s : ℕ → Finset (Fin k)) (T : ℕ) : ℕ → Finset (Fin k) :=
  fun u => if u ≤ T then s u else ∅

theorem Ob_eq_zero (r : QuitRewards k) (i : Fin k) {s : ℕ → Finset (Fin k)}
    (h : ∀ u, s u = ∅) : Ob r i s = 0 := by
  unfold Ob
  rw [dif_neg]
  push Not
  intro t
  rw [h t]

theorem Ob_congr (r : QuitRewards k) (i : Fin k) {s s' : ℕ → Finset (Fin k)} {T : ℕ}
    (hu : ∃ u ≤ T, (s u).Nonempty) (h : ∀ u ≤ T, s u = s' u) : Ob r i s = Ob r i s' := by
  classical
  obtain ⟨u, huT, hsu⟩ := hu
  have hex : ∃ t, (s t).Nonempty := ⟨u, hsu⟩
  have hex' : ∃ t, (s' t).Nonempty := ⟨u, by rw [← h u huT]; exact hsu⟩
  have hle : Nat.find hex ≤ T := (Nat.find_min' hex hsu).trans huT
  have hfind : Nat.find hex = Nat.find hex' := by
    refine le_antisymm (Nat.find_min' hex ?_) (Nat.find_min' hex' ?_)
    · have hle' : Nat.find hex' ≤ T :=
        (Nat.find_min' hex' (show (s' u).Nonempty by rw [← h u huT]; exact hsu)).trans huT
      rw [h _ hle']
      exact Nat.find_spec hex'
    · rw [← h _ hle]
      exact Nat.find_spec hex
  unfold Ob
  rw [dif_pos hex, dif_pos hex']
  congr 3
  rw [← hfind]
  exact h _ hle

theorem Ob_eq_of_first (r : QuitRewards k) (i : Fin k) (s : ℕ → Finset (Fin k)) (n : ℕ)
    (hn : (s n).Nonempty) (hmin : ∀ m < n, ¬ (s m).Nonempty) : Ob r i s = r ⟨s n, hn⟩ i := by
  classical
  have hex : ∃ t, (s t).Nonempty := ⟨n, hn⟩
  have hf : Nat.find hex = n := (Nat.find_eq_iff hex).2 ⟨hn, hmin⟩
  have key : ∀ m (hm : (s m).Nonempty), m = n → r ⟨s m, hm⟩ i = r ⟨s n, hn⟩ i := by
    rintro m hm rfl; rfl
  unfold Ob
  rw [dif_pos hex]
  exact key _ _ (by convert hf)

theorem Ob_trunc (r : QuitRewards k) (i : Fin k) (s : ℕ → Finset (Fin k)) (h0 : s 0 = ∅)
    (T : ℕ) :
    Ob r i (trunc s T) = ∑ t ∈ range T, ∑ S : {x : Finset (Fin k) // x.Nonempty},
      if (∀ u ≤ t, s u = ∅) ∧ s (t + 1) = S.1 then r S i else 0 := by
  classical
  induction T with
  | zero =>
    refine Ob_eq_zero r i fun u => ?_
    simp only [trunc]
    split_ifs with hu
    · rw [Nat.le_zero.1 hu, h0]
    · rfl
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hZ : ∀ u ≤ T, s u = ∅
    · have h1 : Ob r i (trunc s T) = 0 := Ob_eq_zero r i fun u => by
        simp only [trunc]
        split_ifs with hu
        · exact hZ u hu
        · rfl
      rw [h1, zero_add]
      by_cases hn : (s (T + 1)).Nonempty
      · rw [Finset.sum_eq_single ⟨s (T + 1), hn⟩]
        · rw [if_pos ⟨hZ, rfl⟩]
          have hn1 : (trunc s (T + 1) (T + 1)).Nonempty := by simp [trunc, hn]
          rw [Ob_eq_of_first r i _ (T + 1) hn1 fun m hm => by
            simp [trunc, show m ≤ T + 1 by omega, hZ m (by omega)]]
          exact congrArg (fun S => r S i) (Subtype.ext (by simp [trunc]))
        · intro S _ hS
          rw [if_neg]
          rintro ⟨-, h⟩
          exact hS (Subtype.ext h.symm)
        · simp
      · have hn' : s (T + 1) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
        rw [Finset.sum_eq_zero fun S _ => if_neg fun h => S.2.ne_empty (h.2 ▸ hn')]
        refine Ob_eq_zero r i fun u => ?_
        simp only [trunc]
        split_ifs with hu
        · rcases Nat.lt_or_ge u (T + 1) with hu' | hu'
          · exact hZ u (by omega)
          · rw [show u = T + 1 by omega, hn']
        · rfl
    · rw [Finset.sum_eq_zero fun S _ => if_neg fun h => hZ h.1, add_zero]
      push Not at hZ
      obtain ⟨u, hu, hsu⟩ := hZ
      refine Ob_congr r i ⟨u, hu, ?_⟩ fun v hv => ?_
      · simp only [trunc, show u ≤ T + 1 by omega, ↓reduceIte]
        exact hsu
      · simp [trunc, hv, show v ≤ T + 1 by omega]

theorem tendsto_Ob_trunc (r : QuitRewards k) (i : Fin k) (s : ℕ → Finset (Fin k)) :
    Tendsto (fun T => Ob r i (trunc s T)) atTop (𝓝 (Ob r i s)) := by
  by_cases hex : ∃ u, (s u).Nonempty
  · obtain ⟨u, hu⟩ := hex
    refine tendsto_atTop_of_eventually_const (i₀ := u) fun T hT => ?_
    refine Ob_congr r i ⟨u, hT, ?_⟩ fun v hv => ?_
    · simp [trunc, hT, hu]
    · simp [trunc, hv]
  · push Not at hex
    have h0 : ∀ u, s u = ∅ := hex
    rw [Ob_eq_zero r i h0]
    refine tendsto_const_nhds.congr fun T => (Ob_eq_zero r i fun u => ?_).symm
    simp [trunc, h0]

theorem abs_Ob_le (r : QuitRewards k) (i : Fin k) (s : ℕ → Finset (Fin k)) :
    |Ob r i s| ≤ ∑ S, |r S i| := by
  unfold Ob
  split_ifs with h
  · exact Finset.single_le_sum (f := fun S => |r S i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  · simpa using Finset.sum_nonneg fun S _ => abs_nonneg (r S i)

/-! ### Stop sets of independent rows -/

theorem stoppers_dec (S : Finset (Fin k)) :
    QuitRewards.stoppers (fun j => decide (j ∈ S)) = S := by
  ext j
  simp [QuitRewards.stoppers]

theorem stoppers_law (R : (j : Fin k) → Distr Bool) (S : Finset (Fin k)) :
    (Distr.independent R).image QuitRewards.stoppers S = ∏ j, R j (decide (j ∈ S)) := by
  classical
  rw [Distr.image_apply, Finset.sum_eq_single (fun j => decide (j ∈ S))]
  · rw [if_pos (stoppers_dec S), Distr.independent_apply]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    funext j
    subst h
    cases hb' : b j <;> simp [QuitRewards.stoppers, hb']
  · simp

theorem image_eq_dirac {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z] (p : Distr Y)
    (f : Y → Z) (c : Z) (h : ∀ y, 0 < p y → f y = c) : p.image f = Distr.dirac c := by
  ext z
  rw [Distr.image_apply, Distr.dirac_apply]
  by_cases hz : z = c
  · subst hz
    rw [if_pos rfl, ← p.sum_eq_one]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · rcases (p.nonneg y).lt_or_eq with hp | hp
      · exact absurd (h y hp) hy
      · exact hp
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · rcases (p.nonneg y).lt_or_eq with hp | hp
      · exact absurd (hy ▸ h y hp) hz
      · exact hp.symm
    · rfl

/-! ### A game with a quitting projection -/

variable {X' L' : Type} {A' : Fin k → Type} [Fintype X'] [Fintype L'] [∀ j, Fintype (A' j)]
  (G' : ObservedGame k X' A' L') (σ : X' → Finset (Fin k)) (π : (j : Fin k) → A' j → Bool)

/-- Nobody has stopped through time `t`. -/
def Zp (ω : Trace X' A' L') (t : ℕ) : Prop := ∀ u ≤ t, σ (ω u).1 = ∅

noncomputable def zI (ω : Trace X' A' L') (t : ℕ) : ℝ := by
  classical
  exact if Zp σ ω t then 1 else 0

/-- Nobody stopped through time `t`, and the stop set at time `t + 1` is `S`. -/
noncomputable def cEv (ω : Trace X' A' L') (t : ℕ) (S : Finset (Fin k)) : ℝ := by
  classical
  exact zI σ ω t * (if σ (ω (t + 1)).1 = S then 1 else 0)

/-- The stop marginal of player `j` at time `t`. -/
noncomputable def dev (P : Profile X' A' L') (j : Fin k) (ω : Trace X' A' L') (t : ℕ) :
    Distr Bool :=
  (P j (pastOf t ω) (ω t).1).image (π j)

/-- From a nonempty stop set, the next stop set is the set of stoppers. -/
def QuitProj : Prop :=
  ∀ x a, σ x = ∅ → ∀ ly, 0 < G'.trans x a ly → σ ly.2 = QuitRewards.stoppers fun j => π j (a j)

theorem next_sigma (hσ : QuitProj G' σ π) (P : Profile X' A' L') (h : Past X' A' L') (x : X')
    (hx : σ x = ∅) (S : Finset (Fin k)) :
    ∑ y, G'.next P h x y * (if σ y.1 = S then 1 else 0) =
      ∏ j, ((P j h x).image (π j)) (decide (j ∈ S)) := by
  classical
  have e : ∑ y, G'.next P h x y * (if σ y.1 = S then 1 else 0) =
      ((G'.next P h x).image fun y => σ y.1) S := by
    rw [Distr.image_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [e, ← stoppers_law, ← FMS.Sec8.Stay.independent_image, Distr.image_image]
  simp only [next]
  rw [Distr.image_mix]
  have hin : ∀ a : (j : Fin k) → A' j,
      (((G'.trans x a).image fun (l, y) => (y, some (a, l))).image fun y => σ y.1) =
        Distr.dirac (QuitRewards.stoppers fun j => π j (a j)) := by
    intro a
    rw [Distr.image_image]
    exact image_eq_dirac _ _ _ fun ly hly => hσ x a hx ly hly
  simp_rw [hin]
  rw [Distr.mix_dirac_right]
  rfl

theorem zI_dep {ω ω' : Trace X' A' L'} {t : ℕ} (h : ∀ u ≤ t, ω u = ω' u) :
    zI σ ω t = zI σ ω' t := by
  classical
  have : Zp σ ω t ↔ Zp σ ω' t := forall₂_congr fun u hu => by rw [h u hu]
  unfold zI
  exact if_congr this rfl rfl

theorem zI_succ (ω : Trace X' A' L') (t : ℕ) : zI σ ω (t + 1) = cEv σ ω t ∅ := by
  classical
  have : Zp σ ω (t + 1) ↔ Zp σ ω t ∧ σ (ω (t + 1)).1 = ∅ :=
    ⟨fun h => ⟨fun u hu => h u (by omega), h (t + 1) le_rfl⟩, fun h u hu => by
      rcases Nat.lt_or_ge u (t + 1) with h' | h'
      · exact h.1 u (by omega)
      · rw [show u = t + 1 by omega]; exact h.2⟩
  unfold cEv zI
  by_cases h1 : Zp σ ω t <;> by_cases h2 : σ (ω (t + 1)).1 = ∅ <;> simp [this, h1, h2]

theorem zI_nonneg (ω : Trace X' A' L') (t : ℕ) : 0 ≤ zI σ ω t := by
  unfold zI; split_ifs <;> norm_num

theorem zI_le_one (ω : Trace X' A' L') (t : ℕ) : zI σ ω t ≤ 1 := by
  unfold zI; split_ifs <;> norm_num

theorem dev_dep (P : Profile X' A' L') (j : Fin k) {ω ω' : Trace X' A' L'} {t : ℕ}
    (h : ∀ u ≤ t, ω u = ω' u) : dev π P j ω t = dev π P j ω' t := by
  unfold dev
  rw [pastOf_congr h, h t le_rfl]

theorem distr_le_one {Y : Type*} [Fintype Y] (p : Distr Y) (y : Y) : p y ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (f := fun y => p y) (fun y _ => p.nonneg y) (Finset.mem_univ y)

theorem distr_bool_false (p : Distr Bool) : p false = 1 - p true := by
  have := p.sum_eq_one
  rw [Fintype.sum_bool] at this
  linarith

section Measure

variable (P : Profile X' A' L') (x0 : X')

theorem measurable_dep (s : Node X' A' L') {f : Trace X' A' L' → ℝ} {n : ℕ}
    (hf : ∀ ω ω', (∀ u ≤ n, ω u = ω' u) → f ω = f ω') : Measurable f :=
  FMS.MarkovChain.measurable_of_dep (S := Node X' A' L') hf s

theorem integrable_dep {f : Trace X' A' L' → ℝ} {n : ℕ}
    (hf : ∀ ω ω', (∀ u ≤ n, ω u = ω' u) → f ω = f ω') (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f (G'.playLaw P x0) :=
  Integrable.of_bound (measurable_dep (x0, none) hf).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

open Classical in
theorem ae_good' : ∀ᵐ ω ∂(G'.playLaw P x0), ∀ n,
    FMS.Sec8.Traj.Good (Distr.dirac ((x0, none) : Node X' A' L')) (G'.stageD P) n ω := by
  classical
  rw [playLaw_eq]
  convert FMS.Sec8.Traj.ae_good (Distr.dirac ((x0, none) : Node X' A' L')) (G'.stageD P) _
    (G'.historyKernel_eq P)

theorem good_zero {_inst : DecidableEq (Node X' A' L')} {n : ℕ} {ω : Trace X' A' L'}
    (hg : FMS.Sec8.Traj.Good (Distr.dirac ((x0, none) : Node X' A' L')) (G'.stageD P) n ω) :
    ω 0 = (x0, none) := by
  have := hg.1
  simp only [Distr.dirac] at this
  by_contra hne
  simp [hne] at this

theorem good_succ {_inst : DecidableEq (Node X' A' L')} {n : ℕ} {ω : Trace X' A' L'}
    (hg : FMS.Sec8.Traj.Good (Distr.dirac ((x0, none) : Node X' A' L')) (G'.stageD P) n ω)
    (t : ℕ) (ht : t < n) : 0 < G'.next P (pastOf t ω) (ω t).1 (ω (t + 1)) := by
  have := hg.2 t ht
  rwa [G'.stageD_frestrictLe] at this

theorem next_pos {h : Past X' A' L'} {x : X'} {y : Node X' A' L'} (hy : 0 < G'.next P h x y) :
    ∃ a l, y.2 = some (a, l) ∧ 0 < Distr.independent (fun j => P j h x) a ∧
      0 < G'.trans x a (l, y.1) := by
  simp only [next] at hy
  obtain ⟨a, ha, hb⟩ := FMS.Sec8.Stay.pos_mix hy
  obtain ⟨ly, hly, hly'⟩ := FMS.Sec8.Stay.pos_image hb
  subst hly
  exact ⟨a, ly.1, rfl, ha, hly'⟩

theorem pos_independent {B : Fin k → Type*} [∀ j, Fintype (B j)] {R : (j : Fin k) → Distr (B j)}
    {a : (j : Fin k) → B j} (h : 0 < Distr.independent R a) (j : Fin k) : 0 < R j (a j) := by
  rw [Distr.independent_apply] at h
  rcases ((R j).nonneg (a j)).lt_or_eq with h' | h'
  · exact h'
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) h'.symm] at h
    exact absurd h (lt_irrefl 0)

/-- Probability that nobody stopped through time `t`. -/
noncomputable def aS (t : ℕ) : ℝ := ∫ ω, zI σ ω t ∂(G'.playLaw P x0)

/-- Probability that nobody stopped through time `t` and `i` stops at time `t`. -/
noncomputable def gS (i : Fin k) (t : ℕ) : ℝ :=
  ∫ ω, zI σ ω t * dev π P i ω t true ∂(G'.playLaw P x0)

theorem integral_cEv (hσ : QuitProj G' σ π) (t : ℕ) (S : Finset (Fin k)) :
    ∫ ω, cEv σ ω t S ∂(G'.playLaw P x0) =
      ∫ ω, zI σ ω t * ∏ j, dev π P j ω t (decide (j ∈ S)) ∂(G'.playLaw P x0) := by
  classical
  have key := FMS.Sec8.Traj.integral_dep_succ (Distr.dirac ((x0, none) : Node X' A' L'))
    (G'.stageD P) (G'.historyKernel P) (G'.historyKernel_eq P) t
    (fun ω y => zI σ ω t * (if σ y.1 = S then 1 else 0))
    (fun ω ω' y h => by rw [zI_dep σ h])
  rw [playLaw_eq]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  congr 1
  funext ω
  rw [G'.stageD_frestrictLe]
  unfold zI
  split_ifs with hz
  · simp only [one_mul]
    exact next_sigma G' σ π hσ P _ _ (hz t le_rfl) S
  · simp

theorem integral_cEv_eq (hσ : QuitProj G' σ π) (i : Fin k) (seq : ℕ → Fin k → Distr Bool)
    (hH : ∀ᵐ ω ∂(G'.playLaw P x0), ∀ t, Zp σ ω t → ∀ j, j ≠ i → dev π P j ω t = seq t j)
    (t : ℕ) (S : Finset (Fin k)) :
    ∫ ω, cEv σ ω t S ∂(G'.playLaw P x0) =
      (∏ j ∈ univ.erase i, seq t j (decide (j ∈ S))) *
        (if i ∈ S then gS G' σ π P x0 i t else aS G' σ P x0 t - gS G' σ π P x0 i t) := by
  classical
  rw [integral_cEv G' σ π P x0 hσ]
  have hae : ∀ᵐ ω ∂(G'.playLaw P x0), zI σ ω t * ∏ j, dev π P j ω t (decide (j ∈ S)) =
      (∏ j ∈ univ.erase i, seq t j (decide (j ∈ S))) *
        (zI σ ω t * dev π P i ω t (decide (i ∈ S))) := by
    filter_upwards [hH] with ω hω
    by_cases hz : Zp σ ω t
    · rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
        Finset.prod_congr rfl fun j hj => by rw [hω t hz j (Finset.ne_of_mem_erase hj)]]
      ring
    · simp [zI, hz]
  rw [integral_congr_ae hae, integral_const_mul]
  congr 1
  have hint : ∀ b, Integrable (fun ω => zI σ ω t * dev π P i ω t b) (G'.playLaw P x0) :=
    fun b => integrable_dep G' P x0 (n := t) (fun ω ω' h => by
      rw [zI_dep σ h, dev_dep π P i h]) 1 fun ω => by
      rw [abs_of_nonneg (mul_nonneg (zI_nonneg σ ω t) ((dev π P i ω t).nonneg b))]
      exact mul_le_one₀ (zI_le_one σ ω t) ((dev π P i ω t).nonneg b) (distr_le_one _ b)
  split_ifs with hi
  · simp only [hi, decide_true, gS]
  · simp only [hi, decide_false]
    unfold aS gS
    rw [← integral_sub (integrable_dep G' P x0 (n := t) (fun ω ω' h => zI_dep σ h) 1
      fun ω => by rw [abs_of_nonneg (zI_nonneg σ ω t)]; exact zI_le_one σ ω t) (hint true)]
    congr 1
    funext ω
    rw [distr_bool_false]
    ring

theorem aS_zero (h0 : σ x0 = ∅) : aS G' σ P x0 0 = 1 := by
  classical
  have : ∀ᵐ ω ∂(G'.playLaw P x0), zI σ ω 0 = 1 := by
    filter_upwards [ae_good' G' P x0] with ω hω
    have := good_zero G' P x0 (hω 0)
    simp [zI, Zp, this, h0]
  rw [aS, integral_congr_ae this]
  simp

theorem aS_succ (hσ : QuitProj G' σ π) (i : Fin k) (seq : ℕ → Fin k → Distr Bool)
    (hH : ∀ᵐ ω ∂(G'.playLaw P x0), ∀ t, Zp σ ω t → ∀ j, j ≠ i → dev π P j ω t = seq t j)
    (t : ℕ) :
    aS G' σ P x0 (t + 1) = (∏ j ∈ univ.erase i, seq t j false) *
      (aS G' σ P x0 t - gS G' σ π P x0 i t) := by
  have := integral_cEv_eq G' σ π P x0 hσ i seq hH t ∅
  simp only [Finset.notMem_empty, decide_false, ↓reduceIte] at this
  rw [aS]
  simp_rw [zI_succ]
  exact this

theorem gS_nonneg (i : Fin k) (t : ℕ) : 0 ≤ gS G' σ π P x0 i t :=
  integral_nonneg fun ω => mul_nonneg (zI_nonneg σ ω t) ((dev π P i ω t).nonneg _)

theorem gS_le_aS (i : Fin k) (t : ℕ) : gS G' σ π P x0 i t ≤ aS G' σ P x0 t := by
  refine integral_mono (integrable_dep G' P x0 (n := t) (fun ω ω' h => by
      rw [zI_dep σ h, dev_dep π P i h]) 1 fun ω => by
      rw [abs_of_nonneg (mul_nonneg (zI_nonneg σ ω t) ((dev π P i ω t).nonneg _))]
      exact mul_le_one₀ (zI_le_one σ ω t) ((dev π P i ω t).nonneg _) (distr_le_one _ _))
    (integrable_dep G' P x0 (n := t) (fun ω ω' h => zI_dep σ h) 1
      fun ω => by rw [abs_of_nonneg (zI_nonneg σ ω t)]; exact zI_le_one σ ω t) fun ω => ?_
  exact mul_le_of_le_one_right (zI_nonneg σ ω t) (distr_le_one _ _)

/-- The expected first-stop payoff as a limit of finite sums of the stop-set probabilities. -/
theorem tendsto_expected (h0 : σ x0 = ∅) (r : QuitRewards k) (i : Fin k) :
    Tendsto (fun T => ∑ t ∈ range T, ∑ S : {x : Finset (Fin k) // x.Nonempty},
        r S i * ∫ ω, cEv σ ω t S.1 ∂(G'.playLaw P x0)) atTop
      (𝓝 (∫ ω, Ob r i (fun t => σ (ω t).1) ∂(G'.playLaw P x0))) := by
  classical
  have hdepT : ∀ T, ∀ ω ω' : Trace X' A' L', (∀ u ≤ T, ω u = ω' u) →
      Ob r i (trunc (fun t => σ (ω t).1) T) = Ob r i (trunc (fun t => σ (ω' t).1) T) := by
    intro T ω ω' h
    congr 1
    funext u
    simp only [trunc]
    split_ifs with hu
    · rw [h u hu]
    · rfl
  have hlim := tendsto_integral_of_dominated_convergence (μ := G'.playLaw P x0)
    (F := fun T ω => Ob r i (trunc (fun t => σ (ω t).1) T))
    (f := fun ω => Ob r i (fun t => σ (ω t).1)) (fun _ => ∑ S, |r S i|)
    (fun T => (measurable_dep (x0, none) (hdepT T)).aestronglyMeasurable) (integrable_const _)
    (fun T => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_Ob_le r i _)
    (Eventually.of_forall fun ω => tendsto_Ob_trunc r i _)
  refine hlim.congr fun T => ?_
  have hz : ∀ᵐ ω ∂(G'.playLaw P x0), σ (ω 0).1 = ∅ := by
    filter_upwards [ae_good' G' P x0] with ω hω
    rw [good_zero G' P x0 (hω 0)]
    exact h0
  rw [integral_congr_ae (hz.mono fun ω hω => Ob_trunc r i _ hω T)]
  have hterm : ∀ t (S : {x : Finset (Fin k) // x.Nonempty}),
      Integrable (fun ω : Trace X' A' L' =>
        if (∀ u ≤ t, σ (ω u).1 = ∅) ∧ σ (ω (t + 1)).1 = S.1 then r S i else 0)
        (G'.playLaw P x0) := by
    intro t S
    refine integrable_dep G' P x0 (n := t + 1) (fun ω ω' h => ?_) |r S i| fun ω => ?_
    · have : (∀ u ≤ t, σ (ω u).1 = ∅) ↔ (∀ u ≤ t, σ (ω' u).1 = ∅) :=
        forall₂_congr fun u hu => by rw [h u (by omega)]
      simp only [this, h (t + 1) le_rfl]
    · split_ifs <;> simp
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun S _ => hterm t S]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun S _ => hterm t S]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ω
  simp only [cEv, zI]
  by_cases h1 : Zp σ ω t
  · by_cases h2 : σ (ω (t + 1)).1 = S.1
    · rw [if_pos (show (∀ u ≤ t, σ (ω u).1 = ∅) ∧ _ from ⟨h1, h2⟩), if_pos h1, if_pos h2,
        mul_one, mul_one]
    · rw [if_neg (fun h : (∀ u ≤ t, σ (ω u).1 = ∅) ∧ _ => h2 h.2), if_neg h2, mul_zero,
        mul_zero]
  · rw [if_neg (fun h : (∀ u ≤ t, σ (ω u).1 = ∅) ∧ _ => h1 h.1), if_neg h1, zero_mul,
      mul_zero]

end Measure

theorem ae_some (P : Profile X' A' L') (x0 : X') :
    ∀ᵐ ω ∂(G'.playLaw P x0), ∀ u, ∃ al, (ω (u + 1)).2 = some al := by
  filter_upwards [ae_good' G' P x0] with ω hω
  intro u
  obtain ⟨a, l, h, -, -⟩ := next_pos G' P (good_succ G' P x0 (hω (u + 1)) u u.lt_succ_self)
  exact ⟨(a, l), h⟩

theorem gS_of_dev (P : Profile X' A' L') (x0 : X') (i : Fin k) (D : ℕ → Distr Bool)
    (hd : ∀ᵐ ω ∂(G'.playLaw P x0), ∀ t, dev π P i ω t = D t) (t : ℕ) :
    gS G' σ π P x0 i t = aS G' σ P x0 t * D t true := by
  unfold gS aS
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hd] with ω hω
  rw [hω t]

/-! ### Comparing two games through their rates -/

theorem rates_unique (c β : ℕ → ℝ) {a₁ g₁ a₂ g₂ : ℕ → ℝ} (h1 : a₁ 0 = 1) (h2 : a₂ 0 = 1)
    (r1 : ∀ t, a₁ (t + 1) = c t * (a₁ t - g₁ t)) (r2 : ∀ t, a₂ (t + 1) = c t * (a₂ t - g₂ t))
    (hg1 : ∀ t, g₁ t = a₁ t * β t) (hg2 : ∀ t, g₂ t = a₂ t * β t) :
    ∀ t, a₁ t = a₂ t ∧ g₁ t = g₂ t := by
  have ha : ∀ t, a₁ t = a₂ t := by
    intro t
    induction t with
    | zero => rw [h1, h2]
    | succ t ih => rw [r1, r2, hg1, hg2, ih]
  exact fun t => ⟨ha t, by rw [hg1, hg2, ha]⟩

/-- Two quitting-type plays with the same opponents' stop rows and the same conditional stop
rates of player `i` give player `i` the same expected first-stop payoff. -/
theorem expected_eq_of_rates {X₁ L₁ X₂ L₂ : Type} {A₁ A₂ : Fin k → Type} [Fintype X₁] [Fintype L₁]
    [∀ j, Fintype (A₁ j)] [Fintype X₂] [Fintype L₂] [∀ j, Fintype (A₂ j)]
    (G₁ : ObservedGame k X₁ A₁ L₁) (σ₁ : X₁ → Finset (Fin k)) (π₁ : (j : Fin k) → A₁ j → Bool)
    (P₁ : Profile X₁ A₁ L₁) (x₁ : X₁)
    (G₂ : ObservedGame k X₂ A₂ L₂) (σ₂ : X₂ → Finset (Fin k)) (π₂ : (j : Fin k) → A₂ j → Bool)
    (P₂ : Profile X₂ A₂ L₂) (x₂ : X₂)
    (i : Fin k) (seq : ℕ → Fin k → Distr Bool) (β : ℕ → ℝ)
    (hσ₁ : QuitProj G₁ σ₁ π₁) (hσ₂ : QuitProj G₂ σ₂ π₂) (h0₁ : σ₁ x₁ = ∅) (h0₂ : σ₂ x₂ = ∅)
    (hH₁ : ∀ᵐ ω ∂(G₁.playLaw P₁ x₁), ∀ t, Zp σ₁ ω t → ∀ j, j ≠ i → dev π₁ P₁ j ω t = seq t j)
    (hH₂ : ∀ᵐ ω ∂(G₂.playLaw P₂ x₂), ∀ t, Zp σ₂ ω t → ∀ j, j ≠ i → dev π₂ P₂ j ω t = seq t j)
    (hg₁ : ∀ t, gS G₁ σ₁ π₁ P₁ x₁ i t = aS G₁ σ₁ P₁ x₁ t * β t)
    (hg₂ : ∀ t, gS G₂ σ₂ π₂ P₂ x₂ i t = aS G₂ σ₂ P₂ x₂ t * β t) (r : QuitRewards k) :
    ∫ ω, Ob r i (fun t => σ₁ (ω t).1) ∂(G₁.playLaw P₁ x₁) =
      ∫ ω, Ob r i (fun t => σ₂ (ω t).1) ∂(G₂.playLaw P₂ x₂) := by
  have hr := rates_unique (fun t => ∏ j ∈ univ.erase i, seq t j false) β
    (aS_zero G₁ σ₁ P₁ x₁ h0₁) (aS_zero G₂ σ₂ P₂ x₂ h0₂)
    (aS_succ G₁ σ₁ π₁ P₁ x₁ hσ₁ i seq hH₁) (aS_succ G₂ σ₂ π₂ P₂ x₂ hσ₂ i seq hH₂) hg₁ hg₂
  refine tendsto_nhds_unique (tendsto_expected G₁ σ₁ P₁ x₁ h0₁ r i) ?_
  convert tendsto_expected G₂ σ₂ P₂ x₂ h0₂ r i using 1
  funext T
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => ?_
  rw [integral_cEv_eq G₁ σ₁ π₁ P₁ x₁ hσ₁ i seq hH₁, integral_cEv_eq G₂ σ₂ π₂ P₂ x₂ hσ₂ i seq hH₂,
    (hr t).1, (hr t).2]

/-! ### The original quitting game and its public-mode expansion -/

/-- A Bernoulli row (clamped to `[0, 1]`). -/
noncomputable def bern (b : ℝ) : Distr Bool where
  prob x := if x then max 0 (min b 1) else 1 - max 0 (min b 1)
  nonneg x := by
    have : max 0 (min b 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    split_ifs
    · exact le_max_left _ _
    · linarith
  sum_eq_one := by simp [Fintype.sum_bool]

theorem bern_true {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : bern b true = b := by
  simp [bern, min_eq_left h1, max_eq_right h0]

theorem pastOf_length {X L : Type*} {A : Fin k → Type*} {ω : Trace (k := k) X A L} {t : ℕ}
    (h : ∀ u < t, ∃ al, (ω (u + 1)).2 = some al) : (pastOf t ω).length = t := by
  induction t with
  | zero => simp [pastOf]
  | succ t ih =>
    obtain ⟨al, hal⟩ := h t t.lt_succ_self
    rw [FMS.Sec8.Stay.pastOf_succ hal, List.length_append, ih fun u hu => h u (by omega)]
    rfl

theorem quitProj_orig :
    QuitProj (QuitRewards.game (k := k)) id (fun _ b => b) := by
  intro x a hx ly hly
  simp only [QuitRewards.game] at hly
  have : ly = ((), if x = ∅ then QuitRewards.stoppers a else x) := by
    by_contra hne
    simp [Distr.dirac, hne] at hly
  subst this
  simp only [id] at hx ⊢
  rw [if_pos hx]

/-- The clock rows on the original game: row `seq n` at stage `n`. -/
theorem hH_clock (P : Profile (Finset (Fin k)) (fun _ => Bool) Unit) (D : ℕ → Fin k → Distr Bool)
    (j : Fin k) (hP : ∀ h x, P j h x = D h.length j) (x0 : Finset (Fin k)) :
    ∀ᵐ ω ∂((QuitRewards.game (k := k)).playLaw P x0), ∀ t,
      dev (fun _ b => b) P j ω t = D t j := by
  filter_upwards [ae_some _ P x0] with ω hω
  intro t
  unfold dev
  rw [hP, pastOf_length fun u _ => hω u, FMS.Sec8.Stay.image_id']

variable {B : ℕ}

theorem quitProj_exp (init : Modes (fun _ : Fin k => B)) :
    QuitProj ((QuitRewards.game (k := k)).withPublicModes (fun _ => B) init) (fun x => x.1)
      (fun _ u => u.1) := by
  intro x u hx ly hly
  simp only [withPublicModes] at hly
  obtain ⟨⟨l0, y0⟩, rfl, hly0⟩ := FMS.Sec8.Stay.pos_image hly
  exact quitProj_orig x.1 (fun j => (u j).1) hx (l0, y0) hly0

/-- Advance a mode modulo the period. -/
def succMod (P : ℕ) (hP : 0 < P) (hPB : P ≤ B) (m : Fin B) : Fin B :=
  ⟨(m.val + 1) % P, lt_of_lt_of_le (Nat.mod_lt _ hP) hPB⟩

/-- Public rows of a periodic profile: a player's own mode is the stage modulo the period. -/
noncomputable def clockRows (seq : ℕ → QuitRewards.Rows k) (P : ℕ) (hP : 0 < P) (hPB : P ≤ B) :
    PublicRows (Finset (Fin k)) (fun _ : Fin k => Bool) (fun _ : Fin k => B) where
  act j _ m := seq (m j).val j
  up j _ m _ := Distr.dirac (succMod P hP hPB (m j))

theorem paired_fst {b : Fin k → ℕ} (p : PublicRows (Finset (Fin k)) (fun _ : Fin k => Bool) b)
    (j : Fin k) (x : Finset (Fin k)) (m : Modes b) :
    ((p.act j x m).mix fun a => (p.up j x m a).image (a, ·)).image Prod.fst = p.act j x m := by
  rw [Distr.image_mix]
  simp_rw [Distr.image_image]
  rw [show (fun a => (p.up j x m a).image (Prod.fst ∘ (a, ·))) = fun a => Distr.dirac a from
    funext fun a => Distr.image_const _ a, Distr.mix_dirac_right]
  exact FMS.Sec8.Stay.image_id' _

theorem seq_mod {seq : ℕ → QuitRewards.Rows k} {P : ℕ} (hper : QuitRewards.IsPeriodic P seq)
    (t : ℕ) : seq (t % P) = seq t := by
  have : ∀ n m, seq (n + P * m) = seq n := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, hper.2, ih]
  conv_rhs => rw [← Nat.mod_add_div t P]
  exact (this _ _).symm

/-- Honest modes count the stages modulo the period. -/
theorem ae_counter (seq : ℕ → QuitRewards.Rows k) (P : ℕ) (hP : 0 < P) (hPB : P ≤ B)
    (init : Modes (fun _ : Fin k => B)) (honest : Fin k → Prop)
    (Pe : Profile (Finset (Fin k) × Modes (fun _ : Fin k => B)) (fun _ => Bool × Fin B) Unit)
    (hPe : ∀ j, honest j → ∀ h s, Pe j h s = (clockRows seq P hP hPB).paired j s)
    (M0 : Modes (fun _ : Fin k => B)) (hM0 : ∀ j, honest j → (M0 j).val = 0) :
    ∀ᵐ ω ∂(((QuitRewards.game (k := k)).withPublicModes (fun _ => B) init).playLaw Pe (∅, M0)),
      ∀ t j, honest j → ((ω t).1.2 j).val = t % P := by
  classical
  filter_upwards [ae_good' _ Pe (∅, M0)] with ω hω
  intro t
  induction t with
  | zero =>
    intro j hj
    rw [good_zero _ Pe _ (hω 0)]
    simp [hM0 j hj]
  | succ t ih =>
    intro j hj
    obtain ⟨u, l, -, hu, htr⟩ := next_pos _ Pe (good_succ _ Pe _ (hω (t + 1)) t t.lt_succ_self)
    simp only [withPublicModes] at htr
    obtain ⟨⟨l0, y0⟩, hly, -⟩ := FMS.Sec8.Stay.pos_image htr
    have hmode : (ω (t + 1)).1.2 = fun j => (u j).2 := by
      have := congrArg (fun z => z.2.2) hly
      simp only at this
      exact this.symm
    have hrow := pos_independent hu j
    rw [hPe j hj] at hrow
    simp only [PublicRows.paired, clockRows] at hrow
    obtain ⟨a, -, ha⟩ := FMS.Sec8.Stay.pos_mix hrow
    obtain ⟨s', hs', hs'pos⟩ := FMS.Sec8.Stay.pos_image ha
    have : s' = succMod P hP hPB ((ω t).1.2 j) := by
      by_contra hne
      simp [Distr.dirac, hne] at hs'pos
    rw [hmode]
    simp only
    rw [← hs', this]
    simp only [succMod, ih j hj, Nat.mod_add_mod]

theorem hH_orig (seq : ℕ → QuitRewards.Rows k) (i : Fin k)
    (Po : Profile (Finset (Fin k)) (fun _ => Bool) Unit)
    (hPo : ∀ j, j ≠ i → ∀ h x, Po j h x = seq h.length j) :
    ∀ᵐ ω ∂((QuitRewards.game (k := k)).playLaw Po ∅), ∀ t, Zp id ω t → ∀ j, j ≠ i →
      dev (fun _ b => b) Po j ω t = seq t j := by
  filter_upwards [ae_some _ Po ∅] with ω hω
  intro t _ j hj
  unfold dev
  rw [hPo j hj, pastOf_length fun u _ => hω u, FMS.Sec8.Stay.image_id']

theorem dev_clock (seq : ℕ → QuitRewards.Rows k) (P : ℕ) (hper : QuitRewards.IsPeriodic P seq)
    (hPB : P ≤ B)
    (Pe : Profile (Finset (Fin k) × Modes (fun _ : Fin k => B)) (fun _ => Bool × Fin B) Unit)
    (j : Fin k) (hPe : ∀ h s, Pe j h s = (clockRows seq P hper.1 hPB).paired j s)
    (ω : Trace (Finset (Fin k) × Modes (fun _ : Fin k => B)) (fun _ => Bool × Fin B) Unit)
    (t : ℕ) (hc : ((ω t).1.2 j).val = t % P) :
    dev (fun _ u => u.1) Pe j ω t = seq t j := by
  unfold dev
  rw [hPe]
  change (((clockRows seq P hper.1 hPB).act j (ω t).1.1 (ω t).1.2).mix fun a =>
    ((clockRows seq P hper.1 hPB).up j (ω t).1.1 (ω t).1.2 a).image (a, ·)).image Prod.fst = _
  rw [paired_fst]
  simp only [clockRows, hc, seq_mod hper]

/-- **Periodic equilibria give public equilibria.** If the periodic profile `seq` is an
ordinary `ε'`-equilibrium of the quitting game, the clock rows with `B ≥ period` modes form a
public `ε'`-equilibrium against all deviations. -/
theorem public_of_periodic (r : QuitRewards k) (seq : ℕ → QuitRewards.Rows k) (P : ℕ)
    (hper : QuitRewards.IsPeriodic P seq) (hPB : P ≤ B) (ε' : ℝ)
    (hN : (QuitRewards.game (k := k)).IsEpsNash r.objective ε' (QuitRewards.profile seq)) :
    (QuitRewards.game (k := k)).IsPublicEpsNash (fun _ => B)
      (fun _ => ⟨0, lt_of_lt_of_le hper.1 hPB⟩) (fun _ => Set.univ)
      (fun i ω => r.objective i (FMS.Statements.forgetModes ω)) ε' (clockRows seq P hper.1 hPB).paired := by
  simp only [IsPublicEpsNash]
  intro i m _ q _
  set init : Modes (fun _ : Fin k => B) := fun _ => ⟨0, lt_of_lt_of_le hper.1 hPB⟩ with hinit
  set rows := clockRows seq P hper.1 hPB with hrows
  set E := (QuitRewards.game (k := k)).withPublicModes (fun _ => B) init with hE
  set Pd := Function.update (stationaryProfile (L := Unit) rows.paired) i q with hPd
  set Pb := stationaryProfile (L := Unit) rows.paired with hPb
  set x0d : Finset (Fin k) × Modes (fun _ : Fin k => B) := (∅, Function.update init i m) with hx0d
  set a := aS E (fun x => x.1) Pd x0d with ha
  set g := gS E (fun x => x.1) (fun _ u => u.1) Pd x0d i with hg
  set β : ℕ → ℝ := fun t => g t / a t with hβdef
  have ha0 : ∀ t, 0 ≤ a t := fun t => integral_nonneg fun ω => zI_nonneg _ ω t
  have hβ : ∀ t, g t = a t * β t := by
    intro t
    rcases (ha0 t).lt_or_eq with hpos | hzero
    · simp only [hβdef]; field_simp
    · have h1 := gS_le_aS E (fun x => x.1) (fun _ u => u.1) Pd x0d i t
      have h2 := gS_nonneg E (fun x => x.1) (fun _ u => u.1) Pd x0d i t
      rw [← ha, ← hg, ← hzero] at h1
      rw [← hg] at h2
      rw [le_antisymm h1 h2, ← hzero, zero_mul]
  have hβ0 : ∀ t, 0 ≤ β t := fun t =>
    div_nonneg (gS_nonneg E (fun x => x.1) (fun _ u => u.1) Pd x0d i t) (ha0 t)
  have hβ1 : ∀ t, β t ≤ 1 := fun t =>
    div_le_one_of_le₀ (gS_le_aS E (fun x => x.1) (fun _ u => u.1) Pd x0d i t) (ha0 t)
  set q' : Policy (Finset (Fin k)) (fun _ => Bool) Unit i := fun h _ => bern (β h.length)
  set Po := Function.update (QuitRewards.profile seq) i q' with hPo
  -- the opponents are the clock in both games
  have hcd := ae_counter seq P hper.1 hPB init (fun j => j ≠ i) Pd
    (fun j hj h s => by simp only [hPd, Function.update_of_ne hj, hPb, stationaryProfile, hrows]) x0d.2
    (fun j hj => by simp [hx0d, Function.update_of_ne hj, hinit])
  have hHd : ∀ᵐ ω ∂(E.playLaw Pd x0d), ∀ t, Zp (fun x => x.1) ω t → ∀ j, j ≠ i →
      dev (fun _ u => u.1) Pd j ω t = seq t j := by
    filter_upwards [hcd] with ω hω
    intro t _ j hj
    exact dev_clock seq P hper hPB Pd j
      (fun h s => by simp only [hPd, Function.update_of_ne hj, hPb, stationaryProfile, hrows]) ω t (hω t j hj)
  have hHo := hH_orig seq i Po fun j hj h x => by
    simp only [hPo, Function.update_of_ne hj, QuitRewards.profile]
  have hgo : ∀ t, gS (QuitRewards.game (k := k)) id (fun _ b => b) Po ∅ i t =
      aS (QuitRewards.game (k := k)) id Po ∅ t * β t := by
    intro t
    rw [gS_of_dev _ id (fun _ b => b) Po ∅ i (fun t => bern (β t)) ?_ t,
      bern_true (hβ0 t) (hβ1 t)]
    filter_upwards [ae_some _ Po ∅] with ω hω
    intro t
    unfold dev
    simp only [hPo, Function.update_self, q']
    rw [pastOf_length fun u _ => hω u, FMS.Sec8.Stay.image_id']
  have e1 : E.expected Pd x0d (fun ω => r.objective i (FMS.Statements.forgetModes ω)) =
      (QuitRewards.game (k := k)).expected Po ∅ (r.objective i) :=
    expected_eq_of_rates E (fun x => x.1) (fun _ u => u.1) Pd x0d
      (QuitRewards.game (k := k)) id (fun _ b => b) Po ∅ i seq β
      (quitProj_exp init) quitProj_orig rfl rfl hHd hHo hβ hgo r
  -- the baseline
  have hcb := ae_counter seq P hper.1 hPB init (fun _ => True) Pb
    (fun j _ h s => rfl) init (fun j _ => rfl)
  have hHb : ∀ᵐ ω ∂(E.playLaw Pb (∅, init)), ∀ t, Zp (fun x => x.1) ω t → ∀ j, j ≠ i →
      dev (fun _ u => u.1) Pb j ω t = seq t j := by
    filter_upwards [hcb] with ω hω
    intro t _ j _
    exact dev_clock seq P hper hPB Pb j (fun h s => rfl) ω t (hω t j trivial)
  have hgb : ∀ t, gS E (fun x => x.1) (fun _ u => u.1) Pb (∅, init) i t =
      aS E (fun x => x.1) Pb (∅, init) t * seq t i true := by
    intro t
    refine gS_of_dev E _ _ Pb (∅, init) i (fun t => seq t i) ?_ t
    filter_upwards [hcb] with ω hω
    intro t
    exact dev_clock seq P hper hPB Pb i (fun h s => rfl) ω t (hω t i trivial)
  have hHb' := hH_orig seq i (QuitRewards.profile seq) fun j _ h x => rfl
  have hgb' : ∀ t, gS (QuitRewards.game (k := k)) id (fun _ b => b) (QuitRewards.profile seq) ∅ i t
      = aS (QuitRewards.game (k := k)) id (QuitRewards.profile seq) ∅ t * seq t i true := by
    intro t
    refine gS_of_dev _ id (fun _ b => b) _ ∅ i (fun t => seq t i) ?_ t
    filter_upwards [ae_some _ (QuitRewards.profile seq) ∅] with ω hω
    intro t
    unfold dev
    simp only [QuitRewards.profile]
    rw [pastOf_length fun u _ => hω u, FMS.Sec8.Stay.image_id']
  have e2 : E.expected Pb (∅, init) (fun ω => r.objective i (FMS.Statements.forgetModes ω)) =
      (QuitRewards.game (k := k)).expected (QuitRewards.profile seq) ∅ (r.objective i) :=
    expected_eq_of_rates E (fun x => x.1) (fun _ u => u.1) Pb (∅, init)
      (QuitRewards.game (k := k)) id (fun _ b => b) (QuitRewards.profile seq) ∅ i seq
      (fun t => seq t i true) (quitProj_exp init) quitProj_orig rfl rfl hHb hHb' hgb hgb' r
  calc E.expected Pd x0d (fun ω => r.objective i (FMS.Statements.forgetModes ω))
      = (QuitRewards.game (k := k)).expected Po ∅ (r.objective i) := e1
    _ ≤ (QuitRewards.game (k := k)).expected (QuitRewards.profile seq) ∅ (r.objective i) + ε' :=
        hN i q'
    _ = E.expected Pb (∅, init) (fun ω => r.objective i (FMS.Statements.forgetModes ω)) + ε' := by rw [e2]

end FMS.Sec8.Quit

end
