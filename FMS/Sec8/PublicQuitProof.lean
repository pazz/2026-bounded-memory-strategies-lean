module

public import FMS.Sec8.Quitting
public import FMS.Sec8.PublicBridge
public import FMS.Defs.Applications.QuitInput

/-!
# The stopping semantics of the encoded quitting game

The unique table entry for a state and joint action determines the transition. This
description also controls absorbing transitions, where their signals identify the stop set.
-/

@[expose] public section

namespace FMS.Sec8.PublicQuitProof

open FMS.ObservedGame FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.FOR.ExFOR.QuitInput
open FMS.Sec6
open Classical

variable {k : ℕ}
  {r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ}
  {gm : Game k (Fin (2 ^ k)) (Fin 2) (Fin (2 ^ k))}

theorem stopSet_code (a : Fin k → Fin 2) :
    stopSet (code a) = QuitRewards.stoppers (fun i => a i == 1) := by
  ext i
  simp [stopSet, QuitInput.code, QuitRewards.stoppers]

/-- The encoded transition is a point mass at its canonical table entry. -/
theorem trans_dirac (hRep : (quitInput r).Represents gm) (v : Fin (2 ^ k)) (a : Fin k → Fin 2) :
    let t := entryIndex (v, a)
    let o := (quitInput r).entry t
    gm.trans v a = Distr.dirac (entryRewards hRep t, o.signal, o.target) := by
  classical
  intro t o
  ext ⟨w, sig, v'⟩
  rw [trans_eq_table hRep]
  rw [Finset.sum_eq_single t]
  · have hv : ((quitInput r).entry t).source = v := by simp [t, entry_source]
    have ha : ((quitInput r).entry t).action = a := by simp [t, entry_action]
    have hp : (quitInput r).probability t = 1 := by
      simp only [GameInput.probability]
      rw [hv, ha, rowMass_quitInput, entry_coeff]
      norm_num [ANRCoeff.number, InputNumber.value]
    simp only [hv, ha, true_and, hp, Rat.cast_one, Distr.dirac_apply, Prod.mk.injEq, o]
    congr 1
    apply propext
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₃.symm, h₁.symm, h₂.symm⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂.symm, h₃.symm, h₁.symm⟩
  · intro j _ hj
    simp only [entry_source, entry_action]
    rw [ite_eq_right]
    rintro ⟨hs, ha, -⟩
    exact hj ((entryIndex (k := k)).symm.injective (by
      simpa only [t, Equiv.symm_apply_apply] using Prod.ext hs ha))
  · simp

theorem start_stopSet (hRep : (quitInput r).Represents gm) :
    stopSet gm.asObserved.start.1 = ∅ := by
  change stopSet gm.s₀ = _
  rw [hRep.1]
  change stopSet (code fun _ => 0) = _
  rw [stopSet_code]
  simp [QuitRewards.stoppers]

/-- Positive transitions advance the stop set when live and keep it fixed after stopping.
Their labels give zero on live steps and the absorbing payoff on stopped steps. -/
theorem observed_transition (hRep : (quitInput r).Represents gm) (x : Fin (2 ^ k) ×
    (Fin k → Fin (2 ^ k))) (a : Fin k → Fin 2) (y : Fin (2 ^ k) × (Fin k → Fin (2 ^ k)))
    (l : Fin k → gm.rewards) (h : 0 < gm.asObserved.trans x a (l, y)) :
    (y.1 = if (stopSet x.1).Nonempty then x.1 else code a) ∧
      ∀ i, (l i : ℚ) = if h : (stopSet x.1).Nonempty then r ⟨stopSet x.1, h⟩ i else 0 := by
  dsimp only [Game.asObserved] at h
  rw [trans_dirac hRep] at h
  rw [Distr.image_dirac] at h
  have hl : (l, y) =
      (entryRewards hRep (entryIndex (x.1, a)),
        ((quitInput r).entry (entryIndex (x.1, a))).target,
        ((quitInput r).entry (entryIndex (x.1, a))).signal) := by
    by_contra hn
    simp [Distr.dirac_apply, hn] at h
  obtain ⟨hl, hy⟩ := Prod.mk.inj hl
  constructor
  · rw [hy]
    simp only [quitInput, Equiv.symm_apply_apply]
    split <;> simp_all
  · subst l
    intro i
    change ((quitInput r).reward (((quitInput r).entry (entryIndex (x.1, a))).reward i)).value = _
    simp only [quitInput, Equiv.symm_apply_apply]
    split <;> simp_all [InputNumber.value, QuitInput.rewardIndex]


section PublicModes

open FMS.Sec8.Quit MeasureTheory Filter
open scoped Topology

variable {B : ℕ}

abbrev bound (k B : ℕ) : Fin k → ℕ := fun _ => B
abbrev X (k : ℕ) := Fin (2 ^ k) × (Fin k → Fin (2 ^ k))
abbrev Xb (k B : ℕ) := X k × Modes (bound k B)
abbrev Ab (k B : ℕ) : Fin k → Type := fun _ => Fin 2 × Fin B
abbrev Lb (gm : Game k (Fin (2 ^ k)) (Fin 2) (Fin (2 ^ k))) := Fin k → gm.rewards

def projected (x : Xb k B) : Finset (Fin k) := stopSet x.1.1

def stops (_ : Fin k) (a : Fin 2 × Fin B) : Bool := a.1 == 1

theorem positive_mode_step (hRep : (quitInput r).Represents gm) (init : Modes (bound k B))
    (x y : Xb k B) (a : ∀ i, Ab k B i) (l : Lb gm)
    (h : 0 < (gm.asObserved.withPublicModes (bound k B) init).trans x a (l, y)) :
    y.2 = (fun i => (a i).2) ∧
    (y.1.1 = if (projected x).Nonempty then x.1.1 else QuitInput.code fun i => (a i).1) ∧
    ∀ i, (l i : ℚ) = if h : (projected x).Nonempty then r ⟨projected x, h⟩ i else 0 := by
  simp only [withPublicModes] at h
  obtain ⟨⟨l', y'⟩, hEq, hp⟩ := Stay.pos_image h
  obtain ⟨hl, hy⟩ := Prod.mk.inj hEq
  obtain ⟨hy', hm⟩ := Prod.mk.inj hy
  have hT := observed_transition hRep x.1 _ y' l' hp
  exact ⟨hm.symm, (congrArg Prod.fst hy').symm.trans hT.1, fun i => hl ▸ hT.2 i⟩

theorem quit_projection (hRep : (quitInput r).Represents gm) (init : Modes (bound k B)) :
    QuitProj (gm.asObserved.withPublicModes (bound k B) init) projected stops := by
  intro x a hx ⟨l, y⟩ hp
  have h := (positive_mode_step hRep init x y a l hp).2.1
  change stopSet x.1.1 = ∅ at hx
  change stopSet y.1.1 = _
  rw [h, ite_eq_right (by simp [projected, hx]), stopSet_code]
  rfl

private theorem mean_of_eventually_constant {f : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (h : ∀ t ≥ N, f t = c) :
    liminf (fun n => (∑ t ∈ Finset.range n, f t) / (n : ℝ)) atTop = c := by
  have hz := tendsto_inv_mul_sum_of_eventually_zero (fun t => f t - c) N
    (fun t ht => sub_eq_zero.mpr (h t ht))
  have ht := hz.add (tendsto_const_nhds (x := c))
  rw [zero_add] at ht
  apply Tendsto.liminf_eq (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The long-run reward under every behavioural profile is the first-stop payoff. -/
theorem expected_first_stop (hRep : (quitInput r).Represents gm) (init m : Modes (bound k B))
    (P : Profile (Xb k B) (Ab k B) (Lb gm)) (i : Fin k) :
    let E := gm.asObserved.withPublicModes (bound k B) init
    let x₀ := (gm.asObserved.start, m)
    E.expected P x₀ (meanObjective fun l => ((l i : ℚ) : ℝ)) =
      ∫ ω, Ob (fun S j => (r S j : ℝ)) i (fun t => projected (ω t).1) ∂(E.playLaw P x₀) := by
  intro E x₀
  unfold ObservedGame.expected
  apply integral_congr_ae
  filter_upwards [ae_good' E P x₀] with ω hω
  let path := fun t => projected (ω t).1
  have hStep (t : ℕ) :
      ((path t).Nonempty → path (t + 1) = path t) ∧
      rewardAt (fun l : Lb gm => ((l i : ℚ) : ℝ)) ω t =
        if h : (path t).Nonempty then (r ⟨path t, h⟩ i : ℝ) else 0 := by
    obtain ⟨a, l, ha, -, hp⟩ := next_pos E P (good_succ E P x₀ (hω (t + 1)) t t.lt_succ_self)
    have h := positive_mode_step hRep init (ω t).1 (ω (t + 1)).1 a l hp
    constructor
    · intro ht
      exact congrArg stopSet (h.2.1.trans (if_pos ht))
    · rw [rewardAt, ha]
      change ((l i : ℚ) : ℝ) = _
      rw [h.2.2 i]
      split <;> simp_all [path]
  by_cases hs : ∃ t, (path t).Nonempty
  · let n := Nat.find hs
    have hn : (path n).Nonempty := Nat.find_spec hs
    have hStay (t : ℕ) (ht : n ≤ t) : path t = path n := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        exact ((hStep t).1 (ih.symm ▸ hn)).trans ih
    rw [Ob_eq_of_first _ _ path n hn (fun _ ht => Nat.find_min hs ht)]
    apply mean_of_eventually_constant (N := n)
    intro t ht
    have he := hStay t ht
    rw [(hStep t).2]
    simp only [he, dite_eq_left hn]
  · rw [Ob, dif_neg hs]
    apply mean_of_eventually_constant (N := 0)
    intro t _
    rw [(hStep t).2, dite_eq_right (fun h => hs ⟨t, h⟩)]

end PublicModes


section Clock

open FMS.Sec8.Quit MeasureTheory

variable {B : ℕ}
  (seq : ℕ → QuitRewards.Rows k) {period : ℕ}
  (hper : QuitRewards.IsPeriodic period seq) (hB : period ≤ B)

def encodeAction (a : Bool) : Fin 2 := if a then 1 else 0

private theorem decode_encode (j : Fin k) (a : Bool) (m : Fin B) :
    stops j (encodeAction a, m) = a := by cases a <;> rfl

noncomputable def encodedClock : PublicRows (X k) (fun _ : Fin k => Fin 2) (bound k B) where
  act j _ m := (seq (m j).val j).image encodeAction
  up j _ m _ := Distr.dirac (succMod period hper.1 hB (m j))

private theorem paired_encodedClock (j : Fin k) (x : Xb k B) :
    (encodedClock seq hper hB).paired j x =
      (seq (x.2 j).val j).image (fun a => (encodeAction a, succMod period hper.1 hB (x.2 j))) := by
  rcases x with ⟨x, m⟩
  simp only [encodedClock, PublicRows.paired, Distr.image_dirac]
  rw [Distr.mix_dirac_right, Distr.image_image]
  rfl

private theorem clock_marginal (j : Fin k) (x : Xb k B) :
    ((encodedClock seq hper hB).paired j x).image (stops j) = seq (x.2 j).val j := by
  rw [paired_encodedClock, Distr.image_image]
  have h : (stops j ∘ fun a => (encodeAction a, succMod period hper.1 hB (x.2 j))) =
      id := funext fun a => decode_encode j a _
  rw [h]
  exact Stay.image_id' _

private theorem ae_clock (hRep : (quitInput r).Represents gm) (init m : Modes (bound k B))
    (honest : Fin k → Prop) (P : Profile (Xb k B) (Ab k B) (Lb gm))
    (hP : ∀ j, honest j → ∀ h x, P j h x = (encodedClock seq hper hB).paired j x)
    (hm : ∀ j, honest j → (m j).val = 0) :
    let E := gm.asObserved.withPublicModes (bound k B) init
    let x₀ := (gm.asObserved.start, m)
    ∀ᵐ ω ∂(E.playLaw P x₀), ∀ t j, honest j → dev stops P j ω t = seq t j := by
  intro E x₀
  filter_upwards [ae_good' E P x₀] with ω hω
  have hMode : ∀ t j, honest j → ((ω t).1.2 j).val = t % period := by
    intro t
    induction t with
    | zero =>
      intro j hj
      rw [good_zero E P x₀ (hω 0)]
      simp [x₀, hm j hj]
    | succ t ih =>
      intro j hj
      obtain ⟨a, l, -, ha, ht⟩ := next_pos E P (good_succ E P x₀ (hω (t + 1)) t t.lt_succ_self)
      have hNext := (positive_mode_step hRep init (ω t).1 (ω (t + 1)).1 a l ht).1
      have hMarg := pos_independent ha j
      rw [hP j hj, paired_encodedClock] at hMarg
      obtain ⟨b, hb, -⟩ := Stay.pos_image hMarg
      have hAct := congrArg Prod.snd hb
      rw [hNext]
      change ((a j).2 : ℕ) = _
      rw [← hAct]
      simp only [succMod, ih j hj, Nat.mod_add_mod]
  intro t j hj
  unfold dev
  rw [hP j hj, clock_marginal, hMode t j hj, seq_mod hper]

/-- Clock strategies lift a periodic equilibrium to every sufficiently large public
mode bound in the encoded quitting game. -/
theorem encoded_of_periodic (hRep : (quitInput r).Represents gm) (ε' : ℝ)
    (hNE : (QuitRewards.game (k := k)).IsEpsNash
      (fun i ω => QuitRewards.objective (fun S j => (r S j : ℝ)) i ω) ε' (QuitRewards.profile seq)) :
    gm.asObserved.IsPublicEpsNash (bound k B)
      (fun _ => ⟨0, lt_of_lt_of_le hper.1 hB⟩) (fun _ => Set.univ)
      (fun i => meanObjective fun l : Lb gm => ((l i : ℚ) : ℝ)) ε'
      (encodedClock seq hper hB).paired := by
  intro i m _ q _
  let rr : QuitRewards k := fun S j => (r S j : ℝ)
  let init : Modes (bound k B) := fun _ => ⟨0, lt_of_lt_of_le hper.1 hB⟩
  let m₁ := Function.update init i m
  let E := gm.asObserved.withPublicModes (bound k B) init
  let x₀ := (gm.asObserved.start, m₁)
  let xb := (gm.asObserved.start, init)
  let P := stationaryProfile (L := Lb gm) (encodedClock seq hper hB).paired
  let Pd := Function.update P i q
  let Q := QuitRewards.game (k := k)
  let Po := QuitRewards.profile seq
  let a := aS E projected Pd x₀
  let g := gS E projected stops Pd x₀ i
  let β := fun t => g t / a t
  have ha : ∀ t, 0 ≤ a t := fun t => integral_nonneg fun ω => zI_nonneg _ ω t
  have hg : ∀ t, 0 ≤ g t := fun t => gS_nonneg E projected stops Pd x₀ i t
  have hga : ∀ t, g t ≤ a t := fun t => gS_le_aS E projected stops Pd x₀ i t
  have hβ (t : ℕ) : g t = a t * β t := by
    rcases (ha t).lt_or_eq with hp | hz
    · simp only [β]
      field_simp
    · have hgz : g t = 0 := le_antisymm ((hga t).trans hz.ge) (hg t)
      simp [hgz, ← hz]
  have βnonneg (t : ℕ) : 0 ≤ β t := div_nonneg (hg t) (ha t)
  have βle (t : ℕ) : β t ≤ 1 := div_le_one_of_le₀ (hga t) (ha t)
  let q' : Policy (Finset (Fin k)) (fun _ => Bool) Unit i := fun h _ => bern (β h.length)
  let Po' := Function.update Po i q'
  have hdo : ∀ᵐ ω ∂(E.playLaw Pd x₀), ∀ t j, j ≠ i → dev stops Pd j ω t = seq t j :=
    ae_clock seq hper hB hRep init m₁ (fun j => j ≠ i) Pd
      (fun j hj h x => by simp [Pd, P, Function.update_of_ne hj, stationaryProfile])
      (fun j hj => by simp [m₁, init, Function.update_of_ne hj])
  have hbo : ∀ᵐ ω ∂(E.playLaw P xb), ∀ t j, dev stops P j ω t = seq t j := by
    filter_upwards [ae_clock seq hper hB hRep init init (fun _ => True) P
      (fun _ _ _ _ => rfl) (fun _ _ => rfl)] with ω hω
    exact fun t j => hω t j trivial
  have hx : projected x₀ = ∅ := start_stopSet hRep
  have hb : projected xb = ∅ := start_stopSet hRep
  have hgo : ∀ t, gS Q id (fun _ b => b) Po' ∅ i t = aS Q id Po' ∅ t * β t := by
    intro t
    rw [gS_of_dev Q id (fun _ b => b) Po' ∅ i (fun t => bern (β t)) ?_ t,
      bern_true (βnonneg t) (βle t)]
    filter_upwards [ae_some Q Po' ∅] with ω hω
    intro t
    simp only [dev, Po', Function.update_self, q']
    rw [pastOf_length (fun u _ => hω u), Stay.image_id']
  have hd : E.expected Pd x₀ (meanObjective fun l : Lb gm => ((l i : ℚ) : ℝ)) =
      Q.expected Po' ∅ (rr.objective i) := by
    rw [expected_first_stop hRep init m₁ Pd i, ObservedGame.expected]
    exact expected_eq_of_rates E projected stops Pd x₀ Q id (fun _ b => b) Po' ∅ i seq β
      (quit_projection hRep init) quitProj_orig hx rfl
      (hdo.mono fun _ h t _ j hj => h t j hj)
      (hH_orig seq i Po' fun j hj _ _ => by simp [Po', Po, Function.update_of_ne hj, QuitRewards.profile])
      hβ hgo rr
  have hb' : E.expected P xb (meanObjective fun l : Lb gm => ((l i : ℚ) : ℝ)) =
      Q.expected Po ∅ (rr.objective i) := by
    rw [expected_first_stop hRep init init P i, ObservedGame.expected]
    refine expected_eq_of_rates E projected stops P xb Q id (fun _ b => b) Po ∅ i seq
      (fun t => seq t i true) (quit_projection hRep init) quitProj_orig hb rfl
      (hbo.mono fun _ h t _ j _ => h t j) (hH_orig seq i Po fun _ _ _ _ => rfl)
      (fun t => gS_of_dev E projected stops P xb i (fun t => seq t i)
        (hbo.mono fun _ h t => h t i) t) ?_ rr
    exact fun t => gS_of_dev Q id (fun _ b => b) Po ∅ i (fun t => seq t i)
      (hH_clock Po seq i (fun _ _ => rfl) ∅) t
  calc
    _ = Q.expected Po' ∅ (rr.objective i) := hd
    _ ≤ Q.expected Po ∅ (rr.objective i) + ε' := hNE i q'
    _ = _ := congrArg (· + ε') hb'.symm

end Clock


/-- Retain the periodic witness before translating it into public rows. The
quantitative choices are those of the quitting witness proof. -/
theorem periodic_small (hC : Hypotheses.QuittingContinuationCycle)
    (hS : Hypotheses.QuittingStageToEquilibrium) (hk : 1 ≤ k)
    (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ) (hε : 0 < ε)
    (hnorm : QuitRewards.IsNormalized (fun S i => (r S i : ℝ))) :
    ∃ (P : ℕ) (seq : ℕ → QuitRewards.Rows k) (ε' : ℝ),
      P ≤ QuitNum.Cp k * (QuitRewards.unaryInputSize r ε + 1) ^ (163 * k) ∧
      QuitRewards.IsPeriodic P seq ∧ 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
      (QuitRewards.game (k := k)).IsEpsNash
        (fun i ω => QuitRewards.objective (fun S j => (r S j : ℝ)) i ω)
        ε' (QuitRewards.profile seq) := by
  set n := QuitRewards.unaryInputSize r ε with hn
  have hn1 : 1 ≤ n := QuitNum.size_pos r ε
  set rr : QuitRewards k := fun s j => (r s j : ℝ) with hrr
  obtain ⟨L, hL⟩ : ∃ L, L = QuitNum.Lp k n := ⟨_, rfl⟩
  set ρ : ℝ := 2 * n with hρ
  set h : ℝ := ((2 : ℝ) ^ (40 * L))⁻¹ with hh
  set η : ℝ := h / (ρ + 2) with hη
  obtain ⟨D, hD⟩ : ∃ D, D = QuitNum.Dp k n := ⟨_, rfl⟩
  have hL9 : 9 ≤ L := by simp only [hL, QuitNum.Lp]; omega
  have hLk : k ≤ L := by simp only [hL, QuitNum.Lp]; omega
  have hDpos : 0 < D := by rw [hD, QuitNum.Dp]; positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hh0 : 0 < h := by positivity
  have hh1 : h < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := (div_le_self hh0.le (by linarith)).trans hh1.le
  have hr : ∀ s i, 2 * |rr s i| ≤ ρ := fun s i => by
    simp only [hρ, hrr]
    linarith [QuitNum.abs_r_le r ε s i]
  have hηsq : (k : ℝ) / D = η ^ 2 := by
    rw [hη, hh, hD, QuitNum.Dp, ← hL, hρ]
    push_cast
    rw [show 80 * L = 40 * L * 2 by ring, pow_mul]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨cell, hcell⟩ := QuitNum.exists_cell k n D hk hDpos
  obtain ⟨period, seq, hPN, hper, hst⟩ := hC.cycle k ((4 * n * D + 1) ^ k) rr ρ η
    (QuitRewards.continuationSet k ρ) (by omega) hη0 hη1 hρ0
    (QuitNum.continuationSet_nonempty hk hρ0) (QuitNum.continuationSet_compact k ρ)
    (hC.correspondence k rr ρ η (by omega) hnorm hr hη0 hη1) cell
    (fun w w' hw => (hcell w w' hw).trans_eq hηsq)
  have hρη : (ρ + 2) * η = h := by
    simp only [hη]
    field_simp
  rw [hρη] at hst
  have hkh : (k : ℝ) * h ^ 2 ≤ h := by
    have hk2 : (k : ℝ) ≤ 2 ^ (40 * L) := by
      have : k < 2 ^ (40 * L) :=
        (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this.le
    have : (k : ℝ) * h ≤ 1 := by
      simp only [hh]
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hk2
    calc (k : ℝ) * h ^ 2 = (k * h) * h := by ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right this hh0.le
      _ = h := one_mul h
  have hnat : ∃ m : ℕ, (m : ℝ) = h ^ (-(11 / 40) : ℝ) := ⟨_, (QuitNum.h_rpow_neg L).symm⟩
  have hexp := QuitNum.one_sub_pow_le hL9
  have e14 : h ^ ((1 / 4) : ℝ) = ((2 : ℝ) ^ (10 * L))⁻¹ :=
    QuitNum.h_rpow_nat L (10 * L) _ (by push_cast; ring)
  have e12 : h ^ ((1 / 2) : ℝ) = ((2 : ℝ) ^ (20 * L))⁻¹ :=
    QuitNum.h_rpow_nat L (20 * L) _ (by push_cast; ring)
  have e940 : h ^ ((9 / 40) : ℝ) = ((2 : ℝ) ^ (9 * L))⁻¹ :=
    QuitNum.h_rpow_nat L (9 * L) _ (by push_cast; ring)
  set x9 : ℝ := ((2 : ℝ) ^ (9 * L))⁻¹ with hx9
  have hx90 : 0 < x9 := by positivity
  have hhx : h ≤ x9 := QuitNum.inv_two_pow_anti (by omega)
  have h12x : ((2 : ℝ) ^ (20 * L))⁻¹ ≤ x9 := QuitNum.inv_two_pow_anti (by omega)
  have h14x : ((2 : ℝ) ^ (10 * L))⁻¹ ≤ x9 := QuitNum.inv_two_pow_anti (by omega)
  set K : ℝ := (7 * k + 7) * (ρ + 1) with hK
  have hsmall : 3 * (x9 * K) < ε := by
    have hεpos : (0 : ℝ) < ε := by exact_mod_cast hε
    have hQ : (QuitNum.Qp k n : ℝ) < 2 ^ L := by rw [hL]; exact_mod_cast QuitNum.Qp_lt k n
    have h2L : (2 : ℝ) ^ L ≤ 2 ^ (9 * L) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hQK : (QuitNum.Qp k n : ℝ) = 3 * K * n := by
      simp only [QuitNum.Qp, hK, hρ]
      push_cast
      ring
    have hεn := QuitNum.eps_size r ε hε
    have hKpos : 0 < K := by positivity
    have hpos : (0 : ℝ) < 2 ^ (9 * L) := by positivity
    have key : 3 * K < (ε : ℝ) * 2 ^ (9 * L) := by
      calc 3 * K ≤ 3 * K * ((ε : ℝ) * n) := le_mul_of_one_le_right (by positivity) hεn
        _ = (ε : ℝ) * QuitNum.Qp k n := by rw [hQK]; ring
        _ < (ε : ℝ) * 2 ^ L := mul_lt_mul_of_pos_left hQ hεpos
        _ ≤ (ε : ℝ) * 2 ^ (9 * L) := mul_le_mul_of_nonneg_left h2L hεpos.le
    calc 3 * (x9 * K) = 3 * K / 2 ^ (9 * L) := by simp only [hx9]; ring
      _ < ε := (div_lt_iff₀ hpos).2 key
  have hB1 : 1 ≤ (4 * n * D + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have hkr : (0 : ℝ) ≤ k := by positivity
  rcases hS.transfer k rr seq ρ h η (by omega) hnorm hr hh0 hh1 hkh hη0 hnat hexp hst with
    ⟨x, hx⟩ | hcyc
  · have hε1 : h + ρ * (h + k * h ^ ((1 / 2) : ℝ) + 2 * h ^ ((1 / 4) : ℝ)) ≤ x9 * K := by
      rw [e12, e14]
      have h1 : h + ρ * (h + k * ((2 : ℝ) ^ (20 * L))⁻¹ + 2 * ((2 : ℝ) ^ (10 * L))⁻¹) ≤
          x9 + ρ * (x9 + k * x9 + 2 * x9) := by gcongr
      have h2 : 0 ≤ x9 * (6 * k * ρ + 7 * k + 4 * ρ + 6) := by positivity
      have h3 : x9 * K - (x9 + ρ * (x9 + k * x9 + 2 * x9)) =
          x9 * (6 * k * ρ + 7 * k + 4 * ρ + 6) := by simp only [hK]; ring
      linarith
    have hBound := hD ▸ QuitNum.grid_le k n hn1
    exact ⟨1, fun _ => x, _, hB1.trans hBound, ⟨one_pos, fun _ => rfl⟩,
      by positivity, by linarith, hx 0⟩
  · have hε2 : h + (7 * k + 2) * ρ * h ^ ((1 / 4) : ℝ) + 4 * h ^ ((9 / 40) : ℝ) ≤ x9 * K := by
      rw [e14, e940]
      have h1 : h + (7 * k + 2) * ρ * ((2 : ℝ) ^ (10 * L))⁻¹ + 4 * x9 ≤
          x9 + (7 * k + 2) * ρ * x9 + 4 * x9 := by gcongr
      have h2 : 0 ≤ x9 * (7 * k + 5 * ρ + 2) := by positivity
      have h3 : x9 * K - (x9 + (7 * k + 2) * ρ * x9 + 4 * x9) = x9 * (7 * k + 5 * ρ + 2) := by
        simp only [hK]; ring
      linarith
    have hBound := hD ▸ QuitNum.grid_le k n hn1
    exact ⟨period, seq, _, hPN.trans hBound, hper, by positivity, by linarith, hcyc⟩

end FMS.Sec8.PublicQuitProof

end
