module

public import FMS.Sec2.Ergodic
public import FMS.Defs.Summary

/-!
# Return cycles in a BSCC

Let `C` be a BSCC of a finite Markov chain `M`, `s ∈ C`, and `T = firstPositiveHit {s}` the
first return time to `s` (the least `k ≥ 1` with `ω k = s`). For every start state `x ∈ C`:

* `ae_firstPositiveHit_ne_top`: `T < ⊤` almost surely, with the geometric tail
  `integral_avoids_le` (`ℙ_x(T > k m) ≤ qᵏ` for some `m ≥ 1`, `q < 1`);
* `integrable_hitTime`, `integrable_hitSum`: `T` and every sum `∑_{t<T} H(ω_t, ω_{t+1})`
  of an edge function `H` up to time `T` are integrable; in particular `cycleReward` and
  `cycleDuration` are integrable (`integrable_cycleReward`, `integrable_cycleDuration`) and
  `0 < expectedCycleDuration s` (`expectedCycleDuration_pos`);
* **first-step analysis** (`integral_hitSum`): the expectation of `∑_{t<T} H(ω_t, ω_{t+1})`
  is `u x` for any solution `u` of the linear system
  `u y = H̄ y + ∑ⱼ P(y,j) [j ≠ s] u j` (`y ∈ C`), where `H̄ = stepMean H`;
  such a solution exists (`exists_killed_solution`).

Mathlib has no strong Markov property for `Kernel.traj`, and these proofs do not need it: they
only use the one-step Markov property `integral_mul_step'` (`FMS/Sec2/RunMeasure.lean`). The probability of
avoiding `s` during `m` steps from `y` is `noHitProb s m y = (Qᵐ 1) y`, with
`Q u y = killedMul s u y = ∑ⱼ P(y,j) [j ≠ s] u j` the transition operator of the chain
killed on entering `s`.
-/

@[expose] public section

namespace FMS.MarkovChain

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-! ### The chain killed on entering `s` -/

/-- The transition operator of the chain killed on entering `s`:
`Q u y = ∑ⱼ P(y,j) [j ≠ s] u j`. -/
def killedMul (s : S) (u : S → ℝ) (y : S) : ℝ := ∑ j, M.P y j * (if j = s then 0 else u j)

/-- `noHitProb s m y = (Qᵐ 1) y`: the probability, starting from `y`, of not visiting `s` at
the times `1, …, m` (`integral_mul_avoids`). -/
def noHitProb (s : S) (m : ℕ) : S → ℝ := (M.killedMul s)^[m] fun _ => 1

@[simp] theorem noHitProb_zero (s y : S) : M.noHitProb s 0 y = 1 := rfl

theorem noHitProb_succ (s : S) (m : ℕ) :
    M.noHitProb s (m + 1) = M.killedMul s (M.noHitProb s m) :=
  Function.iterate_succ_apply' _ _ _

theorem killedMul_le_of_edge {s : S} {u v : S → ℝ} {y : S}
    (h : ∀ j, M.Edge y j → u j ≤ v j) : M.killedMul s u y ≤ M.killedMul s v y := by
  unfold killedMul
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (M.P_nonneg y j).lt_or_eq with hp | hp
  · split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (h j hp) hp.le
  · rw [← hp]; simp

theorem abs_killedMul_le {s : S} {u v : S → ℝ} {y : S}
    (h : ∀ j, M.Edge y j → |u j| ≤ v j) : |M.killedMul s u y| ≤ M.killedMul s v y := by
  unfold killedMul
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (M.P_nonneg y j)]
  rcases (M.P_nonneg y j).lt_or_eq with hp | hp
  · split_ifs
    · simp
    · exact mul_le_mul_of_nonneg_left (h j hp) hp.le
  · rw [← hp]; simp

theorem killedMul_add (s : S) (u v : S → ℝ) (y : S) :
    M.killedMul s (u + v) y = M.killedMul s u y + M.killedMul s v y := by
  simp only [killedMul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_add]

theorem killedMul_smul (s : S) (c : ℝ) (u : S → ℝ) (y : S) :
    M.killedMul s (c • u) y = c * M.killedMul s u y := by
  simp only [killedMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp; ring

theorem killedMul_const_le (s : S) {c : ℝ} (hc : 0 ≤ c) (y : S) :
    M.killedMul s (fun _ => c) y ≤ c := by
  unfold killedMul
  calc ∑ j, M.P y j * (if j = s then 0 else c) ≤ ∑ j, M.P y j * c :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> simp [hc]) (M.P_nonneg y j)
    _ = c := by rw [← Finset.sum_mul, M.P_row_sum, one_mul]

theorem noHitProb_nonneg (s : S) : ∀ m y, 0 ≤ M.noHitProb s m y
  | 0, _ => zero_le_one
  | m + 1, y => by
      rw [noHitProb_succ]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (M.P_nonneg y j) (by
        split_ifs
        · exact le_rfl
        · exact noHitProb_nonneg s m j)

theorem noHitProb_le_one (s : S) : ∀ m y, M.noHitProb s m y ≤ 1
  | 0, _ => le_rfl
  | m + 1, y => by
      rw [noHitProb_succ]
      exact (M.killedMul_le_of_edge (v := fun _ => 1)
        fun j _ => noHitProb_le_one s m j).trans (M.killedMul_const_le s zero_le_one y)

theorem noHitProb_succ_le (s : S) : ∀ m y, M.noHitProb s (m + 1) y ≤ M.noHitProb s m y
  | 0, y => M.noHitProb_le_one s 1 y
  | m + 1, _ => by
      conv_lhs => rw [noHitProb_succ]
      conv_rhs => rw [noHitProb_succ]
      exact M.killedMul_le_of_edge fun j _ => noHitProb_succ_le s m j

theorem noHitProb_antitone (s y : S) : Antitone fun m => M.noHitProb s m y :=
  antitone_nat_of_succ_le fun m => M.noHitProb_succ_le s m y

theorem noHitProb_succ_lt_one {s y z : S} {m : ℕ} (hyz : M.Edge y z)
    (hz : z = s ∨ M.noHitProb s m z < 1) : M.noHitProb s (m + 1) y < 1 := by
  rw [noHitProb_succ]
  unfold killedMul
  calc ∑ j, M.P y j * (if j = s then 0 else M.noHitProb s m j) < ∑ j, M.P y j * 1 := by
        refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (M.P_nonneg y j))
          ⟨z, Finset.mem_univ _, ?_⟩
        · split_ifs
          · exact zero_le_one
          · exact M.noHitProb_le_one s m j
        · refine mul_lt_mul_of_pos_left ?_ hyz
          rcases hz with rfl | hz
          · simp
          · split_ifs
            · exact zero_lt_one
            · exact hz
    _ = 1 := by simp [M.P_row_sum]

/-- Along a path of positive length to `s`, `s` is hit with positive probability. -/
theorem exists_noHitProb_lt_one {s y : S} (h : Relation.TransGen M.Edge y s) :
    ∃ m, M.noHitProb s m y < 1 := by
  induction h using Relation.TransGen.head_induction_on with
  | single hys => exact ⟨1, M.noHitProb_succ_lt_one hys (Or.inl rfl)⟩
  | head hyz _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, M.noHitProb_succ_lt_one hyz (Or.inr hm)⟩

/-- In a BSCC, every state reaches every state by a path of positive length. -/
theorem transGen_of_isBSCC {C : Set S} (hC : M.IsBSCC C) {y z : S} (hy : y ∈ C) (hz : z ∈ C) :
    Relation.TransGen M.Edge y z := by
  obtain ⟨j, hj⟩ : ∃ j, M.Edge y j := by
    by_contra h
    push Not at h
    have : ∑ j, M.P y j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (not_lt.1 (h j)) (M.P_nonneg y j)
    rw [M.P_row_sum] at this
    exact one_ne_zero this
  exact Relation.TransGen.head'_iff.2 ⟨j, hj, hC.2.2 j (hC.2.1 y hy j hj) z hz⟩

/-- **Uniform bound**: in a BSCC `C ∋ s` there are `m ≥ 1` and `q < 1` such that from every
state of `C` the probability of avoiding `s` during `m` steps is at most `q`. -/
theorem exists_noHitProb_le {C : Set S} (hC : M.IsBSCC C) {s : S} (hs : s ∈ C) :
    ∃ m q, 1 ≤ m ∧ 0 ≤ q ∧ q < 1 ∧ ∀ y ∈ C, M.noHitProb s m y ≤ q := by
  classical
  have h : ∀ y, ∃ m, y ∈ C → M.noHitProb s m y < 1 := fun y => by
    by_cases hy : y ∈ C
    · obtain ⟨m, hm⟩ := M.exists_noHitProb_lt_one (M.transGen_of_isBSCC hC hy hs)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose my hmy using h
  have : Nonempty S := ⟨s⟩
  set m := Finset.univ.sup my + 1
  have hlt : ∀ y ∈ C, M.noHitProb s m y < 1 := fun y hy =>
    lt_of_le_of_lt (M.noHitProb_antitone s y
      (by have := Finset.le_sup (f := my) (Finset.mem_univ y); omega)) (hmy y hy)
  let f : S → ℝ := fun y => if y ∈ C then M.noHitProb s m y else 0
  refine ⟨m, Finset.univ.sup' Finset.univ_nonempty f, by omega, ?_, ?_, fun y hy => ?_⟩
  · refine le_trans ?_ (Finset.le_sup' f (Finset.mem_univ s))
    simp only [f, hs, ↓reduceIte]
    exact M.noHitProb_nonneg s m s
  · rw [Finset.sup'_lt_iff]
    intro y _
    simp only [f]
    split_ifs with hy
    · exact hlt y hy
    · exact zero_lt_one
  · have := Finset.le_sup' f (Finset.mem_univ y)
    simp only [f, hy, ↓reduceIte] at this
    exact this

/-! ### The cycle linear system -/

/-- **Existence of a solution of the cycle linear system**: for every `F` there is `u` with
`u y = F y + ∑ⱼ P(y,j) [j ≠ s] u j` on the BSCC `C ∋ s`. (`I - Q` is injective on functions
on `C` by the maximum principle, hence surjective.) -/
theorem exists_killed_solution {C : Set S} (hC : M.IsBSCC C) {s : S} (hs : s ∈ C)
    (F : S → ℝ) : ∃ u : S → ℝ, ∀ y ∈ C, u y = F y + M.killedMul s u y := by
  classical
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u y => if y ∈ C then u y - M.killedMul s u y else u y
      map_add' := fun u v => by
        funext y
        simp only [Pi.add_apply, M.killedMul_add]
        split_ifs <;> ring
      map_smul' := fun c u => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, M.killedMul_smul]
        split_ifs <;> ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : ∀ y, (if y ∈ C then u y - M.killedMul s u y else u y) = 0 :=
      fun y => congrFun hu y
    have : Nonempty S := ⟨s⟩
    set B := Finset.univ.sup' Finset.univ_nonempty fun y => |u y|
    have hB : ∀ y, |u y| ≤ B := fun y => Finset.le_sup' (fun y => |u y|) (Finset.mem_univ y)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s)
    have hk : ∀ k, ∀ y ∈ C, |u y| ≤ B * M.noHitProb s k y := by
      intro k
      induction k with
      | zero => intro y _; simpa using hB y
      | succ k ih =>
        intro y hy
        have h1 : u y = M.killedMul s u y := by
          have := hu' y; rw [ite_eq_left hy] at this; linarith
        rw [h1]
        refine (M.abs_killedMul_le (v := fun j => B * M.noHitProb s k j)
          fun j hj => ih j (hC.2.1 y hy j hj)).trans (le_of_eq ?_)
        simp only [noHitProb_succ, killedMul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    obtain ⟨m, q, -, hq0, hq1, hq⟩ := M.exists_noHitProb_le hC hs
    have hall : ∀ y, |u y| ≤ B * q := by
      intro y
      by_cases hy : y ∈ C
      · exact (hk m y hy).trans (mul_le_mul_of_nonneg_left (hq y hy) hB0)
      · have := hu' y; rw [ite_eq_right hy] at this
        rw [this, abs_zero]; positivity
    have hBq : B ≤ B * q := by
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun y => |u y|
      calc B = |u y| := hy
        _ ≤ B * q := hall y
    have hB' : B ≤ 0 := by nlinarith
    funext y
    exact abs_nonpos_iff.1 ((hB y).trans hB')
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun y => if y ∈ C then F y else 0
  refine ⟨u, fun y hy => ?_⟩
  have := congrFun hu y
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hy] at this
  linarith

/-! ### Avoiding `s` along a run -/

/-- `avoids s a b ω` is `1` if the run `ω` does not visit `s` at the times `a+1, …, b`, and
`0` otherwise. -/
def avoids (s : S) (a b : ℕ) (ω : ℕ → S) : ℝ := if ∀ k ∈ Finset.Ioc a b, ω k ≠ s then 1 else 0

omit [Fintype S] in
theorem avoids_nonneg (s : S) (a b : ℕ) (ω : ℕ → S) : 0 ≤ avoids s a b ω := by
  unfold avoids; split_ifs <;> norm_num

omit [Fintype S] in
theorem avoids_le_one (s : S) (a b : ℕ) (ω : ℕ → S) : avoids s a b ω ≤ 1 := by
  unfold avoids; split_ifs <;> norm_num

omit [Fintype S] in
theorem avoids_self (s : S) (a : ℕ) (ω : ℕ → S) : avoids s a a ω = 1 := by
  rw [avoids, ite_eq_left]
  intro k hk
  rw [Finset.Ioc_self] at hk
  exact absurd hk (Finset.notMem_empty k)

omit [Fintype S] in
theorem avoids_mul {s : S} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (ω : ℕ → S) :
    avoids s a b ω * avoids s b c ω = avoids s a c ω := by
  have h : (∀ k ∈ Ioc a c, ω k ≠ s) ↔ (∀ k ∈ Ioc a b, ω k ≠ s) ∧ (∀ k ∈ Ioc b c, ω k ≠ s) := by
    simp only [Finset.mem_Ioc]
    constructor
    · intro h
      exact ⟨fun k hk => h k ⟨hk.1, hk.2.trans hbc⟩, fun k hk => h k ⟨hab.trans_lt hk.1, hk.2⟩⟩
    · rintro ⟨h1, h2⟩ k hk
      rcases le_or_gt k b with hkb | hkb
      · exact h1 k ⟨hk.1, hkb⟩
      · exact h2 k ⟨hkb, hk.2⟩
  unfold avoids
  by_cases h1 : ∀ k ∈ Ioc a b, ω k ≠ s <;> by_cases h2 : ∀ k ∈ Ioc b c, ω k ≠ s
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h.2 ⟨h1, h2⟩), one_mul]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h3 => h2 (h.1 h3).2, mul_zero]
  · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 (h.1 h3).1, zero_mul]
  · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 (h.1 h3).1, zero_mul]

omit [Fintype S] in
theorem avoids_succ (s : S) (n : ℕ) (ω : ℕ → S) :
    avoids s n (n + 1) ω = if ω (n + 1) = s then 0 else 1 := by
  simp only [avoids, Nat.Ioc_succ_singleton, Finset.mem_singleton, forall_eq]
  split_ifs <;> simp_all

omit [Fintype S] in
theorem avoids_antitone (s : S) (a : ℕ) (ω : ℕ → S) : Antitone fun b => avoids s a b ω := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_cases h : a ≤ n
  · rw [← avoids_mul h n.le_succ]
    exact mul_le_of_le_one_right (avoids_nonneg _ _ _ _) (avoids_le_one _ _ _ _)
  · have h1 : Ioc a n = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : Ioc a (n + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [avoids, h1, h2]

omit [Fintype S] in
/-- `avoids s a b` only depends on the first `b + 1` states. -/
theorem avoids_congr {s : S} {a b : ℕ} {ω ω' : ℕ → S} (h : ∀ k ≤ b, ω k = ω' k) :
    avoids s a b ω = avoids s a b ω' := by
  have : (∀ k ∈ Ioc a b, ω k ≠ s) ↔ (∀ k ∈ Ioc a b, ω' k ≠ s) :=
    forall₂_congr fun k hk => by rw [h k (Finset.mem_Ioc.1 hk).2]
  unfold avoids
  by_cases h1 : ∀ k ∈ Ioc a b, ω k ≠ s
  · rw [ite_eq_left h1, ite_eq_left (this.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt this.2 h1)]

omit [Fintype S] [DecidableEq S] in
theorem lt_firstPositiveHit_iff {s : S} {n : ℕ} {ω : ℕ → S} :
    (n : WithTop ℕ) < firstPositiveHit {s} ω ↔ ∀ k ∈ Ioc 0 n, ω k ≠ s := by
  rw [← not_le, firstPositiveHit, Nat.cast_withTop, hittingAfter_le_iff]
  constructor
  · intro h k hk hks
    exact h ⟨k, ⟨by have := (Finset.mem_Ioc.1 hk).1; omega, (Finset.mem_Ioc.1 hk).2⟩, hks⟩
  · rintro h ⟨k, ⟨hk1, hkn⟩, hks⟩
    exact h k (Finset.mem_Ioc.2 ⟨by omega, hkn⟩) hks

omit [Fintype S] in
theorem avoids_zero_eq (s : S) (n : ℕ) (ω : ℕ → S) :
    avoids s 0 n ω = if (n : WithTop ℕ) < firstPositiveHit {s} ω then 1 else 0 := by
  unfold avoids
  by_cases h : ∀ k ∈ Ioc 0 n, ω k ≠ s
  · rw [ite_eq_left h, ite_eq_left (lt_firstPositiveHit_iff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt lt_firstPositiveHit_iff.1 h)]

omit [Fintype S] [DecidableEq S] in
theorem one_le_firstPositiveHit (s : S) (ω : ℕ → S) : (1 : WithTop ℕ) ≤ firstPositiveHit {s} ω :=
  le_hittingAfter ω

/-! ### Sums up to the first return -/

/-- The first positive hitting time of `s` as a natural number (`0` if `s` is never hit at a
positive time). -/
noncomputable def hitTime (s : S) (ω : ℕ → S) : ℕ := (firstPositiveHit {s} ω).untopD 0

/-- `∑_{t<T} H(ω_t, ω_{t+1})` with `T = firstPositiveHit {s} ω` (`0` if `T = ⊤`). -/
noncomputable def hitSum (s : S) (H : S → S → ℝ) (ω : ℕ → S) : ℝ :=
  ∑ t ∈ range (hitTime s ω), H (ω t) (ω (t + 1))

theorem cycleReward_eq_hitSum (M : MarkovChain S) (s : S) :
    M.cycleReward s = hitSum s M.r := rfl

theorem cycleDuration_eq_hitSum (M : MarkovChain S) (s : S) :
    M.cycleDuration s = hitSum s M.d := rfl

omit [Fintype S] [DecidableEq S] in
theorem hitSum_one (s : S) (ω : ℕ → S) : hitSum s (fun _ _ => 1) ω = hitTime s ω := by
  simp [hitSum]

omit [Fintype S] [DecidableEq S] in
theorem coe_hitTime {s : S} {ω : ℕ → S} (hT : firstPositiveHit {s} ω ≠ ⊤) :
    (hitTime s ω : WithTop ℕ) = firstPositiveHit {s} ω := by
  obtain ⟨T, hT'⟩ := WithTop.ne_top_iff_exists.1 hT
  rw [hitTime, ← hT', WithTop.untopD_coe, Nat.cast_withTop]

omit [Fintype S] [DecidableEq S] in
theorem one_le_hitTime {s : S} {ω : ℕ → S} (hT : firstPositiveHit {s} ω ≠ ⊤) :
    1 ≤ hitTime s ω := by
  have := one_le_firstPositiveHit s ω
  rw [← coe_hitTime hT] at this
  exact_mod_cast this

omit [Fintype S] in
/-- On a run that returns, `avoids s 0 t ω = [t < T]`. -/
theorem avoids_zero_eq_of_ne_top {s : S} {ω : ℕ → S} (hT : firstPositiveHit {s} ω ≠ ⊤)
    (t : ℕ) : avoids s 0 t ω = if t < hitTime s ω then 1 else 0 := by
  rw [avoids_zero_eq, ← coe_hitTime hT]
  simp only [Nat.cast_withTop, WithTop.coe_lt_coe]

omit [Fintype S] in
/-- The truncated sums `∑_{t<n} [t < T] H(ω_t, ω_{t+1})`. -/
theorem sum_avoids_mul_eq {s : S} {ω : ℕ → S} (hT : firstPositiveHit {s} ω ≠ ⊤)
    (H : S → S → ℝ) (n : ℕ) :
    ∑ t ∈ range n, avoids s 0 t ω * H (ω t) (ω (t + 1)) =
      ∑ t ∈ range (min n (hitTime s ω)), H (ω t) (ω (t + 1)) := by
  simp_rw [avoids_zero_eq_of_ne_top hT, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

section Measure

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [DecidableEq S] in
theorem measurable_hitTime (s : S) : Measurable (hitTime s) :=
  (measurable_of_countable (fun n : WithTop ℕ => n.untopD 0)).comp
    (measurable_firstPositiveHit {s})

omit [DecidableEq S] in
theorem measurable_hitSum (s : S) (H : S → S → ℝ) : Measurable (hitSum s H) :=
  (measurable_from_prod_countable_left
    (f := fun p : (ℕ → S) × ℕ => ∑ t ∈ range p.2, H (p.1 t) (p.1 (t + 1)))
    fun n => show Measurable fun ω : ℕ → S => ∑ t ∈ range n, H (ω t) (ω (t + 1)) from
      Finset.measurable_sum _ fun t _ => measurable_edgeFun H t).comp
    (measurable_id.prodMk (measurable_hitTime s))

/-- Runs start at their initial state. -/
theorem ae_zero (x : S) : ∀ᵐ ω ∂(M.runMeasure x), ω 0 = x := by
  have h1 : M.runMeasure x =
      Kernel.traj M.histKernel 0 ((MeasurableEquiv.piUnique (fun _ : Iic 0 => S)).symm x) := by
    rw [runMeasure, Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.measurable _)]
    exact Measure.dirac_bind (Kernel.measurable _) _
  have h2 := Kernel.traj_map_frestrictLe_of_le (X := fun _ => S) (κ := M.histKernel) (le_refl 0)
  have h3 : (M.runMeasure x).map (Preorder.frestrictLe 0) =
      Measure.dirac ((MeasurableEquiv.piUnique (fun _ : Iic 0 => S)).symm x) := by
    rw [h1, ← Kernel.map_apply _ (by fun_prop), h2]
    simp [Kernel.deterministic_apply]
    rfl
  have h4 : ∀ᵐ y ∂((M.runMeasure x).map (Preorder.frestrictLe 0)), y ⟨0, by simp⟩ = x := by
    rw [h3]; simp
  exact ae_of_ae_map (by fun_prop) h4

/-- Runs from a state of a closed set `C` stay in `C`. -/
theorem ae_mem_of_closed {C : Set S} (hC : ∀ i ∈ C, ∀ j, M.Edge i j → j ∈ C) {x : S}
    (hx : x ∈ C) : ∀ᵐ ω ∂(M.runMeasure x), ∀ n, ω n ∈ C := by
  filter_upwards [M.ae_zero x, M.ae_edge x] with ω h0 he n
  induction n with
  | zero => rw [h0]; exact hx
  | succ n ih => exact hC _ ih _ (he n)

/-- **Multi-step Markov property for avoiding `s`**: for a function `G` of the first `n + 1`
states, `𝔼[G · 1{ω_{n+1}, …, ω_{n+m} ≠ s}] = 𝔼[G · noHitProb s m (ω_n)]`. -/
theorem integral_mul_avoids (x s : S) : ∀ (m n : ℕ) {G : (ℕ → S) → ℝ},
    (∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → G ω = G ω') →
    ∫ ω, G ω * avoids s n (n + m) ω ∂(M.runMeasure x) =
      ∫ ω, G ω * M.noHitProb s m (ω n) ∂(M.runMeasure x)
  | 0, n, G, _ => by simp [avoids_self, noHitProb]
  | m + 1, n, G, hG => by
    have hsplit : ∀ ω, avoids s n (n + (m + 1)) ω =
        avoids s n (n + 1) ω * avoids s (n + 1) (n + 1 + m) ω := by
      intro ω
      rw [avoids_mul (by omega) (by omega)]
      congr 1
      omega
    simp_rw [hsplit, ← mul_assoc]
    rw [integral_mul_avoids x s m (n + 1) (G := fun ω => G ω * avoids s n (n + 1) ω)
      fun ω ω' h => by
        rw [hG ω ω' fun k hk => h k (by omega), avoids_congr h]]
    let H : S → S → ℝ := fun _ j => if j = s then 0 else M.noHitProb s m j
    have : ∀ ω : ℕ → S, G ω * avoids s n (n + 1) ω * M.noHitProb s m (ω (n + 1)) =
        G ω * H (ω n) (ω (n + 1)) := by
      intro ω
      simp only [H, avoids_succ]
      split_ifs <;> simp
    rw [integral_congr_ae (Eventually.of_forall this), M.integral_mul_step' x n hG H]
    simp only [noHitProb_succ, killedMul, H]

/-- **Geometric tail of the return time.** If `noHitProb s m ≤ q` on the BSCC `C ∋ x`,
then `ℙ_x(T > k m) ≤ qᵏ`. -/
theorem integral_avoids_le {C : Set S} (hC : M.IsBSCC C) {s x : S} (hx : x ∈ C) {m : ℕ}
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ y ∈ C, M.noHitProb s m y ≤ q) (k : ℕ) :
    ∫ ω, avoids s 0 (k * m) ω ∂(M.runMeasure x) ≤ q ^ k := by
  induction k with
  | zero => simp [avoids_self]
  | succ k ih =>
    have hsplit : ∀ ω, avoids s 0 ((k + 1) * m) ω =
        avoids s 0 (k * m) ω * avoids s (k * m) (k * m + m) ω := by
      intro ω
      rw [avoids_mul (Nat.zero_le _) (by omega)]
      congr 1
      ring
    simp_rw [hsplit]
    rw [M.integral_mul_avoids x s m (k * m) fun ω ω' h => avoids_congr h]
    have hint : Integrable (fun ω => avoids s 0 (k * m) ω) (M.runMeasure x) :=
      integrable_of_dep (n := k * m) (fun ω ω' h => avoids_congr h) _ x
    calc ∫ ω, avoids s 0 (k * m) ω * M.noHitProb s m (ω (k * m)) ∂(M.runMeasure x)
        ≤ ∫ ω, avoids s 0 (k * m) ω * q ∂(M.runMeasure x) := by
          refine integral_mono_ae
            (integrable_of_dep (n := k * m) (fun ω ω' h => by rw [avoids_congr h, h _ le_rfl])
              _ x) (hint.mul_const q) ?_
          filter_upwards [M.ae_mem_of_closed hC.2.1 hx] with ω hω
          exact mul_le_mul_of_nonneg_left (hq _ (hω _)) (avoids_nonneg _ _ _ _)
      _ = q * ∫ ω, avoids s 0 (k * m) ω ∂(M.runMeasure x) := by
          rw [integral_mul_const, mul_comm]
      _ ≤ q * q ^ k := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) := by ring

/-- `ℙ_x(T > n) → 0` for `x` in the BSCC of `s`. -/
theorem tendsto_integral_avoids {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) :
    Tendsto (fun n => ∫ ω, avoids s 0 n ω ∂(M.runMeasure x)) atTop (𝓝 0) := by
  obtain ⟨m, q, hm, hq0, hq1, hq⟩ := M.exists_noHitProb_le hC hs
  refine squeeze_zero (fun n => integral_nonneg fun ω => avoids_nonneg _ _ _ _) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (Nat.tendsto_div_const_atTop (by omega : m ≠ 0)))
  calc ∫ ω, avoids s 0 n ω ∂(M.runMeasure x)
      ≤ ∫ ω, avoids s 0 (n / m * m) ω ∂(M.runMeasure x) :=
        integral_mono (integrable_of_dep (n := n) (fun ω ω' h => avoids_congr h) _ x)
          (integrable_of_dep (n := n / m * m) (fun ω ω' h => avoids_congr h) _ x)
          fun ω => avoids_antitone s 0 ω (Nat.div_mul_le_self n m)
    _ ≤ q ^ (n / m) := M.integral_avoids_le hC hx hq0 hq (n / m)

/-- **Almost sure return**: from every state of the BSCC of `s`, `s` is hit at a positive
time almost surely. -/
theorem ae_firstPositiveHit_ne_top {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) : ∀ᵐ ω ∂(M.runMeasure x), firstPositiveHit {s} ω ≠ ⊤ := by
  have hmeas : MeasurableSet {ω : ℕ → S | firstPositiveHit {s} ω = ⊤} :=
    measurable_firstPositiveHit {s} (measurableSet_singleton ⊤)
  have hle : ∀ n, (M.runMeasure x).real {ω | firstPositiveHit {s} ω = ⊤} ≤
      ∫ ω, avoids s 0 n ω ∂(M.runMeasure x) := by
    intro n
    rw [← integral_indicator_one hmeas]
    refine integral_mono ((integrable_const 1).indicator hmeas)
      (integrable_of_dep (n := n) (fun ω ω' h => avoids_congr h) _ x) fun ω => ?_
    by_cases h : firstPositiveHit {s} ω = ⊤
    · simp [Set.indicator, h, avoids_zero_eq]
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
      exact avoids_nonneg _ _ _ _
  have h0 : (M.runMeasure x).real {ω | firstPositiveHit {s} ω = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto' (M.tendsto_integral_avoids hC hs hx) hle) measureReal_nonneg
  rw [measureReal_eq_zero_iff] at h0
  rw [ae_iff]
  simpa using h0

/-- The finite-horizon first-step identity:
`𝔼_x[∑_{t<n} [t < T] H(ω_t, ω_{t+1})] = u x - 𝔼_x[[n < T] u(ω_n)]`. -/
theorem integral_sum_avoids {C : Set S} (hC : M.IsBSCC C) {s x : S} (hx : x ∈ C)
    (H : S → S → ℝ) {u : S → ℝ} (hu : ∀ y ∈ C, u y = M.stepMean H y + M.killedMul s u y)
    (n : ℕ) :
    ∫ ω, ∑ t ∈ range n, avoids s 0 t ω * H (ω t) (ω (t + 1)) ∂(M.runMeasure x) =
      u x - ∫ ω, avoids s 0 n ω * u (ω n) ∂(M.runMeasure x) := by
  set b : ℕ → ℝ := fun t => ∫ ω, avoids s 0 t ω * u (ω t) ∂(M.runMeasure x)
  have hb0 : b 0 = u x := by
    simp only [b, avoids_self, one_mul]
    rw [integral_congr_ae (g := fun _ => u x) (by
      filter_upwards [M.ae_zero x] with ω h; rw [h])]
    simp
  have hstep : ∀ t, ∫ ω, avoids s 0 t ω * H (ω t) (ω (t + 1)) ∂(M.runMeasure x) =
      b t - b (t + 1) := by
    intro t
    have hdep : ∀ ω ω' : ℕ → S, (∀ k ≤ t, ω k = ω' k) → avoids s 0 t ω = avoids s 0 t ω' :=
      fun ω ω' h => avoids_congr h
    let G : S → S → ℝ := fun _ j => if j = s then 0 else u j
    rw [M.integral_mul_step' x t hdep H]
    have h1 : ∀ᵐ ω ∂(M.runMeasure x), avoids s 0 t ω * ∑ j, M.P (ω t) j * H (ω t) j =
        avoids s 0 t ω * u (ω t) - avoids s 0 t ω * ∑ j, M.P (ω t) j * G (ω t) j := by
      filter_upwards [M.ae_mem_of_closed hC.2.1 hx] with ω hω
      rw [← mul_sub]
      congr 1
      have := hu _ (hω t)
      simp only [stepMean, killedMul] at this
      simp only [G]
      linarith
    rw [integral_congr_ae h1, integral_sub
      (integrable_of_dep (n := t) (fun ω ω' h => by rw [avoids_congr h, h t le_rfl]) _ x)
      (integrable_of_dep (n := t) (fun ω ω' h => by rw [avoids_congr h, h t le_rfl]) _ x),
      ← M.integral_mul_step' x t hdep G]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [G]
    rw [← avoids_mul (Nat.zero_le t) t.le_succ, avoids_succ]
    split_ifs with h
    · simp
    · ring
  rw [integral_finsetSum _ fun t _ =>
    integrable_of_dep (n := t + 1) (fun ω ω' h => by
      rw [avoids_congr fun k hk => h k (by omega), h t (by omega), h (t + 1) le_rfl]) _ x]
  simp_rw [hstep]
  rw [Finset.sum_range_sub', hb0]

/-- The truncated sums converge in expectation to the solution of the linear system. -/
theorem tendsto_integral_sum_avoids {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) (H : S → S → ℝ) {u : S → ℝ}
    (hu : ∀ y ∈ C, u y = M.stepMean H y + M.killedMul s u y) :
    Tendsto (fun n => ∫ ω, ∑ t ∈ range n, avoids s 0 t ω * H (ω t) (ω (t + 1))
      ∂(M.runMeasure x)) atTop (𝓝 (u x)) := by
  simp_rw [M.integral_sum_avoids hC hx H hu]
  obtain ⟨B, hB0, hB⟩ := exists_abs_le fun (_ : S) j => u j
  have h0 : Tendsto (fun n => ∫ ω, avoids s 0 n ω * u (ω n) ∂(M.runMeasure x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => B * ∫ ω, avoids s 0 n ω ∂(M.runMeasure x))
      (fun n => ?_) (by simpa using (M.tendsto_integral_avoids hC hs hx).const_mul B)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((integrable_of_dep (n := n) (fun ω ω' h => avoids_congr h) _ x).const_mul B)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (avoids_nonneg _ _ _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB (ω 0) (ω n)) (avoids_nonneg _ _ _ _)
  simpa using h0.const_sub (u x)

/-- **The return time is integrable** from every state of the BSCC of `s`. -/
theorem integrable_hitTime {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C) (hx : x ∈ C) :
    Integrable (fun ω => (hitTime s ω : ℝ)) (M.runMeasure x) := by
  obtain ⟨u, hu⟩ := M.exists_killed_solution hC hs (M.stepMean fun _ _ => 1)
  set g : ℕ → (ℕ → S) → ℝ := fun n ω => ∑ t ∈ range n, avoids s 0 t ω * 1
  have hgint : ∀ n, Integrable (g n) (M.runMeasure x) := fun n =>
    integrable_of_dep (n := n) (fun ω ω' h => Finset.sum_congr rfl fun t ht => by
      rw [avoids_congr fun k hk => h k (by simp at ht; omega)]) _ x
  have hgnn : ∀ n ω, 0 ≤ g n ω := fun n ω =>
    Finset.sum_nonneg fun t _ => by simpa using avoids_nonneg s 0 t ω
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := M.runMeasure x)
    (f := fun n ω => ENNReal.ofReal (g n ω))
    (F := fun ω => ENNReal.ofReal (hitTime s ω : ℝ))
    (fun n => (hgint n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun ω => fun n n' hnn' => ENNReal.ofReal_le_ofReal (by
      simp only [g]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnn')
        fun t _ _ => by simpa using avoids_nonneg s 0 t ω))
    (by
      filter_upwards [M.ae_firstPositiveHit_ne_top hC hs hx] with ω hT
      refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_atTop_of_eventually_const
        (i₀ := hitTime s ω) fun n hn => ?_)
      have := sum_avoids_mul_eq hT (fun _ _ => (1 : ℝ)) n
      simp only [g]
      rw [this, min_eq_right hn]
      simp)
  have hlim2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂(M.runMeasure x)) atTop
      (𝓝 (ENNReal.ofReal (u x))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp
      (M.tendsto_integral_sum_avoids hC hs hx _ hu)).congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hgint n) (Eventually.of_forall (hgnn n))
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_hitTime s)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity),
    tendsto_nhds_unique hlim hlim2]
  exact ENNReal.ofReal_lt_top

/-- Sums of an edge function up to the return time are integrable. -/
theorem integrable_hitSum {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C) (hx : x ∈ C)
    (H : S → S → ℝ) : Integrable (hitSum s H) (M.runMeasure x) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le H
  refine Integrable.mono' ((M.integrable_hitTime hC hs hx).const_mul B)
    (measurable_hitSum s H).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, hitSum]
  calc _ ≤ ∑ t ∈ range (hitTime s ω), |H (ω t) (ω (t + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range (hitTime s ω), B :=
        Finset.sum_le_sum fun t _ => hB _ _
    _ = B * (hitTime s ω : ℝ) := by simp [mul_comm]

/-- **First-step analysis for return cycles.** If `u` solves the cycle linear system for the
edge function `H` on the BSCC `C ∋ s`, then `𝔼_x[∑_{t<T} H(ω_t, ω_{t+1})] = u x` for `x ∈ C`. -/
theorem integral_hitSum {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C) (hx : x ∈ C)
    (H : S → S → ℝ) {u : S → ℝ} (hu : ∀ y ∈ C, u y = M.stepMean H y + M.killedMul s u y) :
    ∫ ω, hitSum s H ω ∂(M.runMeasure x) = u x := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le H
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n ω => ∑ t ∈ range n, avoids s 0 t ω * H (ω t) (ω (t + 1)))
    (f := hitSum s H) (μ := M.runMeasure x)
    (fun ω => B * (hitTime s ω : ℝ))
    (fun n => (integrable_of_dep (n := n) (fun ω ω' h => Finset.sum_congr rfl fun t ht => by
      simp only [Finset.mem_range] at ht
      rw [avoids_congr fun k hk => h k (by omega), h t (by omega), h (t + 1) (by omega)])
      _ x).aestronglyMeasurable)
    ((M.integrable_hitTime hC hs hx).const_mul B)
    (fun n => by
      filter_upwards [M.ae_firstPositiveHit_ne_top hC hs hx] with ω hT
      rw [sum_avoids_mul_eq hT, Real.norm_eq_abs]
      calc _ ≤ ∑ t ∈ range (min n (hitTime s ω)),
            |H (ω t) (ω (t + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ range (min n (hitTime s ω)), B :=
            Finset.sum_le_sum fun t _ => hB _ _
        _ = B * (min n (hitTime s ω) : ℕ) := by simp [mul_comm]
        _ ≤ B * (hitTime s ω : ℝ) := by
            gcongr
            exact_mod_cast min_le_right _ _)
    (by
      filter_upwards [M.ae_firstPositiveHit_ne_top hC hs hx] with ω hT
      refine tendsto_atTop_of_eventually_const
        (i₀ := hitTime s ω) fun n hn => ?_
      rw [sum_avoids_mul_eq hT, min_eq_right hn]
      rfl)
  exact tendsto_nhds_unique h (M.tendsto_integral_sum_avoids hC hs hx H hu)

/-! ### Cycle reward and duration -/

theorem integrable_cycleReward_of_mem {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) : Integrable (M.cycleReward s) (M.runMeasure x) :=
  M.integrable_hitSum hC hs hx M.r

theorem integrable_cycleDuration_of_mem {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) : Integrable (M.cycleDuration s) (M.runMeasure x) :=
  M.integrable_hitSum hC hs hx M.d

/-- Almost surely, the cycle duration is at least the least edge duration. -/
theorem ae_le_cycleDuration {C : Set S} (hC : M.IsBSCC C) {s x : S} (hs : s ∈ C)
    (hx : x ∈ C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i j, 0 < M.P i j → δ ≤ M.d i j) :
    ∀ᵐ ω ∂(M.runMeasure x), δ ≤ M.cycleDuration s ω := by
  filter_upwards [M.ae_firstPositiveHit_ne_top hC hs hx, M.ae_edge x] with ω hT he
  have h1 := one_le_hitTime hT
  have := M.le_cumDuration he hδ (hitTime s ω)
  rw [cycleDuration_eq_hitSum]
  calc δ = 1 * δ := (one_mul δ).symm
    _ ≤ hitTime s ω * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hδ0
    _ ≤ _ := this

theorem IsRecurrent.ae_firstPositiveHit_ne_top {s : S} (hs : M.IsRecurrent s) :
    ∀ᵐ ω ∂(M.runMeasure s), firstPositiveHit {s} ω ≠ ⊤ := by
  obtain ⟨C, hC, hsC⟩ := hs
  exact M.ae_firstPositiveHit_ne_top hC hsC hsC

theorem IsRecurrent.integrable_hitTime {s : S} (hs : M.IsRecurrent s) :
    Integrable (fun ω => (hitTime s ω : ℝ)) (M.runMeasure s) := by
  obtain ⟨C, hC, hsC⟩ := hs
  exact M.integrable_hitTime hC hsC hsC

theorem IsRecurrent.integrable_cycleReward {s : S} (hs : M.IsRecurrent s) :
    Integrable (M.cycleReward s) (M.runMeasure s) := by
  obtain ⟨C, hC, hsC⟩ := hs
  exact M.integrable_cycleReward_of_mem hC hsC hsC

theorem IsRecurrent.integrable_cycleDuration {s : S} (hs : M.IsRecurrent s) :
    Integrable (M.cycleDuration s) (M.runMeasure s) := by
  obtain ⟨C, hC, hsC⟩ := hs
  exact M.integrable_cycleDuration_of_mem hC hsC hsC

/-- **The expected cycle duration is positive** at a recurrent state, so `cycleRatio` is a
genuine ratio. -/
theorem IsRecurrent.expectedCycleDuration_pos {s : S} (hs : M.IsRecurrent s) :
    0 < M.expectedCycleDuration s := by
  obtain ⟨C, hC, hsC⟩ := hs
  obtain ⟨δ, hδ, hd⟩ := M.exists_d_lower
  have := integral_mono_ae (integrable_const δ) (M.integrable_cycleDuration_of_mem hC hsC hsC)
    (M.ae_le_cycleDuration hC hsC hsC hδ.le hd)
  rw [integral_const, probReal_univ, one_smul] at this
  exact hδ.trans_le this

end Measure

end FMS.MarkovChain

end
