module

public import FMS.Sec2.Cycles

/-!
# Reach probabilities and BSCC correspondences

## Reach probabilities as a linear-system quantity

For a set `C` of states, `escMul C u y = ∑ⱼ P(y,j) 1_{j∉C} u j` is the transition operator of
the chain killed on entering `C`, `avoidProb C n = (escMul C)ⁿ 1` and
`escapeProb C = infₙ avoidProb C n`. Then

* `reachProb_eq`: `reachProb s C = 1 - 1_{s∉C} · escapeProb C s`
  (by the multi-step Markov property `integral_indicator_avoid_mul`);
* `escapeProb C` is the **greatest** function `v ≤ 1` with `v ≤ escMul C v`
  (`escapeProb_le_escMul`, `le_escapeProb`).

So two chains have the same reach probabilities as soon as each one's `escapeProb` yields a
sub-solution `v ≤ 1, v ≤ escMul C v` of the other's system on shared states.

## BSCCs under a state embedding

`bsccEquiv`: if `ι : T ↪ S` preserves and reflects reachability between shared states and
every state of `M` reaches a shared state, then `C ↦ ι⁻¹ C` is a bijection between the BSCCs of
`M` and of `M'`, with `C ∩ range ι = ι '' (ι⁻¹ C)` nonempty.
-/

@[expose] public section

namespace FMS.MarkovChain

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-! ### The chain killed on entering a set -/

/-- The transition operator of the chain killed on entering `C`:
`escMul C u y = ∑ⱼ P(y,j) 1_{j∉C} u j`. -/
noncomputable def escMul (C : Set S) (u : S → ℝ) (y : S) : ℝ := ∑ j, M.P y j * Cᶜ.indicator u j

/-- `avoidProb C n = (escMul C)ⁿ 1`: from `y`, the probability of not visiting `C` at the times
`1, …, n`. -/
noncomputable def avoidProb (C : Set S) (n : ℕ) : S → ℝ := (M.escMul C)^[n] fun _ => 1

/-- The probability of never visiting `C` at a positive time. -/
noncomputable def escapeProb (C : Set S) (y : S) : ℝ := ⨅ n, M.avoidProb C n y

theorem escMul_mono (C : Set S) {u v : S → ℝ} (h : ∀ y, u y ≤ v y) (y : S) :
    M.escMul C u y ≤ M.escMul C v y :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Set.indicator_le_indicator (h j)) (M.P_nonneg y j)

theorem escMul_nonneg (C : Set S) {u : S → ℝ} (h : ∀ y, 0 ≤ u y) (y : S) :
    0 ≤ M.escMul C u y :=
  Finset.sum_nonneg fun j _ => mul_nonneg (M.P_nonneg y j)
    (Set.indicator_nonneg (fun k _ => h k) j)

theorem escMul_le_one (C : Set S) {u : S → ℝ} (h : ∀ y, u y ≤ 1) (y : S) :
    M.escMul C u y ≤ 1 := by
  calc M.escMul C u y ≤ M.escMul C (fun _ => 1) y := M.escMul_mono C h y
    _ ≤ ∑ j, M.P y j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Set.indicator_le_self' (fun _ _ => zero_le_one) j) (M.P_nonneg y j)
    _ = 1 := by simp [M.P_row_sum]

theorem avoidProb_succ (C : Set S) (n : ℕ) :
    M.avoidProb C (n + 1) = M.escMul C (M.avoidProb C n) :=
  Function.iterate_succ_apply' _ _ _

theorem avoidProb_nonneg (C : Set S) : ∀ n y, 0 ≤ M.avoidProb C n y
  | 0, _ => zero_le_one
  | n + 1, y => by
    rw [avoidProb_succ]; exact M.escMul_nonneg C (avoidProb_nonneg C n) y

theorem avoidProb_le_one (C : Set S) : ∀ n y, M.avoidProb C n y ≤ 1
  | 0, _ => le_rfl
  | n + 1, y => by
    rw [avoidProb_succ]; exact M.escMul_le_one C (avoidProb_le_one C n) y

theorem avoidProb_succ_le (C : Set S) : ∀ n y, M.avoidProb C (n + 1) y ≤ M.avoidProb C n y
  | 0, y => by rw [avoidProb_succ]; exact M.escMul_le_one C (fun _ => le_rfl) y
  | n + 1, y => by
    have h := M.escMul_mono C (avoidProb_succ_le C n) y
    rwa [← avoidProb_succ, ← avoidProb_succ] at h

theorem avoidProb_antitone (C : Set S) (y : S) : Antitone fun n => M.avoidProb C n y :=
  antitone_nat_of_succ_le fun n => M.avoidProb_succ_le C n y

theorem tendsto_avoidProb (C : Set S) (y : S) :
    Tendsto (fun n => M.avoidProb C n y) atTop (𝓝 (M.escapeProb C y)) :=
  tendsto_atTop_ciInf (M.avoidProb_antitone C y) ⟨0, by
    rintro _ ⟨n, rfl⟩; exact M.avoidProb_nonneg C n y⟩

theorem escapeProb_nonneg (C : Set S) (y : S) : 0 ≤ M.escapeProb C y :=
  le_ciInf fun n => M.avoidProb_nonneg C n y

theorem escapeProb_le_one (C : Set S) (y : S) : M.escapeProb C y ≤ 1 :=
  (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact M.avoidProb_nonneg C n y⟩ 0).trans le_rfl

/-- `escapeProb C` is a fixed point of `escMul C`. -/
theorem escMul_escapeProb (C : Set S) (y : S) :
    M.escMul C (M.escapeProb C) y = M.escapeProb C y := by
  have h1 : Tendsto (fun n => M.escMul C (M.avoidProb C n) y) atTop
      (𝓝 (M.escMul C (M.escapeProb C) y)) := by
    refine tendsto_finsetSum _ fun j _ => (tendsto_const_nhds (x := M.P y j)).mul ?_
    by_cases hj : j ∈ Cᶜ
    · simpa [Set.indicator_of_mem hj] using M.tendsto_avoidProb C j
    · simp [Set.indicator_of_notMem hj]
  have h2 := (M.tendsto_avoidProb C y).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp [avoidProb_succ]

theorem escapeProb_le_escMul (C : Set S) (y : S) :
    M.escapeProb C y ≤ M.escMul C (M.escapeProb C) y :=
  (M.escMul_escapeProb C y).ge

/-- **Maximality**: every `v ≤ 1` with `v ≤ escMul C v` lies below `escapeProb C`. -/
theorem le_escapeProb (C : Set S) {v : S → ℝ} (hv1 : ∀ y, v y ≤ 1)
    (hv : ∀ y, v y ≤ M.escMul C v y) (y : S) : v y ≤ M.escapeProb C y := by
  have h : ∀ n y, v y ≤ M.avoidProb C n y := by
    intro n
    induction n with
    | zero => exact hv1
    | succ n ih =>
      intro y
      rw [avoidProb_succ]
      exact (hv y).trans (M.escMul_mono C ih y)
  exact le_ciInf fun n => h n y

/-! ### BSCCs under a state embedding -/

/-- A BSCC is closed under reachability. -/
theorem mem_of_isBSCC_reachable {C : Set S} (hC : M.IsBSCC C) {x y : S} (hx : x ∈ C)
    (h : M.Reachable x y) : y ∈ C := by
  induction h with
  | refl => exact hx
  | tail _ hyz ih => exact hC.2.1 _ ih _ hyz

section Embedding

variable {T : Type*} [Fintype T] [DecidableEq T] {M} {M' : MarkovChain T} {ι : T ↪ S}

/-- Under (h1) and (h2), the shared states of a BSCC of `M` form a BSCC of `M'`. -/
theorem isBSCC_preimage (h1 : ∀ a b, M'.Reachable a b ↔ M.Reachable (ι a) (ι b))
    (h2 : ∀ s, ∃ t, M.Reachable s (ι t)) {C : Set S} (hC : M.IsBSCC C) :
    M'.IsBSCC (ι ⁻¹' C) := by
  refine ⟨?_, fun a ha b hab => ?_, fun a ha b hb => (h1 a b).2 (hC.2.2 _ ha _ hb)⟩
  · obtain ⟨c, hc⟩ := hC.1
    obtain ⟨t, ht⟩ := h2 c
    exact ⟨t, M.mem_of_isBSCC_reachable hC hc ht⟩
  · exact M.mem_of_isBSCC_reachable hC ha ((h1 a b).1 (Relation.ReflTransGen.single hab))

/-- The set of states of `M` reachable from a BSCC of `M'`. -/
def reachSet (ι : T ↪ S) (C' : Set T) : Set S := {s | ∃ t ∈ C', M.Reachable (ι t) s}

/-- Under (h1) and (h2), the states of `M` reachable from a BSCC of `M'` form a BSCC of `M`. -/
theorem isBSCC_reachSet (h1 : ∀ a b, M'.Reachable a b ↔ M.Reachable (ι a) (ι b))
    (h2 : ∀ s, ∃ t, M.Reachable s (ι t)) {C' : Set T} (hC' : M'.IsBSCC C') :
    M.IsBSCC (M.reachSet ι C') := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hC'.1
    exact ⟨ι c, c, hc, Relation.ReflTransGen.refl⟩
  · rintro x ⟨t, ht, htx⟩ y hxy
    exact ⟨t, ht, htx.tail hxy⟩
  · rintro x ⟨t, ht, htx⟩ y ⟨t', ht', hty⟩
    obtain ⟨r, hxr⟩ := h2 x
    have hr : r ∈ C' := M'.mem_of_isBSCC_reachable hC' ht ((h1 t r).2 (htx.trans hxr))
    exact hxr.trans (((h1 r t').1 (hC'.2.2 r hr t' ht')).trans hty)

/-- **BSCC correspondence** under a state embedding `ι : T ↪ S` that preserves and reflects
reachability (h1), when every state of `M` reaches a shared state (h2): `C ↦ ι⁻¹ C`. -/
def bsccEquiv (h1 : ∀ a b, M'.Reachable a b ↔ M.Reachable (ι a) (ι b))
    (h2 : ∀ s, ∃ t, M.Reachable s (ι t)) : M.BSCC ≃ M'.BSCC where
  toFun C := ⟨ι ⁻¹' C.val, isBSCC_preimage h1 h2 C.2⟩
  invFun C' := ⟨M.reachSet ι C'.val, isBSCC_reachSet h1 h2 C'.2⟩
  left_inv C := by
    refine Subtype.ext (Set.ext fun s => ⟨?_, fun hs => ?_⟩)
    · rintro ⟨t, ht, hts⟩
      exact M.mem_of_isBSCC_reachable C.2 ht hts
    · obtain ⟨r, hsr⟩ := h2 s
      have hr : ι r ∈ C.val := M.mem_of_isBSCC_reachable C.2 hs hsr
      exact ⟨r, hr, C.2.2.2 _ hr _ hs⟩
  right_inv C' := by
    refine Subtype.ext (Set.ext fun t => ⟨?_, fun ht => ⟨t, ht, Relation.ReflTransGen.refl⟩⟩)
    rintro ⟨t', ht', h⟩
    exact M'.mem_of_isBSCC_reachable C'.2 ht' ((h1 t' t).2 h)

theorem bsccEquiv_apply (h1 : ∀ a b, M'.Reachable a b ↔ M.Reachable (ι a) (ι b))
    (h2 : ∀ s, ∃ t, M.Reachable s (ι t)) (C : M.BSCC) :
    (bsccEquiv h1 h2 C).val = ι ⁻¹' C.val := rfl

end Embedding

/-! ### Reach probabilities -/

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The runs that avoid `C` at the times `0, …, n`. -/
def avoidUpTo (C : Set S) (n : ℕ) : Set (ℕ → S) := {ω | ∀ k ≤ n, ω k ∉ C}

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
theorem measurableSet_avoidUpTo {C : Set S} (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (avoidUpTo C n) := by
  have : avoidUpTo C n = ⋂ k, ⋂ (_ : k ≤ n), (fun ω : ℕ → S => ω k) ⁻¹' Cᶜ := by
    ext ω; simp [avoidUpTo]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_pi_apply k hC.compl

/-- **Multi-step Markov property for avoiding a set**:
`𝔼_s[1{ω₀, …, ωₙ ∉ C} F(ωₙ)] = 1_{s∉C} ((escMul C)ⁿ F)(s)`. -/
theorem integral_indicator_avoid_mul (C : Set S) (s : S) :
    ∀ (n : ℕ) (F : S → ℝ), ∫ ω, (avoidUpTo C n).indicator 1 ω * F (ω n) ∂(M.runMeasure s) =
      Cᶜ.indicator ((M.escMul C)^[n] F) s
  | 0, F => by
    have : ∀ᵐ ω ∂(M.runMeasure s), (avoidUpTo C 0).indicator 1 ω * F (ω 0) =
        Cᶜ.indicator F s := by
      filter_upwards [M.ae_zero s] with ω h0
      by_cases hs : s ∈ C
      · have : ω ∉ avoidUpTo C 0 := fun h => h 0 le_rfl (h0 ▸ hs)
        simp [this, Set.indicator_of_notMem (show s ∉ Cᶜ from fun h => h hs)]
      · have : ω ∈ avoidUpTo C 0 := fun k hk => by
          rw [Nat.le_zero.1 hk, h0]; exact hs
        simp [this, Set.indicator_of_mem (show s ∈ Cᶜ from hs), h0]
    rw [integral_congr_ae this]
    simp
  | n + 1, F => by
    have hstep : ∀ ω, (avoidUpTo C (n + 1)).indicator 1 ω * F (ω (n + 1)) =
        (avoidUpTo C n).indicator 1 ω * (fun _ j => Cᶜ.indicator F j) (ω n) (ω (n + 1)) := by
      intro ω
      by_cases hω : ω ∈ avoidUpTo C n
      · by_cases hn : ω (n + 1) ∈ C
        · have : ω ∉ avoidUpTo C (n + 1) := fun h => h (n + 1) le_rfl hn
          simp [this, hω, Set.indicator_of_notMem (show ω (n + 1) ∉ Cᶜ from fun h => h hn)]
        · have : ω ∈ avoidUpTo C (n + 1) := fun k hk => by
            rcases Nat.lt_or_ge k (n + 1) with h | h
            · exact hω k (by omega)
            · rw [show k = n + 1 by omega]; exact hn
          simp [this, hω, Set.indicator_of_mem (show ω (n + 1) ∈ Cᶜ from hn)]
      · have : ω ∉ avoidUpTo C (n + 1) := fun h => hω fun k hk => h k (by omega)
        simp [this, hω]
    refine (integral_congr_ae (Eventually.of_forall hstep)).trans
      ((M.integral_mul_step' s n (f := (avoidUpTo C n).indicator 1) (fun ω ω' h => by
      have : ω ∈ avoidUpTo C n ↔ ω' ∈ avoidUpTo C n := by
        simp only [avoidUpTo, Set.mem_ofPred_eq]
        exact forall₂_congr fun k hk => by rw [h k hk]
      by_cases hω : ω ∈ avoidUpTo C n
      · simp [hω, this.1 hω]
      · simp [hω, mt this.2 hω]) (fun _ j => Cᶜ.indicator F j)).trans ?_)
    rw [show (fun ω : ℕ → S => (avoidUpTo C n).indicator 1 ω *
        ∑ j, M.P (ω n) j * Cᶜ.indicator F j) =
        fun ω => (avoidUpTo C n).indicator 1 ω * M.escMul C F (ω n) from rfl,
      integral_indicator_avoid_mul C s n (M.escMul C F), Function.iterate_succ_apply]

/-- **Reach probabilities**: `ℙ_s(Reach C) = 1 - 1_{s∉C} · escapeProb C s`. -/
theorem reachProb_eq (C : Set S) (s : S) :
    M.reachProb s C = 1 - Cᶜ.indicator (M.escapeProb C) s := by
  have hC : MeasurableSet C := C.to_countable.measurableSet
  set μ := M.runMeasure s
  have hE : ∀ n, μ.real (avoidUpTo C n) = Cᶜ.indicator (M.avoidProb C n) s := by
    intro n
    have := M.integral_indicator_avoid_mul C s n (fun _ => 1)
    simp only [mul_one] at this
    rw [← integral_indicator_one (measurableSet_avoidUpTo hC n), this]
    rfl
  have hInter : ⋂ n, avoidUpTo C n = (reachEvent C)ᶜ := by
    ext ω
    simp only [Set.mem_iInter, avoidUpTo, reachEvent, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_exists]
    exact ⟨fun h k => h k k le_rfl, fun h _ k _ => h k⟩
  have hlim : Tendsto (fun n => μ.real (avoidUpTo C n)) atTop (𝓝 (μ.real (reachEvent C)ᶜ)) := by
    rw [← hInter]
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurableSet_avoidUpTo hC n).nullMeasurableSet)
      (fun m n hmn ω hω k hk => hω k (hk.trans hmn)) ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  have hlim2 : Tendsto (fun n => μ.real (avoidUpTo C n)) atTop
      (𝓝 (Cᶜ.indicator (M.escapeProb C) s)) := by
    simp_rw [hE]
    by_cases hs : s ∈ Cᶜ
    · simpa [Set.indicator_of_mem hs] using M.tendsto_avoidProb C s
    · simp [Set.indicator_of_notMem hs]
  rw [reachProb, ← measureReal_def, ← tendsto_nhds_unique hlim hlim2,
    measureReal_compl (measurableSet_reachEvent C), probReal_univ]
  ring

/-! ### Summaries under a state embedding -/

section Embedding

variable {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T]
  [MeasurableSingletonClass T] {M} {M' : MarkovChain T} {ι : T ↪ S}

/-- **Summary criterion** for a chain `M'` on states `T ↪ S`: reachability is preserved and
reflected on shared states (h1), every state reaches a shared state (h2), reach probabilities
of each BSCC `C` and of `ι⁻¹ C` agree from shared states, and cycle ratios agree at shared
recurrent states. -/
theorem isSummary_of_embedding (h1 : ∀ a b, M'.Reachable a b ↔ M.Reachable (ι a) (ι b))
    (h2 : ∀ s, ∃ t, M.Reachable s (ι t))
    (hreach : ∀ C : Set S, M.IsBSCC C → ∀ t, M.reachProb (ι t) C = M'.reachProb t (ι ⁻¹' C))
    (hcycle : ∀ t, M.IsRecurrent (ι t) → M.cycleRatio (ι t) = M'.cycleRatio t) :
    M'.IsSummary M (Function.Embedding.refl S) ι := by
  refine ⟨bsccEquiv h1 h2, fun C => ?_, fun C s t hst => ?_, fun s t hst hs => ?_⟩
  · simp only [Function.Embedding.coe_refl, Set.image_id, Set.range_id, Set.inter_univ,
      bsccEquiv_apply, Set.image_preimage_eq_inter_range]
    refine ⟨?_, trivial⟩
    obtain ⟨c, hc⟩ := C.2.1
    obtain ⟨t, ht⟩ := h2 c
    exact ⟨ι t, M.mem_of_isBSCC_reachable C.2 hc ht, t, rfl⟩
  · simp only [Function.Embedding.coe_refl, id] at hst
    subst hst
    exact hreach C.val C.2 t
  · simp only [Function.Embedding.coe_refl, id] at hst
    subst hst
    exact hcycle t hs

end Embedding

end FMS.MarkovChain

end
