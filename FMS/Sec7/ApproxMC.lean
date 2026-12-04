module

public import FMS.Sec7.WorkingANR
public import FMS.Sec7.ApproxState
public import FMS.Sec7.Solan
public import FMS.Sec5.Procedure

/-!
# Lemma 7.13: approximate value of a represented Markov chain

`lemma_7_13`. Write `n = card S`, `R` for the largest
absolute reward, `c = R + 1`, `C = 2R + 1`, `U` for the working precision
`ApproxPrecision.working` and `ξ = Γ_U(8n²)`.

* **Preparation** (`prepare_spec`): every row is lifted by Lemma 7.12, so the decoded transitions
  are `(U,n)`-close to the input; shifted rewards are rounded down (`(U,1)`-close); durations are
  exactly `1`. Against the exact shifted chain (value `v + c`, `expectedMPR_shiftChain`),
  `abs_expectedMPR_sub_le_of_uclose` (Lemma 7.9 + label perturbation) gives the error
  `(4nΓ_U(n) + Γ_U(2)) C ≤ (16n² + 8) C 2^{-U}`, and the edge rates are at most `(1+ξ)² C`.
* **The schedule** (`procedure_spec`): induction along `ApproxChain.procedureWithOrder` on the
  rounded chains. Each recursive call performs an optional loop elimination and a state
  elimination (`loopStep`, `stateStep`, wrapping the one-step bounds of Lemmas 7.10/7.11), each
  costing at most `δ = 64 (2C) n²(4n+3) 2^{-U}` while the rate bound grows by `(1+ξ)²`; since
  `(1+ξ)^{4n} ≤ 2` the rates stay below `2C`. The stored absorption tests agree with the decoded
  chain (`isAbsorbing_iff`).
* **Readout** (`terminal_spec`): the rounded terminal formula is `(U, 2n+3)`-close to the exact
  terminal formula (`MarkovChain.expectedMPR_terminal`), contributing `Γ_U(2n+3) 2C`.
* **Total** (`shiftedValue_spec`): all contributions are at most
  `ApproxPrecision.totalError n C · 2^{-U} < ε/4` by the choice of `U` (`working_spec`).
* **Output** (`coarsen_spec`): the signed dyadic coarsening lands strictly in `(v, v + ε)`.
  The working precision is at most `1000 (L+1)²` and the output has at most `3L + 12` bits.
-/

@[expose] public section

namespace FMS.Sec7

open FMS MarkovChain Finset

/-! ### Decoded working chains -/

section Basic

variable {u : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem approx_toReal_P (M : ApproxChain u T) (hM : M.Valid) (i j : T) :
    (M.toReal hM).P i j = (M.coeff i j).toReal / UFloat.coeffSum (M.coeff i) := rfl

theorem approx_toReal_P_pos_iff (M : ApproxChain u T) (hM : M.Valid) (i j : T) :
    0 < (M.toReal hM).P i j ↔ (M.coeff i j).isZero = false := by
  rw [approx_toReal_P, UFloat_isZero_eq_false_iff]
  exact div_pos_iff_of_pos_right (hM.sum_pos i)

theorem approx_toReal_P_eq_zero_iff (M : ApproxChain u T) (hM : M.Valid) (i j : T) :
    (M.toReal hM).P i j = 0 ↔ (M.coeff i j).isZero = true := by
  rw [approx_toReal_P, UFloat_isZero_eq_true_iff, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (hM.sum_pos i).ne', Or.inl⟩

/-- A chain state is absorbing exactly when all other entries of its row vanish. -/
theorem isAbsorbing_iff_offdiag (M : MarkovChain T) (i : T) :
    M.IsAbsorbing i ↔ ∀ j, j ≠ i → M.P i j = 0 := by
  have hrow : M.P i i + ∑ j ∈ univ.erase i, M.P i j = 1 := by
    rw [Finset.add_sum_erase _ _ (mem_univ i)]; exact M.P_row_sum i
  have hnn : ∀ j ∈ univ.erase i, 0 ≤ M.P i j := fun j _ => M.P_nonneg i j
  unfold MarkovChain.IsAbsorbing
  constructor
  · intro h j hj
    have h0 : ∑ j ∈ univ.erase i, M.P i j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 j (Finset.mem_erase.2 ⟨hj, mem_univ j⟩)
  · intro h
    have : ∑ j ∈ univ.erase i, M.P i j = 0 :=
      Finset.sum_eq_zero fun j hj => h j (Finset.ne_of_mem_erase hj)
    linarith

/-- The stored absorption test agrees with the decoded chain. -/
theorem isAbsorbing_iff (M : ApproxChain u T) (hM : M.Valid) {order : List T}
    (complete : ∀ i, i ∈ order) (i : T) :
    M.isAbsorbing i order = true ↔ (M.toReal hM).IsAbsorbing i := by
  rw [isAbsorbing_iff_offdiag]
  unfold ApproxChain.isAbsorbing
  rw [List.all_eq_true]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hj
    rcases h j (complete j) with h | h
    · exact absurd h hj
    · exact (approx_toReal_P_eq_zero_iff M hM i j).2 h
  · intro h j _
    by_cases hj : j = i
    · exact Or.inl hj
    · exact Or.inr ((approx_toReal_P_eq_zero_iff M hM i j).1 (h j hj))

/-- Decoded rewards are nonnegative and durations positive on edges. -/
theorem approx_labels_pos (M : ApproxChain u T) (hM : M.Valid) {i j : T}
    (h : 0 < (M.toReal hM).P i j) :
    0 < (M.toReal hM).r i j ∧ 0 < (M.toReal hM).d i j :=
  hM.labels_pos i j ((approx_toReal_P_pos_iff M hM i j).1 h)

end Basic

/-! ### Closeness bookkeeping -/

/-- `List.mapM` in `SetM` has a result when every entry has one. -/
theorem setM_run_mapM_nonempty {α β : Type} (g : α → SetM β) :
    ∀ (l : List α), (∀ a ∈ l, (SetM.run (g a)).Nonempty) → (SetM.run (l.mapM g)).Nonempty
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    exact setM_run_bind_nonempty (h a List.mem_cons_self) fun _ _ =>
      setM_run_bind_nonempty (setM_run_mapM_nonempty g l fun b hb => h b (List.mem_cons_of_mem a hb))
        fun _ _ => setM_run_pure_nonempty _

/-- Closeness as an absolute error relative to the first argument. -/
theorem abs_sub_le_of_uclose {u t : ℕ} {x y : ℝ} (h : UClose u t x y) :
    |y - x| ≤ gamma u t * x := by
  obtain ⟨hu, hx, hy, h1, h2⟩ := uclose_iff.1 h
  have hK := one_le_G_pow hu t
  rw [gamma_eq, abs_le]
  constructor
  · -- `x - y ≤ (1 - G^{-t}) x ≤ (G^t - 1) x`
    have : x ≤ G u ^ t * y := h1
    nlinarith [mul_le_mul_of_nonneg_left hK hy, sq_nonneg (G u ^ t - 1), mul_nonneg hx
      (sq_nonneg (G u ^ t - 1))]
  · nlinarith

/-- `Γ_u` is monotone in its index. -/
theorem gamma_mono {u s t : ℕ} (hu : 2 ≤ u) (h : s ≤ t) : gamma u s ≤ gamma u t := by
  rw [gamma_eq, gamma_eq]; linarith [G_pow_mono hu h]

/-- A right-associated downward-rounded sum of entrywise `(u,t)`-close floats is
`(u, t + ℓ)`-close to the exact sum, `ℓ` its length. -/
theorem roundedSum_uclose {u t : ℕ} (hu : 2 ≤ u) :
    ∀ {ys : List ℝ} {xs : List (UFloat u)} {s : UFloat u},
      List.Forall₂ (fun y x => UClose u t y x.toReal) ys xs →
      UFloat.RoundedSum UFloat.RoundsDown xs s → UClose u (t + xs.length) ys.sum s.toReal
  | _, _, _, .nil, h => by
    cases h
    simpa [UFloat.toReal] using uclose_refl (t := t) hu le_rfl
  | _, _, _, .cons (a := y) (b := x) hxy hrest, h => by
    cases h with
    | cons hb hc =>
      have ih := roundedSum_uclose hu hrest hb
      have := (proposition_7_7_4 _ _ _ _ _ _ _ _ hxy ih).1 hc
      simp only [List.sum_cons, List.length_cons]
      exact uclose_mono this (by omega)

/-! ### The rounded terminal readout -/

section Terminal

variable {U : ℕ} {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T]
  [MeasurableSingletonClass T]

/-- **The rounded terminal formula.** If every state other than `s` is absorbing and `s` is
absorbing or has no self-loop, the rounded readout has a result, and every result is within
`Γ_U(2n+3) K` of the value, where `K` bounds the edge rates. -/
theorem terminal_spec (M : ApproxChain U T) (hM : M.Valid) (s : T) {order : List T}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) (hU : 2 ≤ U) {K : ℝ}
    (hK : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ K)
    (hother : ∀ i, i ≠ s → M.isAbsorbing i order = true)
    (hdiag : (M.coeff s s).isZero = true ∨ M.isAbsorbing s order = true) :
    (M.terminalValue (FloatArithmetic.relational U) s order).run.Nonempty ∧
    ∀ x ∈ (M.terminalValue (FloatArithmetic.relational U) s order).run,
      |x.toReal - (M.toReal hM).expectedMPR s| ≤ gamma U (2 * Fintype.card T + 3) * K := by
  set Mh := M.toReal hM with hMh
  have hU1 : 1 ≤ U := by omega
  have hOther : ∀ i, i ≠ s → Mh.IsAbsorbing i := fun i hi =>
    (isAbsorbing_iff M hM complete i).1 (hother i hi)
  have hDiag : Mh.P s s = 0 ∨ Mh.IsAbsorbing s := by
    rcases hdiag with h | h
    · exact Or.inl ((approx_toReal_P_eq_zero_iff M hM s s).2 h)
    · exact Or.inr ((isAbsorbing_iff M hM complete s).1 h)
  have hval := Mh.expectedMPR_terminal s hOther hDiag
  -- the value lies in `[0, K]`
  have hv : Mh.expectedMPR s ∈ Set.Icc 0 K := Mh.expectedMPR_mem_Icc' s fun i j h => by
    obtain ⟨hr, hd⟩ := approx_labels_pos M hM h
    exact ⟨by simpa using hr.le, (div_le_iff₀ hd).1 (hK i j h)⟩
  -- absorbing states have a positive diagonal duration
  have hdpos : ∀ j, Mh.IsAbsorbing j → 0 < (M.d j j).toReal := fun j hj =>
    (approx_labels_pos M hM (i := j) (j := j) (by rw [hj]; exact one_pos)).2
  have hG := gamma_nonneg hU
  unfold ApproxChain.terminalValue
  split_ifs with habs
  · -- the start is absorbing: one rounded division
    have habs' := (isAbsorbing_iff M hM complete s).1 habs
    refine ⟨exists_mem_run_div hU1 _ (hdpos s habs'), fun x hx => ?_⟩
    obtain ⟨-, hx⟩ := hx
    have hcl := uclose_roundsDown hU (div_nonneg (M.r s s).toReal_nonneg (hdpos s habs').le) hx
    have hv' : Mh.expectedMPR s = (M.r s s).toReal / (M.d s s).toReal := by
      rw [hval, MarkovChain.terminalValue, ite_eq_left habs']; rfl
    rw [hv']
    calc |x.toReal - (M.r s s).toReal / (M.d s s).toReal|
        ≤ gamma U 1 * ((M.r s s).toReal / (M.d s s).toReal) := abs_sub_le_of_uclose hcl
      _ ≤ gamma U (2 * Fintype.card T + 3) * K := by
        rw [← hv']
        exact mul_le_mul (gamma_mono hU (by omega)) hv.2 hv.1 (hG _)
  · have hss : (M.coeff s s).isZero = true := hdiag.resolve_right habs
    have hss' : (M.coeff s s).toReal = 0 := (UFloat_isZero_eq_true_iff _).1 hss
    have habs' : ¬ Mh.IsAbsorbing s := fun h => habs ((isAbsorbing_iff M hM complete s).2 h)
    set lst := order.filter fun j => (j != s) && M.isAbsorbing j order with hlst
    have hlst' : lst = order.filter fun j => decide (j ≠ s) := by
      rw [hlst]
      refine List.filter_congr fun j _ => ?_
      by_cases hj : j = s
      · simp [hj]
      · simp [hj, hother j hj]
    have hlen : lst.length ≤ Fintype.card T := by
      rw [← list_length_eq_card complete nodup]; exact List.length_filter_le _ _
    have hmem : ∀ j ∈ lst, j ≠ s ∧ Mh.IsAbsorbing j := fun j hj => by
      rw [hlst'] at hj
      have : j ≠ s := by simpa using (List.mem_filter.1 hj).2
      exact ⟨this, hOther j this⟩
    -- the exact row sum over the listed states
    set A := UFloat.coeffSum (M.coeff s) with hA
    have hApos : 0 < A := hM.sum_pos s
    have hsumA : ((lst.map (M.coeff s)).map UFloat.toReal).sum = A := by
      rw [List.map_map, hlst', exits_sum complete nodup s, hA, UFloat.coeffSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = s
      · subst hj; simp [hss']
      · simp [hj]
    -- the exact terminal sum over the listed states
    set g : T → ℝ := fun j => Mh.P s j * (Mh.r j j / Mh.d j j) with hg
    have hsumv : (lst.map g).sum = Mh.expectedMPR s := by
      rw [hval, MarkovChain.terminalValue, ite_eq_right habs', hlst', exits_sum complete nodup s,
        ← Finset.filter_ne', Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = s <;> simp [hj, hg]
    have hnonempty : ∀ total : UFloat U, 0 < total.toReal → ∀ j ∈ lst,
        (SetM.run (do
          let p ← (FloatArithmetic.relational U).div (M.coeff s j) total
          let rate ← (FloatArithmetic.relational U).div (M.r j j) (M.d j j)
          (FloatArithmetic.relational U).mul p rate)).Nonempty := fun total ht j hj =>
      setM_run_bind_nonempty (exists_mem_run_div hU1 _ ht) fun _ _ =>
        setM_run_bind_nonempty (exists_mem_run_div hU1 _ (hdpos j (hmem j hj).2)) fun _ _ =>
          exists_mem_run_mul hU1 _ _
    -- the rounded row sum is close to `A`
    have htotal : ∀ total : UFloat U, UFloat.RoundedSum UFloat.RoundsDown (lst.map (M.coeff s))
        total → UClose U lst.length A total.toReal ∧ 0 < total.toReal := by
      intro total ht
      obtain ⟨h1, h2⟩ := roundedSum_bounds hU ht
      rw [hsumA, List.length_map] at *
      have hc : UClose U lst.length A total.toReal :=
        uclose_iff.2 ⟨hU, hApos.le, total.toReal_nonneg, h2, by
          nlinarith [one_le_G_pow hU lst.length]⟩
      exact ⟨hc, (uclose_pos_iff hc).1 hApos⟩
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨total, htot⟩ := exists_mem_run_sum hU1 (lst.map (M.coeff s))
      refine setM_run_bind_nonempty ⟨total, htot⟩ fun total' htot' => ?_
      have hpos := (htotal total' ((mem_run_sum _ _).1 htot')).2
      exact setM_run_bind_nonempty (setM_run_mapM_nonempty _ _ (hnonempty total' hpos))
        fun terms _ => exists_mem_run_sum hU1 terms
    · simp only [setM_mem_run_bind] at hx
      obtain ⟨total, htot, terms, hterms, hx⟩ := hx
      obtain ⟨hcl, hpos⟩ := htotal total ((mem_run_sum _ _).1 htot)
      have hF := (setM_mem_run_mapM _ _ _).1 hterms
      have h0 : ∀ a : UFloat U, UClose U 0 a.toReal a.toReal := fun a =>
        uclose_refl hU a.toReal_nonneg
      have hF' : List.Forall₂ (fun y x => UClose U (lst.length + 3) y x.toReal) (lst.map g)
          terms := by
        rw [List.forall₂_map_left_iff]
        refine hF.imp fun j term hj => ?_
        simp only [setM_mem_run_bind] at hj
        obtain ⟨p, hp, rate, hrate, hterm⟩ := hj
        have k1 := (proposition_7_7_4 U _ _ _ _ _ _ p (h0 (M.coeff s j)) hcl).2.1 hApos hp
        have k2 := (proposition_7_7_4 U _ _ _ _ _ _ rate (h0 (M.r j j)) (h0 (M.d j j))).2.1
          hrate.1 hrate
        have k3 := (proposition_7_7_4 U _ _ _ _ _ _ term k1 k2).2.2 hterm
        exact uclose_mono k3 (by omega)
      have hfin := roundedSum_uclose hU hF' ((mem_run_sum _ _).1 hx)
      rw [← hF.length_eq, hsumv] at hfin
      calc |x.toReal - Mh.expectedMPR s|
          ≤ gamma U (lst.length + 3 + lst.length) * Mh.expectedMPR s := abs_sub_le_of_uclose hfin
        _ ≤ gamma U (2 * Fintype.card T + 3) * K :=
          mul_le_mul (gamma_mono hU (by omega)) hv.2 hv.1 (hG _)

end Terminal

/-! ### One rounded elimination step inside the schedule -/

section Steps

variable {U : ℕ} {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T]
  [MeasurableSingletonClass T]

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- Loop elimination replaces only the selected row. -/
theorem eliminateLoop_coeff_of_ne (M : ApproxChain U T) (z : T) (order : List T)
    {M' : ApproxChain U T} (h : M' ∈ (M.eliminateLoop (FloatArithmetic.relational U) z order).run)
    (i : T) (hi : i ≠ z) (j : T) : M'.coeff i j = M.coeff i j := by
  unfold ApproxChain.eliminateLoop at h
  simp only [setM_mem_run_bind, setM_mem_run_pure] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  simp [hi]

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- The absorption test of a row depends only on that row. -/
theorem isAbsorbing_congr {M M' : ApproxChain U T} {i : T} (order : List T)
    (h : ∀ j, M'.coeff i j = M.coeff i j) : M'.isAbsorbing i order = M.isAbsorbing i order := by
  unfold ApproxChain.isAbsorbing
  simp only [h]

omit [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- A decoded probability is at most one. -/
theorem P_le_one (M : MarkovChain T) (i j : T) : M.P i j ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => M.P i k) (fun k _ => M.P_nonneg i k)
    (Finset.mem_univ j)
  rwa [M.P_row_sum] at h

/-- The paper's one-step polynomial is monotone in the number of states. -/
theorem elimPoly_mono {c n : ℕ} (h : c ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    64 * K * (c : ℝ) ^ 2 * (4 * c + 3) ≤ 64 * K * (n : ℝ) ^ 2 * (4 * n + 3) := by
  have hc : (c : ℝ) ≤ n := by exact_mod_cast h
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  gcongr

/-- **Rounded loop elimination inside the schedule**: at a nonabsorbing state with a stored
self-loop, every result is valid, has no stored self-loop at `z`, keeps the other rows, changes
every value by at most `64 K n²(4n+3) 2^{-U}` and has edge rates at most `(1 + ξ)² K`. -/
theorem loopStep (M : ApproxChain U T) (hM : M.Valid) (z : T) {order : List T}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) {n : ℕ} (hcard : Fintype.card T ≤ n)
    (hU : 1000 * n ^ 2 ≤ U) {K : ℝ}
    (hK : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ K)
    (hz : M.isAbsorbing z order = false) (hzz : (M.coeff z z).isZero = false) :
    (M.eliminateLoop (FloatArithmetic.relational U) z order).run.Nonempty ∧
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational U) z order).run, ∃ hM' : M'.Valid,
      (M'.coeff z z).isZero = true ∧ (∀ i, i ≠ z → ∀ j, M'.coeff i j = M.coeff i j) ∧
      (∀ t, |(M.toReal hM).expectedMPR t - (M'.toReal hM').expectedMPR t| ≤
        64 * K * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U) ∧
      (∀ i j, 0 < (M'.toReal hM').P i j → (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤
        (1 + gamma U (8 * n ^ 2)) ^ 2 * K) := by
  have hcU : 1000 * Fintype.card T ^ 2 ≤ U := le_trans (by gcongr) hU
  have hn1 : 1 ≤ Fintype.card T := Fintype.card_pos_iff.2 ⟨z⟩
  have hU2 : 2 ≤ U := by nlinarith [precision_lt_two_pow hcU]
  have hloop : 0 < (M.toReal hM).P z z := (approx_toReal_P_pos_iff M hM z z).2 hzz
  have hexit : (M.toReal hM).P z z < 1 := by
    refine lt_of_le_of_ne (P_le_one _ z z) fun h => ?_
    have := (isAbsorbing_iff M hM complete z).2 h
    rw [hz] at this; exact Bool.false_ne_true this
  have hK0 : 0 < K := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hK z
  obtain ⟨hne, hall⟩ := eliminateLoop_spec M hM z order hU2 hloop hexit complete nodup
  refine ⟨hne, fun M' hrun => ?_⟩
  obtain ⟨hM', hP, -⟩ := hall M' hrun
  refine ⟨hM', ?_, eliminateLoop_coeff_of_ne M z order hrun, fun t => ?_, fun i j h => ?_⟩
  · have h0 := hP z z
    rw [MarkovChain.eliminateLoop_P_self] at h0
    have : ¬ 0 < (M'.toReal hM').P z z := fun h => lt_irrefl _ ((uclose_pos_iff h0).2 h)
    exact (approx_toReal_P_eq_zero_iff M' hM' z z).1
      (le_antisymm (not_lt.1 this) ((M'.toReal hM').P_nonneg z z))
  · refine (eliminateLoop_value M hM K z order hcU hK hloop hexit complete nodup hrun hM' t).trans ?_
    exact div_le_div_of_nonneg_right (elimPoly_mono hcard hK0.le) (by positivity)
  · refine (eliminateLoop_rounded_rate_le M hM K z order hU2 hK hloop hexit complete nodup M'
      hrun hM' i j h).trans ?_
    have hg := gamma_mono (s := 8 * Fintype.card T ^ 2) (t := 8 * n ^ 2) hU2 (by gcongr)
    have hg0 := gamma_nonneg hU2 (8 * Fintype.card T ^ 2)
    gcongr

/-- **Rounded state elimination inside the schedule**: for `z ≠ s` without stored self-loop,
every result is valid, changes the value from `s` by at most `64 K n²(4n+3) 2^{-U}` and has edge
rates at most `(1 + ξ)² K`. -/
theorem stateStep (M : ApproxChain U T) (hM : M.Valid) (z : T) {order : List T}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) {n : ℕ} (hcard : Fintype.card T ≤ n)
    (hU : 1000 * n ^ 2 ≤ U) {K : ℝ}
    (hK : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ K)
    (hzz : (M.coeff z z).isZero = true) (s : T) (hs : s ≠ z) :
    (M.eliminateState (FloatArithmetic.relational U) z order).run.Nonempty ∧
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational U) z order).run, ∃ hM' : M'.Valid,
      |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR ⟨s, hs⟩| ≤
        64 * K * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U ∧
      (∀ i j, 0 < (M'.toReal hM').P i j → (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤
        (1 + gamma U (8 * n ^ 2)) ^ 2 * K) := by
  have hcU : 1000 * Fintype.card T ^ 2 ≤ U := le_trans (by gcongr) hU
  have hn1 : 1 ≤ Fintype.card T := Fintype.card_pos_iff.2 ⟨z⟩
  have hU2 : 2 ≤ U := by nlinarith [precision_lt_two_pow hcU]
  have hn : (M.toReal hM).P z z = 0 := (approx_toReal_P_eq_zero_iff M hM z z).2 hzz
  have hK0 : 0 < K := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hK z
  refine ⟨eliminateState_run_nonempty M hM z order hU2 hn complete nodup, fun M' hrun => ?_⟩
  have hM' := eliminateState_valid M hM z order hU2 hn complete nodup M' hrun
  refine ⟨hM', ?_, fun i j h => ?_⟩
  · refine (eliminateState_value M hM K s z hs order hcU hK hn complete nodup hrun hM').trans ?_
    exact div_le_div_of_nonneg_right (elimPoly_mono hcard hK0.le) (by positivity)
  · refine (eliminateState_rounded_rate_le M hM K z order hU2 hK hn complete nodup M'
      hrun hM' i j h).trans ?_
    have hg := gamma_mono (s := 8 * Fintype.card T ^ 2) (t := 8 * n ^ 2) hU2 (by gcongr)
    have hg0 := gamma_nonneg hU2 (8 * Fintype.card T ^ 2)
    gcongr

end Steps

/-! ### The rounded schedule -/

section Schedule

variable {U : ℕ}

/-- **The rounded elimination schedule** (the induction in the proof of Lemma 7.13). Write
`ξ = Γ_U(8n²)`, assume `1000 n² ≤ U` and `(1 + ξ)^{4n} ≤ 2`. For a valid working chain on
`N ≤ n` states with edge rates at most `(1 + ξ)^{2 + 4(n - N)} C`, the relational run of
`procedureWithOrder` has a result, and every result is within
`(2N - 1) δ 2^{-U} + Γ_U(2n+3) 2C` of the value, where `δ = 64 (2C) n² (4n+3)`. Each recursive
call performs at most two eliminations, each multiplying the rate bound by at most `(1 + ξ)²`,
so the rate bound stays below `2C`. -/
theorem procedure_spec {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hU : 1000 * n ^ 2 ≤ U)
    (hξ : (1 + gamma U (8 * n ^ 2)) ^ (4 * n) ≤ 2) (N : ℕ) :
    ∀ (T : Type) [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
      (M : ApproxChain U T) (hM : M.Valid) (s : T) (order : List T)
      (complete : ∀ i, i ∈ order) (nodup : order.Nodup),
      Fintype.card T = N → N ≤ n →
      (∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤
        (1 + gamma U (8 * n ^ 2)) ^ (2 + 4 * (n - N)) * C) →
      (M.procedureWithOrder (FloatArithmetic.relational U) s order complete nodup).run.Nonempty ∧
      ∀ x ∈ (M.procedureWithOrder (FloatArithmetic.relational U) s order complete nodup).run,
        |x.toReal - (M.toReal hM).expectedMPR s| ≤
          ((2 * N - 1 : ℕ) : ℝ) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U) +
            gamma U (2 * n + 3) * (2 * C) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T _ _ _ _ M hM s order complete nodup hcard hN hK
  have hN1 : 1 ≤ N := hcard ▸ Fintype.card_pos_iff.2 ⟨s⟩
  have hn1 : 1 ≤ n := hN1.trans hN
  have hU2 : 2 ≤ U := by nlinarith [precision_lt_two_pow hU]
  set ξ := gamma U (8 * n ^ 2) with hξdef
  have hξ0 : 0 ≤ ξ := gamma_nonneg hU2 _
  have h1ξ : 1 ≤ 1 + ξ := by linarith
  have h2C : ∀ a, a ≤ 4 * n → (1 + ξ) ^ a * C ≤ 2 * C := fun a ha =>
    mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h1ξ ha).trans hξ) hC
  set δ := 64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hG0 := gamma_nonneg hU2 (2 * n + 3)
  have hterm0 : 0 ≤ gamma U (2 * n + 3) * (2 * C) := by positivity
  set K := (1 + ξ) ^ (2 + 4 * (n - N)) * C with hKdef
  have hK2 : K ≤ 2 * C := h2C _ (by omega)
  have hK' : (1 + ξ) ^ 2 * K ≤ 2 * C := by
    rw [hKdef, ← mul_assoc, ← pow_add]; exact h2C _ (by omega)
  have hK0 : 0 ≤ K := by positivity
  -- one-step errors at rate bound `K` or `(1+ξ)² K` are at most `δ`
  have hstep : ∀ K' : ℝ, 0 ≤ K' → K' ≤ 2 * C →
      64 * K' * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U ≤ δ := fun K' h0 h1 => by
    rw [hδ]; gcongr
  rw [ApproxChain.procedureWithOrder]
  split
  · -- no eligible state: an optional loop elimination at the start, then the readout
    rename_i hfind
    have hother : ∀ i, i ≠ s → M.isAbsorbing i order = true := fun i hi => by
      have := List.find?_eq_none.1 hfind i (complete i)
      simpa [hi] using this
    have hNerr : (1 : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * N - 1 := by omega
      exact_mod_cast this
    -- the readout on a chain with rate bound `K'` and the terminal shape
    have hread : ∀ (M' : ApproxChain U T) (hM' : M'.Valid) (K' : ℝ), 0 ≤ K' → K' ≤ 2 * C →
        (∀ i j, 0 < (M'.toReal hM').P i j →
          (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤ K') →
        (∀ i, i ≠ s → M'.isAbsorbing i order = true) →
        ((M'.coeff s s).isZero = true ∨ M'.isAbsorbing s order = true) →
        (M'.terminalValue (FloatArithmetic.relational U) s order).run.Nonempty ∧
        ∀ x ∈ (M'.terminalValue (FloatArithmetic.relational U) s order).run,
          |x.toReal - (M'.toReal hM').expectedMPR s| ≤ gamma U (2 * n + 3) * (2 * C) := by
      intro M' hM' K' hK'0 hK'2 hrate hoth hdg
      obtain ⟨hne, hall⟩ := terminal_spec M' hM' s complete nodup hU2 hrate hoth hdg
      refine ⟨hne, fun x hx => (hall x hx).trans ?_⟩
      exact mul_le_mul (gamma_mono hU2 (by omega)) hK'2 hK'0 hG0
    dsimp only
    split_ifs with hcond
    · -- no loop elimination
      simp only [Bool.or_eq_true] at hcond
      obtain ⟨hne, hall⟩ := hread M hM K hK0 hK2 hK hother hcond
      refine ⟨by simpa [setM_mem_run_bind] using hne, fun x hx => ?_⟩
      simp only [setM_mem_run_bind, setM_mem_run_pure, exists_eq_left] at hx
      refine (hall x hx).trans ?_
      nlinarith
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
      obtain ⟨hne, hall⟩ := loopStep M hM s complete nodup (hcard ▸ hN) hU hK hcond.2 hcond.1
      refine ⟨?_, fun x hx => ?_⟩
      · refine setM_run_bind_nonempty hne fun M' hM'run => ?_
        obtain ⟨hM', hzz, hrows, -, hrate⟩ := hall M' hM'run
        exact (hread M' hM' _ (by positivity) hK' hrate (fun i hi =>
          (isAbsorbing_congr order (hrows i hi)).trans (hother i hi)) (Or.inl hzz)).1
      · rw [setM_mem_run_bind] at hx
        obtain ⟨M', hM'run, hx⟩ := hx
        obtain ⟨hM', hzz, hrows, hval, hrate⟩ := hall M' hM'run
        have h1 := (hread M' hM' _ (by positivity) hK' hrate (fun i hi =>
          (isAbsorbing_congr order (hrows i hi)).trans (hother i hi)) (Or.inl hzz)).2 x hx
        have h2 := (hval s).trans (hstep K hK0 hK2)
        calc |x.toReal - (M.toReal hM).expectedMPR s|
            ≤ |x.toReal - (M'.toReal hM').expectedMPR s| +
              |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR s| := by
              rw [abs_sub_comm ((M.toReal hM).expectedMPR s)]; exact abs_sub_le _ _ _
          _ ≤ gamma U (2 * n + 3) * (2 * C) + δ := add_le_add h1 h2
          _ ≤ _ := by nlinarith
  · -- an eligible state `z ≠ s`
    rename_i z hfind
    have hz := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
    obtain ⟨hzs, hzabs⟩ := hz
    have hN2 : 2 ≤ N := hcard ▸ Fintype.one_lt_card_iff.2 ⟨z, s, hzs⟩
    -- the optional loop elimination at `z`
    have hpre : ∀ (A : SetM (ApproxChain U T)), A.run.Nonempty →
        (∀ M' ∈ A.run, ∃ hM' : M'.Valid, (M'.coeff z z).isZero = true ∧
          |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR s| ≤ δ ∧
          ∀ i j, 0 < (M'.toReal hM').P i j →
            (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤ (1 + ξ) ^ 2 * K) →
        (SetM.run (do
          let noLoop ← A
          let out ← noLoop.eliminateState (FloatArithmetic.relational U) z order
          ApproxChain.procedureWithOrder (FloatArithmetic.relational U) out ⟨s, Ne.symm hzs⟩
            (MarkovChain.survivingOrder order z) (MarkovChain.mem_survivingOrder order complete z)
            (survivingOrder_nodup nodup z))).Nonempty ∧
        ∀ x ∈ (SetM.run (do
          let noLoop ← A
          let out ← noLoop.eliminateState (FloatArithmetic.relational U) z order
          ApproxChain.procedureWithOrder (FloatArithmetic.relational U) out ⟨s, Ne.symm hzs⟩
            (MarkovChain.survivingOrder order z) (MarkovChain.mem_survivingOrder order complete z)
            (survivingOrder_nodup nodup z))),
          |x.toReal - (M.toReal hM).expectedMPR s| ≤
            ((2 * N - 1 : ℕ) : ℝ) * δ + gamma U (2 * n + 3) * (2 * C) := by
      intro A hAne hA
      have hcardT' : Fintype.card {i // i ≠ z} = N - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      -- the state elimination and the recursive call
      have hrec : ∀ M' ∈ A.run, ∀ out ∈ (M'.eliminateState (FloatArithmetic.relational U) z
          order).run, ∃ hout : out.Valid,
          |(M.toReal hM).expectedMPR s - (out.toReal hout).expectedMPR ⟨s, Ne.symm hzs⟩| ≤ 2 * δ ∧
          ∀ i j, 0 < (out.toReal hout).P i j → (out.toReal hout).r i j / (out.toReal hout).d i j ≤
            (1 + ξ) ^ (2 + 4 * (n - (N - 1))) * C := by
        intro M' hM'run out hout
        obtain ⟨hM', hzz, hval1, hrate1⟩ := hA M' hM'run
        obtain ⟨-, hall⟩ := stateStep M' hM' z complete nodup (hcard ▸ hN) hU hrate1 hzz s
          (Ne.symm hzs)
        obtain ⟨hout', hval2, hrate2⟩ := hall out hout
        refine ⟨hout', ?_, fun i j h => (hrate2 i j h).trans_eq ?_⟩
        · have := (abs_sub_le ((M.toReal hM).expectedMPR s) ((M'.toReal hM').expectedMPR s)
            ((out.toReal hout').expectedMPR ⟨s, Ne.symm hzs⟩))
          have := hval2.trans (hstep _ (by positivity) hK')
          linarith
        · rw [hKdef, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          congr 2; omega
      refine ⟨?_, fun x hx => ?_⟩
      · refine setM_run_bind_nonempty hAne fun M' hM'run => ?_
        obtain ⟨hM', hzz, -, hrate1⟩ := hA M' hM'run
        refine setM_run_bind_nonempty
          (stateStep M' hM' z complete nodup (hcard ▸ hN) hU hrate1 hzz s (Ne.symm hzs)).1
          fun out hout => ?_
        obtain ⟨hout', -, hrate⟩ := hrec M' hM'run out hout
        exact (ih (N - 1) (by omega) {i // i ≠ z} out hout' ⟨s, Ne.symm hzs⟩ _ _ _ hcardT'
          (by omega) hrate).1
      · simp only [setM_mem_run_bind] at hx
        obtain ⟨M', hM'run, out, hout, hx⟩ := hx
        obtain ⟨hout', hval, hrate⟩ := hrec M' hM'run out hout
        have h1 := (ih (N - 1) (by omega) {i // i ≠ z} out hout' ⟨s, Ne.symm hzs⟩ _ _ _ hcardT'
          (by omega) hrate).2 x hx
        have hcast : ((2 * N - 1 : ℕ) : ℝ) = ((2 * (N - 1) - 1 : ℕ) : ℝ) + 2 := by
          have : 2 * N - 1 = (2 * (N - 1) - 1) + 2 := by omega
          rw [this]; push_cast; ring
        rw [hcast]
        calc |x.toReal - (M.toReal hM).expectedMPR s|
            ≤ |x.toReal - (out.toReal hout').expectedMPR ⟨s, Ne.symm hzs⟩| +
              |(M.toReal hM).expectedMPR s - (out.toReal hout').expectedMPR ⟨s, Ne.symm hzs⟩| := by
              rw [abs_sub_comm ((M.toReal hM).expectedMPR s)]; exact abs_sub_le _ _ _
          _ ≤ _ := by linarith
    dsimp only
    split_ifs with hzz
    · refine hpre (pure M) (setM_run_pure_nonempty M) fun M' hM' => ?_
      rw [setM_mem_run_pure] at hM'
      subst hM'
      exact ⟨hM, hzz, by simpa using hδ0, fun i j h =>
        (hK i j h).trans (le_mul_of_one_le_left hK0 (one_le_pow₀ h1ξ))⟩
    · rw [Bool.not_eq_true] at hzz
      obtain ⟨hne, hall⟩ := loopStep M hM z complete nodup (hcard ▸ hN) hU hK hzabs hzz
      refine hpre _ hne fun M' hM'run => ?_
      obtain ⟨hM', hzz', -, hval, hrate⟩ := hall M' hM'run
      exact ⟨hM', hzz', (hval s).trans (hstep K hK0 hK2), hrate⟩

end Schedule

/-! ### Preparation: lift, shift and round -/

section Prepare

theorem foldl_ge {β : Type*} (g : ℚ → β → ℚ) (hg : ∀ C b, C ≤ g C b) :
    ∀ (l : List β) (C0 : ℚ), C0 ≤ l.foldl g C0
  | [], _ => le_rfl
  | a :: l, C0 => (hg C0 a).trans (foldl_ge g hg l _)

theorem le_foldl_of_mem {β : Type*} (g : ℚ → β → ℚ) (hg : ∀ C b, C ≤ g C b) {x : ℚ} {b : β}
    (hb : ∀ C, x ≤ g C b) : ∀ (l : List β) (C0 : ℚ), b ∈ l → x ≤ l.foldl g C0
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: l, C0, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (hb C0).trans (foldl_ge g hg l _)
    · exact le_foldl_of_mem g hg hb l _ h

/-- The largest absolute reward bounds every reward. -/
theorem maxReward_spec {S : Type} [Fintype S] (reward : S → S → ℚ) {order : List S}
    (complete : ∀ i, i ∈ order) :
    0 ≤ ApproxInput.maxReward reward order ∧
      ∀ i j, |reward i j| ≤ ApproxInput.maxReward reward order := by
  unfold ApproxInput.maxReward
  set g : ℚ → S → ℚ := fun C i => order.foldl (fun C j => max C |reward i j|) C with hg
  have hin : ∀ C i, C ≤ g C i := fun C i =>
    foldl_ge (fun C j => max C |reward i j|) (fun C b => le_max_left _ _) order C
  refine ⟨foldl_ge g hin order 0, fun i j => ?_⟩
  refine le_foldl_of_mem g hin (b := i) (fun C => ?_) order 0 (complete i)
  exact le_foldl_of_mem (fun C j => max C |reward i j|) (fun C b => le_max_left _ _)
    (fun C => le_max_right _ _) order C (complete j)

/-- The float `1` is exactly representable. -/
theorem roundsDown_one {U : ℕ} (hU : 1 ≤ U) {a : UFloat U} (h : UFloat.RoundsDown 1 a) :
    a.toReal = 1 := by
  have h1 : 2 ^ (U - 1) ≤ 2 ^ (U - 1) := le_rfl
  have h2 : 2 ^ (U - 1) < 2 ^ U := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hone : (UFloat.positive (2 ^ (U - 1)) ((U - 1 : ℕ) : ℤ) h1 h2 : UFloat U).toReal = 1 := by
    simp only [UFloat.toReal]
    push_cast
    rw [zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  exact le_antisymm h.1 (hone ▸ h.2 _ hone.le)

variable {u U : ℕ} {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem UFloat_isZero_true_eq {a : UFloat U} (h : a.isZero = true) : a = .zero := by
  cases a with
  | zero => rfl
  | positive => simp [UFloat.isZero] at h

/-- **The prepared working chain**. The relational run of
`ApproxInput.prepare` has a result; every result `M₀` is valid, its decoded transitions are
`(U,n)`-close to those of the input (Lemma 7.12), and on every input edge its reward is
`(U,1)`-close to the shifted reward `r + c` and its duration is `1`. -/
theorem prepare_spec (I : ApproxInput u S) {order : List S} (complete : ∀ i, i ∈ order)
    (nodup : order.Nodup) (huU : u ≤ U) (hU : 2 ≤ U) :
    (ApproxInput.prepare (FloatArithmetic.relational U) (fun i => (I.row i).coeff) I.reward
      order).run.Nonempty ∧
    ∀ M ∈ (ApproxInput.prepare (FloatArithmetic.relational U) (fun i => (I.row i).coeff)
      I.reward order).run, ∃ hM : M.Valid,
      (∀ i j, UClose U (Fintype.card S) (I.toReal.P i j) ((M.toReal hM).P i j)) ∧
      (∀ i j, 0 < I.toReal.P i j →
        UClose U 1 ((I.reward i j : ℝ) + ((ApproxInput.maxReward I.reward order + 1 : ℚ) : ℝ))
          ((M.toReal hM).r i j) ∧ (M.toReal hM).d i j = 1) := by
  have hU1 : 1 ≤ U := by omega
  obtain ⟨hR0, hR⟩ := maxReward_spec I.reward complete
  set R := ApproxInput.maxReward I.reward order with hRdef
  have hshift : ∀ i j, (1 : ℝ) ≤ ((I.reward i j + (R + 1) : ℚ) : ℝ) := fun i j => by
    have := (abs_le.1 (hR i j)).1
    have : (1 : ℚ) ≤ I.reward i j + (R + 1) := by linarith
    exact_mod_cast this
  refine ⟨?_, fun M hM => ?_⟩
  · unfold ApproxInput.prepare
    obtain ⟨one, hone⟩ := roundsDown_exists (u := U) hU1 (x := ((1 : ℚ) : ℝ)) (by norm_num)
    refine setM_run_bind_nonempty ⟨one, hone⟩ fun one _ => ?_
    refine setM_run_bind_nonempty (run_tabulate_nonempty fun i _ => ?_) fun _ _ =>
      setM_run_pure_nonempty _
    refine setM_run_bind_nonempty (liftRow_spec (I.row i) huU complete nodup).1 fun lifted _ =>
      run_tabulate_nonempty fun j _ => ?_
    dsimp only
    split
    · exact setM_run_pure_nonempty _
    · exact setM_run_bind_nonempty (roundsDown_exists hU1 (by linarith [hshift i j]))
        fun _ _ => setM_run_pure_nonempty _
  · unfold ApproxInput.prepare at hM
    simp only [setM_mem_run_bind, setM_mem_run_pure] at hM
    obtain ⟨one, hone, rows, hrows, rfl⟩ := hM
    have hone' : one.toReal = 1 := by
      have h1 : UFloat.RoundsDown (((1 : ℚ) : ℝ)) one := hone
      rw [Rat.cast_one] at h1
      exact roundsDown_one hU1 h1
    have hrow := (mem_run_tabulate hrows).1
    simp only [setM_mem_run_bind] at hrow
    choose lifted hlifted hlrow using fun i => hrow i (complete i)
    have hentry : ∀ i j, (rows i j).1 = lifted i j ∧ ((lifted i j).isZero = false →
        UFloat.RoundsDown ((I.reward i j + (R + 1) : ℚ) : ℝ) (rows i j).2.1 ∧
          (rows i j).2.2 = one) := by
      intro i j
      have h := (mem_run_tabulate (hlrow i)).1 j (complete j)
      split at h
      · rename_i hz
        rw [setM_mem_run_pure] at h
        rw [h, UFloat_isZero_true_eq hz]
        exact ⟨rfl, by simp [UFloat.isZero]⟩
      · rename_i hz
        simp only [setM_mem_run_bind, setM_mem_run_pure] at h
        obtain ⟨rr, hrr, h⟩ := h
        rw [h]
        exact ⟨rfl, fun _ => ⟨hrr, rfl⟩⟩
    have hcoeff : ∀ i, (fun j => (rows i j).1) = lifted i := fun i => funext fun j => (hentry i j).1
    choose b hbcoeff hbbounds hbcl using fun i =>
      (liftRow_spec (I.row i) huU complete nodup).2 (lifted i) (hlifted i)
    have hvalid : ApproxChain.Valid
        (⟨fun i j => (rows i j).1, fun i j => (rows i j).2.1, fun i j => (rows i j).2.2⟩ :
          ApproxChain U S) := by
      refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
      · change 0 < UFloat.coeffSum (fun j => (rows i j).1)
        rw [hcoeff, ← hbcoeff]; exact (b i).sum_pos
      · change UClose U _ (UFloat.coeffSum (fun j => (rows i j).1)) 1
        rw [hcoeff, ← hbcoeff]; exact (b i).sum_close
      · change (rows i j).1.isZero = false at hij
        rw [(hentry i j).1] at hij
        obtain ⟨hr, hd⟩ := (hentry i j).2 hij
        refine ⟨?_, ?_⟩
        · exact (roundsDown_bounds hU (by linarith [hshift i j]) hr).2.2 (by linarith [hshift i j])
        · change 0 < (rows i j).2.2.toReal
          rw [hd, hone']; exact one_pos
    refine ⟨hvalid, fun i j => ?_, fun i j hij => ?_⟩
    · have hP : (ApproxChain.toReal _ hvalid).P i j = (b i).toDistr j := by
        change (rows i j).1.toReal / UFloat.coeffSum (fun j => (rows i j).1) = _
        rw [hcoeff, (hentry i j).1, ← hbcoeff]; rfl
      rw [hP]; exact hbcl i j
    · -- an input edge has a positive lifted coefficient
      have hpos : 0 < (b i).toDistr j := (uclose_pos_iff (hbcl i j)).1 hij
      have hlz : (lifted i j).isZero = false := by
        rw [UFloat_isZero_eq_false_iff, ← hbcoeff]
        exact (div_pos_iff_of_pos_right (b i).sum_pos).1 hpos
      obtain ⟨hr, hd⟩ := (hentry i j).2 hlz
      refine ⟨?_, ?_⟩
      · have := uclose_roundsDown hU (by linarith [hshift i j]) hr
        simpa [ApproxChain.toReal] using this
      · change (rows i j).2.2.toReal = 1
        rw [hd, hone']

end Prepare

/-! ### Logarithms, grids and the working precision -/

section Numerics

theorem le_two_pow_ceilLog₂ (x : ℚ) : x ≤ 2 ^ ApproxPrecision.ceilLog₂ x := by
  unfold ApproxPrecision.ceilLog₂
  split_ifs with h
  · simpa using h
  · push Not at h
    have hc : 1 < ⌈x⌉ := Int.lt_ceil.2 (by exact_mod_cast h)
    set k := ⌈x⌉.toNat - 1 with hk
    have hk1 : ((k + 1 : ℕ) : ℤ) = ⌈x⌉ := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ ⌈x⌉); omega
    have h1 : x ≤ ((k + 1 : ℕ) : ℚ) := by
      have := Int.le_ceil x; rw [← hk1] at this; exact_mod_cast this
    have h2 : k + 1 ≤ 2 ^ (k.log2 + 1) := Nat.lt_log2_self
    calc x ≤ ((k + 1 : ℕ) : ℚ) := h1
      _ ≤ ((2 ^ (k.log2 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      _ = _ := by push_cast; rfl

theorem ceilLog₂_le {x : ℚ} {k : ℕ} (h : x ≤ 2 ^ k) : ApproxPrecision.ceilLog₂ x ≤ k := by
  unfold ApproxPrecision.ceilLog₂
  split_ifs with h1
  · exact Nat.zero_le _
  · push Not at h1
    have hc : 1 < ⌈x⌉ := Int.lt_ceil.2 (by exact_mod_cast h1)
    have hc2 : ⌈x⌉ ≤ ((2 ^ k : ℕ) : ℤ) := Int.ceil_le.2 (by push_cast; exact h)
    have hk0 : ⌈x⌉.toNat - 1 ≠ 0 := by omega
    have : ⌈x⌉.toNat - 1 < 2 ^ k := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ ⌈x⌉)
      omega
    have := (Nat.log2_lt hk0).2 this
    omega

theorem floorTo_value (t : ℕ) (x : ℚ) :
    (ApproxDyadic.floorTo t x).value ≤ x ∧ x - 1 / 2 ^ t < (ApproxDyadic.floorTo t x).value := by
  simp only [ApproxDyadic.floorTo, ApproxDyadic.value]
  have hp : (0 : ℚ) < 2 ^ t := by positivity
  constructor
  · rw [div_le_iff₀ hp]; exact Int.floor_le _
  · rw [lt_div_iff₀ hp, sub_mul, one_div, inv_mul_cancel₀ hp.ne']
    linarith [Int.lt_floor_add_one (x * 2 ^ t)]

/-- `(2C)`-polynomials of the error budget, read in `ℝ`. -/
theorem totalError_cast {n : ℕ} (hn : 1 ≤ n) (C : ℚ) :
    ((ApproxPrecision.totalError n C : ℚ) : ℝ) =
      (16 * (n : ℝ) ^ 2 + 12) * C + (2 * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3)) +
        128 * (2 * C) * (n + 1) := by
  simp only [ApproxPrecision.totalError, ApproxPrecision.eliminationError,
    ApproxPrecision.terminalError]
  push_cast [Nat.cast_sub hn]
  ring

/-- The selected working precision is large enough for all bounds of the proof. -/
theorem working_spec {u n : ℕ} {C ε : ℚ} (hn : 1 ≤ n) (hC : 1 ≤ C) (hε : 0 < ε) :
    u ≤ ApproxPrecision.working u n C ε ∧ 1000 * n ^ 2 ≤ ApproxPrecision.working u n C ε ∧
      ((ApproxPrecision.totalError n C : ℚ) : ℝ) / 2 ^ ApproxPrecision.working u n C ε <
        (ε : ℝ) / 4 ∧
      (1 + gamma (ApproxPrecision.working u n C ε) (8 * n ^ 2)) ^ (4 * n) ≤ 2 := by
  set U := ApproxPrecision.working u n C ε with hUdef
  have h1 : u ≤ U := le_max_left _ _
  have h2 : 1000 * n ^ 2 ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : ApproxPrecision.ceilLog₂ (4 * ApproxPrecision.totalError n C / ε) + 1 ≤ U :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hU2 : 2 ≤ U := by nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · have hTE : 0 < ApproxPrecision.totalError n C := by
      simp only [ApproxPrecision.totalError, ApproxPrecision.eliminationError,
        ApproxPrecision.terminalError]
      have : (1 : ℚ) ≤ n := by exact_mod_cast hn
      positivity
    have hle := le_two_pow_ceilLog₂ (4 * ApproxPrecision.totalError n C / ε)
    rw [div_le_iff₀ hε] at hle
    have hpow : (2 : ℚ) ^ ApproxPrecision.ceilLog₂ (4 * ApproxPrecision.totalError n C / ε) * 2 ≤
        2 ^ U := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h3
    have hq : 4 * ApproxPrecision.totalError n C < ε * 2 ^ U := by
      have : 0 < ε * 2 ^ ApproxPrecision.ceilLog₂ (4 * ApproxPrecision.totalError n C / ε) := by
        positivity
      nlinarith
    have hq' : (4 : ℝ) * (ApproxPrecision.totalError n C : ℝ) < (ε : ℝ) * 2 ^ U := by
      exact_mod_cast hq
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · -- `256 n³ ≤ 2^U`
    have hn3 : n ^ 3 < 2 ^ (3 * n) := by
      rw [pow_mul']; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
    have hpow : 256 * n ^ 3 ≤ 2 ^ U := by
      calc 256 * n ^ 3 ≤ 2 ^ 8 * 2 ^ (3 * n) := by omega
        _ = 2 ^ (3 * n + 8) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hg := gamma_le (k := 8 * n ^ 2) hU2 (by nlinarith)
    have hg0 := gamma_nonneg hU2 (8 * n ^ 2)
    have hpowR : (256 : ℝ) * (n : ℝ) ^ 3 ≤ 2 ^ U := by exact_mod_cast hpow
    have h2U : (0 : ℝ) < 2 ^ U := by positivity
    have hk : ((4 * n : ℕ) : ℝ) * gamma U (8 * n ^ 2) ≤ 1 / 2 := by
      calc ((4 * n : ℕ) : ℝ) * gamma U (8 * n ^ 2)
          ≤ ((4 * n : ℕ) : ℝ) * (4 * ((8 * n ^ 2 : ℕ) : ℝ) / 2 ^ U) := by gcongr
        _ = 128 * (n : ℝ) ^ 3 / 2 ^ U := by push_cast; ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ h2U]; linarith
    have := one_add_pow_le hg0 (4 * n) hk
    linarith

end Numerics

/-! ### The shifted value -/

section Shifted

variable {u : ℕ} {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

/-- **The shifted-chain computation**: at the working precision
the relational run of `ApproxInput.shiftedValue` has a result, and every result is within `ε/4`
of `v + c`, where `v` is the value of the input chain and `c = R + 1` the reward shift. -/
theorem shiftedValue_spec (I : ApproxInput u S) (s : S) {order : List S}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) {ε : ℚ} (hε : 0 < ε) :
    (ApproxInput.shiftedValue (FloatArithmetic.relational (ApproxPrecision.working u
      (Fintype.card S) (2 * ApproxInput.maxReward I.reward order + 1) ε))
      (fun i => (I.row i).coeff) I.reward s order complete nodup).run.Nonempty ∧
    ∀ x ∈ (ApproxInput.shiftedValue (FloatArithmetic.relational (ApproxPrecision.working u
      (Fintype.card S) (2 * ApproxInput.maxReward I.reward order + 1) ε))
      (fun i => (I.row i).coeff) I.reward s order complete nodup).run,
      |x.toReal - (I.toReal.expectedMPR s + ((ApproxInput.maxReward I.reward order + 1 : ℚ) : ℝ))|
        < (ε : ℝ) / 4 := by
  set n := Fintype.card S with hn_def
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨s⟩
  obtain ⟨hR0, hR⟩ := maxReward_spec I.reward complete
  set R := ApproxInput.maxReward I.reward order with hRdef
  set Cq : ℚ := 2 * R + 1 with hCq
  have hC1 : 1 ≤ Cq := by rw [hCq]; linarith
  set U := ApproxPrecision.working u n Cq ε with hUdef
  obtain ⟨huU, hUn, hTE, hξ⟩ := working_spec (u := u) hn hC1 hε
  rw [← hUdef] at huU hUn hTE hξ
  have hU2 : 2 ≤ U := by nlinarith
  set C : ℝ := (Cq : ℝ) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; exact_mod_cast (zero_le_one.trans hC1)
  set c : ℝ := ((R + 1 : ℚ) : ℝ) with hc
  obtain ⟨hprep, hall⟩ := prepare_spec I complete nodup huU hU2
  set E := shiftChain I.toReal c with hE
  have hEv : E.expectedMPR s = I.toReal.expectedMPR s + c := expectedMPR_shiftChain _ _ _
  have hrE : ∀ i j, (1 : ℝ) ≤ E.r i j := fun i j => by
    have h := (abs_le.1 (hR i j)).1
    have : (1 : ℚ) ≤ I.reward i j + (R + 1) := by linarith
    have : (1 : ℝ) ≤ ((I.reward i j + (R + 1) : ℚ) : ℝ) := by exact_mod_cast this
    change (1 : ℝ) ≤ (I.reward i j : ℝ) + c * 1
    rw [mul_one, hc]; push_cast at this ⊢; linarith
  have hCE : ∀ i j, 0 < E.P i j → E.r i j / E.d i j ≤ C := fun i j _ => by
    have h := (abs_le.1 (hR i j)).2
    have : I.reward i j + (R + 1) ≤ Cq := by rw [hCq]; linarith
    have : ((I.reward i j + (R + 1) : ℚ) : ℝ) ≤ C := by rw [hCdef]; exact_mod_cast this
    change ((I.reward i j : ℝ) + c * 1) / 1 ≤ C
    rw [mul_one, div_one, hc]; push_cast at this ⊢; linarith
  have h2U : (0 : ℝ) < 2 ^ U := by positivity
  have hpowR : (1000 : ℝ) * (n : ℝ) ^ 2 < 2 ^ U := by exact_mod_cast precision_lt_two_pow hUn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ξ := gamma U (8 * n ^ 2) with hξdef
  -- the prepared chain against the exact shifted chain
  have key : ∀ M ∈ (ApproxInput.prepare (FloatArithmetic.relational U)
      (fun i => (I.row i).coeff) I.reward order).run, ∃ hM : M.Valid,
      |E.expectedMPR s - (M.toReal hM).expectedMPR s| ≤ (16 * (n : ℝ) ^ 2 + 8) * C / 2 ^ U ∧
      ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤
        (1 + ξ) ^ (2 + 4 * (n - n)) * C := by
    intro M hM
    obtain ⟨hM0, hP, hlab⟩ := hall M hM
    have hlab' : ∀ i j, 0 < E.P i j →
        UClose U 1 (E.r i j) ((M.toReal hM0).r i j) ∧ UClose U 1 (E.d i j) ((M.toReal hM0).d i j) :=
      fun i j h => by
        obtain ⟨h1, h2⟩ := hlab i j h
        refine ⟨?_, ?_⟩
        · change UClose U 1 ((I.reward i j : ℝ) + c * 1) _
          rw [mul_one]; exact h1
        · change UClose U 1 1 _
          rw [h2]; exact uclose_refl hU2 zero_le_one
    have hg1 := gamma_le (k := n) hU2 (by
      have : 4 * n ≤ 1000 * n ^ 2 := by nlinarith
      exact this.trans (precision_lt_two_pow hUn).le)
    have hg2 := gamma_le (k := 2 * 1) hU2 (by
      have : 4 * (2 * 1) ≤ 1000 * n ^ 2 := by nlinarith
      exact this.trans (precision_lt_two_pow hUn).le)
    have hη : 4 * (Fintype.card S : ℝ) * gamma U n ≤ 1 := by
      calc 4 * (Fintype.card S : ℝ) * gamma U n ≤ 4 * n * (4 * (n : ℝ) / 2 ^ U) := by
            gcongr
        _ = 16 * (n : ℝ) ^ 2 / 2 ^ U := by ring
        _ ≤ 1 := by rw [div_le_one h2U]; nlinarith
    have hv := abs_expectedMPR_sub_le_of_uclose E (M.toReal hM0) (t := n) (t' := 1) (C := C)
      (fun i j => hP i j) hlab' (fun i j _ => by linarith [hrE i j]) hCE hη s
    refine ⟨hM0, hv.trans ?_, fun i j h => ?_⟩
    · have hg0 := gamma_nonneg hU2 n
      calc (4 * (Fintype.card S : ℝ) * gamma U n + gamma U (2 * 1)) * C
          ≤ (4 * n * (4 * (n : ℝ) / 2 ^ U) + 4 * ((2 * 1 : ℕ) : ℝ) / 2 ^ U) * C := by
            gcongr
        _ = (16 * (n : ℝ) ^ 2 + 8) * C / 2 ^ U := by push_cast; ring
    · have hr := rate_le_of_uclose E (M.toReal hM0) hC0
        (fun i j h => (uclose_pos_iff (hP i j)).2 h) hlab' hCE i j h
      refine hr.trans ?_
      rw [Nat.sub_self, mul_zero, add_zero]
      have hg := gamma_mono hU2 (s := 1) (t := 8 * n ^ 2) (by nlinarith)
      have := gamma_nonneg hU2 1
      gcongr
  unfold ApproxInput.shiftedValue
  refine ⟨setM_run_bind_nonempty hprep fun M hM => ?_, fun x hx => ?_⟩
  · obtain ⟨hM0, -, hrate⟩ := key M hM
    exact (procedure_spec hC0 hUn hξ n S M hM0 s order complete nodup rfl le_rfl hrate).1
  · rw [setM_mem_run_bind] at hx
    obtain ⟨M, hM, hx⟩ := hx
    obtain ⟨hM0, hv0, hrate⟩ := key M hM
    have hproc := (procedure_spec hC0 hUn hξ n S M hM0 s order complete nodup rfl le_rfl
      hrate).2 x hx
    have hgt := gamma_le (k := 2 * n + 3) hU2 (by
      have : 4 * (2 * n + 3) ≤ 1000 * n ^ 2 := by nlinarith
      exact this.trans (precision_lt_two_pow hUn).le)
    have hTEc := totalError_cast hn Cq
    rw [← hEv]
    have hsum : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsum] at hproc
    have hfin : ((2 : ℝ) * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U) +
        gamma U (2 * n + 3) * (2 * C) + (16 * (n : ℝ) ^ 2 + 8) * C / 2 ^ U ≤
        ((ApproxPrecision.totalError n Cq : ℚ) : ℝ) / 2 ^ U := by
      rw [hTEc]
      have e1 : gamma U (2 * n + 3) * (2 * C) ≤ 4 * ((2 * n + 3 : ℕ) : ℝ) / 2 ^ U * (2 * C) :=
        mul_le_mul_of_nonneg_right hgt (by positivity)
      have e2 : 4 * ((2 * n + 3 : ℕ) : ℝ) / 2 ^ U * (2 * C) + (16 * (n : ℝ) ^ 2 + 8) * C / 2 ^ U ≤
          ((16 * (n : ℝ) ^ 2 + 12) * C + 128 * (2 * C) * (n + 1)) / 2 ^ U := by
        rw [div_mul_eq_mul_div, ← add_div]
        apply div_le_div_of_nonneg_right _ h2U.le
        push_cast
        nlinarith
      have e3 : ((2 : ℝ) * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3) / 2 ^ U) =
          (2 * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3)) / 2 ^ U := by ring
      rw [e3]
      have e4 : ((16 * (n : ℝ) ^ 2 + 12) * C + (2 * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 *
          (4 * n + 3)) + 128 * (2 * C) * (n + 1)) / 2 ^ U =
          (2 * n - 1) * (64 * (2 * C) * (n : ℝ) ^ 2 * (4 * n + 3)) / 2 ^ U +
            ((16 * (n : ℝ) ^ 2 + 12) * C + 128 * (2 * C) * (n + 1)) / 2 ^ U := by ring
      rw [e4]
      linarith
    calc |x.toReal - E.expectedMPR s|
        ≤ |x.toReal - (M.toReal hM0).expectedMPR s| +
          |E.expectedMPR s - (M.toReal hM0).expectedMPR s| := by
          rw [abs_sub_comm (E.expectedMPR s)]; exact abs_sub_le _ _ _
      _ ≤ _ := add_le_add hproc hv0
      _ ≤ _ := by rw [add_assoc] at hfin ⊢; linarith
      _ < (ε : ℝ) / 4 := hTE

end Shifted

/-! ### Coarsening and sizes -/

section Output

/-- **The dyadic coarsening**: if the shifted value `v̄` is within
`ε/4` of `v + c`, every coarsened output lies strictly between `v` and `v + ε`, on the grid with
`t = ⌈log₂(16/ε)⌉` fractional bits. -/
theorem coarsen_spec {v vbar : ℝ} {c ε : ℚ} (hε : 0 < ε) (hclose : |vbar - (v + c)| < (ε : ℝ) / 4)
    {y : ApproxDyadic} (hy : ApproxDyadic.coarsen vbar c ε y) :
    v < (y.value : ℝ) ∧ (y.value : ℝ) < v + ε ∧
      y.fractionalBits = ApproxPrecision.ceilLog₂ (16 / ε) := by
  obtain ⟨z, hz1, hz2, rfl⟩ := hy
  set t := ApproxPrecision.ceilLog₂ (16 / ε) with ht
  have htt : (16 : ℚ) / ε ≤ 2 ^ t := le_two_pow_ceilLog₂ _
  have hp : (0 : ℚ) < 2 ^ t := by positivity
  have hh : (1 : ℚ) / 2 ^ t ≤ ε / 16 := by
    rw [div_le_iff₀ hp]; rw [div_le_iff₀ hε] at htt; linarith
  have hp3 : (2 : ℚ) ^ (t + 3) = 8 * 2 ^ t := by rw [pow_add]; ring
  -- the three coarsened terms
  set a : ℚ := (⟨z, t + 3⟩ : ApproxDyadic).value with ha
  have ha' : a = z / (8 * 2 ^ t) := by rw [ha, ApproxDyadic.value, hp3]
  have hpR : (0 : ℝ) < 2 ^ (t + 3) := by positivity
  have haR : (a : ℝ) = z / 2 ^ (t + 3) := by
    rw [ha']; push_cast; rw [pow_add]; ring
  have ha1 : (a : ℝ) ≤ vbar := by
    rw [haR, div_le_iff₀ hpR]; exact hz1
  have ha2 : vbar - 1 / (8 * 2 ^ t) < (a : ℝ) := by
    rw [haR, show (8 : ℝ) * 2 ^ t = 2 ^ (t + 3) by rw [pow_add]; ring]
    rw [lt_div_iff₀ hpR, sub_mul, one_div, inv_mul_cancel₀ hpR.ne']
    linarith
  obtain ⟨hb1, hb2⟩ := floorTo_value (t + 3) (ε / 2)
  obtain ⟨hc1, hc2⟩ := floorTo_value (t + 3) c
  rw [hp3] at hb2 hc2
  set X := a + (ApproxDyadic.floorTo (t + 3) (ε / 2)).value -
    (ApproxDyadic.floorTo (t + 3) c).value with hX
  obtain ⟨hy1, hy2⟩ := floorTo_value t X
  have he : ((ε / 2 : ℚ) : ℝ) = (ε : ℝ) / 2 := by push_cast; ring
  have k1 := (Rat.cast_lt (K := ℝ)).2 hy2
  have k1' := (Rat.cast_le (K := ℝ)).2 hy1
  have k2 := (Rat.cast_lt (K := ℝ)).2 hb2
  have k2' := (Rat.cast_le (K := ℝ)).2 hb1
  have k3 := (Rat.cast_lt (K := ℝ)).2 hc2
  have k3' := (Rat.cast_le (K := ℝ)).2 hc1
  have k4 := (Rat.cast_le (K := ℝ)).2 hh
  have hX' := congrArg (fun q : ℚ => (q : ℝ)) hX
  push_cast at k1 k1' k2 k2' k3 k3' k4 hX'
  have k5 : (1 : ℝ) / (8 * 2 ^ t) = 1 / 2 ^ t / 8 := by ring
  have hcl := abs_lt.1 hclose
  refine ⟨?_, ?_, rfl⟩
  · show v < ((ApproxDyadic.floorTo t X).value : ℝ)
    linarith
  · show ((ApproxDyadic.floorTo t X).value : ℝ) < v + ε
    linarith

theorem abs_le_two_pow_bitSize (q : ℚ) :
    |q| ≤ 2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize := by
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h1 : |q| ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by linarith)]
    have : |((q.num : ℤ) : ℚ)| = (q.num.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    nlinarith [Nat.cast_nonneg (α := ℚ) q.num.natAbs]
  have h2 : q.num.natAbs < 2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize := by
    refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [FOR.ExFOR.InputNumber.bitSize]; omega
  calc |q| ≤ (q.num.natAbs : ℚ) := h1
    _ ≤ ((2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize : ℕ) : ℚ) := by exact_mod_cast h2.le
    _ = _ := by push_cast; rfl

theorem inv_le_two_pow_bitSize {q : ℚ} (hq : 0 < q) :
    1 / q ≤ 2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize := by
  have hnum : (1 : ℚ) ≤ q.num := by exact_mod_cast Rat.num_pos.2 hq
  have h1 : 1 / q ≤ (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [one_div_div, div_le_iff₀ (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℚ) q.den]
  have h2 : q.den < 2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize := by
    refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [FOR.ExFOR.InputNumber.bitSize]; omega
  calc 1 / q ≤ (q.den : ℚ) := h1
    _ ≤ ((2 ^ (FOR.ExFOR.InputNumber.binary q).bitSize : ℕ) : ℚ) := by exact_mod_cast h2.le
    _ = _ := by push_cast; rfl

theorem foldl_le {β : Type*} (g : ℚ → β → ℚ) {B : ℚ} (hg : ∀ C b, C ≤ B → g C b ≤ B) :
    ∀ (l : List β) (C0 : ℚ), C0 ≤ B → l.foldl g C0 ≤ B
  | [], _, h => h
  | a :: l, C0, h => foldl_le g hg l _ (hg C0 a h)

theorem maxReward_le {S : Type} [Fintype S] (reward : S → S → ℚ) (order : List S) {B : ℚ}
    (hB : 0 ≤ B) (h : ∀ i j, |reward i j| ≤ B) : ApproxInput.maxReward reward order ≤ B := by
  unfold ApproxInput.maxReward
  refine foldl_le _ (fun C i hC => ?_) order 0 hB
  exact foldl_le _ (fun C j hC => max_le hC (h i j)) order C hC

end Output

/-- **Lemma 7.13**. -/
theorem lemma_7_13 : Statements.lemma_7_13_stmt := by
  refine ⟨1000, 2, ?_⟩
  intro S _ _ _ _ u I s order complete ε nodup hε hε1 L
  set n := Fintype.card S with hn_def
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨s⟩
  obtain ⟨hR0, hR⟩ := maxReward_spec I.reward complete
  set R := ApproxInput.maxReward I.reward order with hRdef
  -- size facts
  have hbits : ∀ i j, (FOR.ExFOR.InputNumber.binary (I.reward i j)).bitSize ≤ I.bitSize := by
    intro i j
    have h1 := Finset.single_le_sum (f := fun j => ((I.row i).coeff j).payloadBits +
      (FOR.ExFOR.InputNumber.binary (I.reward i j)).bitSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, (((I.row i).coeff j).payloadBits +
      (FOR.ExFOR.InputNumber.binary (I.reward i j)).bitSize)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    unfold ApproxInput.bitSize
    omega
  have hnL : n ≤ L := by simp only [L, ApproxInput.bitSize]; omega
  have huL : u ≤ L := by simp only [L, ApproxInput.bitSize]; omega
  have hL1 : 1 ≤ L := by omega
  have hBL : I.bitSize ≤ L := by simp only [L]; omega
  have hεL' : (FOR.ExFOR.InputNumber.binary ε).bitSize ≤ L := by simp only [L]; omega
  set P : ℚ := 2 ^ L with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hpowmono : ∀ {a b : ℕ}, a ≤ b → (2 : ℚ) ^ a ≤ 2 ^ b := fun h =>
    pow_le_pow_right₀ (by norm_num) h
  have hRP : R ≤ P := maxReward_le I.reward order (by positivity) fun i j =>
    (abs_le_two_pow_bitSize _).trans (hpowmono ((hbits i j).trans hBL))
  have hεP : 1 / ε ≤ P := (inv_le_two_pow_bitSize hε).trans (hpowmono hεL')
  have hmP : ((n : ℚ) + 1) ≤ P := by
    have : n + 1 ≤ 2 ^ L := (Nat.add_le_add_right hnL 1).trans Nat.lt_two_pow_self
    have : ((n + 1 : ℕ) : ℚ) ≤ ((2 ^ L : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this; exact this
  have hnR : (1 : ℚ) ≤ n := by exact_mod_cast hn
  -- the value of the input chain lies in `[-R, R]`
  have hv := I.toReal.expectedMPR_mem_Icc' s (a := -(R : ℝ)) (b := R) fun i j _ => by
    have h := abs_le.1 (hR i j)
    change -(R : ℝ) * 1 ≤ (I.reward i j : ℝ) ∧ (I.reward i j : ℝ) ≤ (R : ℝ) * 1
    rw [mul_one, mul_one]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hL2 : ∀ k : ℕ, k ≤ 6 * L + 16 → k ≤ 1000 * (L + 1) ^ 2 := fun k hk => by nlinarith
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · -- the working precision is polynomial
    unfold ApproxPrecision.working
    refine max_le (huL.trans (by nlinarith)) (max_le (by nlinarith) (max_le ?_ ?_))
    · refine hL2 _ (Nat.add_le_add_right (ceilLog₂_le (k := 6 * L + 15) ?_) 1)
      have hTE : ApproxPrecision.totalError n (2 * R + 1) ≤ 2048 * ((n : ℚ) + 1) ^ 4 * (2 * R + 1) := by
        simp only [ApproxPrecision.totalError, ApproxPrecision.eliminationError,
          ApproxPrecision.terminalError]
        push_cast [Nat.cast_sub hn]
        have hC : (0 : ℚ) ≤ 2 * R + 1 := by linarith
        have hpoly : (16 * (n : ℚ) ^ 2 + 12) + ((n : ℚ) - 1) * (64 * 2 * n ^ 2 * (4 * n + 3)) +
            n * (64 * 2 * n ^ 2 * (4 * n + 3)) + 128 * 2 * (n + 1) ≤ 2048 * ((n : ℚ) + 1) ^ 4 := by
          nlinarith [sq_nonneg (n : ℚ), mul_pos (by linarith : (0 : ℚ) < n) (by linarith : (0 : ℚ) < n)]
        nlinarith [mul_le_mul_of_nonneg_right hpoly hC]
      have hC : 2 * R + 1 ≤ 4 * P := by linarith
      have hm4 : ((n : ℚ) + 1) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by positivity) hmP 4
      have hTE0 : 0 ≤ ApproxPrecision.totalError n (2 * R + 1) := by
        simp only [ApproxPrecision.totalError, ApproxPrecision.eliminationError,
          ApproxPrecision.terminalError]
        positivity
      have hTE' : 4 * ApproxPrecision.totalError n (2 * R + 1) ≤ 4 * (2048 * P ^ 4 * (4 * P)) := by
        have : 2048 * ((n : ℚ) + 1) ^ 4 * (2 * R + 1) ≤ 2048 * P ^ 4 * (4 * P) := by gcongr
        linarith
      have hpow : (2 : ℚ) ^ (6 * L + 15) = 32768 * P ^ 6 := by
        rw [pow_add, mul_comm 6 L, pow_mul, ← hP]; norm_num; ring
      calc 4 * ApproxPrecision.totalError n (2 * R + 1) / ε
          = 4 * ApproxPrecision.totalError n (2 * R + 1) * (1 / ε) := by ring
        _ ≤ 4 * (2048 * P ^ 4 * (4 * P)) * P :=
            mul_le_mul hTE' hεP (by positivity) (by positivity)
        _ = 2 ^ (6 * L + 15) := by rw [hpow]; ring
    · refine hL2 _ ((ceilLog₂_le (k := 3 * L + 9) ?_).trans (by omega))
      have h4 : (((4 * n - 1 : ℕ)) : ℚ) ≤ 4 * ((n : ℚ) + 1) := by
        have : 4 * n - 1 ≤ 4 * (n + 1) := by omega
        exact_mod_cast this
      have hm2 : (n : ℚ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc 128 * (n : ℚ) ^ 2 * ((4 * n - 1 : ℕ) : ℚ) ≤ 128 * P ^ 2 * (4 * P) := by
            gcongr
            exact h4.trans (by linarith)
        _ = 2 ^ (3 * L + 9) := by rw [pow_add, mul_comm 3 L, pow_mul, ← hP]; norm_num; ring
  · -- an output exists
    obtain ⟨x, hx⟩ := (shiftedValue_spec I s complete nodup hε).1
    set t := ApproxPrecision.ceilLog₂ (16 / ε)
    refine ⟨ApproxDyadic.finish t ⌊x.toReal * (2 : ℝ) ^ (t + 3)⌋ (R + 1) ε, nodup, x, hx,
      ⌊x.toReal * (2 : ℝ) ^ (t + 3)⌋, Int.floor_le _, Int.lt_floor_add_one _, rfl⟩
  · obtain ⟨nodup', x, hx, hco⟩ := hy
    have hclose := (shiftedValue_spec I s complete nodup' hε).2 x hx
    obtain ⟨h1, h2, ht⟩ := coarsen_spec hε hclose hco
    refine ⟨h1.le, h2, ?_⟩
    -- the size of the output
    set t := ApproxPrecision.ceilLog₂ (16 / ε)
    have htL : t ≤ L + 4 := ceilLog₂_le (by
      calc 16 / ε = 16 * (1 / ε) := by ring
        _ ≤ 16 * P := by gcongr
        _ = 2 ^ (L + 4) := by rw [pow_add, ← hP]; norm_num; ring)
    have hval : |(y.value : ℝ)| ≤ R + 1 := by
      have : (ε : ℝ) < 1 := by exact_mod_cast hε1
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hval' : |y.value| ≤ R + 1 := by exact_mod_cast hval
    have hnum : (y.numerator.natAbs : ℚ) ≤ (R + 1) * 2 ^ t := by
      have hy : y.value * 2 ^ t = y.numerator := by
        rw [ApproxDyadic.value, ht]; field_simp
      have : |(y.numerator : ℚ)| ≤ (R + 1) * 2 ^ t := by
        rw [← hy, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ t)]
        gcongr
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have hnum' : y.numerator.natAbs < 2 ^ (2 * L + 6) := by
      have h2t : (2 : ℚ) ^ t ≤ 2 ^ (L + 4) := hpowmono htL
      have : (y.numerator.natAbs : ℚ) < ((2 ^ (2 * L + 6) : ℕ) : ℚ) := by
        calc (y.numerator.natAbs : ℚ) ≤ (R + 1) * 2 ^ t := hnum
          _ ≤ (P + 1) * 2 ^ (L + 4) := by gcongr
          _ < (2 * P) * (16 * P) * 2 := by rw [show (2 : ℚ) ^ (L + 4) = 16 * P by rw [pow_add, ← hP]; norm_num; ring]; nlinarith
          _ = ((2 ^ (2 * L + 6) : ℕ) : ℚ) := by
            push_cast; rw [pow_add, mul_comm 2 L, pow_mul, ← hP]; norm_num; ring
      exact_mod_cast this
    have hsize : y.numerator.natAbs.size ≤ 2 * L + 6 := Nat.size_le.2 hnum'
    unfold ApproxDyadic.bitSize
    rw [ht]
    nlinarith

end FMS.Sec7

end
