module

public import FMS.Sec7.ApproxElimCommon
public import FMS.Sec5.LoopElim
public import FMS.Statements.Sec7.ApproxElim

/-!
# Lemma 7.11: rounded loop elimination

`lemma_7_11`. Write `M̂ = M.toReal hM` for the decoded
chain, `aⱼ` for the stored coefficients of row `z`, `A = ∑ⱼ aⱼ` and `A' = ∑_{j≠z} aⱼ`, so that
`M̂.P z j = aⱼ / A`. The exact loop elimination `E = M̂.eliminateLoop z` has `E.P z j = aⱼ / A'`
for `j ≠ z` and `E.r z j = r(z,j) + (a_z / A') r(z,z)`; the other rows are those of `M̂`.

* **Entrywise bounds** (`eliminateLoop_spec`). The rounded exit sum `T` is `(u,m)`-close to `A'`
  (`m < n` its length). The new coefficients are `aⱼ ⊘ T`, so their exact normalisation is
  `(u,2)`-close to `aⱼ / A'` whatever `T` is (`uclose_normalize_rounded`); and they form an ANR
  (`anr_of_rounded`). The label `r(z,j) ⊕ ((a_z ⊗ r(z,z)) ⊘ T)` is `(u,m+3)`-close, hence
  `(u,n+2)`-close, to `E.r z j` by Proposition 7.7(iv). These indices are sharper than the
  paper's `(u,6n+2)` and `(u,3n+3)`; the paper's normalisation step loses nothing here because
  the decoded probabilities are exact ratios of the stored coefficients.
  `eliminateLoop_spec_eight` restates the bounds at the paper's index `8n²`, and
  `eliminateLoop_rounded_rate_le` bounds the edge rates of every rounded result by
  `(1 + Γ_u(8n²))² C` (`rate_le_of_uclose`); Lemma 7.13 uses both.
* **Value** (`eliminateLoop_value`). `M̂` and `E` have the same value (Lemma 5.13); `E` keeps
  positive rewards and the rate bound `C` (`eliminateLoop_r_pos`, `eliminateLoop_rate_le`); the
  value comparison `abs_expectedMPR_sub_le_of_uclose` gives
  `|v - v'| ≤ (4nΓ_u(2) + Γ_u(2n+4))C ≤ (40n+16)C 2^{-u} ≤ 64Cn²(4n+3) 2^{-u}`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS MarkovChain Finset

/-! ### The exact loop elimination keeps positive rewards and the rate bound -/

section Exact

variable {S : Type} [Fintype S] [DecidableEq S] (M : MarkovChain S) (z : S)
  (hloop : 0 < M.P z z) (hexit : M.P z z < 1)

/-- The edges and labels of the exact loop elimination. -/
theorem eliminateLoop_edge_cases {i j : S} (h : 0 < (M.eliminateLoop z hloop hexit).P i j) :
    (i ≠ z ∧ 0 < M.P i j ∧ (M.eliminateLoop z hloop hexit).r i j = M.r i j ∧
      (M.eliminateLoop z hloop hexit).d i j = M.d i j) ∨
    (i = z ∧ j ≠ z ∧ 0 < M.P z j ∧
      (M.eliminateLoop z hloop hexit).r z j = M.r z j + M.P z z / M.exitProb z * M.r z z ∧
      (M.eliminateLoop z hloop hexit).d z j = M.d z j + M.P z z / M.exitProb z * M.d z z) := by
  by_cases hi : i = z
  · subst hi
    right
    rw [Sec5.loopElim_P_self] at h
    have hq := Sec5.exitProb_pos (M := M) (n := i) hexit
    split_ifs at h with hj
    · exact absurd h (lt_irrefl _)
    · have hp : 0 < M.P i j := (div_pos_iff_of_pos_right hq).1 h
      refine ⟨rfl, hj, hp, ?_, ?_⟩ <;>
        simp [Sec5.loopElim_r, Sec5.loopElim_d, loopElimLabel, hj, hp.ne']
  · left
    rw [Sec5.loopElim_P_of_ne hi] at h
    exact ⟨hi, h, Sec5.loopElimLabel_of_ne _ hi j, Sec5.loopElimLabel_of_ne _ hi j⟩

/-- Exact loop elimination keeps rewards positive on its edges. -/
theorem eliminateLoop_r_pos (hr : ∀ i j, 0 < M.P i j → 0 < M.r i j) :
    ∀ i j, 0 < (M.eliminateLoop z hloop hexit).P i j →
      0 < (M.eliminateLoop z hloop hexit).r i j := by
  intro i j h
  rcases eliminateLoop_edge_cases M z hloop hexit h with
    ⟨-, hp, hr', -⟩ | ⟨rfl, -, hp, hr', -⟩
  · rw [hr']; exact hr i j hp
  · rw [hr']
    have hq := Sec5.exitProb_pos (M := M) (n := i) hexit
    exact add_pos (hr i j hp) (mul_pos (div_pos hloop hq) (hr i i hloop))

/-- Exact loop elimination preserves an upper bound on the edge rates. -/
theorem eliminateLoop_rate_le {C : ℝ} (hC : ∀ i j, 0 < M.P i j → M.r i j / M.d i j ≤ C) :
    ∀ i j, 0 < (M.eliminateLoop z hloop hexit).P i j →
      (M.eliminateLoop z hloop hexit).r i j / (M.eliminateLoop z hloop hexit).d i j ≤ C := by
  intro i j h
  rcases eliminateLoop_edge_cases M z hloop hexit h with
    ⟨-, hp, hr', hd'⟩ | ⟨rfl, -, hp, hr', hd'⟩
  · rw [hr', hd']; exact hC i j hp
  · rw [hr', hd']
    have hq := Sec5.exitProb_pos (M := M) (n := i) hexit
    have hα : 0 < M.P i i / M.exitProb i := div_pos hloop hq
    have h1 := (div_le_iff₀ (M.d_pos i j hp)).1 (hC i j hp)
    have h2 := (div_le_iff₀ (M.d_pos i i hloop)).1 (hC i i hloop)
    have hD : 0 < M.d i j + M.P i i / M.exitProb i * M.d i i :=
      add_pos (M.d_pos i j hp) (mul_pos hα (M.d_pos i i hloop))
    rw [div_le_iff₀ hD]
    nlinarith

end Exact

/-! ### Enumerations -/

section Order

variable {S : Type} [Fintype S] [DecidableEq S]

theorem order_length {order : List S} (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    order.length = Fintype.card S := by
  rw [← List.toFinset_card_of_nodup nodup]
  congr
  ext i
  simp [complete i]

theorem exits_length_lt {order : List S} (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    (z : S) : (order.filter fun j => decide (j ≠ z)).length < Fintype.card S := by
  rw [← order_length complete nodup, List.length_filter_lt_length_iff_exists]
  exact ⟨z, complete z, by simp⟩

theorem exits_sum {order : List S} (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    (z : S) (f : S → ℝ) :
    ((order.filter fun j => decide (j ≠ z)).map f).sum = ∑ j, if j = z then 0 else f j := by
  rw [← List.sum_toFinset f (nodup.filter _)]
  have : (order.filter fun j => decide (j ≠ z)).toFinset = Finset.univ.filter (· ≠ z) := by
    ext j
    simp [complete j]
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j = z <;> simp [h]

end Order

/-! ### The rounded loop elimination -/

section Rounded

variable {S : Type} [Fintype S] [DecidableEq S] {u : ℕ}

/-- **Rounded loop elimination, entrywise** (the entrywise part of the proof of Lemma 7.11).

The relational run of `ApproxChain.eliminateLoop` has a result, and every result `M'` is a
valid working chain such that, against the exact loop elimination `E` of the decoded chain:
every decoded transition probability is `(u,2)`-close to that of `E` (in particular the
supports agree), and on every edge of `E` the reward and the duration are `(u,n+2)`-close to
those of `E`, where `n = card S`. -/
theorem eliminateLoop_spec (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    (M.eliminateLoop (FloatArithmetic.relational u) z order).run.Nonempty ∧
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run,
      ∃ hM' : M'.Valid,
        (∀ i j, UClose u 2 (((M.toReal hM).eliminateLoop z hloop hexit).P i j)
          ((M'.toReal hM').P i j)) ∧
        (∀ i j, 0 < ((M.toReal hM).eliminateLoop z hloop hexit).P i j →
          UClose u (Fintype.card S + 2) (((M.toReal hM).eliminateLoop z hloop hexit).r i j)
            ((M'.toReal hM').r i j) ∧
          UClose u (Fintype.card S + 2) (((M.toReal hM).eliminateLoop z hloop hexit).d i j)
            ((M'.toReal hM').d i j)) := by
  set Mh := M.toReal hM with hMh
  set E := Mh.eliminateLoop z hloop hexit with hE
  have hu1 : 1 ≤ u := by omega
  set a : S → ℝ := fun j => (M.coeff z j).toReal with ha_def
  set A := UFloat.coeffSum (M.coeff z) with hA_def
  have hApos : 0 < A := hM.sum_pos z
  have hAsum : A = ∑ j, a j := rfl
  set a' : S → ℝ := fun j => if j = z then 0 else a j with ha'_def
  have ha'0 : ∀ j, 0 ≤ a' j := fun j => by
    simp only [ha'_def]; split_ifs
    · exact le_rfl
    · exact (M.coeff z j).toReal_nonneg
  have hsum_a' : ∑ j, a' j = A - a z := by
    have : ∀ j, a' j = a j - if j = z then a j else 0 := fun j => by
      simp only [ha'_def]; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hAsum]
  have hPzz : Mh.P z z = a z / A := rfl
  have haz : a z < A := by
    have := hexit
    rw [hPzz, div_lt_one hApos] at this
    exact this
  have hA' : 0 < ∑ j, a' j := by rw [hsum_a']; linarith
  set exits := order.filter fun j => decide (j ≠ z) with hexits
  set xs := exits.map (M.coeff z) with hxs_def
  have hxs : (xs.map UFloat.toReal).sum = ∑ j, a' j := by
    rw [hxs_def, List.map_map]
    exact exits_sum complete nodup z a
  have hlen : xs.length < Fintype.card S := by
    rw [hxs_def, List.length_map]; exact exits_length_lt complete nodup z
  have hT : ∀ T, T ∈ SetM.run (FloatArithmetic.sum (FloatArithmetic.relational u).add xs) →
      0 < T.toReal ∧ UClose u xs.length (∑ j, a' j) T.toReal := by
    intro T hTm
    obtain ⟨hs1, hs2⟩ := roundedSum_bounds hu ((mem_run_sum xs T).1 hTm)
    rw [hxs] at hs1 hs2
    have hGl := one_le_G_pow hu xs.length
    have hTpos : 0 < T.toReal := by
      by_contra h
      have h0 : T.toReal = 0 := le_antisymm (not_lt.1 h) T.toReal_nonneg
      rw [h0, mul_zero] at hs2
      linarith
    exact ⟨hTpos, uclose_iff.2 ⟨hu, hA'.le, hTpos.le, hs2, by nlinarith⟩⟩
  -- the exact elimination
  have hexitP : Mh.exitProb z = (∑ j, a' j) / A := by
    rw [Mh.exitProb_eq, hPzz, hsum_a']
    field_simp
  have hEP : ∀ j, E.P z j = a' j / ∑ k, a' k := fun j => by
    rw [hE, Sec5.loopElim_P_self, hexitP]
    simp only [ha'_def]
    split_ifs with hj
    · simp
    · change (a j / A) / ((∑ k, a' k) / A) = a j / ∑ k, a' k
      rw [div_div_div_cancel_right₀ hApos.ne']
  have hEr : ∀ j, j ≠ z → 0 < a j →
      E.r z j = (M.r z j).toReal + a z * (M.r z z).toReal / ∑ k, a' k ∧
      E.d z j = (M.d z j).toReal + a z * (M.d z z).toReal / ∑ k, a' k := by
    intro j hj hpos
    have hp : Mh.P z j ≠ 0 := (div_pos hpos hApos).ne'
    have hα : Mh.P z z / Mh.exitProb z = a z / ∑ k, a' k := by
      rw [hexitP, hPzz, div_div_div_cancel_right₀ hApos.ne']
    constructor
    · rw [hE, Sec5.loopElim_r]
      simp only [loopElimLabel, ne_eq, not_true_eq_false, ite_false, hj, hp, or_self, ite_false,
        hα]
      show (M.r z j).toReal + (a z / ∑ k, a' k) * (M.r z z).toReal = _
      ring
    · rw [hE, Sec5.loopElim_d]
      simp only [loopElimLabel, ne_eq, not_true_eq_false, ite_false, hj, hp, or_self, ite_false,
        hα]
      show (M.d z j).toReal + (a z / ∑ k, a' k) * (M.d z z).toReal = _
      ring
  constructor
  · -- a rounded result exists
    unfold ApproxChain.eliminateLoop
    refine setM_run_bind_nonempty (exists_mem_run_sum hu1 _) fun T hTm => ?_
    have hTpos := (hT T hTm).1
    refine setM_run_bind_nonempty (exists_mem_run_mul hu1 _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_div hu1 _ hTpos) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_mul hu1 _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_div hu1 _ hTpos) fun _ _ => ?_
    refine setM_run_bind_nonempty (run_tabulate_nonempty fun j _ => ?_)
      fun _ _ => setM_run_pure_nonempty _
    split
    · exact setM_run_pure_nonempty _
    · refine setM_run_bind_nonempty (exists_mem_run_div hu1 _ hTpos) fun _ _ => ?_
      refine setM_run_bind_nonempty (exists_mem_run_add hu1 _ _) fun _ _ => ?_
      refine setM_run_bind_nonempty (exists_mem_run_add hu1 _ _) fun _ _ => ?_
      exact setM_run_pure_nonempty _
  -- every rounded result
  intro M' hM'
  simp only [ApproxChain.eliminateLoop, setM_mem_run_bind, setM_mem_run_pure] at hM'
  obtain ⟨T, hTm, pr, hpr, rew, hrew, pd, hpd, dur, hdur, upd, hupd, rfl⟩ := hM'
  obtain ⟨hTpos, hTclose⟩ := hT T hTm
  obtain ⟨hupd1, hupd2⟩ := mem_run_tabulate hupd
  have hzu : upd z = (UFloat.zero, UFloat.zero, UFloat.zero) := hupd2 z (by simp)
  have hcase : ∀ j, j ≠ z →
      (a j = 0 ∧ upd j = (UFloat.zero, UFloat.zero, UFloat.zero)) ∨
      (0 < a j ∧ UFloat.RoundedDiv (M.coeff z j) T (upd j).1 ∧
        UFloat.RoundedAdd (M.r z j) rew (upd j).2.1 ∧
        UFloat.RoundedAdd (M.d z j) dur (upd j).2.2) := by
    intro j hj
    have hm := hupd1 j (by simp [complete j, hj])
    by_cases h0 : (M.coeff z j).isZero = true
    · rw [ite_eq_left h0] at hm
      exact Or.inl ⟨(UFloat_isZero_eq_true_iff _).1 h0, hm⟩
    · rw [ite_eq_right h0] at hm
      simp only [setM_mem_run_bind, setM_mem_run_pure] at hm
      obtain ⟨b, hb, r, hr, d, hd, heq⟩ := hm
      refine Or.inr ⟨(UFloat_isZero_eq_false_iff _).1 (by simpa using h0), ?_⟩
      rw [heq]
      exact ⟨hb, hr, hd⟩
  set b : S → UFloat u := fun j => (upd j).1 with hb_def
  have hb : ∀ j, UFloat.RoundsDown (a' j / T.toReal) (b j) := by
    intro j
    by_cases hj : j = z
    · subst hj
      simp only [hb_def, hzu, ha'_def, ite_true, zero_div]
      exact (roundsDown_zero_iff _).2 rfl
    · rcases hcase j hj with ⟨h0, he⟩ | ⟨-, hd, -, -⟩
      · simp only [hb_def, he, ha'_def, hj, ite_false, h0, zero_div]
        exact (roundsDown_zero_iff _).2 rfl
      · simp only [ha'_def, hj, ite_false]
        exact hd.2
  obtain ⟨-, hBpos, hBclose⟩ := anr_of_rounded hu ha'0 hA' hxs ((mem_run_sum xs T).1 hTm) hb
    (N := Fintype.card S) hlen.le (by omega)
  -- the rows of `M'`
  set M'' : ApproxChain u S :=
    ⟨fun i j => if i = z then (upd j).1 else M.coeff i j,
      fun i j => if i = z then (upd j).2.1 else M.r i j,
      fun i j => if i = z then (upd j).2.2 else M.d i j⟩ with hM''
  have hrow : ∀ i, M''.coeff i = if i = z then b else M.coeff i := fun i => by
    funext j; by_cases hi : i = z <;> simp [hM'', hi, hb_def]
  -- labels of `M'` on its support
  have hlab : ∀ j, j ≠ z → 0 < a j →
      UClose u (Fintype.card S + 2) (E.r z j) (upd j).2.1.toReal ∧
      UClose u (Fintype.card S + 2) (E.d z j) (upd j).2.2.toReal := by
    intro j hj hpos
    rcases hcase j hj with ⟨h0, -⟩ | ⟨-, -, hr, hd⟩
    · exact absurd h0 hpos.ne'
    obtain ⟨hEr1, hEd1⟩ := hEr j hj hpos
    have hidx : max 0 (1 + xs.length + 1) + 1 ≤ Fintype.card S + 2 := by omega
    have hcz : UClose u 0 (a z) (M.coeff z z).toReal := uclose_refl hu (M.coeff z z).toReal_nonneg
    constructor
    · have h1 := (proposition_7_7_4 u 0 0 _ _ _ _ pr hcz
        (uclose_refl hu (M.r z z).toReal_nonneg)).2.2 hpr
      have h2 := (proposition_7_7_4 u _ _ _ _ _ _ rew h1 hTclose).2.1 hA' hrew
      have h3 := (proposition_7_7_4 u 0 _ _ _ _ _ _
        (uclose_refl hu (M.r z j).toReal_nonneg) h2).1 hr
      rw [hEr1]
      exact uclose_mono h3 hidx
    · have h1 := (proposition_7_7_4 u 0 0 _ _ _ _ pd hcz
        (uclose_refl hu (M.d z z).toReal_nonneg)).2.2 hpd
      have h2 := (proposition_7_7_4 u _ _ _ _ _ _ dur h1 hTclose).2.1 hA' hdur
      have h3 := (proposition_7_7_4 u 0 _ _ _ _ _ _
        (uclose_refl hu (M.d z j).toReal_nonneg) h2).1 hd
      rw [hEd1]
      exact uclose_mono h3 hidx
  -- validity
  have hval : M''.Valid := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j h => ?_⟩
    · rw [hrow]; split_ifs
      · exact hBpos
      · exact hM.sum_pos i
    · rw [hrow]; split_ifs
      · exact hBclose
      · exact hM.sum_close i
    · by_cases hi : i = z
      · subst hi
        have hbj : 0 < (b j).toReal := by
          have : (M''.coeff i j) = b j := by rw [hrow, ite_eq_left rfl]
          rw [← this]; exact (UFloat_isZero_eq_false_iff _).1 h
        have hj : j ≠ i := by
          rintro rfl
          simp [hb_def, hzu, UFloat.toReal] at hbj
        rcases hcase j hj with ⟨-, he⟩ | ⟨hpos, -, hr, hd⟩
        · simp [hb_def, he, UFloat.toReal] at hbj
        · have hp := hM.labels_pos i j ((UFloat_isZero_eq_false_iff _).2 hpos)
          simp only [hM'', ite_true]
          exact ⟨(roundsDown_bounds hu (add_nonneg (M.r i j).toReal_nonneg rew.toReal_nonneg)
              hr).2.2 (add_pos_of_pos_of_nonneg hp.1 rew.toReal_nonneg),
            (roundsDown_bounds hu (add_nonneg (M.d i j).toReal_nonneg dur.toReal_nonneg)
              hd).2.2 (add_pos_of_pos_of_nonneg hp.2 dur.toReal_nonneg)⟩
      · have : M''.coeff i j = M.coeff i j := by rw [hrow, ite_eq_right hi]
        rw [this] at h
        simp only [hM'', hi, ite_false]
        exact hM.labels_pos i j h
  refine ⟨hval, fun i j => ?_, fun i j hij => ?_⟩
  · -- transitions
    change UClose u 2 (E.P i j) ((M''.coeff i j).toReal / UFloat.coeffSum (M''.coeff i))
    by_cases hi : i = z
    · subst hi
      rw [hrow, ite_eq_left rfl, hEP]
      exact (uclose_normalize_rounded hu ha'0 hA' hTpos hb).2 j
    · rw [hrow, ite_eq_right hi, hE, Sec5.loopElim_P_of_ne hi]
      exact uclose_refl hu ((M.toReal hM).P_nonneg i j)
  · -- labels
    change UClose u _ (E.r i j) (M''.r i j).toReal ∧ UClose u _ (E.d i j) (M''.d i j).toReal
    rcases eliminateLoop_edge_cases Mh z hloop hexit hij with
      ⟨hi, -, hr', hd'⟩ | ⟨rfl, hj, hp, -, -⟩
    · rw [hr', hd']
      simp only [hM'', hi, ite_false]
      exact ⟨uclose_refl hu (M.r i j).toReal_nonneg, uclose_refl hu (M.d i j).toReal_nonneg⟩
    · have hpos : 0 < a j := by
        have : Mh.P i j = a j / A := rfl
        rw [this] at hp
        exact (div_pos_iff_of_pos_right hApos).1 hp
      simp only [hM'', ite_true]
      exact hlab j hj hpos

/-- **Non-emptiness**: the relational run of the rounded loop elimination has a result. -/
theorem eliminateLoop_run_nonempty (M : ApproxChain u S) (hM : M.Valid) (z : S)
    (order : List S) (hu : 2 ≤ u) (hloop : 0 < (M.toReal hM).P z z)
    (hexit : (M.toReal hM).P z z < 1) (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    (M.eliminateLoop (FloatArithmetic.relational u) z order).run.Nonempty :=
  (eliminateLoop_spec M hM z order hu hloop hexit complete nodup).1

/-- **Validity**: every result of the rounded loop elimination is a valid working chain (its
rows are ANRs and its labels are positive on its support). -/
theorem eliminateLoop_valid (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run, M'.Valid := by
  intro M' hrun
  obtain ⟨hM', -⟩ := (eliminateLoop_spec M hM z order hu hloop hexit complete nodup).2 M' hrun
  exact hM'

/-- **Support preservation**: every result of the rounded loop elimination has the transition
support of the exact loop elimination of the decoded chain. -/
theorem eliminateLoop_support (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
      ∀ i j, 0 < ((M.toReal hM).eliminateLoop z hloop hexit).P i j ↔
        0 < (M'.toReal hM').P i j := by
  intro M' hrun hM' i j
  obtain ⟨_, hP, -⟩ := (eliminateLoop_spec M hM z order hu hloop hexit complete nodup).2 M' hrun
  exact uclose_pos_iff (hP i j)

/-- **Rounded loop elimination at the paper's index `8n²`**: for
every rounded result, the decoded transitions are `(u,8n²)`-close to those of the exact loop
elimination `E`, and on the edges of `E` its rewards and durations are `(u,8n²)`-close to those
of `E`. Weakening of `eliminateLoop_spec`. -/
theorem eliminateLoop_spec_eight (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
        (∀ i j, UClose u (8 * Fintype.card S ^ 2)
          (((M.toReal hM).eliminateLoop z hloop hexit).P i j) ((M'.toReal hM').P i j)) ∧
        (∀ i j, 0 < ((M.toReal hM).eliminateLoop z hloop hexit).P i j →
          UClose u (8 * Fintype.card S ^ 2)
            (((M.toReal hM).eliminateLoop z hloop hexit).r i j) ((M'.toReal hM').r i j) ∧
          UClose u (8 * Fintype.card S ^ 2)
            (((M.toReal hM).eliminateLoop z hloop hexit).d i j) ((M'.toReal hM').d i j)) := by
  intro M' hrun hM'
  obtain ⟨_, hP, hlab⟩ :=
    (eliminateLoop_spec M hM z order hu hloop hexit complete nodup).2 M' hrun
  have hn : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨z⟩
  have h1 : 2 ≤ 8 * Fintype.card S ^ 2 := by nlinarith
  have h2 : Fintype.card S + 2 ≤ 8 * Fintype.card S ^ 2 := by nlinarith
  exact ⟨fun i j => uclose_mono (hP i j) h1,
    fun i j h => ⟨uclose_mono (hlab i j h).1 h2, uclose_mono (hlab i j h).2 h2⟩⟩

/-- **Edge rates after rounded loop elimination.** If the decoded chain has edge rates at most
`C`, every rounded result has edge rates at most `(1 + Γ_u(8n²))² C`. -/
theorem eliminateLoop_rounded_rate_le (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (z : S)
    (order : List S) (hu : 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C)
    (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
      ∀ i j, 0 < (M'.toReal hM').P i j →
        (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤
          (1 + gamma u (8 * Fintype.card S ^ 2)) ^ 2 * C := by
  intro M' hrun hM'
  obtain ⟨hP, hlab⟩ :=
    eliminateLoop_spec_eight M hM z order hu hloop hexit complete nodup M' hrun hM'
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  exact rate_le_of_uclose _ (M'.toReal hM') hC0.le
    (fun i j h => (uclose_pos_iff (hP i j)).2 h) hlab (eliminateLoop_rate_le _ z hloop hexit hC)

end Rounded

/-! ### The value bound -/

section Value

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {u : ℕ}

/-- **Lemma 7.11 with the paper's polynomial** `δ₂(n,C) = 64Cn²(4n+3)`: every rounded loop
elimination changes the value from every state by at most `64Cn²(4n+3) 2^{-u}`. -/
theorem eliminateLoop_value (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (z : S)
    (order : List S) (hu : 1000 * Fintype.card S ^ 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C)
    (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) {M' : ApproxChain u S}
    (hrun : M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run)
    (hM' : M'.Valid) (s : S) :
    |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR s| ≤
      64 * C * (Fintype.card S : ℝ) ^ 2 * (4 * Fintype.card S + 3) / 2 ^ u := by
  set n := Fintype.card S with hn_def
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨z⟩
  have hpow := precision_lt_two_pow hu
  have hu2 : 2 ≤ u := by nlinarith
  obtain ⟨hM'', hP, hlab⟩ :=
    (eliminateLoop_spec M hM z order hu2 hloop hexit complete nodup).2 M' hrun
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  have hval := Sec5.lemma_5_13 S (M.toReal hM) z hloop hexit s
  have hpowR : (1000 : ℝ) * (n : ℝ) ^ 2 < 2 ^ u := by exact_mod_cast hpow
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg2 : gamma u 2 ≤ 4 * (2 : ℕ) / 2 ^ u := gamma_le hu2 (by nlinarith)
  have hgn : gamma u (2 * (n + 2)) ≤ 4 * ((2 * (n + 2) : ℕ) : ℝ) / 2 ^ u :=
    gamma_le hu2 (by nlinarith)
  have h2u : (0 : ℝ) < 2 ^ u := by positivity
  have hη : 4 * (n : ℝ) * gamma u 2 ≤ 1 := by
    calc 4 * (n : ℝ) * gamma u 2 ≤ 4 * n * (4 * (2 : ℕ) / 2 ^ u) := by gcongr
      _ = 32 * n / 2 ^ u := by push_cast; ring
      _ ≤ 1 := by rw [div_le_one h2u]; nlinarith
  have hb := abs_expectedMPR_sub_le_of_uclose ((M.toReal hM).eliminateLoop z hloop hexit)
    (M'.toReal hM'') (t' := n + 2) hP hlab
    (eliminateLoop_r_pos _ z hloop hexit (toReal_r_pos M hM))
    (eliminateLoop_rate_le _ z hloop hexit hC) hη s
  rw [hval]
  calc _ ≤ (4 * n * gamma u 2 + gamma u (2 * (n + 2))) * C := hb
    _ ≤ (4 * n * (4 * (2 : ℕ) / 2 ^ u) + 4 * ((2 * (n + 2) : ℕ) : ℝ) / 2 ^ u) * C := by
        gcongr
    _ = (40 * n + 16) * C / 2 ^ u := by push_cast; ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ h2u.le
        have : (40 * n + 16 : ℝ) ≤ 64 * (n : ℝ) ^ 2 * (4 * n + 3) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hC0.le]

/-- **Lemma 7.11 with `ApproxPrecision.eliminationError`** for a rational rate bound `C`:
every rounded loop elimination changes the value from every state by at most
`eliminationError n C · 2^{-u}`, where `n = card S`. -/
theorem eliminateLoop_value_eliminationError (M : ApproxChain u S) (hM : M.Valid) (C : ℚ)
    (z : S) (order : List S) (hu : 1000 * Fintype.card S ^ 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j →
      (M.toReal hM).r i j / (M.toReal hM).d i j ≤ (C : ℝ))
    (hloop : 0 < (M.toReal hM).P z z) (hexit : (M.toReal hM).P z z < 1)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) {M' : ApproxChain u S}
    (hrun : M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run)
    (hM' : M'.Valid) (s : S) :
    |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR s| ≤
      (ApproxPrecision.eliminationError (Fintype.card S) C : ℝ) / 2 ^ u := by
  rw [eliminationError_cast]
  exact eliminateLoop_value M hM C z order hu hC hloop hexit complete nodup hrun hM' s

end Value

/-- **Lemma 7.11** (Loop Elimination). -/
theorem lemma_7_11 : Statements.lemma_7_11_stmt := by
  refine ⟨256, 3, ?_⟩
  intro S _ _ _ _ u M hM C z order hu hC hloop hexit complete nodup
  have hn : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨z⟩
  have hu2 : 2 ≤ u := by nlinarith [precision_lt_two_pow hu]
  obtain ⟨hne, hall⟩ := eliminateLoop_spec M hM z order hu2 hloop hexit complete nodup
  refine ⟨hne, fun M' hrun => ?_⟩
  obtain ⟨hM', -, -⟩ := hall M' hrun
  refine ⟨hM', fun s => ?_⟩
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  refine (eliminateLoop_value M hM C z order hu hC hloop hexit complete nodup hrun hM' s).trans ?_
  push_cast
  exact div_le_div_of_nonneg_right (eliminationError_le _ hC0.le) (by positivity)

end FMS.Sec7

end
