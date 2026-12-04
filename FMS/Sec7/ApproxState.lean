module

public import FMS.Sec7.ApproxElimCommon
public import FMS.Sec7.ApproxLoop
public import FMS.Sec5.StateElim
public import FMS.Statements.Sec7.ApproxElim

/-!
# Lemma 7.10: rounded state elimination

`lemma_7_10`. Write `M̂ = M.toReal hM` for the decoded
chain, `c(i,j)` for the stored coefficients and `A(i) = ∑ⱼ c(i,j)`, so that
`M̂.P i j = c(i,j) / A(i)`; `M̂.P z z = 0` means `c(z,z) = 0`. With
`X(i,j) = c(i,z) c(z,j) / A(z)` and `w(i,j) = c(i,j) + X(i,j)`, the exact elimination
`E = M̂.eliminateState z` has `E.P i j = w(i,j) / A(i)`, `∑ⱼ w(i,j) = A(i)` and
`E.r i j = (c(i,j) r(i,j) + X(i,j)(r(i,z) + r(z,j))) / w(i,j)` on its edges.

* **Entrywise bounds** (`eliminateState_spec`). As `A(z)` is `(u,n)`-close to one (the ANR of
  row `z`), the rounded detour weight `x = c(i,z) ⊗ c(z,j)` is `(u,n+1)`-close to `X(i,j)` and the
  provisional weight `q = c(i,j) ⊕ x` is `(u,n+2)`-close to `w(i,j)`. Normalising doubles the
  index (`uclose_normalize`), and the rounded division by the rounded row sum adds `2`
  (`uclose_normalize_rounded`): the decoded transitions are `(u,2n+6)`-close to `E.P`, and the new
  rows are ANRs (`anr_of_rounded`). The rounded label formula is `(u,2n+7)`-close to `E.r`
  (`stateLabel_uclose`, Proposition 7.7(iv)). The paper states `(u,8n²)` for both; for `n ≥ 2`,
  which holds here as `s ≠ z`, the indices above are smaller. `eliminateState_spec_eight`
  restates the bounds at index `8n²`, and `eliminateState_rounded_rate_le` bounds the edge rates
  of every rounded result by `(1 + Γ_u(8n²))² C`; Lemma 7.13 uses both.
* **Value** (`eliminateState_value`). `M̂` and `E` have the same value from `s` (Lemma 5.10); `E`
  keeps positive rewards and the rate bound (`eliminateState_r_pos`, `eliminateState_rate_le`);
  `abs_expectedMPR_sub_le_of_uclose` gives
  `|v - v'| ≤ (4nΓ_u(2n+6) + Γ_u(4n+14))C ≤ (32n² + 112n + 56)C 2^{-u} ≤ 64Cn²(4n+3) 2^{-u}`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS MarkovChain Finset

/-! ### The exact state elimination keeps positive rewards and the rate bound -/

section Exact

variable {S : Type} [Fintype S] [DecidableEq S] (M : MarkovChain S) (z : S) (hn : M.P z z = 0)

theorem eliminateState_edge {i j : {i // i ≠ z}} (h : 0 < (M.eliminateState z hn).P i j) :
    0 < M.P i j ∨ (0 < M.P i z ∧ 0 < M.P z j) := by
  change 0 < M.P i j + M.P i z * M.P z j at h
  by_contra! hc
  have h1 : M.P i j ≤ 0 := hc.1
  have h2 : M.P i z * M.P z j ≤ 0 := by
    rcases (M.P_nonneg i z).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le (hc.2 hp)
  linarith

/-- Exact state elimination keeps rewards positive on its edges. -/
theorem eliminateState_r_pos (hr : ∀ i j, 0 < M.P i j → 0 < M.r i j) :
    ∀ i j, 0 < (M.eliminateState z hn).P i j → 0 < (M.eliminateState z hn).r i j := by
  intro i j h
  change 0 < (M.P i j * M.r i j + (M.P i z * M.P z j) * (M.r i z + M.r z j)) /
    (M.P i j + M.P i z * M.P z j)
  have hden : 0 < M.P i j + M.P i z * M.P z j := h
  apply div_pos _ hden
  have hdir : 0 ≤ M.P i j * M.r i j := by
    rcases (M.P_nonneg i j).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · exact (mul_pos hp (hr i j hp)).le
  have hind : 0 ≤ (M.P i z * M.P z j) * (M.r i z + M.r z j) := by
    rcases (mul_nonneg (M.P_nonneg i z) (M.P_nonneg z j)).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · have h1 := pos_of_mul_pos_left hp (M.P_nonneg z j)
      have h2 := pos_of_mul_pos_right hp (M.P_nonneg i z)
      exact (mul_pos hp (add_pos (hr i z h1) (hr z j h2))).le
  rcases eliminateState_edge M z hn h with hp | ⟨h1, h2⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (hr i j hp)) hind
  · exact add_pos_of_nonneg_of_pos hdir (mul_pos (mul_pos h1 h2) (add_pos (hr i z h1) (hr z j h2)))

/-- Exact state elimination preserves an upper bound on the edge rates. -/
theorem eliminateState_rate_le {C : ℝ} (hC : ∀ i j, 0 < M.P i j → M.r i j / M.d i j ≤ C) :
    ∀ i j, 0 < (M.eliminateState z hn).P i j →
      (M.eliminateState z hn).r i j / (M.eliminateState z hn).d i j ≤ C := by
  intro i j h
  have hden : 0 < M.P i j + M.P i z * M.P z j := h
  change ((M.P i j * M.r i j + (M.P i z * M.P z j) * (M.r i z + M.r z j)) /
    (M.P i j + M.P i z * M.P z j)) / ((M.P i j * M.d i j + (M.P i z * M.P z j) *
    (M.d i z + M.d z j)) / (M.P i j + M.P i z * M.P z j)) ≤ C
  rw [div_div_div_cancel_right₀ hden.ne']
  have hd := (M.eliminateState z hn).d_pos i j h
  change 0 < (M.P i j * M.d i j + (M.P i z * M.P z j) * (M.d i z + M.d z j)) /
    (M.P i j + M.P i z * M.P z j) at hd
  have hD := (div_pos_iff_of_pos_right hden).1 hd
  rw [div_le_iff₀ hD]
  have hdir : M.P i j * M.r i j ≤ C * (M.P i j * M.d i j) := by
    rcases (M.P_nonneg i j).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · have := (div_le_iff₀ (M.d_pos i j hp)).1 (hC i j hp)
      nlinarith
  have hind : (M.P i z * M.P z j) * (M.r i z + M.r z j) ≤
      C * ((M.P i z * M.P z j) * (M.d i z + M.d z j)) := by
    rcases (mul_nonneg (M.P_nonneg i z) (M.P_nonneg z j)).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · have h1 := pos_of_mul_pos_left hp (M.P_nonneg z j)
      have h2 := pos_of_mul_pos_right hp (M.P_nonneg i z)
      have k1 := (div_le_iff₀ (M.d_pos i z h1)).1 (hC i z h1)
      have k2 := (div_le_iff₀ (M.d_pos z j h2)).1 (hC z j h2)
      nlinarith
  linarith

end Exact

/-! ### The surviving enumeration -/

section Survivors

variable {S : Type} [Fintype S] [DecidableEq S]

omit [Fintype S] in
theorem survivingOrder_nodup {order : List S} (nodup : order.Nodup) (z : S) :
    (MarkovChain.survivingOrder order z).Nodup := by
  unfold MarkovChain.survivingOrder
  apply List.Nodup.filterMap _ nodup
  intro a b j ha hb
  split at ha <;> split at hb <;> simp_all
  exact congrArg Subtype.val (ha.trans hb.symm)

theorem survivingOrder_sum {order : List S} (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    (z : S) (f : {i // i ≠ z} → ℝ) :
    ((MarkovChain.survivingOrder order z).map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset f (survivingOrder_nodup nodup z)]
  congr
  ext j
  simp [MarkovChain.mem_survivingOrder order complete z j]

end Survivors

/-! ### The rounded label formula -/

section Label

variable {S : Type} {u : ℕ}

theorem stateLabel_nonempty (M : ApproxChain u S) (hu : 1 ≤ u) (label : S → S → UFloat u)
    (z i j : S) (x q : UFloat u) :
    (SetM.run (M.stateLabel (FloatArithmetic.relational u) label z i j x q)).Nonempty := by
  unfold ApproxChain.stateLabel
  split
  · exact setM_run_pure_nonempty _
  · rename_i hq
    have hqpos : 0 < q.toReal := (UFloat_isZero_eq_false_iff q).1 (by simpa using hq)
    refine setM_run_bind_nonempty (exists_mem_run_mul hu _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_add hu _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_mul hu _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_add hu _ _) fun _ _ => ?_
    exact exists_mem_run_div hu _ hqpos

/-- The rounded label `((c ⊗ l) ⊕ (x ⊗ (l' ⊕ l''))) ⊘ q` of state elimination, with `x` and `q`
`(u,k)`- and `(u,k+1)`-close to `X` and `Q > 0`, is `(u,2k+5)`-close to
`(c l + X (l' + l'')) / Q`. -/
theorem stateLabel_uclose (M : ApproxChain u S) (hu : 2 ≤ u) (label : S → S → UFloat u)
    (z i j : S) {x q r : UFloat u} {k : ℕ} {X Q : ℝ} (hx : UClose u k X x.toReal)
    (hq : UClose u (k + 1) Q q.toReal) (hQ : 0 < Q)
    (hr : r ∈ SetM.run (M.stateLabel (FloatArithmetic.relational u) label z i j x q)) :
    UClose u (2 * k + 5) (((M.coeff i j).toReal * (label i j).toReal +
      X * ((label i z).toReal + (label z j).toReal)) / Q) r.toReal := by
  have hqpos : 0 < q.toReal := (uclose_pos_iff hq).1 hQ
  have hqz : q.isZero = false := (UFloat_isZero_eq_false_iff q).2 hqpos
  unfold ApproxChain.stateLabel at hr
  rw [hqz] at hr
  simp only [Bool.false_eq_true, ite_false, setM_mem_run_bind] at hr
  obtain ⟨direct, hdir, detour, hdet, indirect, hind, sum, hsum, hdiv⟩ := hr
  have h0 : ∀ a : UFloat u, UClose u 0 a.toReal a.toReal := fun a =>
    uclose_refl hu a.toReal_nonneg
  have h1 := (proposition_7_7_4 u 0 0 _ _ _ _ direct (h0 _) (h0 _)).2.2 hdir
  have h2 := (proposition_7_7_4 u 0 0 _ _ _ _ detour (h0 _) (h0 _)).1 hdet
  have h3 := (proposition_7_7_4 u _ _ _ _ _ _ indirect hx h2).2.2 hind
  have h4 := (proposition_7_7_4 u _ _ _ _ _ _ sum h1 h3).1 hsum
  have h5 := (proposition_7_7_4 u _ _ _ _ _ _ r h4 hq).2.1 hQ hdiv
  exact uclose_mono h5 (by omega)

end Label

/-! ### The rounded state elimination -/

section Rounded

variable {S : Type} [Fintype S] [DecidableEq S] {u : ℕ}

/-- **Rounded state elimination, entrywise** (the entrywise part of the proof of Lemma 7.10).

The relational run of `ApproxChain.eliminateState` has a result, and every result `M'` is a
valid working chain on `{i // i ≠ z}` such that, against the exact state elimination `E` of the
decoded chain: every decoded transition probability is `(u,2n+6)`-close to that of `E` (in
particular the supports agree), and on every edge of `E` the reward and the duration are
`(u,2n+7)`-close to those of `E`, where `n = card S`. -/
theorem eliminateState_spec (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hn : (M.toReal hM).P z z = 0)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    (M.eliminateState (FloatArithmetic.relational u) z order).run.Nonempty ∧
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run,
      ∃ hM' : M'.Valid,
        (∀ i j, UClose u (2 * Fintype.card S + 6)
          (((M.toReal hM).eliminateState z hn).P i j) ((M'.toReal hM').P i j)) ∧
        (∀ i j, 0 < ((M.toReal hM).eliminateState z hn).P i j →
          UClose u (2 * Fintype.card S + 7) (((M.toReal hM).eliminateState z hn).r i j)
            ((M'.toReal hM').r i j) ∧
          UClose u (2 * Fintype.card S + 7) (((M.toReal hM).eliminateState z hn).d i j)
            ((M'.toReal hM').d i j)) := by
  set Mh := M.toReal hM with hMh
  set E := Mh.eliminateState z hn with hE
  set n := Fintype.card S with hn_def
  have hu1 : 1 ≤ u := by omega
  set c : S → S → ℝ := fun i j => (M.coeff i j).toReal with hc_def
  set A : S → ℝ := fun i => UFloat.coeffSum (M.coeff i) with hA_def
  have hA : ∀ i, 0 < A i := hM.sum_pos
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => (M.coeff i j).toReal_nonneg
  have hczz : c z z = 0 := by
    have h : Mh.P z z = c z z / A z := rfl
    rw [hn] at h
    exact (div_eq_zero_iff.1 h.symm).resolve_right (hA z).ne'
  set X : S → S → ℝ := fun i j => c i z * c z j / A z with hX_def
  set w : S → S → ℝ := fun i j => c i j + X i j with hw_def
  have hX0 : ∀ i j, 0 ≤ X i j := fun i j =>
    div_nonneg (mul_nonneg (hc0 i z) (hc0 z j)) (hA z).le
  -- the exact elimination
  have hEP : ∀ i j : {i // i ≠ z}, E.P i j = w i j / A i := fun i j => by
    change c i j / A i + c i z / A i * (c z j / A z) = (c i j + c i z * c z j / A z) / A i
    have := (hA i).ne'
    have := (hA z).ne'
    field_simp
  have hwsum : ∀ i : {i // i ≠ z}, ∑ j : {i // i ≠ z}, w i j = A i := fun i => by
    have e1 : A i = ∑ k : {k // k ≠ z}, c i k + c i z := Sec5.sum_ne_add z (c i)
    have e2 : A z = ∑ k : {k // k ≠ z}, c z k + c z z := Sec5.sum_ne_add z (c z)
    rw [hczz, add_zero] at e2
    have hAz := (hA z).ne'
    calc ∑ j : {i // i ≠ z}, w i j
        = ∑ j : {i // i ≠ z}, c i j + c i z / A z * ∑ j : {i // i ≠ z}, c z j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hw_def, hX_def]
          ring
      _ = A i := by
          rw [← e2, div_mul_cancel₀ _ hAz]
          linarith
  have hEr : ∀ i j : {i // i ≠ z}, 0 < w i j →
      E.r i j = (c i j * (M.r i j).toReal + X i j * ((M.r i z).toReal + (M.r z j).toReal)) /
        w i j ∧
      E.d i j = (c i j * (M.d i j).toReal + X i j * ((M.d i z).toReal + (M.d z j).toReal)) /
        w i j := by
    intro i j hw
    have hAi := (hA i).ne'
    have hAz := (hA z).ne'
    have hden : c i j / A i + c i z / A i * (c z j / A z) = w i j / A i := by
      simp only [hw_def, hX_def]; field_simp
    constructor
    · change (c i j / A i * (M.r i j).toReal + c i z / A i * (c z j / A z) *
        ((M.r i z).toReal + (M.r z j).toReal)) / (c i j / A i + c i z / A i * (c z j / A z)) = _
      rw [hden]
      have hnum : c i j / A i * (M.r i j).toReal + c i z / A i * (c z j / A z) *
          ((M.r i z).toReal + (M.r z j).toReal) =
          (c i j * (M.r i j).toReal + X i j * ((M.r i z).toReal + (M.r z j).toReal)) / A i := by
        simp only [hX_def]; field_simp
      rw [hnum, div_div_div_cancel_right₀ hAi]
    · change (c i j / A i * (M.d i j).toReal + c i z / A i * (c z j / A z) *
        ((M.d i z).toReal + (M.d z j).toReal)) / (c i j / A i + c i z / A i * (c z j / A z)) = _
      rw [hden]
      have hnum : c i j / A i * (M.d i j).toReal + c i z / A i * (c z j / A z) *
          ((M.d i z).toReal + (M.d z j).toReal) =
          (c i j * (M.d i j).toReal + X i j * ((M.d i z).toReal + (M.d z j).toReal)) / A i := by
        simp only [hX_def]; field_simp
      rw [hnum, div_div_div_cancel_right₀ hAi]
  -- the surviving enumeration
  set surv := MarkovChain.survivingOrder order z with hsurv_def
  have hsurv : ∀ j, j ∈ surv := MarkovChain.mem_survivingOrder order complete z
  have hsurv_len : surv.length = Fintype.card {i // i ≠ z} :=
    order_length hsurv (survivingOrder_nodup nodup z)
  -- the provisional weights
  have provFacts : ∀ (i : {i // i ≠ z}) (prov : {i // i ≠ z} → UFloat u × UFloat u),
      (∀ j : {i // i ≠ z}, UFloat.RoundedMul (M.coeff i z) (M.coeff z j) (prov j).1 ∧
        UFloat.RoundedAdd (M.coeff i j) (prov j).1 (prov j).2) →
      ∀ j : {i // i ≠ z}, UClose u (n + 1) (X i j) (prov j).1.toReal ∧
        UClose u (n + 2) (w i j) (prov j).2.toReal := by
    intro i prov hp j
    obtain ⟨hmul, hadd⟩ := hp j
    have k1 : UClose u (0 + n) (c i z * c z j / A z) (c i z * c z j / 1) :=
      uclose_div (uclose_refl hu (mul_nonneg (hc0 _ _) (hc0 _ _))) (hM.sum_close z) (hA z)
        one_pos
    rw [div_one, zero_add] at k1
    have k2 := (proposition_7_7_4 u 0 0 _ _ _ _ _ (uclose_refl hu (hc0 i z))
      (uclose_refl hu (hc0 z j))).2.2 hmul
    have hxc : UClose u (n + 1) (X i j) (prov j).1.toReal := proposition_7_7_2 _ _ _ _ _ _ k1 k2
    refine ⟨hxc, ?_⟩
    have := (proposition_7_7_4 u 0 (n + 1) _ _ _ _ _ (uclose_refl hu (hc0 i j)) hxc).1 hadd
    simpa using this
  have sumFacts : ∀ (i : {i // i ≠ z}) (prov : {i // i ≠ z} → UFloat u × UFloat u),
      (∀ j : {i // i ≠ z}, UClose u (n + 2) (w i j) (prov j).2.toReal) → ∀ T : UFloat u,
      UFloat.RoundedSum UFloat.RoundsDown (surv.map fun j => (prov j).2) T →
      0 < ∑ j, (prov j).2.toReal ∧ 0 < T.toReal := by
    intro i prov hq T hT
    have hqpos := (uclose_normalize hu hq (by rw [hwsum]; exact hA i)).1
    obtain ⟨-, hs2⟩ := roundedSum_bounds hu hT
    rw [List.map_map] at hs2
    rw [show ((surv.map ((fun x : UFloat u => x.toReal) ∘ fun j => (prov j).2)).sum) =
      ∑ j, (prov j).2.toReal from survivingOrder_sum complete nodup z _] at hs2
    refine ⟨hqpos, ?_⟩
    by_contra h
    have h0 : T.toReal = 0 := le_antisymm (not_lt.1 h) T.toReal_nonneg
    rw [h0, mul_zero] at hs2
    linarith
  constructor
  · -- a rounded result exists
    unfold ApproxChain.eliminateState
    refine setM_run_bind_nonempty (run_tabulate_nonempty fun i _ => ?_)
      fun _ _ => setM_run_pure_nonempty _
    refine setM_run_bind_nonempty (run_tabulate_nonempty fun j _ => ?_) fun prov hprov => ?_
    · refine setM_run_bind_nonempty (exists_mem_run_mul hu1 _ _) fun _ _ => ?_
      refine setM_run_bind_nonempty (exists_mem_run_add hu1 _ _) fun _ _ => ?_
      exact setM_run_pure_nonempty _
    have hp : ∀ j : {i // i ≠ z}, UFloat.RoundedMul (M.coeff i z) (M.coeff z j) (prov j).1 ∧
        UFloat.RoundedAdd (M.coeff i j) (prov j).1 (prov j).2 := by
      intro j
      have h := (mem_run_tabulate hprov).1 j (hsurv j)
      simp only [setM_mem_run_bind, setM_mem_run_pure] at h
      obtain ⟨x, hx, q, hq, he⟩ := h
      rw [he]
      exact ⟨hx, hq⟩
    refine setM_run_bind_nonempty (exists_mem_run_sum hu1 _) fun T hT => ?_
    have hTpos := (sumFacts i prov (fun j => (provFacts i prov hp j).2) T
      ((mem_run_sum _ _).1 hT)).2
    refine run_tabulate_nonempty fun j _ => ?_
    refine setM_run_bind_nonempty (exists_mem_run_div hu1 _ hTpos) fun _ _ => ?_
    refine setM_run_bind_nonempty (stateLabel_nonempty M hu1 _ _ _ _ _ _) fun _ _ => ?_
    refine setM_run_bind_nonempty (stateLabel_nonempty M hu1 _ _ _ _ _ _) fun _ _ => ?_
    exact setM_run_pure_nonempty _
  -- every rounded result
  intro M' hM'
  simp only [ApproxChain.eliminateState, setM_mem_run_bind, setM_mem_run_pure] at hM'
  obtain ⟨rows, hrows, rfl⟩ := hM'
  have rowFacts : ∀ i : {i // i ≠ z},
      0 < UFloat.coeffSum (fun j => (rows i j).1) ∧
      UClose u (Fintype.card {i // i ≠ z}) (UFloat.coeffSum (fun j => (rows i j).1)) 1 ∧
      (∀ j, UClose u (2 * n + 6) (E.P i j)
        ((rows i j).1.toReal / UFloat.coeffSum (fun j => (rows i j).1))) ∧
      (∀ j, 0 < E.P i j → UClose u (2 * n + 7) (E.r i j) (rows i j).2.1.toReal ∧
        UClose u (2 * n + 7) (E.d i j) (rows i j).2.2.toReal) ∧
      (∀ j, 0 < (rows i j).1.toReal → 0 < E.P i j) := by
    intro i
    have h := (mem_run_tabulate hrows).1 i (hsurv i)
    simp only [setM_mem_run_bind] at h
    obtain ⟨prov, hprov, T, hT, hrow⟩ := h
    have hp : ∀ j : {i // i ≠ z}, UFloat.RoundedMul (M.coeff i z) (M.coeff z j) (prov j).1 ∧
        UFloat.RoundedAdd (M.coeff i j) (prov j).1 (prov j).2 := by
      intro j
      have h := (mem_run_tabulate hprov).1 j (hsurv j)
      simp only [setM_mem_run_bind, setM_mem_run_pure] at h
      obtain ⟨x, hx, q, hq, he⟩ := h
      rw [he]
      exact ⟨hx, hq⟩
    have hpf := provFacts i prov hp
    have hT' := (mem_run_sum _ _).1 hT
    obtain ⟨hqpos, hTpos⟩ := sumFacts i prov (fun j => (hpf j).2) T hT'
    have hr : ∀ j, UFloat.RoundedDiv (prov j).2 T (rows i j).1 ∧
        (rows i j).2.1 ∈ SetM.run (M.stateLabel (FloatArithmetic.relational u) M.r z i j
          (prov j).1 (prov j).2) ∧
        (rows i j).2.2 ∈ SetM.run (M.stateLabel (FloatArithmetic.relational u) M.d z i j
          (prov j).1 (prov j).2) := by
      intro j
      have h := (mem_run_tabulate hrow).1 j (hsurv j)
      simp only [setM_mem_run_bind, setM_mem_run_pure] at h
      obtain ⟨p, hp, r, hr, d, hd, he⟩ := h
      rw [he]
      exact ⟨hp, hr, hd⟩
    have hb : ∀ j, UFloat.RoundsDown ((prov j).2.toReal / T.toReal) (rows i j).1 :=
      fun j => (hr j).1.2
    have hxs : ((surv.map fun j => (prov j).2).map UFloat.toReal).sum =
        ∑ j, (prov j).2.toReal := by
      rw [List.map_map]
      exact survivingOrder_sum complete nodup z _
    obtain ⟨-, hBpos, hBclose⟩ := anr_of_rounded hu (fun j => (prov j).2.toReal_nonneg) hqpos
      hxs hT' hb (N := Fintype.card {i // i ≠ z}) (by rw [List.length_map, hsurv_len])
      (Fintype.card_pos_iff.2 ⟨i⟩)
    obtain ⟨-, hnorm⟩ := uclose_normalize hu (fun j => (hpf j).2) (by rw [hwsum]; exact hA i)
    obtain ⟨-, hnorm2⟩ :=
      uclose_normalize_rounded hu (fun j => (prov j).2.toReal_nonneg) hqpos hTpos hb
    refine ⟨hBpos, hBclose, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hEP, ← hwsum i]
      exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (hnorm j) (hnorm2 j)) (by omega)
    · have hwpos : 0 < w i j := by
        rw [hEP] at hj
        exact (div_pos_iff_of_pos_right (hA i)).1 hj
      obtain ⟨er, ed⟩ := hEr i j hwpos
      rw [er, ed]
      exact ⟨uclose_mono (stateLabel_uclose M hu M.r z i j (hpf j).1 (hpf j).2 hwpos (hr j).2.1)
          (by omega),
        uclose_mono (stateLabel_uclose M hu M.d z i j (hpf j).1 (hpf j).2 hwpos (hr j).2.2)
          (by omega)⟩
    · have hqj : 0 < (prov j).2.toReal := by
        by_contra hneg
        have h0 : (prov j).2.toReal = 0 := le_antisymm (not_lt.1 hneg) (prov j).2.toReal_nonneg
        have h1 := hb j
        rw [h0, zero_div, roundsDown_zero_iff] at h1
        rw [h1] at hj
        exact lt_irrefl _ hj
      rw [hEP]
      exact div_pos ((uclose_pos_iff (hpf j).2).2 hqj) (hA i)
  have hEpos := eliminateState_r_pos Mh z hn (toReal_r_pos M hM)
  set M'' : ApproxChain u {i // i ≠ z} :=
    ⟨fun i j => (rows i j).1, fun i j => (rows i j).2.1, fun i j => (rows i j).2.2⟩ with hM''
  have hval : M''.Valid := by
    refine ⟨fun i => (rowFacts i).1, fun i => (rowFacts i).2.1, fun i j h => ?_⟩
    have hb : 0 < (rows i j).1.toReal := (UFloat_isZero_eq_false_iff _).1 h
    have hEij := (rowFacts i).2.2.2.2 j hb
    obtain ⟨hr, hd⟩ := (rowFacts i).2.2.2.1 j hEij
    exact ⟨(uclose_pos_iff hr).1 (hEpos i j hEij),
      (uclose_pos_iff hd).1 (E.d_pos i j hEij)⟩
  exact ⟨hval, fun i j => (rowFacts i).2.2.1 j, fun i j h => (rowFacts i).2.2.2.1 j h⟩

/-- **Non-emptiness**: the relational run of the rounded state elimination has a result. -/
theorem eliminateState_run_nonempty (M : ApproxChain u S) (hM : M.Valid) (z : S)
    (order : List S) (hu : 2 ≤ u) (hn : (M.toReal hM).P z z = 0)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    (M.eliminateState (FloatArithmetic.relational u) z order).run.Nonempty :=
  (eliminateState_spec M hM z order hu hn complete nodup).1

/-- **Validity**: every result of the rounded state elimination is a valid working chain (its
rows are ANRs and its labels are positive on its support). -/
theorem eliminateState_valid (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hn : (M.toReal hM).P z z = 0)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run, M'.Valid := by
  intro M' hrun
  obtain ⟨hM', -⟩ := (eliminateState_spec M hM z order hu hn complete nodup).2 M' hrun
  exact hM'

/-- **Support preservation**: every result of the rounded state elimination has the transition
support of the exact state elimination of the decoded chain. -/
theorem eliminateState_support (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hn : (M.toReal hM).P z z = 0)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
      ∀ i j, 0 < ((M.toReal hM).eliminateState z hn).P i j ↔ 0 < (M'.toReal hM').P i j := by
  intro M' hrun hM' i j
  obtain ⟨_, hP, -⟩ := (eliminateState_spec M hM z order hu hn complete nodup).2 M' hrun
  exact uclose_pos_iff (hP i j)

/-- **Rounded state elimination at the paper's index `8n²`**: for
every rounded result, the decoded transitions are `(u,8n²)`-close to those of the exact state
elimination `E`, and on the edges of `E` its rewards and durations are `(u,8n²)`-close to those
of `E`. Weakening of `eliminateState_spec`; a surviving state gives `n ≥ 2`. -/
theorem eliminateState_spec_eight (M : ApproxChain u S) (hM : M.Valid) (z : S) (order : List S)
    (hu : 2 ≤ u) (hn : (M.toReal hM).P z z = 0)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
        (∀ i j, UClose u (8 * Fintype.card S ^ 2)
          (((M.toReal hM).eliminateState z hn).P i j) ((M'.toReal hM').P i j)) ∧
        (∀ i j, 0 < ((M.toReal hM).eliminateState z hn).P i j →
          UClose u (8 * Fintype.card S ^ 2) (((M.toReal hM).eliminateState z hn).r i j)
            ((M'.toReal hM').r i j) ∧
          UClose u (8 * Fintype.card S ^ 2) (((M.toReal hM).eliminateState z hn).d i j)
            ((M'.toReal hM').d i j)) := by
  intro M' hrun hM'
  obtain ⟨_, hP, hlab⟩ := (eliminateState_spec M hM z order hu hn complete nodup).2 M' hrun
  have hidx : ∀ i : {i // i ≠ z}, 2 * Fintype.card S + 7 ≤ 8 * Fintype.card S ^ 2 := fun i => by
    have : 1 < Fintype.card S := Fintype.one_lt_card_iff.2 ⟨i.1, z, i.2⟩
    nlinarith
  exact ⟨fun i j => uclose_mono (hP i j) ((Nat.le_succ _).trans (hidx i)),
    fun i j h => ⟨uclose_mono (hlab i j h).1 (hidx i), uclose_mono (hlab i j h).2 (hidx i)⟩⟩

/-- **Edge rates after rounded state elimination.** If the decoded chain has edge rates at most
`C`, every rounded result has edge rates at most `(1 + Γ_u(8n²))² C`. -/
theorem eliminateState_rounded_rate_le (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (z : S)
    (order : List S) (hu : 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C)
    (hn : (M.toReal hM).P z z = 0) (complete : ∀ i, i ∈ order) (nodup : order.Nodup) :
    ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run, ∀ hM' : M'.Valid,
      ∀ i j, 0 < (M'.toReal hM').P i j →
        (M'.toReal hM').r i j / (M'.toReal hM').d i j ≤
          (1 + gamma u (8 * Fintype.card S ^ 2)) ^ 2 * C := by
  intro M' hrun hM'
  obtain ⟨hP, hlab⟩ := eliminateState_spec_eight M hM z order hu hn complete nodup M' hrun hM'
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  exact rate_le_of_uclose _ (M'.toReal hM') hC0.le
    (fun i j h => (uclose_pos_iff (hP i j)).2 h) hlab (eliminateState_rate_le _ z hn hC)

end Rounded

/-! ### The value bound -/

section Value

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {u : ℕ}

/-- **Lemma 7.10 with the paper's polynomial** `δ₁(n,C) = 64Cn²(4n+3)`: every rounded state
elimination changes the value from a surviving state by at most `64Cn²(4n+3) 2^{-u}`. -/
theorem eliminateState_value (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (s z : S)
    (hs : s ≠ z) (order : List S) (hu : 1000 * Fintype.card S ^ 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C)
    (hn : (M.toReal hM).P z z = 0) (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    {M' : ApproxChain u {i // i ≠ z}}
    (hrun : M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run)
    (hM' : M'.Valid) :
    |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR ⟨s, hs⟩| ≤
      64 * C * (Fintype.card S : ℝ) ^ 2 * (4 * Fintype.card S + 3) / 2 ^ u := by
  set n := Fintype.card S with hn_def
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨z⟩
  have hpow := precision_lt_two_pow hu
  have hu2 : 2 ≤ u := by nlinarith
  obtain ⟨hM'', hP, hlab⟩ :=
    (eliminateState_spec M hM z order hu2 hn complete nodup).2 M' hrun
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  have hval := Sec5.lemma_5_10 S (M.toReal hM) z hn ⟨s, hs⟩
  have hpowR : (1000 : ℝ) * (n : ℝ) ^ 2 < 2 ^ u := by exact_mod_cast hpow
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN : (Fintype.card {i // i ≠ z} : ℝ) ≤ n := by
    exact_mod_cast Fintype.card_subtype_le _
  have hN0 : (0 : ℝ) ≤ Fintype.card {i // i ≠ z} := Nat.cast_nonneg _
  have hg1 : gamma u (2 * n + 6) ≤ 4 * ((2 * n + 6 : ℕ) : ℝ) / 2 ^ u := gamma_le hu2 (by nlinarith)
  have hg2 : gamma u (2 * (2 * n + 7)) ≤ 4 * ((2 * (2 * n + 7) : ℕ) : ℝ) / 2 ^ u :=
    gamma_le hu2 (by nlinarith)
  have hg0 := gamma_nonneg hu2 (2 * n + 6)
  have h2u : (0 : ℝ) < 2 ^ u := by positivity
  have hη : 4 * (Fintype.card {i // i ≠ z} : ℝ) * gamma u (2 * n + 6) ≤ 1 := by
    calc 4 * (Fintype.card {i // i ≠ z} : ℝ) * gamma u (2 * n + 6)
        ≤ 4 * n * (4 * ((2 * n + 6 : ℕ) : ℝ) / 2 ^ u) := by gcongr
      _ = (32 * n ^ 2 + 96 * n) / 2 ^ u := by push_cast; ring
      _ ≤ 1 := by rw [div_le_one h2u]; nlinarith
  have hb := abs_expectedMPR_sub_le_of_uclose ((M.toReal hM).eliminateState z hn)
    (M'.toReal hM'') (t' := 2 * n + 7) hP hlab
    (eliminateState_r_pos _ z hn (toReal_r_pos M hM))
    (eliminateState_rate_le _ z hn hC) hη ⟨s, hs⟩
  rw [hval]
  calc _ ≤ (4 * (Fintype.card {i // i ≠ z} : ℝ) * gamma u (2 * n + 6) +
        gamma u (2 * (2 * n + 7))) * C := hb
    _ ≤ (4 * n * (4 * ((2 * n + 6 : ℕ) : ℝ) / 2 ^ u) +
        4 * ((2 * (2 * n + 7) : ℕ) : ℝ) / 2 ^ u) * C := by gcongr
    _ = (32 * n ^ 2 + 112 * n + 56) * C / 2 ^ u := by push_cast; ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ h2u.le
        have : (32 * n ^ 2 + 112 * n + 56 : ℝ) ≤ 64 * (n : ℝ) ^ 2 * (4 * n + 3) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hC0.le]

/-- **Lemma 7.10 with `ApproxPrecision.eliminationError`** for a rational rate bound `C`:
every rounded state elimination changes the value from a surviving state by at most
`eliminationError n C · 2^{-u}`, where `n = card S`. -/
theorem eliminateState_value_eliminationError (M : ApproxChain u S) (hM : M.Valid) (C : ℚ)
    (s z : S) (hs : s ≠ z) (order : List S) (hu : 1000 * Fintype.card S ^ 2 ≤ u)
    (hC : ∀ i j, 0 < (M.toReal hM).P i j →
      (M.toReal hM).r i j / (M.toReal hM).d i j ≤ (C : ℝ))
    (hn : (M.toReal hM).P z z = 0) (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    {M' : ApproxChain u {i // i ≠ z}}
    (hrun : M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run)
    (hM' : M'.Valid) :
    |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR ⟨s, hs⟩| ≤
      (ApproxPrecision.eliminationError (Fintype.card S) C : ℝ) / 2 ^ u := by
  rw [eliminationError_cast]
  exact eliminateState_value M hM C s z hs order hu hC hn complete nodup hrun hM'

end Value

/-- **Lemma 7.10** (State Elimination). -/
theorem lemma_7_10 : Statements.lemma_7_10_stmt := by
  refine ⟨256, 3, ?_⟩
  intro S _ _ _ _ u M hM C s z hs order hu hC hn complete nodup
  have hn1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨z⟩
  have hu2 : 2 ≤ u := by nlinarith [precision_lt_two_pow hu]
  obtain ⟨hne, hall⟩ := eliminateState_spec M hM z order hu2 hn complete nodup
  refine ⟨hne, fun M' hrun => ?_⟩
  obtain ⟨hM', -, -⟩ := hall M' hrun
  refine ⟨hM', ?_⟩
  have hC0 : 0 < C := rate_bound_pos (M.toReal hM) (toReal_r_pos M hM) hC z
  refine (eliminateState_value M hM C s z hs order hu hC hn complete nodup hrun hM').trans ?_
  push_cast
  exact div_le_div_of_nonneg_right (eliminationError_le _ hC0.le) (by positivity)

end FMS.Sec7

end
