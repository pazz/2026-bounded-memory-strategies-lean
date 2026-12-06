module

public import FMS.Sec7.ApproxElimCommon
public import FMS.Statements.Sec7.ApproxMC

/-!
# Lemma 7.12: working-precision ANR lift

`lemma_7_12`. Write `G = G u` for the base of the error
budget (`FMS/Sec7/Floats.lean`), so that `Γ_U(t) = G^t - 1`.

* **Upward rounding** (`roundsUp_exists`, `roundsUp_bounds`): every nonnegative real `x` has a
  least float `a ≥ x`, and every such `a` satisfies `x ≤ a ≤ G x`. A float is its own upward
  rounding (`roundsUp_eq_of_float`).
* **Upward sums** (`roundedSumUp_bounds`): a right-associated upward-rounded sum of `ℓ ≥ 1` floats
  satisfies `S ≤ S₊ ≤ G^{ℓ-1} S`; the innermost addition of zero is exact.
* **Widening** (`exists_widen`): a `u`-bit float is exactly a `U`-bit float for `u ≤ U`.
* **The lift** (`liftRow_spec`): with `S₊` the upward sum and `bⱼ = aⱼ ⊘ S₊` (rounded down),
  `pⱼ / G^m ≤ bⱼ ≤ pⱼ`, hence `B = ∑ bⱼ ∈ [G^{-m}, 1]`: `b` is a `U`-bit ANR and its normalised
  distribution is `(U,m)`-close to `p` (`m = card X`).
* **Exponents** (`liftRow_exponent`): a positive `bⱼ` lies in `[2^{-(K+2m)}, 1]` where `2^{-K}`
  bounds `aⱼ` from below (`K < 2^L` from the exponent of `aⱼ`), so its exponent `E` satisfies
  `0 ≤ E < U + K + 2m`, which has at most `3 (L + U + 1)` bits.
-/

@[expose] public section

namespace FMS.Sec7

open FMS Finset

/-! ### Upward rounding -/

section RoundsUp

variable {u : ℕ}

/-- The base `G u` is at most `2`. -/
theorem G_le_two {u : ℕ} (hu : 2 ≤ u) : G u ≤ 2 := by
  have h := two_zpow_le_half hu
  have h0 := two_zpow_pos u
  rw [G, div_le_iff₀ (by linarith)]
  linarith

/-- **Existence of upward rounding** for nonnegative reals, with the bound
`a ≤ (1 + 2^{1-u}) x`. -/
theorem roundsUp_exists_le (hu : 1 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    ∃ a : UFloat u, UFloat.RoundsUp x a ∧ a.toReal ≤ (1 + (2 : ℝ) ^ (1 - (u : ℤ))) * x := by
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨.zero, ⟨by simp [UFloat.toReal], fun b _ => ?_⟩, by simp [UFloat.toReal]⟩
    show (0 : ℝ) ≤ _
    exact b.toReal_nonneg
  set n := Int.log 2 x
  have h1 : (2 : ℝ) ^ n ≤ x := Int.zpow_log_le_self one_lt_two hpos
  have h2 : x < (2 : ℝ) ^ (n + 1) := Int.lt_zpow_succ_log_self one_lt_two x
  set e : ℤ := (u : ℤ) - 1 - n
  have hpe : 0 < (2 : ℝ) ^ e := by positivity
  set y := x * 2 ^ e
  have hy0 : 0 ≤ y := by positivity
  have hee : (2 : ℝ) ^ e * 2 ^ (-e) = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
  have hxy : x = y * 2 ^ (-e) := by simp only [y]; rw [mul_assoc, hee, mul_one]
  have hy1 : (2 : ℝ) ^ ((u : ℤ) - 1) ≤ y := by
    have : (2 : ℝ) ^ ((u : ℤ) - 1) = 2 ^ n * 2 ^ e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [this]; exact mul_le_mul_of_nonneg_right h1 hpe.le
  have hy2 : y < (2 : ℝ) ^ (u : ℤ) := by
    have : (2 : ℝ) ^ (u : ℤ) = 2 ^ (n + 1) * 2 ^ e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [this]; exact mul_lt_mul_of_pos_right h2 hpe
  have hcast1 : ((2 ^ (u - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((u : ℤ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; congr 1; omega
  have hcast2 : ((2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ (u : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
  set m := ⌈y⌉₊
  have hm1 : 2 ^ (u - 1) ≤ m := by
    have : ((2 ^ (u - 1) : ℕ) : ℝ) ≤ m := by rw [hcast1]; exact hy1.trans (Nat.le_ceil y)
    exact_mod_cast this
  have hm2 : m ≤ 2 ^ u := by
    apply Nat.ceil_le.2; rw [hcast2]; exact hy2.le
  have hym : y ≤ m := Nat.le_ceil y
  have hmy : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  -- the candidate has value `m 2^{-e}`
  obtain ⟨a, ha⟩ : ∃ a : UFloat u, a.toReal = (m : ℝ) * 2 ^ (-e) := by
    rcases hm2.lt_or_eq with hlt | heq
    · exact ⟨.positive m e hm1 hlt, rfl⟩
    · have hl : 2 ^ (u - 1) ≤ 2 ^ (u - 1) := le_rfl
      have hu' : 2 ^ (u - 1) < 2 ^ u := Nat.pow_lt_pow_right (by norm_num) (by omega)
      refine ⟨.positive (2 ^ (u - 1)) (e - 1) hl hu', ?_⟩
      simp only [UFloat.toReal]
      rw [heq, hcast1, hcast2, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; ring
  have hr : (2 : ℝ) ^ (1 - (u : ℤ)) * 2 ^ ((u : ℤ) - 1) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  refine ⟨a, ⟨?_, fun b hb => ?_⟩, ?_⟩
  · rw [ha, hxy]; exact mul_le_mul_of_nonneg_right hym (by positivity)
  · rw [ha]
    cases b with
    | zero => simp [UFloat.toReal] at hb; linarith
    | positive m' e' l' u' =>
      obtain ⟨hb1, hb2⟩ := UFloat_toReal_binade m' e' l' u' hu
      rcases lt_trichotomy e' e with hlt | heq | hgt
      · -- a smaller exponent: `b ≥ 2^{u-1-e'} ≥ 2^{u-e} ≥ m 2^{-e}`
        have k1 : (2 : ℝ) ^ ((u : ℤ) - e) ≤ 2 ^ ((u : ℤ) - 1 - e') :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have k2 : (m : ℝ) * 2 ^ (-e) ≤ 2 ^ ((u : ℤ) - e) := by
          rw [show (u : ℤ) - e = (u : ℤ) + -e by ring, zpow_add₀ two_ne_zero]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hcast2]; exact_mod_cast hm2
        linarith
      · subst heq
        simp only [UFloat.toReal] at hb ⊢
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : y ≤ (m' : ℝ) := by
          simp only [y]
          calc x * 2 ^ e ≤ (m' * 2 ^ (-e)) * 2 ^ e := mul_le_mul_of_nonneg_right hb hpe.le
            _ = m' := by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; simp
        exact_mod_cast Nat.ceil_le.2 this
      · -- a larger exponent: `b < 2^{u-e'} ≤ 2^{u-1-e} ≤ x`
        exfalso
        have k1 : (2 : ℝ) ^ ((u : ℤ) - e') ≤ 2 ^ ((u : ℤ) - 1 - e) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have k2 : (2 : ℝ) ^ ((u : ℤ) - 1 - e) = 2 ^ n := by congr 1; omega
        simp only [UFloat.toReal] at hb hb2
        linarith
  · rw [ha, hxy]
    have hpe' : (0 : ℝ) < 2 ^ (-e) := by positivity
    have : (m : ℝ) ≤ (1 + (2 : ℝ) ^ (1 - (u : ℤ))) * y := by
      have : 1 ≤ (2 : ℝ) ^ (1 - (u : ℤ)) * y := by
        rw [← hr]; exact mul_le_mul_of_nonneg_left hy1 (two_zpow_pos u).le
      linarith
    calc (m : ℝ) * 2 ^ (-e) ≤ ((1 + (2 : ℝ) ^ (1 - (u : ℤ))) * y) * 2 ^ (-e) :=
          mul_le_mul_of_nonneg_right this hpe'.le
      _ = _ := by ring

/-- **Existence of upward rounding** for nonnegative reals. -/
theorem roundsUp_exists (hu : 1 ≤ u) {x : ℝ} (hx : 0 ≤ x) : ∃ a : UFloat u, UFloat.RoundsUp x a :=
  (roundsUp_exists_le hu hx).imp fun _ h => h.1

/-- An upward-rounded result is within the factor `G u` of the exact value. -/
theorem roundsUp_bounds (hu : 2 ≤ u) {x : ℝ} (hx : 0 ≤ x) {c : UFloat u}
    (h : UFloat.RoundsUp x c) : x ≤ c.toReal ∧ c.toReal ≤ G u * x := by
  obtain ⟨a, ha, hle⟩ := roundsUp_exists_le (u := u) (by omega) hx
  refine ⟨h.1, (h.2 a ha.1).trans (hle.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (one_add_le_G hu) hx

/-- A float is its own upward rounding. -/
theorem roundsUp_eq_of_float {c b : UFloat u} (h : UFloat.RoundsUp b.toReal c) :
    c.toReal = b.toReal :=
  le_antisymm (h.2 b le_rfl) h.1

/-- The relational rounded sum with upward additions is `UFloat.RoundedSum UFloat.RoundsUp`. -/
theorem mem_run_sum_up : ∀ (xs : List (UFloat u)) (s : UFloat u),
    s ∈ SetM.run (FloatArithmetic.sum (FloatArithmetic.relational u).addUp xs) ↔
      UFloat.RoundedSum UFloat.RoundsUp xs s
  | [], s => by
    simp only [FloatArithmetic.sum, setM_mem_run_pure]
    constructor
    · rintro rfl; exact .nil
    · rintro ⟨⟩; rfl
  | a :: xs, s => by
    simp only [FloatArithmetic.sum, setM_mem_run_bind, mem_run_sum_up xs]
    constructor
    · rintro ⟨b, hb, hs⟩; exact .cons hb hs
    · rintro (_ | ⟨hb, hs⟩); exact ⟨_, hb, hs⟩

/-- Every upward rounded sum has a result. -/
theorem exists_roundedSum_up (hu : 1 ≤ u) :
    ∀ xs : List (UFloat u), ∃ s, UFloat.RoundedSum UFloat.RoundsUp xs s
  | [] => ⟨.zero, .nil⟩
  | a :: xs => by
    obtain ⟨b, hb⟩ := exists_roundedSum_up hu xs
    obtain ⟨c, hc⟩ := roundsUp_exists hu (add_nonneg a.toReal_nonneg b.toReal_nonneg)
    exact ⟨c, .cons hb hc⟩

/-- A right-associated upward-rounded sum of `ℓ` floats lies above the exact sum, within the
factor `G u ^ (ℓ - 1)`: the innermost addition of zero is exact. -/
theorem roundedSumUp_bounds (hu : 2 ≤ u) {xs : List (UFloat u)} {s : UFloat u}
    (h : UFloat.RoundedSum UFloat.RoundsUp xs s) :
    (xs.map UFloat.toReal).sum ≤ s.toReal ∧
      s.toReal ≤ G u ^ (xs.length - 1) * (xs.map UFloat.toReal).sum := by
  induction h with
  | nil => simp [UFloat.toReal]
  | @cons a b c xs hxs hc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ha := a.toReal_nonneg
    have hb := b.toReal_nonneg
    have hG := one_le_G hu
    obtain ⟨h1, h2⟩ := roundsUp_bounds hu (add_nonneg ha hb) hc
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    rcases xs with _ | ⟨x, xs⟩
    · cases hxs
      have : c.toReal = a.toReal := by
        have hc' : UFloat.RoundsUp a.toReal c := by simpa [UFloat.toReal] using hc
        exact roundsUp_eq_of_float hc'
      simp [this]
    · simp only [List.length_cons, Nat.add_sub_cancel] at ih2 ⊢
      have hK := one_le_G_pow hu xs.length
      have hS : 0 ≤ ((x :: xs).map UFloat.toReal).sum :=
        List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact y.toReal_nonneg)
      refine ⟨by linarith, ?_⟩
      rw [pow_succ]
      calc c.toReal ≤ G u * (a.toReal + b.toReal) := h2
        _ ≤ G u * (a.toReal + G u ^ xs.length * ((x :: xs).map UFloat.toReal).sum) := by gcongr
        _ ≤ G u * (G u ^ xs.length * (a.toReal + ((x :: xs).map UFloat.toReal).sum)) := by
          gcongr; nlinarith
        _ = _ := by ring

end RoundsUp

/-! ### Widening -/

/-- A `u`-bit float is exactly representable at every precision `U ≥ u`. -/
theorem exists_widen {u U : ℕ} (hu : 1 ≤ u) (huU : u ≤ U) (a : UFloat u) :
    ∃ b : UFloat U, b.toReal = a.toReal := by
  cases a with
  | zero => exact ⟨.zero, rfl⟩
  | positive m e h1 h2 =>
    have k1 : 2 ^ (U - 1) ≤ m * 2 ^ (U - u) := by
      calc 2 ^ (U - 1) = 2 ^ (u - 1) * 2 ^ (U - u) := by rw [← pow_add]; congr 1; omega
        _ ≤ m * 2 ^ (U - u) := Nat.mul_le_mul_right _ h1
    have k2 : m * 2 ^ (U - u) < 2 ^ U := by
      calc m * 2 ^ (U - u) < 2 ^ u * 2 ^ (U - u) :=
            Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
        _ = 2 ^ U := by rw [← pow_add]; congr 1; omega
    refine ⟨.positive (m * 2 ^ (U - u)) (e + (U - u : ℕ)) k1 k2, ?_⟩
    simp only [UFloat.toReal]
    push_cast
    rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg, zpow_neg, zpow_natCast]
    field_simp

/-! ### Sums along an enumeration -/

theorem list_sum_map_eq_sum {X : Type*} [Fintype X] [DecidableEq X] {order : List X}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) (f : X → ℝ) :
    (order.map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset f nodup]
  congr
  ext j
  simp [complete j]

theorem list_length_eq_card {X : Type*} [Fintype X] [DecidableEq X] {order : List X}
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) : order.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup nodup]
  congr
  ext i
  simp [complete i]

/-! ### The lift -/

section Lift

variable {X : Type} [Fintype X] [DecidableEq X] {u U : ℕ}

omit [Fintype X] in
/-- Unfolding a result of the relational `liftRow`. -/
theorem mem_run_liftRow {order : List X} {row : X → UFloat u} {w : X → UFloat U}
    (hw : w ∈ ((FloatArithmetic.relational U).liftRow order row).run) :
    ∃ widened : X → UFloat U, (∀ j ∈ order, (widened j).toReal = (row j).toReal) ∧
      ∃ upper : UFloat U, UFloat.RoundedSum UFloat.RoundsUp (order.map widened) upper ∧
        ∀ j ∈ order, UFloat.RoundedDiv (widened j) upper (w j) := by
  unfold FloatArithmetic.liftRow at hw
  simp only [setM_mem_run_bind] at hw
  obtain ⟨widened, hwid, upper, hup, hdiv⟩ := hw
  refine ⟨widened, fun j hj => (mem_run_tabulate hwid).1 j hj, upper,
    (mem_run_sum_up _ _).1 hup, fun j hj => (mem_run_tabulate hdiv).1 j hj⟩

/-- **Lemma 7.12, the lift.** For an ANR `a` at precision `u ≤ U` and an exhaustive,
duplicate-free enumeration, the relational lift has a result; every result is the coefficient
vector of a `U`-bit ANR whose coefficients satisfy `pⱼ / G^m ≤ bⱼ ≤ pⱼ` and whose normalised
distribution is `(U, m)`-close to `p = a.toDistr`, where `m = card X`. -/
theorem liftRow_spec (a : ANR u X) {order : List X} (huU : u ≤ U) (complete : ∀ i, i ∈ order)
    (nodup : order.Nodup) :
    ((FloatArithmetic.relational U).liftRow order a.coeff).run.Nonempty ∧
    ∀ w ∈ ((FloatArithmetic.relational U).liftRow order a.coeff).run,
      ∃ b : ANR U X, b.coeff = w ∧
        (∀ j, (b.coeff j).toReal ≤ a.toDistr j ∧
          a.toDistr j ≤ G U ^ Fintype.card X * (b.coeff j).toReal) ∧
        ∀ j, UClose U (Fintype.card X) (a.toDistr j) (b.toDistr j) := by
  have hu : 2 ≤ u := a.sum_close.1
  have hU : 2 ≤ U := hu.trans huU
  set S := UFloat.coeffSum a.coeff with hS
  have hSpos : 0 < S := a.sum_pos
  have hlen := list_length_eq_card complete nodup
  have hm : 1 ≤ Fintype.card X := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
    · exfalso
      have : IsEmpty X := Fintype.card_eq_zero_iff.1 h
      simp [hS, UFloat.coeffSum] at hSpos
    · exact h
  -- the upward sum of the widened coefficients
  have hupper : ∀ widened : X → UFloat U, (∀ j ∈ order, (widened j).toReal = (a.coeff j).toReal) →
      ∀ upper : UFloat U, UFloat.RoundedSum UFloat.RoundsUp (order.map widened) upper →
        S ≤ upper.toReal ∧ upper.toReal ≤ G U ^ (Fintype.card X - 1) * S := by
    intro widened hwid upper hup
    obtain ⟨h1, h2⟩ := roundedSumUp_bounds hU hup
    have hsum : ((order.map widened).map UFloat.toReal).sum = S := by
      rw [List.map_map]
      have e1 : order.map (UFloat.toReal ∘ widened) = order.map (fun j => (a.coeff j).toReal) :=
        List.map_congr_left (fun j hj => hwid j hj)
      rw [e1, list_sum_map_eq_sum complete nodup]
      rfl
    rw [hsum] at h1 h2
    rw [List.length_map, hlen] at h2
    exact ⟨h1, h2⟩
  refine ⟨?_, fun w hw => ?_⟩
  · -- non-emptiness
    unfold FloatArithmetic.liftRow
    refine setM_run_bind_nonempty
      (run_tabulate_nonempty fun j _ => exists_widen (by omega) huU (a.coeff j)) fun widened hwid => ?_
    have hwid' := (mem_run_tabulate hwid).1
    obtain ⟨upper, hup⟩ := exists_roundedSum_up (u := U) (by omega) (order.map widened)
    have hpos : 0 < upper.toReal := hSpos.trans_le (hupper widened hwid' upper hup).1
    exact setM_run_bind_nonempty ⟨upper, (mem_run_sum_up _ _).2 hup⟩ fun upper' hup' => by
      have hpos' : 0 < upper'.toReal :=
        hSpos.trans_le (hupper widened hwid' upper' ((mem_run_sum_up _ _).1 hup')).1
      exact run_tabulate_nonempty fun j _ => exists_mem_run_div (by omega) _ hpos'
  · obtain ⟨widened, hwid, upper, hup, hdiv⟩ := mem_run_liftRow hw
    obtain ⟨hS1, hS2⟩ := hupper widened hwid upper hup
    have hUpos : 0 < upper.toReal := hSpos.trans_le hS1
    set m := Fintype.card X
    have hG := one_le_G hU
    have hGm1 := one_le_G_pow hU (m - 1)
    have hGm : G U ^ m = G U * G U ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hp : ∀ j, a.toDistr j = (a.coeff j).toReal / S := fun j => rfl
    -- coefficient bounds
    have hb : ∀ j, (w j).toReal ≤ a.toDistr j ∧ a.toDistr j ≤ G U ^ m * (w j).toReal := by
      intro j
      have haj := (a.coeff j).toReal_nonneg
      obtain ⟨-, hd⟩ := hdiv j (complete j)
      rw [hwid j (complete j)] at hd
      obtain ⟨d1, d2, -⟩ := roundsDown_bounds hU (div_nonneg haj hUpos.le) hd
      rw [hp]
      constructor
      · exact d1.trans (div_le_div_of_nonneg_left haj hSpos hS1)
      · rw [div_le_iff₀ hSpos]
        rw [div_le_iff₀ hUpos] at d2
        calc (a.coeff j).toReal ≤ G U * (w j).toReal * upper.toReal := d2
          _ ≤ G U * (w j).toReal * (G U ^ (m - 1) * S) := by
              gcongr
              exact mul_nonneg (by linarith) (w j).toReal_nonneg
          _ = G U ^ m * (w j).toReal * S := by rw [hGm]; ring
    set B := UFloat.coeffSum w with hB
    have hpsum : ∑ j, a.toDistr j = 1 := a.toDistr.sum_eq_one
    have hB1 : B ≤ 1 := by
      rw [← hpsum]; exact Finset.sum_le_sum fun j _ => (hb j).1
    have hB2 : 1 ≤ G U ^ m * B := by
      rw [← hpsum, hB, UFloat.coeffSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hb j).2
    have hGm' := one_le_G_pow hU m
    have hBpos : 0 < B := by
      by_contra h
      have : B ≤ 0 := not_lt.1 h
      nlinarith
    let b : ANR U X :=
      { coeff := w
        sum_pos := hBpos
        sum_close := uclose_iff.2 ⟨hU, hBpos.le, zero_le_one, by linarith, by linarith⟩ }
    refine ⟨b, rfl, hb, fun j => ?_⟩
    have hq : b.toDistr j = (w j).toReal / B := rfl
    have hwj := (w j).toReal_nonneg
    have hpj := a.toDistr.nonneg j
    rw [hq]
    refine uclose_iff.2 ⟨hU, hpj, div_nonneg hwj hBpos.le, ?_, ?_⟩
    · calc a.toDistr j ≤ G U ^ m * (w j).toReal := (hb j).2
        _ ≤ G U ^ m * ((w j).toReal / B) := by
            gcongr; exact le_div_self hwj hBpos hB1
    · rw [div_le_iff₀ hBpos]
      calc (w j).toReal ≤ a.toDistr j := (hb j).1
        _ ≤ a.toDistr j * (G U ^ m * B) := le_mul_of_one_le_right hpj hB2
        _ = _ := by ring

end Lift

/-! ### Exponent bounds -/

section Exponent

/-- `HasExponentBits` as a strict bound on the exponent magnitude. -/
theorem hasExponentBits_of_lt {u bits : ℕ} {m : ℕ} {e : ℤ} {h1 : 2 ^ (u - 1) ≤ m}
    {h2 : m < 2 ^ u} (h : e.natAbs < 2 ^ bits) :
    (UFloat.positive m e h1 h2 : UFloat u).HasExponentBits bits :=
  Nat.size_le.2 h

/-- A positive `u`-bit float with exponent field `e` is at least `2^{-|e|}`. -/
theorem toReal_ge_two_zpow {u : ℕ} (hu : 1 ≤ u) (m : ℕ) (e : ℤ) (h1 : 2 ^ (u - 1) ≤ m)
    (h2 : m < 2 ^ u) :
    (2 : ℝ) ^ (-(e.natAbs : ℤ)) ≤ (UFloat.positive m e h1 h2 : UFloat u).toReal := by
  obtain ⟨hb, -⟩ := UFloat_toReal_binade m e h1 h2 hu
  refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hb
  have := Int.le_natAbs (a := -e)
  rw [Int.natAbs_neg] at this
  omega

/-- The exponent of a positive float in `[2^{-K}, 1]` at precision `U ≥ 1` lies in
`[U - 1, U + K)`. -/
theorem exponent_bounds {U : ℕ} (hU : 1 ≤ U) (m : ℕ) (E : ℤ) (h1 : 2 ^ (U - 1) ≤ m)
    (h2 : m < 2 ^ U) {K : ℤ} (hlo : (2 : ℝ) ^ (-K) ≤ (UFloat.positive m E h1 h2 : UFloat U).toReal)
    (hhi : (UFloat.positive m E h1 h2 : UFloat U).toReal ≤ 1) :
    (U : ℤ) - 1 ≤ E ∧ E < U + K := by
  obtain ⟨hb1, hb2⟩ := UFloat_toReal_binade m E h1 h2 hU
  constructor
  · by_contra h
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ ((U : ℤ) - 1 - E) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith
  · by_contra h
    have : (2 : ℝ) ^ ((U : ℤ) - E) ≤ 2 ^ (-K) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith

end Exponent

/-- **Lemma 7.12** (Working-precision ANR lift). -/
theorem lemma_7_12 : Statements.lemma_7_12_stmt := by
  refine ⟨3, 1, ?_⟩
  intro X _ _ u U a order huU complete nodup
  simp only
  set L := 1 + u + ∑ j, (a.coeff j).payloadBits with hL
  obtain ⟨hne, hall⟩ := liftRow_spec a huU complete nodup
  refine ⟨hne, fun w hw => ?_⟩
  obtain ⟨b, rfl, hb, hcl⟩ := hall w hw
  have hu : 2 ≤ u := a.sum_close.1
  have hU : 2 ≤ U := hu.trans huU
  refine ⟨b, rfl, fun j => uclose_pos_iff (hcl j), fun j => (hcl j).2.2.2, fun j => ?_⟩
  -- the exponent bound
  set m := Fintype.card X
  have hpay : ∀ j, (a.coeff j).payloadBits ≤ ∑ i, (a.coeff i).payloadBits := fun j =>
    Finset.single_le_sum (f := fun i => (a.coeff i).payloadBits) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hm : m ≤ ∑ i, (a.coeff i).payloadBits := by
    calc m = ∑ _i : X, 1 := by simp [m]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          cases a.coeff i <;> simp only [UFloat.payloadBits] <;> omega
  cases hbj : b.coeff j with
  | zero => trivial
  | positive M E h1 h2 =>
    -- `aⱼ > 0` since `bⱼ > 0`
    have hbpos : 0 < (b.coeff j).toReal := by
      rw [hbj]; exact (UFloat_isZero_eq_false_iff _).1 rfl
    have hpj : 0 < a.toDistr j := hbpos.trans_le (hb j).1
    have hSpos : 0 < UFloat.coeffSum a.coeff := a.sum_pos
    have hapos : 0 < (a.coeff j).toReal := by
      have : a.toDistr j = (a.coeff j).toReal / UFloat.coeffSum a.coeff := rfl
      rw [this] at hpj
      exact (div_pos_iff_of_pos_right hSpos).1 hpj
    cases haj : a.coeff j with
    | zero => rw [haj] at hapos; simp [UFloat.toReal] at hapos
    | positive ma ea ha1 ha2 =>
      have hK : (2 : ℝ) ^ (-(ea.natAbs : ℤ)) ≤ (a.coeff j).toReal := by
        rw [haj]; exact toReal_ge_two_zpow (by omega) ma ea ha1 ha2
      have heaL : ea.natAbs < 2 ^ L := by
        have h := hpay j
        have h' : (a.coeff j).payloadBits = 2 + u + ea.natAbs.size := by rw [haj]; rfl
        have : ea.natAbs.size ≤ L := by
          rw [hL]
          omega
        exact Nat.size_le.1 this
      -- `S ≤ G^m ≤ 2^m`
      have hS : UFloat.coeffSum a.coeff ≤ 2 ^ m := by
        obtain ⟨-, -, -, h, -⟩ := uclose_iff.1 a.sum_close
        calc UFloat.coeffSum a.coeff ≤ G u ^ m * 1 := h
          _ ≤ 2 ^ m := by rw [mul_one]; exact pow_le_pow_left₀ (G_pos hu).le (G_le_two hu) m
      have hGm : G U ^ m ≤ 2 ^ m := pow_le_pow_left₀ (G_pos hU).le (G_le_two hU) m
      -- `bⱼ ≥ 2^{-(|eₐ| + 2m)}`
      have hlo : (2 : ℝ) ^ (-((ea.natAbs : ℤ) + 2 * m)) ≤ (b.coeff j).toReal := by
        have h2m : (0 : ℝ) < 2 ^ m := by positivity
        have e1 : (2 : ℝ) ^ (-((ea.natAbs : ℤ) + 2 * m)) =
            2 ^ (-(ea.natAbs : ℤ)) / (2 ^ m * 2 ^ m) := by
          rw [show (-((ea.natAbs : ℤ) + 2 * m)) = -(ea.natAbs : ℤ) - ((2 * m : ℕ) : ℤ) by
              push_cast; ring, zpow_sub₀ two_ne_zero, zpow_natCast, ← pow_add, ← two_mul]
        rw [e1, div_le_iff₀ (by positivity)]
        have hp : (a.coeff j).toReal / 2 ^ m ≤ a.toDistr j := by
          change _ ≤ (a.coeff j).toReal / UFloat.coeffSum a.coeff
          exact div_le_div_of_nonneg_left hapos.le hSpos hS
        have := (hb j).2
        calc (2 : ℝ) ^ (-(ea.natAbs : ℤ)) ≤ (a.coeff j).toReal := hK
          _ = (a.coeff j).toReal / 2 ^ m * 2 ^ m := by field_simp
          _ ≤ a.toDistr j * 2 ^ m := by gcongr
          _ ≤ G U ^ m * (b.coeff j).toReal * 2 ^ m := by gcongr
          _ ≤ 2 ^ m * (b.coeff j).toReal * 2 ^ m := by gcongr
          _ = (b.coeff j).toReal * (2 ^ m * 2 ^ m) := by ring
      have hhi : (b.coeff j).toReal ≤ 1 := by
        have h := Finset.single_le_sum (f := fun i => a.toDistr i)
          (fun i _ => a.toDistr.nonneg i) (Finset.mem_univ j)
        rw [a.toDistr.sum_eq_one] at h
        exact (hb j).1.trans h
      rw [hbj] at hlo hhi
      obtain ⟨hE1, hE2⟩ := exponent_bounds (by omega) M E h1 h2 hlo hhi
      apply hasExponentBits_of_lt
      have hE : E.natAbs < U + ea.natAbs + 2 * m := by omega
      have hm' : m ≤ L := by omega
      have hpowL : L < 2 ^ L := Nat.lt_two_pow_self
      have hpowU : U < 2 ^ U := Nat.lt_two_pow_self
      have hLU : 2 ^ L ≤ 2 ^ (L + U) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hUL : 2 ^ U ≤ 2 ^ (L + U) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc E.natAbs < U + ea.natAbs + 2 * m := hE
        _ ≤ 2 ^ (L + U) * 8 := by omega
        _ = 2 ^ (L + U + 3) := by rw [pow_add _ (L + U) 3]; norm_num
        _ ≤ 2 ^ (3 * (L + U + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)

end FMS.Sec7

end
