module

public import FMS.Statements.Sec7.Floats
public import Mathlib.Data.Int.Log

/-!
# Proposition 7.7 and Lemma 7.8

Write `G = 1 / (1 - 2^(1-u))`, so that `gamma u t = G^t - 1`. For nonnegative reals,
`(u,t)`-closeness is the pair of inequalities `x ≤ G^t y` and `y ≤ G^t x` (`uclose_iff`).
Every positive real `x` has a float `a` with `a ≤ x < (1 + 2^(1-u)) a ≤ G a`
(`exists_float_near`); hence a downward-rounded result `c` of `z ≥ 0` satisfies
`c ≤ z ≤ G c` (`roundsDown_bounds`), without needing existence of the rounding.
-/

@[expose] public section

namespace FMS.Sec7

open FMS

/-- The base `1 / (1 - 2^(1-u))` of the error budget. -/
noncomputable abbrev G (u : ℕ) : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ)))

theorem gamma_eq (u t : ℕ) : gamma u t = G u ^ t - 1 := rfl

theorem two_zpow_pos (u : ℕ) : 0 < (2 : ℝ) ^ (1 - (u : ℤ)) := by positivity

theorem two_zpow_le_half {u : ℕ} (hu : 2 ≤ u) : (2 : ℝ) ^ (1 - (u : ℤ)) ≤ 1 / 2 := by
  have : (1 - (u : ℤ)) ≤ -1 := by omega
  calc (2 : ℝ) ^ (1 - (u : ℤ)) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
    _ = 1 / 2 := by norm_num

theorem one_add_le_G {u : ℕ} (hu : 2 ≤ u) : 1 + (2 : ℝ) ^ (1 - (u : ℤ)) ≤ G u := by
  have h1 := two_zpow_pos u
  have h2 := two_zpow_le_half hu
  rw [G, le_div_iff₀ (by linarith)]
  nlinarith

theorem one_le_G {u : ℕ} (hu : 2 ≤ u) : 1 ≤ G u := by
  linarith [one_add_le_G hu, two_zpow_pos u]

theorem G_pos {u : ℕ} (hu : 2 ≤ u) : 0 < G u := by linarith [one_le_G hu]

theorem one_le_G_pow {u : ℕ} (hu : 2 ≤ u) (t : ℕ) : 1 ≤ G u ^ t := one_le_pow₀ (one_le_G hu)

theorem G_pow_mono {u : ℕ} (hu : 2 ≤ u) {s t : ℕ} (h : s ≤ t) : G u ^ s ≤ G u ^ t :=
  pow_le_pow_right₀ (one_le_G hu) h

theorem rdist_comm (x y : ℝ) : rdist x y = rdist y x := by
  simp only [rdist, min_comm, max_comm]

theorem rdist_le_iff_of_le {x y K : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hK : 1 ≤ K) :
    rdist x y ≤ ENNReal.ofReal (K - 1) ↔ y ≤ K * x := by
  rw [rdist, min_eq_left hxy, max_eq_right hxy]
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    rcases hxy.eq_or_lt with h1 | h1
    · subst h1; simp
    · simp [h1.ne', not_le.mpr h1]
  · simp only [hpos.ne', ↓reduceIte]
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith), sub_le_sub_iff_right,
      div_le_iff₀ hpos]

/-- Closeness as two multiplicative inequalities. -/
theorem uclose_iff {u t : ℕ} {x y : ℝ} :
    UClose u t x y ↔ 2 ≤ u ∧ 0 ≤ x ∧ 0 ≤ y ∧ x ≤ G u ^ t * y ∧ y ≤ G u ^ t * x := by
  unfold UClose
  rw [gamma_eq]
  constructor
  · rintro ⟨hu, hx, hy, hd⟩
    have hK := one_le_G_pow hu t
    refine ⟨hu, hx, hy, ?_⟩
    rcases le_total x y with hxy | hxy
    · exact ⟨by nlinarith, (rdist_le_iff_of_le hx hxy hK).1 hd⟩
    · rw [rdist_comm] at hd
      exact ⟨(rdist_le_iff_of_le hy hxy hK).1 hd, by nlinarith⟩
  · rintro ⟨hu, hx, hy, h1, h2⟩
    have hK := one_le_G_pow hu t
    refine ⟨hu, hx, hy, ?_⟩
    rcases le_total x y with hxy | hxy
    · exact (rdist_le_iff_of_le hx hxy hK).2 h2
    · rw [rdist_comm]; exact (rdist_le_iff_of_le hy hxy hK).2 h1

theorem uclose_symm {u t : ℕ} {x y : ℝ} (h : UClose u t x y) : UClose u t y x := by
  obtain ⟨hu, hx, hy, h1, h2⟩ := uclose_iff.1 h
  exact uclose_iff.2 ⟨hu, hy, hx, h2, h1⟩

theorem uclose_mono {u s t : ℕ} {x y : ℝ} (h : UClose u s x y) (hst : s ≤ t) :
    UClose u t x y := by
  obtain ⟨hu, hx, hy, h1, h2⟩ := uclose_iff.1 h
  have := G_pow_mono hu hst
  exact uclose_iff.2 ⟨hu, hx, hy, by nlinarith, by nlinarith⟩

/-- Proposition 7.7(ii). -/
theorem proposition_7_7_2 : Statements.proposition_7_7_2_stmt := by
  intro u i j x y z hxy hyz
  obtain ⟨hu, hx, hy, h1, h2⟩ := uclose_iff.1 hxy
  obtain ⟨-, -, hz, h3, h4⟩ := uclose_iff.1 hyz
  have gi := one_le_G_pow hu i
  have gj := one_le_G_pow hu j
  refine uclose_iff.2 ⟨hu, hx, hz, ?_, ?_⟩ <;> rw [pow_add]
  · calc x ≤ G u ^ i * y := h1
      _ ≤ G u ^ i * (G u ^ j * z) := by gcongr
      _ = _ := by ring
  · calc z ≤ G u ^ j * y := h4
      _ ≤ G u ^ j * (G u ^ i * x) := by gcongr
      _ = _ := by ring

/-- Exact addition loses nothing beyond the larger index. -/
theorem uclose_add {u i j : ℕ} {x x' y y' : ℝ} (hx : UClose u i x x') (hy : UClose u j y y') :
    UClose u (max i j) (x + y) (x' + y') := by
  obtain ⟨hu, hx0, hx'0, h1, h2⟩ := uclose_iff.1 hx
  obtain ⟨-, hy0, hy'0, h3, h4⟩ := uclose_iff.1 hy
  have gi := G_pow_mono hu (le_max_left i j)
  have gj := G_pow_mono hu (le_max_right i j)
  exact uclose_iff.2 ⟨hu, by positivity, by positivity, by nlinarith, by nlinarith⟩

theorem uclose_mul {u i j : ℕ} {x x' y y' : ℝ} (hx : UClose u i x x') (hy : UClose u j y y') :
    UClose u (i + j) (x * y) (x' * y') := by
  obtain ⟨hu, hx0, hx'0, h1, h2⟩ := uclose_iff.1 hx
  obtain ⟨-, hy0, hy'0, h3, h4⟩ := uclose_iff.1 hy
  have gi := one_le_G_pow hu i
  have gj := one_le_G_pow hu j
  refine uclose_iff.2 ⟨hu, by positivity, by positivity, ?_, ?_⟩ <;> rw [pow_add]
  · calc x * y ≤ (G u ^ i * x') * (G u ^ j * y') := mul_le_mul h1 h3 hy0 (by positivity)
      _ = _ := by ring
  · calc x' * y' ≤ (G u ^ i * x) * (G u ^ j * y) := mul_le_mul h2 h4 hy'0 (by positivity)
      _ = _ := by ring

theorem uclose_div {u i j : ℕ} {x x' y y' : ℝ} (hx : UClose u i x x') (hy : UClose u j y y')
    (hyp : 0 < y) (hyp' : 0 < y') : UClose u (i + j) (x / y) (x' / y') := by
  have hinv : UClose u j y⁻¹ y'⁻¹ := by
    obtain ⟨hu, -, -, h3, h4⟩ := uclose_iff.1 hy
    have gj := one_le_G_pow hu j
    refine uclose_iff.2 ⟨hu, by positivity, by positivity, ?_, ?_⟩
    · rw [inv_le_iff_one_le_mul₀ hyp]
      calc (1 : ℝ) = y'⁻¹ * y' := (inv_mul_cancel₀ hyp'.ne').symm
        _ ≤ y'⁻¹ * (G u ^ j * y) := by gcongr
        _ = G u ^ j * y'⁻¹ * y := by ring
    · rw [inv_le_iff_one_le_mul₀ hyp']
      calc (1 : ℝ) = y⁻¹ * y := (inv_mul_cancel₀ hyp.ne').symm
        _ ≤ y⁻¹ * (G u ^ j * y') := by gcongr
        _ = G u ^ j * y⁻¹ * y' := by ring
  simpa only [div_eq_mul_inv] using uclose_mul hx hinv

/-- Proposition 7.7(iii). -/
theorem proposition_7_7_3 : Statements.proposition_7_7_3_stmt := by
  intro u i j x x' y y' hx hy
  exact ⟨uclose_add hx hy, uclose_mul hx hy,
    fun h h' => uclose_div hx hy h h'⟩

/-- Every positive real has a float below it within the factor `G u`. -/
theorem exists_float_near {u : ℕ} (hu : 2 ≤ u) {x : ℝ} (hx : 0 < x) :
    ∃ a : UFloat u, 0 < a.toReal ∧ a.toReal ≤ x ∧ x ≤ G u * a.toReal := by
  set n := Int.log 2 x
  have h1 : (2 : ℝ) ^ n ≤ x := Int.zpow_log_le_self one_lt_two hx
  have h2 : x < (2 : ℝ) ^ (n + 1) := Int.lt_zpow_succ_log_self one_lt_two x
  set e : ℤ := (u : ℤ) - 1 - n
  have hpe : 0 < (2 : ℝ) ^ e := by positivity
  set w : ℝ := (2 : ℝ) ^ (-e)
  have hw : 0 < w := by positivity
  have hew : (2 : ℝ) ^ e * w = 1 := by
    simp only [w, zpow_neg]; exact mul_inv_cancel₀ hpe.ne'
  set y := x * 2 ^ e
  have hy0 : 0 ≤ y := by positivity
  have hxy : x = y * w := by
    simp only [y]; rw [mul_assoc, hew, mul_one]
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
  set m := ⌊y⌋₊
  have hm1 : 2 ^ (u - 1) ≤ m := Nat.le_floor (by rw [hcast1]; exact hy1)
  have hm2 : m < 2 ^ u := (Nat.floor_lt hy0).2 (by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; exact hy2)
  have hmle : (m : ℝ) ≤ y := Nat.floor_le hy0
  have hmlt : y < m + 1 := Nat.lt_floor_add_one y
  have hm1' : (2 : ℝ) ^ ((u : ℤ) - 1) ≤ m := by rw [← hcast1]; exact_mod_cast hm1
  have hr : (2 : ℝ) ^ (1 - (u : ℤ)) * 2 ^ ((u : ℤ) - 1) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  have hrm : 1 ≤ (2 : ℝ) ^ (1 - (u : ℤ)) * m := by
    rw [← hr]; exact mul_le_mul_of_nonneg_left hm1' (two_zpow_pos u).le
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1'
  have hG := one_add_le_G hu
  refine ⟨.positive m e hm1 hm2, ?_, ?_, ?_⟩ <;> simp only [UFloat.toReal]
  · positivity
  · rw [hxy]; exact mul_le_mul_of_nonneg_right hmle hw.le
  · rw [hxy]
    calc y * w ≤ (m + 1) * w := mul_le_mul_of_nonneg_right hmlt.le hw.le
      _ ≤ ((1 + (2 : ℝ) ^ (1 - (u : ℤ))) * m) * w := by gcongr; linarith
      _ ≤ (G u * m) * w := by gcongr
      _ = G u * (m * w) := by ring

/-- A downward-rounded result is within the factor `G u` of the exact value. -/
theorem roundsDown_bounds {u : ℕ} (hu : 2 ≤ u) {z : ℝ} (hz : 0 ≤ z) {c : UFloat u}
    (h : UFloat.RoundsDown z c) : c.toReal ≤ z ∧ z ≤ G u * c.toReal ∧ (0 < z → 0 < c.toReal) := by
  rcases hz.eq_or_lt with h0 | hpos
  · subst h0
    have := c.toReal_nonneg
    exact ⟨h.1, by nlinarith [G_pos hu], fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨a, ha0, ha1, ha2⟩ := exists_float_near hu hpos
    have hac := h.2 a ha1
    exact ⟨h.1, ha2.trans (mul_le_mul_of_nonneg_left hac (G_pos hu).le),
      fun _ => ha0.trans_le hac⟩

theorem uclose_roundsDown {u : ℕ} (hu : 2 ≤ u) {z : ℝ} (hz : 0 ≤ z) {c : UFloat u}
    (h : UFloat.RoundsDown z c) : UClose u 1 z c.toReal := by
  obtain ⟨h1, h2, -⟩ := roundsDown_bounds hu hz h
  have := one_le_G hu
  have := c.toReal_nonneg
  exact uclose_iff.2 ⟨hu, hz, c.toReal_nonneg, by simpa using h2, by nlinarith⟩

/-- Proposition 7.7(i). -/
theorem proposition_7_7_1 : Statements.proposition_7_7_1_stmt := by
  intro u x hu hx
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    exact ⟨.zero, uclose_iff.2 ⟨hu, le_rfl, le_rfl, by simp [UFloat.toReal], by simp [UFloat.toReal]⟩⟩
  · obtain ⟨a, ha0, ha1, ha2⟩ := exists_float_near hu hpos
    have := one_le_G hu
    exact ⟨a, uclose_iff.2 ⟨hu, ha0.le, hx, by nlinarith, by simpa using ha2⟩⟩

/-- Proposition 7.7(iv). -/
theorem proposition_7_7_4 : Statements.proposition_7_7_4_stmt := by
  intro u i j x y a b c hx hy
  have hu := hx.1
  refine ⟨fun h => ?_, fun _ h => ?_, fun h => ?_⟩
  · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_add hx hy)
      (uclose_roundsDown hu (add_nonneg a.toReal_nonneg b.toReal_nonneg) h)) (by omega)
  · obtain ⟨hb, hd⟩ := h
    have hy0 : 0 < y := by assumption
    exact proposition_7_7_2 _ _ _ _ _ _ (uclose_div hx hy hy0 hb)
      (uclose_roundsDown hu (div_nonneg a.toReal_nonneg b.toReal_nonneg) hd)
  · exact proposition_7_7_2 _ _ _ _ _ _ (uclose_mul hx hy)
      (uclose_roundsDown hu (mul_nonneg a.toReal_nonneg b.toReal_nonneg) h)

theorem exists_float_below {u : ℕ} (hu : 2 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    ∃ a : UFloat u, a.toReal ≤ x ∧ x ≤ G u * a.toReal := by
  rcases hx.eq_or_lt with h0 | hpos
  · exact ⟨.zero, by simp [UFloat.toReal, ← h0], by simp [UFloat.toReal, ← h0]⟩
  · obtain ⟨a, -, ha1, ha2⟩ := exists_float_near hu hpos
    exact ⟨a, ha1, ha2⟩

/-- Lemma 7.8(i). -/
theorem lemma_7_8_1 : Statements.lemma_7_8_1_stmt := by
  intro u m q hu
  choose a ha1 ha2 using fun i => exists_float_below hu (q.nonneg i)
  have hG := one_le_G hu
  set S := UFloat.coeffSum a with hSdef
  have hS1 : S ≤ 1 := by
    rw [← q.sum_eq_one]; exact Finset.sum_le_sum fun i _ => ha1 i
  have hS2 : 1 ≤ G u * S := by
    rw [← q.sum_eq_one, hSdef, UFloat.coeffSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ha2 i
  have hSpos : 0 < S := by nlinarith
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; have := q.sum_eq_one; simp at this
    · exact h
  have hGm : G u ≤ G u ^ m := by simpa using G_pow_mono hu hm
  have hG1 : G u ≤ G u ^ (2 * m + 2) := by simpa using G_pow_mono hu (by omega : 1 ≤ 2 * m + 2)
  let row : ANR u (Fin m) :=
    { coeff := a
      sum_pos := hSpos
      sum_close := by
        rw [Fintype.card_fin]
        exact uclose_iff.2 ⟨hu, hSpos.le, zero_le_one, by nlinarith [one_le_G_pow hu m],
          by nlinarith⟩ }
  refine ⟨row.toDistr, ⟨row, rfl⟩, fun i => ?_⟩
  change UClose u (2 * m + 2) (q i) ((a i).toReal / S)
  have hai := (a i).toReal_nonneg
  have hqi := q.nonneg i
  set t := (a i).toReal / S with ht
  have hat : (a i).toReal = t * S := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  refine uclose_iff.2 ⟨hu, hqi, ht0, ?_, ?_⟩
  · have := ha2 i
    nlinarith
  · have := ha1 i
    nlinarith

/-- A right-associated downward-rounded sum lies below the exact sum, within the factor
`G u ^ length`. -/
theorem roundedSum_bounds {u : ℕ} (hu : 2 ≤ u) {xs : List (UFloat u)} {s : UFloat u}
    (h : UFloat.RoundedSum UFloat.RoundsDown xs s) :
    s.toReal ≤ (xs.map UFloat.toReal).sum ∧
      (xs.map UFloat.toReal).sum ≤ G u ^ xs.length * s.toReal := by
  induction h with
  | nil => simp [UFloat.toReal]
  | @cons a b c xs _ hc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨h1, h2, -⟩ := roundsDown_bounds hu (add_nonneg a.toReal_nonneg b.toReal_nonneg) hc
    have hK := one_le_G_pow hu xs.length
    have ha := a.toReal_nonneg
    have hb := b.toReal_nonneg
    have hG := one_le_G hu
    simp only [List.map_cons, List.sum_cons, List.length_cons, pow_succ]
    refine ⟨by linarith, ?_⟩
    calc a.toReal + (xs.map UFloat.toReal).sum ≤ a.toReal + G u ^ xs.length * b.toReal := by
          linarith
      _ ≤ G u ^ xs.length * (a.toReal + b.toReal) := by nlinarith
      _ ≤ G u ^ xs.length * (G u * c.toReal) := by gcongr
      _ = _ := by ring

/-- Lemma 7.8(ii). -/
theorem lemma_7_8_2 : Statements.lemma_7_8_2_stmt := by
  intro u m a b s hu hpos hsum hdiv
  obtain ⟨hs1, hs2⟩ := roundedSum_bounds hu hsum
  rw [List.map_ofFn, List.sum_ofFn] at hs1 hs2
  rw [List.length_ofFn] at hs2
  change s.toReal ≤ UFloat.coeffSum a at hs1
  change UFloat.coeffSum a ≤ G u ^ m * s.toReal at hs2
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [UFloat.coeffSum] at hpos
    · exact h
  have hspos : 0 < s.toReal := (hdiv ⟨0, hm⟩).1
  have hG := one_le_G hu
  have hGm : G u ≤ G u ^ m := by simpa using G_pow_mono hu hm
  have hbnd : ∀ i, (b i).toReal ≤ (a i).toReal / s.toReal ∧
      (a i).toReal / s.toReal ≤ G u * (b i).toReal := fun i => by
    obtain ⟨h1, h2, -⟩ := roundsDown_bounds hu
      (div_nonneg (a i).toReal_nonneg hspos.le) (hdiv i).2
    exact ⟨h1, h2⟩
  set B := UFloat.coeffSum b with hB
  have hB1 : B ≤ UFloat.coeffSum a / s.toReal := by
    rw [hB, UFloat.coeffSum, UFloat.coeffSum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hbnd i).1
  have hB2 : UFloat.coeffSum a / s.toReal ≤ G u * B := by
    rw [hB, UFloat.coeffSum, UFloat.coeffSum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hbnd i).2
  have hq1 : 1 ≤ UFloat.coeffSum a / s.toReal := by rw [le_div_iff₀ hspos]; linarith
  have hq2 : UFloat.coeffSum a / s.toReal ≤ G u ^ m := by rw [div_le_iff₀ hspos]; exact hs2
  have hBpos : 0 < B := by nlinarith
  refine ⟨{ coeff := b, sum_pos := hBpos, sum_close := ?_ }, rfl, fun i => rfl⟩
  rw [Fintype.card_fin]
  exact uclose_iff.2 ⟨hu, hBpos.le, zero_le_one, by linarith, by nlinarith⟩

end FMS.Sec7

end
