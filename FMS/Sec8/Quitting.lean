module

public import FMS.Sec8.QuitTransfer

/-!
# §8 quitting games: the bounded public-memory witness (Corollary 8.5)

Let `n` be the unary input length. Every reward has absolute value at most `n` and
`1/ε ≤ n`, so `ρ = 2n` dominates the rewards. Take `L = log₂ Q + k + 9` for a polynomial `Q`
in `n`, the stage error `h = 2^{-40L}` and `η = h / (ρ + 2)`. The continuation box
`continuationSet k ρ` is cut into cells of side `1/D` in each coordinate, with
`D = k · 2^{80L} · (2n + 2)²`; two vectors in one cell are at `ℓ₁` distance `< k / D = η²`.
There are `N = (4nD + 1)^k` cells, which is polynomial in `n` for fixed `k`.

Solan–Vieille's cycle (`Hypotheses.QuittingContinuationCycle`) gives a periodic sequence of
perfect `h`-stage equilibria with period at most `N`. Their Proposition 2.4
(`Hypotheses.QuittingStageToEquilibrium`) turns it into a stationary subgame equilibrium or an
ordinary equilibrium of the periodic profile, with an error below `ε/3`.
`Quit.public_of_periodic` then gives the public witness with `B = N` deterministically advancing
modes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.QuitNum

open Finset

/-! ### Powers of two -/

theorem forty_le_two_pow {L : ℕ} (hL : 9 ≤ L) : 40 * L ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

/-- `(2^{-40L})^c = 2^{-40 L c}`. -/
theorem h_rpow (L : ℕ) (c : ℝ) :
    (((2 : ℝ) ^ (40 * L))⁻¹) ^ c = (2 : ℝ) ^ (-(40 * L : ℝ) * c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  push_cast
  ring_nf

theorem two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem h_rpow_nat (L m : ℕ) (c : ℝ) (hc : -(40 * L : ℝ) * c = -(m : ℝ)) :
    (((2 : ℝ) ^ (40 * L))⁻¹) ^ c = ((2 : ℝ) ^ m)⁻¹ := by
  rw [h_rpow, hc, two_rpow_neg_nat]

theorem h_rpow_neg (L : ℕ) :
    (((2 : ℝ) ^ (40 * L))⁻¹) ^ (-(11 / 40) : ℝ) = ((2 ^ (11 * L) : ℕ) : ℝ) := by
  rw [h_rpow, show -(40 * L : ℝ) * (-(11 / 40)) = ((11 * L : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  push_cast
  rfl

theorem inv_two_pow_anti {a b : ℕ} (h : a ≤ b) : ((2 : ℝ) ^ b)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- The termination premise of Proposition 2.4 at `h = 2^{-40L}`. -/
theorem one_sub_pow_le {L : ℕ} (hL : 9 ≤ L) :
    (1 - (((2 : ℝ) ^ (40 * L))⁻¹) ^ ((1 / 4) : ℝ)) ^
        ((((2 : ℝ) ^ (40 * L))⁻¹) ^ (-(11 / 40) : ℝ)) ≤ ((2 : ℝ) ^ (40 * L))⁻¹ := by
  rw [h_rpow_neg, Real.rpow_natCast,
    h_rpow_nat L (10 * L) _ (by push_cast; ring)]
  set x : ℝ := ((2 : ℝ) ^ (10 * L))⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h1 : (1 - x) ^ (2 ^ (11 * L)) ≤ Real.exp (-x) ^ (2 ^ (11 * L)) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  have hxN : ((2 ^ (11 * L) : ℕ) : ℝ) * -x = -((2 : ℝ) ^ L) := by
    rw [hx]
    push_cast
    rw [show 11 * L = 10 * L + L by ring, pow_add]
    field_simp
  rw [hxN, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (40 * L) ≤ 2 ^ (2 ^ L) := pow_le_pow_right₀ (by norm_num) (forty_le_two_pow hL)
    _ ≤ Real.exp 1 ^ (2 ^ L) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
    _ = Real.exp ((2 : ℝ) ^ L) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf

theorem dirac_isDirac {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (Distr.dirac x).IsDirac :=
  ⟨x, by simp [Distr.dirac]⟩

/-! ### Rational inputs -/

theorem abs_le_num (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs]
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [abs_of_pos (show (0 : ℝ) < q.den by positivity)]
  exact div_le_self (abs_nonneg _) hd

theorem ratSize_le {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ)
    (s : {s : Finset (Fin k) // s.Nonempty}) (i : Fin k) :
    QuitRewards.unaryRatSize (r s i) ≤ QuitRewards.unaryInputSize r ε := by
  classical
  unfold QuitRewards.unaryInputSize
  refine le_add_left ((Finset.single_le_sum (f := fun i => QuitRewards.unaryRatSize (r s i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ?_)
  exact Finset.single_le_sum (f := fun s => ∑ i, QuitRewards.unaryRatSize (r s i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

theorem abs_r_le {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ)
    (s : {s : Finset (Fin k) // s.Nonempty}) (i : Fin k) :
    |(r s i : ℝ)| ≤ QuitRewards.unaryInputSize r ε := by
  refine (abs_le_num _).trans ?_
  have := ratSize_le r ε s i
  unfold QuitRewards.unaryRatSize at this
  exact_mod_cast (show (r s i).num.natAbs ≤ QuitRewards.unaryInputSize r ε by omega)

theorem eps_size {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ)
    (hε : 0 < ε) : 1 ≤ (ε : ℝ) * QuitRewards.unaryInputSize r ε := by
  have hden : ε.den ≤ QuitRewards.unaryInputSize r ε := by
    unfold QuitRewards.unaryInputSize QuitRewards.unaryRatSize
    omega
  have hnum : (1 : ℝ) ≤ ε.num := by exact_mod_cast Rat.num_pos.2 hε
  have h1 : (ε : ℝ) * ε.den = ε.num := by exact_mod_cast Rat.mul_den_eq_num ε
  have hε' : (0 : ℝ) ≤ ε := by exact_mod_cast hε.le
  calc (1 : ℝ) ≤ (ε : ℝ) * ε.den := h1 ▸ hnum
    _ ≤ (ε : ℝ) * QuitRewards.unaryInputSize r ε :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hden) hε'

theorem size_pos {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ) :
    1 ≤ QuitRewards.unaryInputSize r ε := by
  unfold QuitRewards.unaryInputSize QuitRewards.unaryRatSize
  omega

/-! ### The continuation box and its grid -/

theorem continuationSet_compact (k : ℕ) (ρ : ℝ) : IsCompact (QuitRewards.continuationSet k ρ) := by
  have : QuitRewards.continuationSet k ρ =
      (Set.univ.pi fun _ => Set.Icc (-ρ) ρ) ∩ ⋃ i, {w : Fin k → ℝ | w i ≤ 1} := by
    ext w
    simp only [QuitRewards.continuationSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_iUnion, abs_le]
  rw [this]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i) continuous_const)

theorem continuationSet_nonempty {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (QuitRewards.continuationSet k ρ).Nonempty :=
  ⟨0, fun i => by simpa using hρ, ⟨⟨0, hk⟩, by simp⟩⟩

theorem abs_sub_lt_of_floor_eq {a b D : ℝ} (hD : 0 < D) (ha : 0 ≤ a * D) (hb : 0 ≤ b * D)
    (h : ⌊a * D⌋₊ = ⌊b * D⌋₊) : |a - b| < 1 / D := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one (a * D)
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one (b * D)
  rw [h] at h1 h2
  rw [lt_div_iff₀ hD, show |a - b| * D = |a * D - b * D| by
    rw [← sub_mul, abs_mul, abs_of_pos hD], abs_lt]
  constructor <;> linarith

theorem exists_cell (k n D : ℕ) (hk : 1 ≤ k) (hD : 0 < D) :
    ∃ cell : QuitRewards.continuationSet k (2 * n) → Fin ((4 * n * D + 1) ^ k),
      ∀ w w' : QuitRewards.continuationSet k (2 * n), cell w = cell w' →
        ∑ i, |w.val i - w'.val i| < (k : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hidx : ∀ (w : QuitRewards.continuationSet k (2 * n)) j,
      ⌊(w.val j + 2 * n) * D⌋₊ < 4 * n * D + 1 := by
    intro w j
    have h1 := abs_le.1 (w.2.1 j)
    have : (w.val j + 2 * n) * D ≤ ((4 * n * D : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have := Nat.floor_le_floor this
    rw [Nat.floor_natCast] at this
    omega
  let e := (Fintype.equivFin (Fin k → Fin (4 * n * D + 1))).trans (finCongr (show Fintype.card (Fin k → Fin (4 * n * D + 1)) = (4 * n * D + 1) ^ k by simp))
  refine ⟨fun w => e fun j => ⟨_, hidx w j⟩, fun w w' hww' => ?_⟩
  have hfun := e.injective hww'
  have hj : ∀ j, ⌊(w.val j + 2 * n) * D⌋₊ = ⌊(w'.val j + 2 * n) * D⌋₊ :=
    fun j => congrArg Fin.val (congrFun hfun j)
  have hnn : ∀ (w : QuitRewards.continuationSet k (2 * n)) j, 0 ≤ (w.val j + 2 * n) * D :=
    fun w j => mul_nonneg (by linarith [(abs_le.1 (w.2.1 j)).1]) hD'.le
  calc ∑ i, |w.val i - w'.val i| < ∑ _i : Fin k, (1 / D : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j _ => ?_
        have := abs_sub_lt_of_floor_eq hD' (hnn w j) (hnn w' j) (hj j)
        rwa [show w.val j + 2 * n - (w'.val j + 2 * n) = w.val j - w'.val j by ring] at this
    _ = (k : ℝ) / D := by simp [div_eq_mul_inv]

/-! ### The size bound -/

/-- The polynomial `Q` with `3 (7k + 7)(ρ + 1) / ε ≤ Q`. -/
def Qp (k n : ℕ) : ℕ := 3 * (7 * k + 7) * (2 * n + 1) * n

def Lp (k n : ℕ) : ℕ := Nat.log 2 (Qp k n) + k + 9

def Dp (k n : ℕ) : ℕ := k * 2 ^ (80 * Lp k n) * (2 * n + 2) ^ 2

def c1 (k : ℕ) : ℕ := 9 * (7 * k + 7) * 2 ^ (k + 9)

def Cp (k : ℕ) : ℕ := (16 * k * c1 k ^ 80 + 1) ^ k

theorem Qp_lt (k n : ℕ) : Qp k n < 2 ^ Lp k n :=
  (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by unfold Lp; omega))

theorem two_pow_Lp_le (k n : ℕ) (hn : 1 ≤ n) : 2 ^ Lp k n ≤ c1 k * (n + 1) ^ 2 := by
  have hQ : Qp k n ≠ 0 := by unfold Qp; positivity
  have h1 : 2 ^ Nat.log 2 (Qp k n) ≤ Qp k n := Nat.pow_log_le_self 2 hQ
  have h2 : Qp k n ≤ 9 * (7 * k + 7) * (n + 1) ^ 2 := by
    unfold Qp
    have : 3 * ((2 * n + 1) * n) ≤ 9 * (n + 1) ^ 2 := by nlinarith
    calc 3 * (7 * k + 7) * (2 * n + 1) * n = (7 * k + 7) * (3 * ((2 * n + 1) * n)) := by ring
      _ ≤ (7 * k + 7) * (9 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 9 * (7 * k + 7) * (n + 1) ^ 2 := by ring
  calc 2 ^ Lp k n = 2 ^ Nat.log 2 (Qp k n) * 2 ^ (k + 9) := by unfold Lp; rw [← pow_add]; ring_nf
    _ ≤ 9 * (7 * k + 7) * (n + 1) ^ 2 * 2 ^ (k + 9) := Nat.mul_le_mul_right _ (h1.trans h2)
    _ = c1 k * (n + 1) ^ 2 := by unfold c1; ring

theorem grid_le (k n : ℕ) (hn : 1 ≤ n) :
    (4 * n * Dp k n + 1) ^ k ≤ Cp k * (n + 1) ^ (163 * k) := by
  have h80 : 2 ^ (80 * Lp k n) ≤ c1 k ^ 80 * (n + 1) ^ 160 := by
    calc 2 ^ (80 * Lp k n) = (2 ^ Lp k n) ^ 80 := by rw [← pow_mul, mul_comm]
      _ ≤ (c1 k * (n + 1) ^ 2) ^ 80 := Nat.pow_le_pow_left (two_pow_Lp_le k n hn) _
      _ = c1 k ^ 80 * (n + 1) ^ 160 := by rw [mul_pow, ← pow_mul]
  have hD : Dp k n ≤ 4 * k * c1 k ^ 80 * (n + 1) ^ 162 := by
    unfold Dp
    calc k * 2 ^ (80 * Lp k n) * (2 * n + 2) ^ 2
        ≤ k * (c1 k ^ 80 * (n + 1) ^ 160) * (2 * n + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h80)
      _ = 4 * k * c1 k ^ 80 * (n + 1) ^ 162 := by ring
  have hM : 4 * n * Dp k n + 1 ≤ (16 * k * c1 k ^ 80 + 1) * (n + 1) ^ 163 := by
    have h1 : 1 ≤ (n + 1) ^ 163 := Nat.one_le_pow _ _ (by omega)
    calc 4 * n * Dp k n + 1 ≤ 4 * (n + 1) * (4 * k * c1 k ^ 80 * (n + 1) ^ 162) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hD) _
      _ = 16 * k * c1 k ^ 80 * (n + 1) ^ 163 + 1 := by ring
      _ ≤ 16 * k * c1 k ^ 80 * (n + 1) ^ 163 + (n + 1) ^ 163 := Nat.add_le_add_left h1 _
      _ = (16 * k * c1 k ^ 80 + 1) * (n + 1) ^ 163 := by ring
  calc (4 * n * Dp k n + 1) ^ k ≤ ((16 * k * c1 k ^ 80 + 1) * (n + 1) ^ 163) ^ k :=
        Nat.pow_le_pow_left hM _
    _ = Cp k * (n + 1) ^ (163 * k) := by unfold Cp; rw [mul_pow, ← pow_mul]

end FMS.Sec8.QuitNum

namespace FMS.Sec8

open FMS.Statements

theorem corollary_8_5_witness : corollary_8_5_witness_stmt := by
  intro hC hS k hk
  refine ⟨QuitNum.Cp k, 163 * k, ?_⟩
  intro r ε hε hnorm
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
    refine ⟨(4 * n * D + 1) ^ k, hD ▸ QuitNum.grid_le k n hn1, _, _, _, by positivity,
      by linarith, ?_, Quit.public_of_periodic rr (fun _ => x) 1 ⟨one_pos, fun _ => rfl⟩ hB1
        _ (hx 0)⟩
    intro _ _ _ _
    exact QuitNum.dirac_isDirac _
  · have hε2 : h + (7 * k + 2) * ρ * h ^ ((1 / 4) : ℝ) + 4 * h ^ ((9 / 40) : ℝ) ≤ x9 * K := by
      rw [e14, e940]
      have h1 : h + (7 * k + 2) * ρ * ((2 : ℝ) ^ (10 * L))⁻¹ + 4 * x9 ≤
          x9 + (7 * k + 2) * ρ * x9 + 4 * x9 := by gcongr
      have h2 : 0 ≤ x9 * (7 * k + 5 * ρ + 2) := by positivity
      have h3 : x9 * K - (x9 + (7 * k + 2) * ρ * x9 + 4 * x9) = x9 * (7 * k + 5 * ρ + 2) := by
        simp only [hK]; ring
      linarith
    refine ⟨(4 * n * D + 1) ^ k, hD ▸ QuitNum.grid_le k n hn1, _, _, _, by positivity,
      by linarith, ?_, Quit.public_of_periodic rr seq period hper hPN _ hcyc⟩
    intro _ _ _ _
    exact QuitNum.dirac_isDirac _

end FMS.Sec8

end
