module

public import FMS.Defs.ExFORWitness
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Atomwise denominator clearing for FO(ℝ)

Each comparison uses the product of the denominators of both sides. Scaling both sides
preserves every comparison and leaves the factor lists, Boolean tree and written prefix
intact. Coefficients still use the rational syntax, with denominator one. The witness
bound measures the coefficients after subtracting the sides and collecting like terms.
-/

@[expose] public section

namespace FMS.FOR

namespace SparsePoly

variable {n : ℕ}

/-- Every stored coefficient is an integer. -/
def integerCoefficients (p : SparsePoly n) : Prop :=
  ∀ term ∈ p.terms, term.1.den = 1

/-- A positive common multiple of the stored denominators. -/
def denominatorProduct (p : SparsePoly n) : ℕ :=
  (p.terms.map fun term => term.1.den).prod

theorem denominatorProduct_pos (p : SparsePoly n) : 0 < p.denominatorProduct := by
  unfold denominatorProduct
  induction p.terms with
  | nil => exact Nat.zero_lt_one
  | cons term terms ih =>
    exact Nat.mul_pos term.1.den_pos ih

theorem den_dvd_denominatorProduct (p : SparsePoly n) {term : ℚ × List (Fin n)}
    (h : term ∈ p.terms) : term.1.den ∣ p.denominatorProduct := by
  unfold denominatorProduct
  revert h
  induction p.terms with
  | nil => simp
  | cons head tail ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact (ih h).trans (Nat.dvd_mul_left _ _)

/-- Multiply every stored coefficient by the same natural number. -/
def scale (p : SparsePoly n) (D : ℕ) : SparsePoly n :=
  ⟨p.terms.map fun (c, xs) => ((D : ℚ) * c, xs)⟩

@[simp]
theorem realize_scale (p : SparsePoly n) (D : ℕ) (v : Fin n → ℝ) :
    (p.scale D).realize v = (D : ℝ) * p.realize v := by
  simp only [scale, realize, List.map_map]
  induction p.terms with
  | nil => simp
  | cons term terms ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]
    rw [ih, mul_add, mul_assoc]

@[simp]
theorem degree_scale (p : SparsePoly n) (D : ℕ) : (p.scale D).degree = p.degree := by
  unfold scale degree
  induction p.terms with
  | nil => rfl
  | cons term terms ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]

private theorem scale_coeff_eq_intCast {D : ℕ} {c : ℚ} (h : c.den ∣ D) :
    (D : ℚ) * c = ((↑(D / c.den) * c.num : ℤ) : ℚ) := by
  rw [Int.cast_mul, Int.cast_natCast, Rat.natCast_div _ _ h, mul_comm (_ / _) _,
    ← mul_div_assoc, mul_comm (c.num : ℚ) _, mul_div_assoc, Rat.num_div_den]

theorem integerCoefficients_scale (p : SparsePoly n) (D : ℕ)
    (h : p.denominatorProduct ∣ D) : (p.scale D).integerCoefficients := by
  intro term ht
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp ht
  change ((D : ℚ) * original.1).den = 1
  rw [scale_coeff_eq_intCast ((p.den_dvd_denominatorProduct ho).trans h), Rat.den_intCast]

/-- The charge of one term in `SparsePoly.size`. -/
private def termCharge (term : ℚ × List (Fin n)) : ℕ :=
  3 + term.1.num.natAbs.size + term.1.den.size +
    (term.2.map fun i => 1 + i.val.size).sum

private theorem denominatorProduct_lt_two_pow_size (p : SparsePoly n) :
    p.denominatorProduct < 2 ^ p.size := by
  have h : p.denominatorProduct ≤ 2 ^ (p.terms.map termCharge).sum := by
    unfold denominatorProduct
    induction p.terms with
    | nil => exact Nat.le_refl 1
    | cons term terms ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
      have hden : term.1.den.size ≤ termCharge term := by simp only [termCharge]; omega
      exact Nat.mul_le_mul (Nat.size_le.mp hden).le ih
  change p.denominatorProduct < 2 ^ (1 + (p.terms.map termCharge).sum)
  rw [Nat.pow_add]
  exact h.trans_lt (by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right
      (by decide : 1 < 2 ^ 1) (Nat.two_pow_pos (p.terms.map termCharge).sum))

private theorem length_terms_le_size (p : SparsePoly n) : p.terms.length ≤ p.size := by
  calc
    p.terms.length = (p.terms.map fun _ => 1).sum := by simp
    _ ≤ (p.terms.map termCharge).sum :=
      List.sum_le_sum fun term _ => by simp only [termCharge]; omega
    _ ≤ p.size := Nat.le_add_left _ _

private theorem size_scaled_magnitude_le (p : SparsePoly n) (D B : ℕ)
    (hD : p.denominatorProduct ∣ D) (hDB : D < 2 ^ B) (hpB : p.size ≤ B)
    {term : ℚ × List (Fin n)} (ht : term ∈ p.terms) :
    ((D : ℚ) * term.1).num.natAbs.size ≤ B + B := by
  have hnum : term.1.num.natAbs.size ≤ B := by
    have hterm := List.le_sum_of_mem (List.mem_map_of_mem (f := termCharge) ht)
    exact (show term.1.num.natAbs.size ≤ termCharge term by simp only [termCharge]; omega).trans
      (hterm.trans ((Nat.le_add_left _ 1 : (p.terms.map termCharge).sum ≤ p.size).trans hpB))
  rw [scale_coeff_eq_intCast ((p.den_dvd_denominatorProduct ht).trans hD),
    Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast, Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le
    ((Nat.div_le_self _ _).trans_lt hDB) (Nat.size_le.mp hnum).le (Nat.two_pow_pos _)

private theorem size_scale_le (p : SparsePoly n) (D B : ℕ)
    (hD : p.denominatorProduct ∣ D) (hDB : D < 2 ^ B) (hpB : p.size ≤ B) :
    (p.scale D).size ≤ (B + B + 1) * p.size := by
  have hterms : ((p.scale D).terms.map termCharge).sum ≤
      (p.terms.map fun term => (B + B + 1) * termCharge term).sum := by
    simp only [scale, List.map_map, Function.comp_def]
    apply List.sum_le_sum
    intro term ht
    have hn := p.size_scaled_magnitude_le D B hD hDB hpB ht
    have hden : ((D : ℚ) * term.1).den = 1 :=
      p.integerCoefficients_scale D hD _ (List.mem_map_of_mem ht)
    have hdenSize := Nat.size_pos.mpr term.1.den_pos
    have hcharge : 1 ≤ termCharge term := by simp only [termCharge]; omega
    have hmul := Nat.mul_le_mul_left (B + B) hcharge
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one] at hmul ⊢
    simp only [termCharge, hden, Nat.size_one] at hn hmul ⊢
    omega
  have hsum : (p.terms.map fun term => (B + B + 1) * termCharge term).sum =
      (B + B + 1) * (p.terms.map termCharge).sum := by
    induction p.terms with
    | nil => simp
    | cons term terms ih => simp [ih, Nat.mul_add]
  rw [hsum] at hterms
  change 1 + ((p.scale D).terms.map termCharge).sum ≤
    (B + B + 1) * (1 + (p.terms.map termCharge).sum)
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem coefficient_eq_intCast_of_bound (p : SparsePoly n)
    (factors : Multiset (Fin n)) (M : ℕ) (hi : p.integerCoefficients)
    (hb : ∀ term ∈ p.terms, term.1.num.natAbs ≤ M) :
    ∃ z : ℤ, p.coefficient factors = (z : ℚ) ∧ z.natAbs ≤ p.terms.length * M := by
  unfold coefficient
  revert hi hb
  unfold integerCoefficients
  induction p.terms with
  | nil =>
    intro _ _
    exact ⟨0, by simp, by simp⟩
  | cons term terms ih =>
    simp only [List.forall_mem_cons]
    intro ⟨hi, his⟩ ⟨hb, hbs⟩
    obtain ⟨z, hz, hzb⟩ := ih his hbs
    by_cases hf : (term.2 : Multiset (Fin n)) = factors
    · refine ⟨term.1.num + z, ?_, ?_⟩
      · simp [hf, hz, (Rat.den_eq_one_iff _).mp hi]
      · simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using
          (Int.natAbs_add_le _ _).trans (Nat.add_le_add hb hzb)
    · refine ⟨z, by simp [hf, hz], ?_⟩
      simp only [List.length_cons, Nat.succ_mul]
      omega

end SparsePoly

namespace QFMatrix

variable {n : ℕ}

/-- Both sides of every comparison have integer coefficients. -/
def integerCoefficients : QFMatrix n → Prop
  | .truth | .falsity => True
  | .atom _ p q => p.integerCoefficients ∧ q.integerCoefficients
  | .neg p => p.integerCoefficients
  | .conj p q | .disj p q | .imp p q => p.integerCoefficients ∧ q.integerCoefficients

/-- Clear denominators using one positive multiplier per comparison. -/
def clearDenominators : QFMatrix n → QFMatrix n
  | .truth => .truth
  | .falsity => .falsity
  | .atom op p q =>
    let D := p.denominatorProduct * q.denominatorProduct
    .atom op (p.scale D) (q.scale D)
  | .neg p => .neg p.clearDenominators
  | .conj p q => .conj p.clearDenominators q.clearDenominators
  | .disj p q => .disj p.clearDenominators q.clearDenominators
  | .imp p q => .imp p.clearDenominators q.clearDenominators

@[simp]
theorem realize_clearDenominators (p : QFMatrix n) (v : Fin n → ℝ) :
    p.clearDenominators.realize v ↔ p.realize v := by
  induction p with
  | atom op p q =>
    have h : (0 : ℝ) < (↑(p.denominatorProduct * q.denominatorProduct) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos p.denominatorProduct_pos q.denominatorProduct_pos)
    simp only [clearDenominators, realize, SparsePoly.realize_scale]
    cases op with
    | eq => exact mul_right_inj' h.ne'
    | lt => exact mul_lt_mul_iff_of_pos_left h
    | le => exact mul_le_mul_iff_of_pos_left h
  | _ => simp_all [clearDenominators, realize]

theorem integerCoefficients_clearDenominators (p : QFMatrix n) :
    p.clearDenominators.integerCoefficients := by
  induction p with
  | atom op p q =>
    exact ⟨p.integerCoefficients_scale _ (Nat.dvd_mul_right _ _),
      q.integerCoefficients_scale _ (Nat.dvd_mul_left _ _)⟩
  | _ => simp_all [clearDenominators, integerCoefficients]

@[simp]
theorem degree_clearDenominators (p : QFMatrix n) :
    p.clearDenominators.degree = p.degree := by
  induction p <;> simp_all [clearDenominators, degree]

@[simp]
theorem atomCount_clearDenominators (p : QFMatrix n) :
    p.clearDenominators.atomCount = p.atomCount := by
  induction p <;> simp_all [clearDenominators, atomCount]

private theorem atomMultiplier_lt (p q : SparsePoly n) :
    p.denominatorProduct * q.denominatorProduct < 2 ^ (p.size + q.size) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le p.denominatorProduct_lt_two_pow_size
    q.denominatorProduct_lt_two_pow_size.le (Nat.two_pow_pos _)

private theorem size_clearDenominators_le_of_size_le (p : QFMatrix n) (B : ℕ)
    (h : p.size ≤ B) : p.clearDenominators.size ≤ (B + B + 1) * p.size := by
  induction p with
  | atom op p q =>
    let D := p.denominatorProduct * q.denominatorProduct
    have hD : D < 2 ^ B :=
      (atomMultiplier_lt p q).trans_le (Nat.pow_le_pow_right (by decide) (by
        simp only [size] at h
        omega))
    have hp := p.size_scale_le D B (Nat.dvd_mul_right _ _) hD (by simp [size] at h; omega)
    have hq := q.size_scale_le D B (Nat.dvd_mul_left _ _) hD (by simp [size] at h; omega)
    simp only [clearDenominators, size, Nat.mul_add, Nat.mul_one]
    dsimp only [D] at hp hq
    omega
  | _ =>
    simp only [clearDenominators, size, Nat.mul_add, Nat.mul_one] at *
    omega

/-- Clearing denominators has at most quadratic cost in the original matrix size. -/
theorem size_clearDenominators_le (p : QFMatrix n) :
    p.clearDenominators.size ≤ (p.size + p.size + 1) * p.size :=
  p.size_clearDenominators_le_of_size_le p.size le_rfl

/-- An atom's collected integer coefficients have bit length linear in its charged size. -/
theorem integerCoefficientBound_clearDenominators_atom (op : Comparison) (p q : SparsePoly n) :
    ((.atom op p q : QFMatrix n).clearDenominators).integerCoefficientBound
      (3 * (p.size + q.size) + 1) := by
  let B := p.size + q.size
  let D := p.denominatorProduct * q.denominatorProduct
  have hp : p.denominatorProduct ∣ D := Nat.dvd_mul_right _ _
  have hq : q.denominatorProduct ∣ D := Nat.dvd_mul_left _ _
  have hD : D < 2 ^ B := atomMultiplier_lt p q
  have scaled_bound (r : SparsePoly n) (hr : r.denominatorProduct ∣ D) (hsize : r.size ≤ B) :
      ∀ term ∈ (r.scale D).terms, term.1.num.natAbs ≤ 2 ^ (B + B) := by
    intro term ht
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp ht
    exact (Nat.size_le.mp (r.size_scaled_magnitude_le D B hr hD hsize ho)).le
  intro factors
  obtain ⟨a, ha, hna⟩ := (p.scale D).coefficient_eq_intCast_of_bound factors _
    (p.integerCoefficients_scale D hp) (scaled_bound p hp (Nat.le_add_right _ _))
  obtain ⟨b, hb, hnb⟩ := (q.scale D).coefficient_eq_intCast_of_bound factors _
    (q.integerCoefficients_scale D hq) (scaled_bound q hq (Nat.le_add_left _ _))
  change ((p.scale D).coefficient factors - (q.scale D).coefficient factors).den = 1 ∧
    1 + ((p.scale D).coefficient factors - (q.scale D).coefficient factors).num.natAbs.size ≤
      3 * B + 1
  rw [ha, hb, ← Int.cast_sub, Rat.den_intCast, Rat.num_intCast]
  refine ⟨rfl, ?_⟩
  rw [Nat.add_comm 1, Nat.add_le_add_iff_right, Nat.size_le]
  have hab := (Int.natAbs_sub_le a b).trans (Nat.add_le_add hna hnb)
  simp only [SparsePoly.scale, List.length_map, ← Nat.add_mul] at hab
  calc
    (a - b).natAbs ≤ (p.terms.length + q.terms.length) * 2 ^ (B + B) := hab
    _ ≤ B * 2 ^ (B + B) := Nat.mul_le_mul_right _
      (Nat.add_le_add p.length_terms_le_size q.length_terms_le_size)
    _ < 2 ^ B * 2 ^ (B + B) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (3 * B) := by rw [← Nat.pow_add, show B + (B + B) = 3 * B by omega]

private theorem integerCoefficientBound_mono (p : QFMatrix n) {τ τ' : ℕ}
    (hτ : τ ≤ τ') (h : p.integerCoefficientBound τ) : p.integerCoefficientBound τ' := by
  induction p with
  | atom op p q =>
    intro factors
    exact ⟨(h factors).1, (h factors).2.trans hτ⟩
  | _ => simp_all [integerCoefficientBound]

/-- The coefficient bits measured by Lemma 6.5 are linear in the original matrix size. -/
theorem integerCoefficientBound_clearDenominators (p : QFMatrix n) :
    p.clearDenominators.integerCoefficientBound (3 * p.size + 1) := by
  induction p with
  | truth | falsity => trivial
  | atom op p q =>
    exact integerCoefficientBound_mono _ (by simp only [size]; omega)
      (integerCoefficientBound_clearDenominators_atom op p q)
  | neg p ih =>
    exact integerCoefficientBound_mono _ (by simp only [size]; omega) ih
  | conj p q hp hq | disj p q hp hq | imp p q hp hq =>
    exact ⟨integerCoefficientBound_mono _ (by simp only [size]; omega) hp,
      integerCoefficientBound_mono _ (by simp only [size]; omega) hq⟩

end QFMatrix

namespace Formula

/-- Both sides of every comparison in the matrix have integer coefficients. -/
def integerCoefficients : {n : ℕ} → Formula n → Prop
  | _, .matrix p => p.integerCoefficients
  | _, .block _ _ body => body.integerCoefficients

/-- Clear the matrix while copying each written quantifier block. -/
def clearDenominators : {n : ℕ} → Formula n → Formula n
  | _, .matrix p => .matrix p.clearDenominators
  | _, .block q w body => .block q w body.clearDenominators

@[simp]
theorem realize_clearDenominators {n : ℕ} (p : Formula n) (v : Fin n → ℝ) :
    p.clearDenominators.realize v ↔ p.realize v := by
  induction p with
  | matrix p => exact p.realize_clearDenominators v
  | block q w body ih => cases q <;> simp [clearDenominators, realize, ih]

theorem integerCoefficients_clearDenominators {n : ℕ} (p : Formula n) :
    p.clearDenominators.integerCoefficients := by
  induction p with
  | matrix p => exact p.integerCoefficients_clearDenominators
  | block q w body ih => exact ih

@[simp]
theorem prefixBlocks_clearDenominators {n : ℕ} (p : Formula n) :
    p.clearDenominators.prefixBlocks = p.prefixBlocks := by
  induction p <;> simp_all [clearDenominators, prefixBlocks]

@[simp]
theorem boundVarCount_clearDenominators {n : ℕ} (p : Formula n) :
    p.clearDenominators.boundVarCount = p.boundVarCount := by
  induction p <;> simp_all [clearDenominators, boundVarCount]

@[simp]
theorem altDepthFrom_clearDenominators {n : ℕ} (p : Formula n) (prev : Option Quantifier) :
    altDepthFrom prev p.clearDenominators = altDepthFrom prev p := by
  induction p generalizing prev <;> simp_all [clearDenominators, altDepthFrom]

@[simp]
theorem altDepth_clearDenominators {n : ℕ} (p : Formula n) :
    p.clearDenominators.altDepth = p.altDepth :=
  p.altDepthFrom_clearDenominators none

/-- Maximum syntactic total degree of the formula's matrix. -/
def matrixDegree : {n : ℕ} → Formula n → ℕ
  | _, .matrix p => p.degree
  | _, .block _ _ body => body.matrixDegree

@[simp]
theorem matrixDegree_clearDenominators {n : ℕ} (p : Formula n) :
    p.clearDenominators.matrixDegree = p.matrixDegree := by
  induction p <;> simp_all [clearDenominators, matrixDegree]

private theorem size_clearDenominators_le_of_size_le {n : ℕ} (p : Formula n) (B : ℕ)
    (h : p.size ≤ B) : p.clearDenominators.size ≤ (B + B + 1) * p.size := by
  induction p with
  | matrix p =>
    have hp := p.size_clearDenominators_le_of_size_le B (by simp [size] at h; omega)
    simp only [clearDenominators, size, Nat.mul_add, Nat.mul_one]
    omega
  | block q w body ih =>
    simp only [clearDenominators, size, Nat.mul_add, Nat.mul_one] at h ⊢
    have hb := ih (by omega)
    have hw := Nat.mul_le_mul_right w (show 1 ≤ B + B + 1 by omega)
    rw [Nat.one_mul] at hw
    omega

/-- Clearing denominators has at most quadratic cost in the original formula size. -/
theorem size_clearDenominators_le {n : ℕ} (p : Formula n) :
    p.clearDenominators.size ≤ (p.size + p.size + 1) * p.size :=
  p.size_clearDenominators_le_of_size_le p.size le_rfl

/-- Transfer an original degree bound to Lemma 6.5 parameters for the cleared formula.
A bound on original formula size controls both comparison count and coefficient bits. -/
theorem matrixBounds_clearDenominators {n : ℕ} (p : Formula n) {s d τ : ℕ}
    (hs : p.size ≤ s) (hd : p.matrixDegree ≤ d) (hτ : 3 * p.size + 1 ≤ τ) :
    p.clearDenominators.matrixBounds s d τ := by
  induction p with
  | matrix p =>
    simp only [size, matrixDegree] at hs hd hτ
    refine ⟨?_, ?_, p.clearDenominators.integerCoefficientBound_mono (by omega)
      p.integerCoefficientBound_clearDenominators⟩
    · rw [p.atomCount_clearDenominators]
      exact p.atomCount_le_size.trans (by omega)
    · simpa using hd
  | block q w body ih =>
    simp only [size, matrixDegree] at hs hd hτ
    exact ih (by omega) hd (by omega)

end Formula

@[simp]
theorem Sentence.realize_clearDenominators (p : Sentence) :
    Sentence.realize p.clearDenominators ↔ Sentence.realize p :=
  Formula.realize_clearDenominators p Fin.elim0

end FMS.FOR

end
