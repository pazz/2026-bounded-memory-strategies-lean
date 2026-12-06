module

public import FMS.Sec7.BestResponseFormula
public import FMS.Sec7.Floats

/-!
# Lemma 7.6, the coefficients of the fixed strategies

The proof of Lemma 7.6: a `u`-bit represented strategy is fixed in the response
formula by the coefficients `a_j` of the ANRs of its rows. The formula fixes a strategy through
its padded table on `Fin b` (`padStrategy`, as in §6); the padded action rows are rows of the
strategy, and the padded update rows push a row forward along the labelling (`padUpdate`), which
keeps an ANR with the same exponents (`hasBoundedRepresentation_padUpdate`).

`anrCoef` chooses the coefficients of an ANR of a row (zero if there is none), `stratCoef` collects
them on the coordinates of a strategy valuation, and `profileCoef` on those of a profile
valuation, as numerical input literals (`floatInput`, a `.scaled` literal of bit size at most
`2u + 4`). If every row has a `u`-bit ANR, these coefficients represent the padded encoding
(`coefRep_stratCoef`), so the fixing equations of the formula determine it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec7.BestResponse

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

/-! ### Floats as input literals -/

/-- A float as a numerical input literal. -/
def floatInput {u : ℕ} : UFloat u → InputNumber
  | .zero => .binary 0
  | .positive m e _ _ => .scaled m e

theorem floatInput_value {u : ℕ} (a : UFloat u) : ((floatInput a).value : ℝ) = a.toReal := by
  cases a with
  | zero => simp [floatInput, InputNumber.value, UFloat.toReal]
  | positive m e _ _ => simp [floatInput, InputNumber.value, UFloat.toReal]

theorem floatInput_bitSize {u : ℕ} (a : UFloat u) (h : a.HasExponentBits u) :
    (floatInput a).bitSize ≤ 2 * u + 4 := by
  cases a with
  | zero => simp [floatInput, InputNumber.bitSize]
  | positive m e lo hi =>
    simp only [UFloat.HasExponentBits] at h
    have hm : m.size ≤ u := Nat.size_le.2 hi
    simp only [floatInput, InputNumber.bitSize, Rat.num_natCast, Int.natAbs_natCast,
      Rat.den_natCast, Nat.size_one]
    omega

/-! ### Coefficients of a row -/

section Row

variable {X : Type*} [Fintype X]

/-- The coefficients of a chosen `u`-bit ANR with `u`-bit exponents of `q` (zero if there is
none). -/
noncomputable def anrCoef (u : ℕ) (q : Distr X) : X → UFloat u :=
  open Classical in if h : ANR.HasBoundedRepresentation u u q then h.choose.coeff else fun _ => .zero

theorem anrCoef_bits (u : ℕ) (q : Distr X) (x : X) : (anrCoef u q x).HasExponentBits u := by
  unfold anrCoef
  split_ifs with h
  · exact h.choose_spec.2 x
  · trivial

theorem anrCoef_spec {u : ℕ} {q : Distr X} (h : ANR.HasBoundedRepresentation u u q) :
    0 < UFloat.coeffSum (anrCoef u q) ∧
      ∀ x, q x * UFloat.coeffSum (anrCoef u q) = (anrCoef u q x).toReal := by
  have e : anrCoef u q = h.choose.coeff := by unfold anrCoef; rw [dite_eq_left h]
  rw [e]
  refine ⟨h.choose.sum_pos, fun x => ?_⟩
  calc q x * UFloat.coeffSum h.choose.coeff
      = h.choose.toDistr x * UFloat.coeffSum h.choose.coeff := by rw [h.choose_spec.1]
    _ = (h.choose.coeff x).toReal := div_mul_cancel₀ _ h.choose.sum_pos.ne'

/-- Pushing a row forward along an embedding keeps a `u`-bit ANR with `u`-bit exponents. -/
theorem hasBoundedRepresentation_padUpdate {M : Type} [Fintype M] {b u : ℕ} (label : M ↪ Fin b)
    {q : Distr M} (h : ANR.HasBoundedRepresentation u u q) :
    ANR.HasBoundedRepresentation u u (padUpdate label q) := by
  classical
  obtain ⟨a, rfl, hbits⟩ := h
  let c : Fin b → UFloat u := fun n => if h : ∃ m, label m = n then a.coeff h.choose else .zero
  have hc (n : Fin b) : (c n).toReal = ∑ m, if label m = n then (a.coeff m).toReal else 0 := by
    by_cases h : ∃ m, label m = n
    · simp only [c, dite_eq_left h]
      rw [Finset.sum_eq_single h.choose]
      · rw [ite_eq_left h.choose_spec]
      · intro m _ hm
        rw [ite_eq_right]
        intro hmn
        exact hm (label.injective (hmn.trans h.choose_spec.symm))
      · simp
    · simp only [c, dite_eq_right h, UFloat.toReal]
      symm
      exact Finset.sum_eq_zero fun m _ => ite_eq_right fun hmn => h ⟨m, hmn⟩
  have hS : UFloat.coeffSum c = UFloat.coeffSum a.coeff := by
    unfold UFloat.coeffSum
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp
  refine ⟨⟨c, hS ▸ a.sum_pos, ?_⟩, ?_, fun n => ?_⟩
  · rw [hS]
    exact uclose_mono a.sum_close (by simpa using Fintype.card_le_of_embedding label)
  · ext n
    change (c n).toReal / UFloat.coeffSum c =
      ∑ m, if label m = n then (a.coeff m).toReal / UFloat.coeffSum a.coeff else 0
    rw [hc, hS, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · simp only [c]
    split_ifs with h
    · exact hbits _
    · trivial

end Row

/-! ### Coefficients of a strategy -/

section Strat

variable {s b a : ℕ}

/-- The ANR coefficients of the rows of the padded table of `τ`, on the coordinates of a
strategy valuation. -/
noncomputable def stratCoef (u : ℕ) (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (p : Fin (stratWidth s b a)) : UFloat u :=
  let (((sg, m), x), kind) := (stratIndex s b a).symm p
  match kind with
  | .inl _ => anrCoef u ((padStrategy τ label).act m sg) x
  | .inr m' => anrCoef u ((padStrategy τ label).up m sg x) m'

theorem stratCoef_action (u : ℕ) (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (sg : Fin s) (m : Fin b) (x : Fin a) :
    stratCoef u τ label (actionIndex sg m x) = anrCoef u ((padStrategy τ label).act m sg) x := by
  simp [stratCoef, actionIndex]

theorem stratCoef_update (u : ℕ) (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (sg : Fin s) (m : Fin b) (x : Fin a) (m' : Fin b) :
    stratCoef u τ label (updateIndex sg m x m') =
      anrCoef u ((padStrategy τ label).up m sg x) m' := by
  simp [stratCoef, updateIndex]

theorem stratCoef_bits (u : ℕ) (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (p : Fin (stratWidth s b a)) : (stratCoef u τ label p).HasExponentBits u := by
  rcases stratIndex_cases p with ⟨sg, m, x, rfl⟩ | ⟨sg, m, x, m', rfl⟩
  · rw [stratCoef_action]; exact anrCoef_bits _ _ _
  · rw [stratCoef_update]; exact anrCoef_bits _ _ _

theorem padded_act_rep {u : ℕ} {τ : FMStrategy (Fin a) (Fin s)}
    (hτ : ∀ m sg, ANR.HasBoundedRepresentation u u (τ.act m sg)) (label : InitialLabel τ b)
    (m : Fin b) (sg : Fin s) :
    ANR.HasBoundedRepresentation u u ((padStrategy τ label).act m sg) := by
  obtain ⟨m', hm'⟩ : ∃ m', (padStrategy τ label).act m sg = τ.act m' sg := ⟨_, rfl⟩
  rw [hm']
  exact hτ m' sg

theorem padded_up_rep {u : ℕ} {τ : FMStrategy (Fin a) (Fin s)}
    (hτ : ∀ m sg x, ANR.HasBoundedRepresentation u u (τ.up m sg x)) (label : InitialLabel τ b)
    (m : Fin b) (sg : Fin s) (x : Fin a) :
    ANR.HasBoundedRepresentation u u ((padStrategy τ label).up m sg x) := by
  obtain ⟨m', hm'⟩ : ∃ m', (padStrategy τ label).up m sg x =
      padUpdate label.embed (τ.up m' sg x) := ⟨_, rfl⟩
  rw [hm']
  exact hasBoundedRepresentation_padUpdate _ (hτ m' sg x)

/-- If every row of `τ` has a `u`-bit ANR with `u`-bit exponents, the chosen coefficients
represent the padded encoding of `τ`. -/
theorem coefRep_stratCoef {u b' : ℕ} {τ : FMStrategy (Fin a) (Fin s)}
    (hτ : τ.IsUBitRepresented u b') (label : InitialLabel τ b) :
    CoefRep (fun p => (stratCoef u τ label p).toReal) (encodePadded τ label) := by
  have hA := padded_act_rep hτ.2.1 label
  have hU := padded_up_rep hτ.2.2 label
  refine ⟨fun sg m => ?_, fun sg m x => ?_, fun sg m j => ?_, fun sg m x j => ?_⟩
  · simp only [stratCoef_action]
    exact (anrCoef_spec (hA m sg)).1
  · simp only [stratCoef_update]
    exact (anrCoef_spec (hU m sg x)).1
  · simp only [stratCoef_action]
    exact (congrArg (· * UFloat.coeffSum (anrCoef u ((padStrategy τ label).act m sg)))
      (encodeStrategy_action (b := b) (padStrategy τ label).act (padStrategy τ label).up sg m
        j)).trans ((anrCoef_spec (hA m sg)).2 j)
  · simp only [stratCoef_update]
    exact (congrArg (· * UFloat.coeffSum (anrCoef u ((padStrategy τ label).up m sg x)))
      (encodeStrategy_update (b := b) (padStrategy τ label).act (padStrategy τ label).up sg m x
        j)).trans ((anrCoef_spec (hU m sg x)).2 j)

end Strat

/-! ### Coefficients of a profile -/

section Profile

variable {k s a : ℕ} {b : Fin k → ℕ}

/-- The coefficients of a bounded profile, on the coordinates of a profile valuation, as input
literals. -/
noncomputable def profileCoef (u : ℕ) (π : FMProfile k (Fin a) (Fin s))
    (hπ : π ∈ boundedProfiles b) (p : Fin (profileWidth s a b)) : InputNumber :=
  floatInput (stratCoef u (π ((profileIndex b).symm p).1)
    (initialLabelOfBound _ (hπ ((profileIndex b).symm p).1)) ((profileIndex b).symm p).2)

theorem profileCoef_apply (u : ℕ) (π : FMProfile k (Fin a) (Fin s))
    (hπ : π ∈ boundedProfiles b) (l : Fin k) (r : Fin (stratWidth s (b l) a)) :
    profileCoef u π hπ (profileIndex b ⟨l, r⟩) =
      floatInput (stratCoef u (π l) (initialLabelOfBound _ (hπ l)) r) := by
  change (fun q : (Σ l : Fin k, Fin (stratWidth s (b l) a)) =>
      floatInput (stratCoef u (π q.1) (initialLabelOfBound _ (hπ q.1)) q.2))
    ((profileIndex b).symm (profileIndex b ⟨l, r⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem profileCoef_bitSize (u : ℕ) (π : FMProfile k (Fin a) (Fin s))
    (hπ : π ∈ boundedProfiles b) (p : Fin (profileWidth s a b)) :
    (profileCoef u π hπ p).bitSize ≤ 2 * u + 4 :=
  floatInput_bitSize _ (stratCoef_bits _ _ _ _)

end Profile

end FMS.Sec7.BestResponse

end
