module

public import FMS.Sec7.ApproxMC
public import FMS.Sec6.ElimInit

/-!
# Lemma 7.14: induced-chain input

`lemma_7_14`. Write `P` for the induced transition
probabilities, `R` for the largest absolute reward, `c = R + 1`, `C = 2R + 1`.

* **Interval evaluation** (`PositiveExpr.evaluate_spec`): on a tree with nonnegative literals and
  positive divisors (`PositiveExpr.Good`) both outward-rounded endpoints enclose the value and are
  `(V, size)`-close to it.
* **Edge expressions** (`edge_spec`, via `outcomes_sum` and the §6 table identities
  `Sec6.inducedProb_eq_table`, `Sec6.inducedRewardMass_eq_table`): an edge is absent iff `P = 0`;
  otherwise the probability tree has value `P` and the reward tree value `c̄ + c`, `c̄` the
  conditional reward. Every tree has at most `treeBound` nodes (`edge_size`).
* **Rows** (`row_spec`): every rounded row is a `U`-bit ANR whose normalised distribution is
  `(U,2)`-close to `P`, using `Γ_V(2(B+N+1)) ≤ Γ_U(1)/8`; stored rewards are within
  `CΓ_V(B) + 2^{-t}` of `c̄` (`edgeInterval_spec`).
* **Value** (`builds_correct`): Lemma 7.9 plus label equality on the shifted chains bounds the
  transition perturbation by `4NCΓ_U(2) < τ/2`; `expectedMPR_le_add` bounds the reward
  perturbation by `3τ/8`.
* **Existence** (`builds_exists`) at the selected precisions (`precisions_spec`).
* **Sizes**: positive induced probabilities are at least `2^{-K}` with
  `K = 2^L + L^{2k+1} + 2k(2^L + L)` (`inducedProb_ge`), which bounds coefficient exponents
  (`hasExponentBits_of_ge`, `exponent_budget`); rewards have `≤ 3L + 12` bits (`rewardBits_le`);
  `N ≤ (L+1)^{2k+1}`, and all bounds are at most `20000 (L+1)^{8k+6}` (`envelope`).
-/

@[expose] public section

namespace FMS.Sec7

open FMS Finset

/-! ### Outward interval evaluation of positive trees -/

section Interval

/-- An upward-rounded result is `(u,1)`-close to the exact value. -/
theorem uclose_roundsUp {u : ℕ} (hu : 2 ≤ u) {z : ℝ} (hz : 0 ≤ z) {c : UFloat u}
    (h : UFloat.RoundsUp z c) : UClose u 1 z c.toReal := by
  obtain ⟨h1, h2⟩ := roundsUp_bounds hu hz h
  have := one_le_G hu
  exact uclose_iff.2 ⟨hu, hz, c.toReal_nonneg, by nlinarith, by simpa using h2⟩

theorem UFloat_toRat_cast {u : ℕ} (a : UFloat u) : ((a.toRat : ℚ) : ℝ) = a.toReal := by
  cases a with
  | zero => simp [UFloat.toRat, UFloat.toReal]
  | positive m e _ _ => simp [UFloat.toRat, UFloat.toReal]

end Interval

end FMS.Sec7

namespace FMS.PositiveExpr

open FMS FMS.Sec7

/-- Literals are nonnegative and every divisor has a positive value. -/
def Good : PositiveExpr → Prop
  | .literal x => 0 ≤ x
  | .add a b => a.Good ∧ b.Good
  | .mul a b => a.Good ∧ b.Good
  | .div a b => a.Good ∧ b.Good ∧ 0 < b.value

theorem Good.value_nonneg : ∀ {e : PositiveExpr}, e.Good → 0 ≤ e.value
  | .literal _, h => h
  | .add _ _, h => add_nonneg h.1.value_nonneg h.2.value_nonneg
  | .mul _ _, h => mul_nonneg h.1.value_nonneg h.2.value_nonneg
  | .div _ _, h => div_nonneg h.1.value_nonneg h.2.1.value_nonneg

theorem sum_value (xs : List PositiveExpr) : (sum xs).value = (xs.map value).sum := by
  induction xs with
  | nil => simp [sum, value]
  | cons a l ih => simp only [sum, List.foldr_cons, value] at ih ⊢; rw [ih]; simp

theorem product_value (xs : List PositiveExpr) : (product xs).value = (xs.map value).prod := by
  induction xs with
  | nil => simp [product, value]
  | cons a l ih => simp only [product, List.foldr_cons, value] at ih ⊢; rw [ih]; simp

theorem sum_size (xs : List PositiveExpr) : (sum xs).size = (xs.map size).sum + xs.length + 1 := by
  induction xs with
  | nil => simp [sum, size]
  | cons a l ih =>
    simp only [sum, List.foldr_cons, size] at ih ⊢; rw [ih]; simp; ring

theorem product_size (xs : List PositiveExpr) :
    (product xs).size = (xs.map size).sum + xs.length + 1 := by
  induction xs with
  | nil => simp [product, size]
  | cons a l ih =>
    simp only [product, List.foldr_cons, size] at ih ⊢; rw [ih]; simp; ring

theorem sum_good {xs : List PositiveExpr} (h : ∀ x ∈ xs, x.Good) : (sum xs).Good := by
  induction xs with
  | nil => show (0 : ℝ) ≤ 0; exact le_rfl
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)⟩

theorem product_good {xs : List PositiveExpr} (h : ∀ x ∈ xs, x.Good) : (product xs).Good := by
  induction xs with
  | nil => show (0 : ℝ) ≤ 1; exact zero_le_one
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)⟩

theorem mem_outward {v : ℕ} {lo hi : ℝ} {I : Interval v} :
    I ∈ (outward v lo hi).run ↔ UFloat.RoundsDown lo I.lo ∧ UFloat.RoundsUp hi I.hi := Iff.rfl

theorem outward_nonempty {v : ℕ} (hv : 1 ≤ v) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    (outward v lo hi).run.Nonempty := by
  obtain ⟨a, ha⟩ := roundsDown_exists (u := v) hv hlo
  obtain ⟨b, hb⟩ := roundsUp_exists (u := v) hv hhi
  exact ⟨⟨a, b⟩, ha, hb⟩

/-- **Outward evaluation**: on a good tree the interval
evaluation has a result, and both endpoints of every result enclose the value and are
`(v, size)`-close to it. -/
theorem evaluate_spec {v : ℕ} (hv : 2 ≤ v) : ∀ (e : PositiveExpr), e.Good →
    (evaluate v e).run.Nonempty ∧ ∀ I ∈ (evaluate v e).run,
      I.lo.toReal ≤ e.value ∧ e.value ≤ I.hi.toReal ∧
      UClose v e.size e.value I.lo.toReal ∧ UClose v e.size e.value I.hi.toReal
  | .literal x, hx => by
    have hx : 0 ≤ x := hx
    refine ⟨outward_nonempty (by omega) hx hx, fun I hI => ?_⟩
    obtain ⟨h1, h2⟩ := (mem_outward).1 hI
    exact ⟨h1.1, h2.1, uclose_roundsDown hv hx h1, uclose_roundsUp hv hx h2⟩
  | .add a b, ⟨ha, hb⟩ => by
    obtain ⟨hna, hsa⟩ := evaluate_spec hv a ha
    obtain ⟨hnb, hsb⟩ := evaluate_spec hv b hb
    refine ⟨?_, fun I hI => ?_⟩
    · refine setM_run_bind_nonempty hna fun x _ => setM_run_bind_nonempty hnb fun y _ =>
        outward_nonempty (by omega) (add_nonneg x.lo.toReal_nonneg y.lo.toReal_nonneg)
          (add_nonneg x.hi.toReal_nonneg y.hi.toReal_nonneg)
    · simp only [evaluate, setM_mem_run_bind] at hI
      obtain ⟨x, hx, y, hy, hI⟩ := hI
      obtain ⟨h1, h2⟩ := (mem_outward).1 hI
      obtain ⟨xa1, xa2, xa3, xa4⟩ := hsa x hx
      obtain ⟨yb1, yb2, yb3, yb4⟩ := hsb y hy
      have k1 := uclose_roundsDown hv (add_nonneg x.lo.toReal_nonneg y.lo.toReal_nonneg) h1
      have k2 := uclose_roundsUp hv (add_nonneg x.hi.toReal_nonneg y.hi.toReal_nonneg) h2
      refine ⟨h1.1.trans (add_le_add xa1 yb1), (add_le_add xa2 yb2).trans h2.1, ?_, ?_⟩
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_add xa3 yb3) k1)
          (by simp only [size]; omega)
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_add xa4 yb4) k2)
          (by simp only [size]; omega)
  | .mul a b, ⟨ha, hb⟩ => by
    obtain ⟨hna, hsa⟩ := evaluate_spec hv a ha
    obtain ⟨hnb, hsb⟩ := evaluate_spec hv b hb
    refine ⟨?_, fun I hI => ?_⟩
    · refine setM_run_bind_nonempty hna fun x _ => setM_run_bind_nonempty hnb fun y _ =>
        outward_nonempty (by omega) (mul_nonneg x.lo.toReal_nonneg y.lo.toReal_nonneg)
          (mul_nonneg x.hi.toReal_nonneg y.hi.toReal_nonneg)
    · simp only [evaluate, setM_mem_run_bind] at hI
      obtain ⟨x, hx, y, hy, hI⟩ := hI
      obtain ⟨h1, h2⟩ := (mem_outward).1 hI
      obtain ⟨xa1, xa2, xa3, xa4⟩ := hsa x hx
      obtain ⟨yb1, yb2, yb3, yb4⟩ := hsb y hy
      have k1 := uclose_roundsDown hv (mul_nonneg x.lo.toReal_nonneg y.lo.toReal_nonneg) h1
      have k2 := uclose_roundsUp hv (mul_nonneg x.hi.toReal_nonneg y.hi.toReal_nonneg) h2
      refine ⟨h1.1.trans (mul_le_mul xa1 yb1 y.lo.toReal_nonneg ha.value_nonneg), ?_, ?_, ?_⟩
      · exact (mul_le_mul xa2 yb2 hb.value_nonneg x.hi.toReal_nonneg).trans h2.1
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_mul xa3 yb3) k1)
          (by simp only [size]; omega)
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_mul xa4 yb4) k2)
          (by simp only [size]; omega)
  | .div a b, ⟨ha, hb, hbpos⟩ => by
    obtain ⟨hna, hsa⟩ := evaluate_spec hv a ha
    obtain ⟨hnb, hsb⟩ := evaluate_spec hv b hb
    have hpos : ∀ y ∈ (evaluate v b).run, 0 < y.lo.toReal ∧ 0 < y.hi.toReal := fun y hy => by
      obtain ⟨-, -, h3, h4⟩ := hsb y hy
      exact ⟨(uclose_pos_iff h3).1 hbpos, (uclose_pos_iff h4).1 hbpos⟩
    refine ⟨?_, fun I hI => ?_⟩
    · refine setM_run_bind_nonempty hna fun x _ => setM_run_bind_nonempty hnb fun y hy => ?_
      obtain ⟨z, hz⟩ := outward_nonempty (v := v) (by omega)
        (div_nonneg x.lo.toReal_nonneg y.hi.toReal_nonneg)
        (div_nonneg x.hi.toReal_nonneg y.lo.toReal_nonneg)
      exact ⟨z, (hpos y hy).1, (hpos y hy).2, hz⟩
    · simp only [evaluate, setM_mem_run_bind] at hI
      obtain ⟨x, hx, hI⟩ := hI
      obtain ⟨y, hy, hI⟩ := (setM_mem_run_bind _ _ _).1 hI
      have hI2 : I ∈ (outward v (x.lo.toReal / y.hi.toReal) (x.hi.toReal / y.lo.toReal)).run :=
        hI.2.2
      obtain ⟨h1, h2⟩ := (mem_outward).1 hI2
      obtain ⟨xa1, xa2, xa3, xa4⟩ := hsa x hx
      obtain ⟨yb1, yb2, yb3, yb4⟩ := hsb y hy
      obtain ⟨ylo, yhi⟩ := hpos y hy
      have k1 := uclose_roundsDown hv (div_nonneg x.lo.toReal_nonneg y.hi.toReal_nonneg) h1
      have k2 := uclose_roundsUp hv (div_nonneg x.hi.toReal_nonneg y.lo.toReal_nonneg) h2
      have hav := ha.value_nonneg
      refine ⟨h1.1.trans ?_, le_trans ?_ h2.1, ?_, ?_⟩
      · exact div_le_div₀ hav xa1 hbpos yb2
      · exact div_le_div₀ x.hi.toReal_nonneg xa2 ylo yb1
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_div xa3 yb4 hbpos yhi) k1)
          (by simp only [size]; omega)
      · exact uclose_mono (proposition_7_7_2 _ _ _ _ _ _ (uclose_div xa4 yb3 hbpos ylo) k2)
          (by simp only [size]; omega)

end FMS.PositiveExpr

namespace FMS.Sec7

open FMS Finset


/-! ### The expanded edge expressions -/

section Edge

open FOR.ExFOR PositiveExpr

theorem sum_filterMap_ite {α β : Type*} (l : List α) (c : α → Prop) [DecidablePred c]
    (w : α → β) (F : α × β → ℝ) :
    ((l.filterMap fun t => if c t then some (t, w t) else none).map F).sum =
      (l.map fun t => if c t then F (t, w t) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    by_cases h : c a <;> simp [h, ih]

theorem filterMap_ite_eq_nil {α β : Type*} (l : List α) (c : α → Prop) [DecidablePred c]
    (w : α → β) :
    (l.filterMap fun t => if c t then some (t, w t) else none) = [] ↔ ∀ t ∈ l, ¬ c t := by
  rw [List.filterMap_eq_nil_iff]
  refine forall₂_congr fun t _ => ?_
  by_cases h : c t <;> simp [h]

theorem mem_filterMap_ite {α β : Type*} {l : List α} {c : α → Prop} [DecidablePred c]
    {w : α → β} {tw : α × β}
    (h : tw ∈ l.filterMap fun t => if c t then some (t, w t) else none) :
    c tw.1 ∧ tw.2 = w tw.1 := by
  obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 h
  by_cases hc : c t
  · simp only [hc, ite_true, Option.some.injEq] at ht
    subst ht; exact ⟨hc, rfl⟩
  · simp [hc] at ht

theorem ANRCoeff_value_nonneg (c : ANRCoeff) : (0 : ℝ) ≤ (c.number.value : ℝ) := by
  cases c with
  | zero => simp [ANRCoeff.number, InputNumber.value]
  | positive f e => simp only [ANRCoeff.number, InputNumber.value]; positivity

theorem ANRCoeff_value_pos_iff (c : ANRCoeff) :
    (0 : ℝ) < (c.number.value : ℝ) ↔ InducedApprox.coeffIsPositive c = true := by
  cases c with
  | zero => simp [ANRCoeff.number, InputNumber.value, InducedApprox.coeffIsPositive]
  | positive f e =>
    simp only [ANRCoeff.number, InputNumber.value, InducedApprox.coeffIsPositive, bne_iff_ne,
      ne_eq]
    push_cast
    constructor
    · intro h hf; subst hf; simp at h
    · intro hf; have : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf
      positivity

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

theorem gameFactor_value (t : Fin entries) :
    (InducedApprox.gameFactor (G := G) t).value = (G.probability t : ℝ) := by
  simp only [InducedApprox.gameFactor, PositiveExpr.value, sum_value, List.map_map,
    GameInput.probability, GameInput.rowMass]
  push_cast [Rat.cast_list_sum]
  simp [Function.comp_def, PositiveExpr.value]

theorem gameFactor_good (hv : G.Valid) (t : Fin entries) :
    (InducedApprox.gameFactor (G := G) t).Good := by
  refine ⟨ANRCoeff_value_nonneg _, sum_good ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨q, -, rfl⟩
    exact ANRCoeff_value_nonneg _
  · have h := hv.2.1 (G.entry t).source (G.entry t).action
    simp only [GameInput.rowMass] at h
    rw [sum_value, List.map_map]
    have : (0 : ℝ) < (((G.row (G.entry t).source (G.entry t).action).map
        fun q => (G.entry q).coeff.number.value).sum : ℚ) := by exact_mod_cast h
    push_cast [Rat.cast_list_sum] at this
    simpa [Function.comp_def, PositiveExpr.value] using this

theorem expression_value {X : Type} [Fintype X] [DecidableEq X] {p : Distr X}
    (r : EncodedDistr p) {order : List X} (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    (i : X) : (r.expression order i).value = p i := by
  have h : (r.expression order i).value = r.row.toDistr i := by
    simp only [EncodedDistr.expression, PositiveExpr.value, sum_value, List.map_map]
    rw [show (PositiveExpr.value ∘ fun j => PositiveExpr.literal (r.row.coeff j).toReal) =
      fun j => (r.row.coeff j).toReal from rfl, list_sum_map_eq_sum complete nodup]
    rfl
  rw [h, r.decodes]

theorem expression_good {X : Type} [Fintype X] [DecidableEq X] {p : Distr X}
    (r : EncodedDistr p) {order : List X} (complete : ∀ i, i ∈ order) (nodup : order.Nodup)
    (i : X) : (r.expression order i).Good := by
  refine ⟨(r.row.coeff i).toReal_nonneg, sum_good ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨q, -, rfl⟩
    exact (r.row.coeff q).toReal_nonneg
  · simp only [sum_value, List.map_map]
    rw [show (PositiveExpr.value ∘ fun j => PositiveExpr.literal (r.row.coeff j).toReal) =
      fun j => (r.row.coeff j).toReal from rfl, list_sum_map_eq_sum complete nodup]
    exact r.row.sum_pos

end Edge


/-! ### Outcome terms -/

section Outcomes

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- The positive weight expression of an outcome entry (as in `InducedApprox.outcomes`). -/
noncomputable def termExpr (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ) (t : Fin entries) :
    PositiveExpr :=
  (InducedApprox.gameFactor (G := G) t).mul (PositiveExpr.product ((List.finRange k).map fun j =>
    (((enc j).act (x.2.1 j) (x.2.2 j)).expression (List.finRange actions)
      ((G.entry t).action j)).mul
    (((enc j).up (x.2.1 j) (x.2.2 j) ((G.entry t).action j)).expression Finset.univ.toList
      (y.2.1 j))))

/-- The selection condition of an outcome entry (as in `InducedApprox.outcomes`). -/
def termCond (G : GameInput k states actions signals rewards entries)
    (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ) (t : Fin entries) : Prop :=
  (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧ (G.entry t).signal = y.2.2 ∧
    InducedApprox.coeffIsPositive (G.entry t).coeff = true ∧
    ∀ j, (((enc j).act (x.2.1 j) (x.2.2 j)).row.coeff ((G.entry t).action j)).isZero = false ∧
      (((enc j).up (x.2.1 j) (x.2.2 j) ((G.entry t).action j)).row.coeff (y.2.1 j)).isZero = false

open Classical in
theorem outcomes_eq (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ) :
    InducedApprox.outcomes (game := game) G enc x y = (List.finRange entries).filterMap fun t =>
      if termCond G enc x y t then some (t, termExpr G enc x y t) else none := by
  unfold InducedApprox.outcomes
  refine List.filterMap_congr fun t _ => ?_
  simp only [termCond, termExpr]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · simp only [h, ite_false]

theorem encoded_pos_iff {X : Type} [Fintype X] {p : Distr X} (r : EncodedDistr p) (i : X) :
    0 < p i ↔ (r.row.coeff i).isZero = false := by
  have : p i = r.row.toDistr i := by rw [r.decodes]
  rw [this, UFloat_isZero_eq_false_iff]
  exact div_pos_iff_of_pos_right r.row.sum_pos

theorem mul_pos_iff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun h => ⟨lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_⟩,
    fun h => mul_pos h.1 h.2⟩
  · rw [← h0, zero_mul] at h; exact lt_irrefl _ h
  · rw [← h0, mul_zero] at h; exact lt_irrefl _ h

theorem prod_pos_iff_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) :
    0 < ∏ i ∈ s, f i ↔ ∀ i ∈ s, 0 < f i := by
  refine ⟨fun hp i hi => lt_of_le_of_ne (h i hi) fun h0 => ?_, Finset.prod_pos⟩
  rw [Finset.prod_eq_zero hi h0.symm] at hp
  exact lt_irrefl _ hp

theorem termExpr_value (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ)
    (t : Fin entries) :
    (termExpr G enc x y t).value =
      (G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 := by
  simp only [termExpr, PositiveExpr.value, gameFactor_value, product_value, List.map_map]
  congr 1
  rw [Game.jointProb, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, PositiveExpr.value]
  rw [expression_value _ (List.mem_finRange) (List.nodup_finRange _),
    expression_value _ (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (Finset.nodup_toList _)]

theorem termExpr_good (hv : G.Valid) (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ)
    (t : Fin entries) : (termExpr G enc x y t).Good := by
  refine ⟨gameFactor_good hv t, product_good ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨j, -, rfl⟩
  exact ⟨expression_good _ List.mem_finRange (List.nodup_finRange _) _,
    expression_good _ (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (Finset.nodup_toList _) _⟩

theorem probability_nonneg (hv : G.Valid) (t : Fin entries) : (0 : ℝ) ≤ (G.probability t : ℝ) := by
  have h := hv.2.1 (G.entry t).source (G.entry t).action
  have h1 := ANRCoeff_value_nonneg (G.entry t).coeff
  simp only [GameInput.probability]
  push_cast
  exact div_nonneg h1 (by exact_mod_cast h.le)

/-- A selected term has a positive value; an unselected term with the right endpoints has value
zero. -/
theorem termValue_pos_iff (hv : G.Valid) (enc : ∀ j, EncodedStrategy (σ j))
    (x y : game.InducedState σ) (t : Fin entries) (hbase : (G.entry t).source = x.1 ∧
      (G.entry t).target = y.1 ∧ (G.entry t).signal = y.2.2) :
    0 < (G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 ↔
      termCond G enc x y t := by
  have hrow := hv.2.1 (G.entry t).source (G.entry t).action
  have hrowR : (0 : ℝ) < (G.rowMass (G.entry t).source (G.entry t).action : ℝ) := by
    exact_mod_cast hrow
  have hprob : 0 < (G.probability t : ℝ) ↔ InducedApprox.coeffIsPositive (G.entry t).coeff = true := by
    rw [← ANRCoeff_value_pos_iff]
    simp only [GameInput.probability]
    push_cast
    exact div_pos_iff_of_pos_right hrowR
  have hJ : 0 < Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 ↔
      ∀ j, (((enc j).act (x.2.1 j) (x.2.2 j)).row.coeff ((G.entry t).action j)).isZero = false ∧
        (((enc j).up (x.2.1 j) (x.2.2 j) ((G.entry t).action j)).row.coeff (y.2.1 j)).isZero =
          false := by
    unfold Game.jointProb
    rw [prod_pos_iff_nonneg _ _ (fun j _ => mul_nonneg ((σ j).act _ _ |>.nonneg _)
      ((σ j).up _ _ _ |>.nonneg _))]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun j => ?_
    rw [mul_pos_iff_nonneg ((σ j).act _ _ |>.nonneg _) ((σ j).up _ _ _ |>.nonneg _),
      encoded_pos_iff, encoded_pos_iff]
  rw [mul_pos_iff_nonneg (probability_nonneg hv t)
    (Game.jointProb_nonneg σ _ _ _ _), hprob, hJ]
  unfold termCond
  tauto

/-- Weighted sums over the outcome list are sums over the table. -/
theorem outcomes_sum (hv : G.Valid) (enc : ∀ j, EncodedStrategy (σ j))
    (x y : game.InducedState σ) (g : Fin entries → ℝ) :
    ((InducedApprox.outcomes (game := game) G enc x y).map fun tw => g tw.1 * tw.2.value).sum =
      ∑ t, if (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧
        (G.entry t).signal = y.2.2 then
        g t * ((G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1)
        else 0 := by
  classical
  rw [outcomes_eq, sum_filterMap_ite, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : termCond G enc x y t
  · rw [ite_eq_left hc, ite_eq_left (⟨hc.1, hc.2.1, hc.2.2.1⟩ : _ ∧ _ ∧ _), termExpr_value]
  · rw [ite_eq_right hc]
    split_ifs with hb
    · have h0 := (termValue_pos_iff hv enc x y t hb).not.2 hc
      have hnn := mul_nonneg (probability_nonneg hv t) (Game.jointProb_nonneg σ x.2.1 x.2.2
        (G.entry t).action y.2.1)
      rw [le_antisymm (not_lt.1 h0) hnn, mul_zero]
    · rfl

theorem outcomes_mem (hv : G.Valid) (enc : ∀ j, EncodedStrategy (σ j))
    (x y : game.InducedState σ) {tw : Fin entries × PositiveExpr}
    (h : tw ∈ InducedApprox.outcomes (game := game) G enc x y) :
    termCond G enc x y tw.1 ∧ tw.2 = termExpr G enc x y tw.1 ∧ tw.2.Good ∧ 0 < tw.2.value := by
  classical
  rw [outcomes_eq] at h
  obtain ⟨hc, hw⟩ := mem_filterMap_ite h
  refine ⟨hc, hw, hw ▸ termExpr_good hv enc x y _, ?_⟩
  rw [hw, termExpr_value]
  exact (termValue_pos_iff hv enc x y _ ⟨hc.1, hc.2.1, hc.2.2.1⟩).2 hc

theorem outcomes_eq_nil_iff (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ) :
    InducedApprox.outcomes (game := game) G enc x y = [] ↔ game.inducedProb σ x y = 0 := by
  classical
  have htab : game.inducedProb σ x y = _ := Sec6.inducedProb_eq_table hRep σ x y
  rw [htab, outcomes_eq, filterMap_ite_eq_nil]
  have hnn : ∀ t, 0 ≤ (if (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧
      (G.entry t).signal = y.2.2 then (G.probability t : ℝ) *
        Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 else 0) := fun t => by
    split_ifs
    · exact mul_nonneg (probability_nonneg hv t) (Game.jointProb_nonneg σ _ _ _ _)
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ => hnn t]
  constructor
  · intro h t _
    split_ifs with hb
    · have := (termValue_pos_iff hv enc x y t hb).not.2 (h t (List.mem_finRange t))
      exact le_antisymm (not_lt.1 this) (hnn t |>.trans_eq (ite_eq_left hb))
    · rfl
  · intro h t _ hc
    have hb : (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧ (G.entry t).signal = y.2.2 :=
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have := h t (Finset.mem_univ t)
    rw [ite_eq_left hb] at this
    exact (lt_irrefl 0) (this ▸ (termValue_pos_iff hv enc x y t hb).2 hc)

end Outcomes


/-! ### Edge values -/

section EdgeSpec

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

theorem induced_maxReward_spec (G : GameInput k states actions signals rewards entries) :
    0 ≤ InducedApprox.maxReward G ∧
      ∀ r, |(G.reward r).value| ≤ InducedApprox.maxReward G := by
  unfold InducedApprox.maxReward
  set g : ℚ → Fin rewards → ℚ := fun C i => max C |(G.reward i).value| with hg
  have hin : ∀ C i, C ≤ g C i := fun C i => le_max_left _ _
  refine ⟨foldl_ge g hin _ 0, fun r => ?_⟩
  exact le_foldl_of_mem g hin (b := r) (fun C => le_max_right _ _) _ 0 (List.mem_finRange r)

/-- **The edge expressions**: the edge is absent exactly when
the induced transition probability is zero; otherwise its probability expression has the exact
induced probability as value and its reward expression the shifted conditional reward. -/
theorem edge_spec (hv : G.Valid) (hRep : G.Represents game) (enc : ∀ j, EncodedStrategy (σ j))
    (j : Fin k) (x y : game.InducedState σ) :
    (InducedApprox.edge (game := game) G enc j x y = none ↔ game.inducedProb σ x y = 0) ∧
    ∀ p r, InducedApprox.edge (game := game) G enc j x y = some (p, r) →
      p.Good ∧ r.Good ∧ p.value = game.inducedProb σ x y ∧ 0 < p.value ∧
      r.value = game.inducedRewardMass σ j x y / game.inducedProb σ x y +
        ((InducedApprox.maxReward G + 1 : ℚ) : ℝ) := by
  obtain ⟨hR0, hR⟩ := induced_maxReward_spec G
  have hnil := outcomes_eq_nil_iff hv hRep enc x y
  have hP0 := game.inducedProb_nonneg σ x y
  set terms := InducedApprox.outcomes (game := game) G enc x y with hterms
  have hpv : (PositiveExpr.sum (terms.map Prod.snd)).value = game.inducedProb σ x y := by
    rw [sum_value, List.map_map]
    have h := outcomes_sum hv enc x y (fun _ => 1)
    simp only [one_mul] at h
    rw [show (PositiveExpr.value ∘ Prod.snd) = fun tw : Fin entries × PositiveExpr => tw.2.value
      from rfl, h]
    have htab : game.inducedProb σ x y = _ := Sec6.inducedProb_eq_table hRep σ x y
    rw [htab]
  unfold InducedApprox.edge
  simp only [← hterms]
  constructor
  · by_cases he : terms = []
    · simp [he, ← hnil]
    · simp only [List.isEmpty_iff, he, ite_false, reduceCtorEq, false_iff]
      exact fun h => he (hnil.2 h)
  · intro p r hpr
    by_cases he : terms = []
    · simp [he] at hpr
    · simp only [List.isEmpty_iff, he, ite_false, Option.some.injEq, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hPpos : 0 < game.inducedProb σ x y := lt_of_le_of_ne hP0 fun h => he (hnil.2 h.symm)
      have hgood : ∀ tw ∈ terms, tw.2.Good := fun tw h => (outcomes_mem hv enc x y h).2.2.1
      have hpgood : (PositiveExpr.sum (terms.map Prod.snd)).Good := sum_good fun w hw => by
        obtain ⟨tw, htw, rfl⟩ := List.mem_map.1 hw
        exact hgood tw htw
      refine ⟨hpgood, ⟨sum_good fun w hw => ?_, hpgood, by rw [hpv]; exact hPpos⟩, hpv,
        by rw [hpv]; exact hPpos, ?_⟩
      · obtain ⟨tw, htw, rfl⟩ := List.mem_map.1 hw
        refine ⟨?_, hgood tw htw⟩
        have h1 := (abs_le.1 (hR ((G.entry tw.1).reward j))).1
        show (0 : ℝ) ≤ (((G.reward ((G.entry tw.1).reward j)).value +
          InducedApprox.maxReward G + 1 : ℚ) : ℝ)
        have : (0 : ℚ) ≤ (G.reward ((G.entry tw.1).reward j)).value +
            InducedApprox.maxReward G + 1 := by linarith
        exact_mod_cast this
      · -- the reward expression
        simp only [PositiveExpr.value]
        rw [hpv, sum_value, List.map_map]
        have h := outcomes_sum hv enc x y (fun t =>
          (((G.reward ((G.entry t).reward j)).value + InducedApprox.maxReward G + 1 : ℚ) : ℝ))
        have hmass : (List.map (PositiveExpr.value ∘ fun x : Fin entries × PositiveExpr =>
            (PositiveExpr.literal (((G.reward ((G.entry x.1).reward j)).value +
              InducedApprox.maxReward G + 1 : ℚ) : ℝ)).mul x.2) terms) =
            terms.map fun tw => (((G.reward ((G.entry tw.1).reward j)).value +
              InducedApprox.maxReward G + 1 : ℚ) : ℝ) * tw.2.value := rfl
        rw [hmass, h]
        have hmtab : game.inducedRewardMass σ j x y = _ :=
          Sec6.inducedRewardMass_eq_table hRep σ j x y
        have htab : game.inducedProb σ x y = _ := Sec6.inducedProb_eq_table hRep σ x y
        set c : ℝ := ((InducedApprox.maxReward G + 1 : ℚ) : ℝ) with hc
        have key : (∑ t, if (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧
            (G.entry t).signal = y.2.2 then
            (((G.reward ((G.entry t).reward j)).value + InducedApprox.maxReward G + 1 : ℚ) : ℝ) *
              ((G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1)
            else 0) =
            (∑ t, if (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧
              (G.entry t).signal = y.2.2 then
              ((G.reward ((G.entry t).reward j)).value : ℝ) *
                ((G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1)
              else 0) +
            c * ∑ t, if (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧
              (G.entry t).signal = y.2.2 then
              (G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1
              else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs
          · rw [hc]; push_cast; ring
          · simp
        rw [div_add' _ _ _ hPpos.ne']
        congr 1
        linear_combination key - hmtab - c * htab

end EdgeSpec


/-! ### Edge intervals and rounded rows -/

section Rows

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- The reward mass is at most `R` times the probability, `R` the largest absolute reward. -/
theorem abs_rewardMass_le (hv : G.Valid) (hRep : G.Represents game) (j : Fin k)
    (x y : game.InducedState σ) :
    |game.inducedRewardMass σ j x y| ≤ (InducedApprox.maxReward G : ℝ) * game.inducedProb σ x y := by
  obtain ⟨-, hR⟩ := induced_maxReward_spec G
  have hmtab : game.inducedRewardMass σ j x y = _ := Sec6.inducedRewardMass_eq_table hRep σ j x y
  have htab : game.inducedProb σ x y = _ := Sec6.inducedProb_eq_table hRep σ x y
  rw [hmtab, htab, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  split_ifs
  · have hw := mul_nonneg (probability_nonneg hv t) (Game.jointProb_nonneg σ x.2.1 x.2.2
      (G.entry t).action y.2.1)
    rw [abs_mul, abs_of_nonneg hw]
    have h := hR ((G.entry t).reward j)
    have h' : |((G.reward ((G.entry t).reward j)).value : ℝ)| ≤ (InducedApprox.maxReward G : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast h
    exact mul_le_mul_of_nonneg_right h' hw
  · simp

/-- **Edge intervals**. An absent edge has the zero interval.
On an edge, the probability interval encloses the induced probability and both endpoints are
`(V,B)`-close to it, and the stored reward is within `Γ_V(B) (c̄ + c) + 2^{-t}` of the
conditional reward `c̄`, where `c` is the shift and `t = ⌈log₂(8/τ)⌉`. -/
theorem edgeInterval_spec (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) (x y : game.InducedState σ) {V B : ℕ}
    (hV : 2 ≤ V) {τ : ℚ}
    (hsize : ∀ p r, InducedApprox.edge (game := game) G enc j x y = some (p, r) →
      p.size ≤ B ∧ r.size ≤ B)
    {b : Interval V × ℚ}
    (hb : b ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
      (InducedApprox.edge (game := game) G enc j x y)).run) :
    (game.inducedProb σ x y = 0 → b.1.lo = .zero ∧ b.1.hi = .zero) ∧
    (0 < game.inducedProb σ x y →
      b.1.lo.toReal ≤ game.inducedProb σ x y ∧ game.inducedProb σ x y ≤ b.1.hi.toReal ∧
      UClose V B (game.inducedProb σ x y) b.1.lo.toReal ∧
      UClose V B (game.inducedProb σ x y) b.1.hi.toReal ∧
      |(b.2 : ℝ) - game.inducedRewardMass σ j x y / game.inducedProb σ x y| ≤
        gamma V B * (game.inducedRewardMass σ j x y / game.inducedProb σ x y +
          ((InducedApprox.maxReward G + 1 : ℚ) : ℝ)) +
          1 / 2 ^ ApproxPrecision.ceilLog₂ (8 / τ)) := by
  obtain ⟨hnone, hsome⟩ := edge_spec hv hRep enc j x y
  have hP0 := game.inducedProb_nonneg σ x y
  constructor
  · intro hP
    rw [hnone.2 hP] at hb
    simp only [InducedApprox.edgeInterval, setM_mem_run_pure] at hb
    subst hb
    exact ⟨rfl, rfl⟩
  · intro hP
    cases he : InducedApprox.edge (game := game) G enc j x y with
    | none => exact absurd (hnone.1 he) hP.ne'
    | some pr =>
      obtain ⟨p, r⟩ := pr
      obtain ⟨hpg, hrg, hpv, -, hrv⟩ := hsome p r he
      obtain ⟨hps, hrs⟩ := hsize p r he
      rw [he] at hb
      simp only [InducedApprox.edgeInterval, setM_mem_run_bind, setM_mem_run_pure] at hb
      obtain ⟨prob, hprob, reward, hreward, rfl⟩ := hb
      obtain ⟨-, hp⟩ := evaluate_spec hV p hpg
      obtain ⟨-, hr⟩ := evaluate_spec hV r hrg
      obtain ⟨p1, p2, p3, p4⟩ := hp prob hprob
      obtain ⟨-, -, r3, -⟩ := hr reward hreward
      rw [hpv] at p1 p2 p3 p4
      refine ⟨p1, p2, uclose_mono p3 hps, uclose_mono p4 hps, ?_⟩
      -- the reward
      set t := ApproxPrecision.ceilLog₂ (8 / τ)
      obtain ⟨f1, f2⟩ := floorTo_value t (reward.lo.toRat - (InducedApprox.maxReward G + 1))
      have f1' := (Rat.cast_le (K := ℝ)).2 f1
      have f2' := (Rat.cast_lt (K := ℝ)).2 f2
      push_cast [UFloat_toRat_cast] at f1' f2'
      have hcl := abs_sub_le_of_uclose (uclose_mono r3 hrs)
      rw [hrv] at hcl
      have hg0 := gamma_nonneg hV B
      simp only
      push_cast at hcl ⊢
      rw [abs_le] at hcl ⊢
      have ht : (0 : ℝ) < 1 / 2 ^ t := by positivity
      constructor <;> linarith [hcl.1, hcl.2]

/-- **A rounded row**. Whatever results the interval
evaluation and the rounded row normalisation return, the coefficients form a `U`-bit ANR whose
normalised distribution is `(U,2)`-close to the induced row. A row with one successor uses the
exact coefficient `1`; otherwise `pₑ / G_U² ≤ bₑ ≤ pₑ` by the precision constraint
`Γ_V(2(B+N+1)) ≤ Γ_U(1)/8`. -/
theorem row_spec (hv : G.Valid) (hRep : G.Represents game) (enc : ∀ j, EncodedStrategy (σ j))
    (j : Fin k) (x : game.InducedState σ) {U V B : ℕ} (hU : 2 ≤ U) (hUV : U ≤ V)
    (hprec : gamma V (2 * (B + Fintype.card (game.InducedState σ) + 1)) ≤ gamma U 1 / 8)
    (hsize : ∀ y p r, InducedApprox.edge (game := game) G enc j x y = some (p, r) →
      p.size ≤ B ∧ r.size ≤ B) {τ : ℚ}
    (bounds : game.InducedState σ → Interval V × ℚ)
    (hb : ∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
      (InducedApprox.edge (game := game) G enc j x y)).run)
    (coeff : game.InducedState σ → UFloat U)
    (hsingle : (∃! y, ((bounds y).1.lo).isZero = false) → ∀ y, coeff y ∈
      ((FloatArithmetic.relational U).literal (if ((bounds y).1.lo).isZero then 0 else 1)).run)
    (hmulti : ¬ (∃! y, ((bounds y).1.lo).isZero = false) →
      ∃ order : List (game.InducedState σ), order.Nodup ∧ (∀ y, y ∈ order) ∧
        ∃ total : UFloat V,
          UFloat.RoundedSum UFloat.RoundsUp (order.map fun y => (bounds y).1.hi) total ∧
          0 < total.toReal ∧ ∀ y, UFloat.RoundsDown ((bounds y).1.lo.toReal / total.toReal)
            (coeff y)) :
    0 < UFloat.coeffSum coeff ∧
      UClose U (Fintype.card (game.InducedState σ)) (UFloat.coeffSum coeff) 1 ∧
      (∀ y, UClose U 2 (game.inducedProb σ x y) ((coeff y).toReal / UFloat.coeffSum coeff)) ∧
      ∀ y, (coeff y).toReal ≤ 1 ∧ game.inducedProb σ x y ≤ Sec7.G U ^ 2 * (coeff y).toReal := by
  set N := Fintype.card (game.InducedState σ) with hN
  set P := game.inducedProb σ x with hPdef
  have hV : 2 ≤ V := hU.trans hUV
  have hP0 : ∀ y, 0 ≤ P y := fun y => game.inducedProb_nonneg σ x y
  have hPsum : ∑ y, P y = 1 := game.inducedProb_row_sum σ x
  have hspec := fun y => edgeInterval_spec hv hRep enc j x y hV (hsize y) (hb y)
  have hlz : ∀ y, ((bounds y).1.lo).isZero = false ↔ 0 < P y := fun y => by
    rcases (hP0 y).eq_or_lt with h | h
    · rw [(hspec y).1 h.symm |>.1]; simp [UFloat.isZero, ← h]
    · rw [UFloat_isZero_eq_false_iff]
      exact ⟨fun _ => h, fun _ => (uclose_pos_iff ((hspec y).2 h).2.2.1).1 h⟩
  by_cases hs : ∃! y, ((bounds y).1.lo).isZero = false
  · have hc := hsingle hs
    obtain ⟨y0, hy0, huniq⟩ := hs
    have hcv : ∀ y, (coeff y).toReal = if y = y0 then 1 else 0 := fun y => by
      have h := hc y
      by_cases hy : y = y0
      · subst hy
        rw [hy0] at h
        have h' : UFloat.RoundsDown (((1 : ℚ) : ℝ)) (coeff y) := h
        rw [Rat.cast_one] at h'
        simp [roundsDown_one (by omega) h']
      · have hz : ((bounds y).1.lo).isZero = true := by
          by_contra hz; exact hy (huniq y (by simpa using hz))
        rw [hz] at h
        have h' : UFloat.RoundsDown (((0 : ℚ) : ℝ)) (coeff y) := h
        rw [Rat.cast_zero] at h'
        simp [hy, (roundsDown_zero_iff _).1 h']
    have hS : UFloat.coeffSum coeff = 1 := by
      simp [UFloat.coeffSum, hcv]
    have hPy : ∀ y, P y = if y = y0 then 1 else 0 := by
      have hz : ∀ y, y ≠ y0 → P y = 0 := fun y hy => by
        have : ¬ 0 < P y := fun h => hy (huniq y ((hlz y).2 h))
        exact le_antisymm (not_lt.1 this) (hP0 y)
      intro y
      split_ifs with hy
      · subst hy
        rw [← hPsum, Finset.sum_eq_single y (fun b _ hb => hz b hb) (by simp)]
      · exact hz y hy
    refine ⟨by rw [hS]; exact one_pos, by rw [hS]; exact uclose_refl hU zero_le_one, fun y => ?_,
      fun y => ?_⟩
    · rw [hS, div_one, hcv, hPy]
      exact uclose_refl hU (by split_ifs <;> norm_num)
    · rw [hcv, hPy]
      have := one_le_G_pow hU 2
      split_ifs <;> constructor <;> nlinarith
  · obtain ⟨order, hnd, hcomp, total, hsum, htot, hdiv⟩ := hmulti hs
    -- at least two successors
    obtain ⟨y1, hy1⟩ : ∃ y, 0 < P y := by
      by_contra h; push Not at h
      have : ∑ y, P y ≤ 0 := Finset.sum_nonpos fun y _ => h y
      linarith
    have hN2 : 2 ≤ N := by
      have : ∃ y2, y2 ≠ y1 ∧ ((bounds y2).1.lo).isZero = false := by
        by_contra h; push Not at h
        exact hs ⟨y1, (hlz y1).2 hy1, fun y hy => by
          by_contra hne
          have := h y hne
          simp_all⟩
      obtain ⟨y2, hne, -⟩ := this
      exact Fintype.one_lt_card_iff.2 ⟨y2, y1, hne⟩
    have hGu := one_le_G hU
    have hGv := one_le_G hV
    set lo := fun y => ((bounds y).1.lo).toReal with hlo
    set hi := fun y => ((bounds y).1.hi).toReal with hhi
    -- uniform endpoint bounds
    have hend : ∀ y, lo y ≤ P y ∧ P y ≤ hi y ∧ P y ≤ Sec7.G V ^ B * lo y ∧ hi y ≤ Sec7.G V ^ B * P y := by
      intro y
      rcases (hP0 y).eq_or_lt with h | h
      · obtain ⟨h1, h2⟩ := (hspec y).1 h.symm
        simp only [hlo, hhi, h1, h2, UFloat.toReal, ← h, mul_zero, le_refl, and_self]
      · obtain ⟨h1, h2, h3, h4, -⟩ := (hspec y).2 h
        obtain ⟨-, -, -, a1, -⟩ := uclose_iff.1 h3
        obtain ⟨-, -, -, -, a2⟩ := uclose_iff.1 h4
        exact ⟨h1, h2, a1, a2⟩
    have hhisum : (((order.map fun y => (bounds y).1.hi)).map UFloat.toReal).sum = ∑ y, hi y := by
      rw [List.map_map]; exact list_sum_map_eq_sum hcomp hnd _
    have hlen : (order.map fun y => (bounds y).1.hi).length = N := by
      rw [List.length_map]; exact list_length_eq_card hcomp hnd
    obtain ⟨t1, t2⟩ := roundedSumUp_bounds hV hsum
    rw [hhisum] at t1 t2
    rw [hlen] at t2
    have hHi1 : 1 ≤ ∑ y, hi y := hPsum ▸ Finset.sum_le_sum fun y _ => (hend y).2.1
    have hHi2 : ∑ y, hi y ≤ Sec7.G V ^ B := by
      calc ∑ y, hi y ≤ ∑ y, Sec7.G V ^ B * P y := Finset.sum_le_sum fun y _ => (hend y).2.2.2
        _ = Sec7.G V ^ B := by rw [← Finset.mul_sum, hPsum, mul_one]
    have hT1 : 1 ≤ total.toReal := hHi1.trans t1
    have hT2 : total.toReal ≤ Sec7.G V ^ (N - 1 + B) := by
      rw [pow_add]
      calc total.toReal ≤ Sec7.G V ^ (N - 1) * ∑ y, hi y := t2
        _ ≤ Sec7.G V ^ (N - 1) * Sec7.G V ^ B := by gcongr
    -- `G_V^{2B+N-1} ≤ G_U`
    have hGG : Sec7.G V ^ (B + (N - 1 + B)) ≤ Sec7.G U := by
      have h1 : Sec7.G V ^ (B + (N - 1 + B)) ≤ Sec7.G V ^ (2 * (B + N + 1)) := G_pow_mono hV (by omega)
      have h2 : Sec7.G V ^ (2 * (B + N + 1)) = 1 + gamma V (2 * (B + N + 1)) := by
        rw [gamma_eq]; ring
      have h3 : Sec7.G U = 1 + gamma U 1 := by rw [gamma_eq]; ring
      have h4 := gamma_nonneg hU 1
      linarith
    have hb : ∀ y, (coeff y).toReal ≤ P y ∧ P y ≤ Sec7.G U ^ 2 * (coeff y).toReal := by
      intro y
      obtain ⟨e1, e2, e3, -⟩ := hend y
      have hloy : 0 ≤ lo y := ((bounds y).1.lo).toReal_nonneg
      obtain ⟨d1, d2, -⟩ := roundsDown_bounds hU (div_nonneg hloy htot.le) (hdiv y)
      have hq : lo y / total.toReal ≤ lo y := div_le_self hloy hT1
      refine ⟨d1.trans (hq.trans e1), ?_⟩
      calc P y ≤ Sec7.G V ^ B * lo y := e3
        _ = Sec7.G V ^ B * total.toReal * (lo y / total.toReal) := by
            rw [mul_assoc, mul_div_cancel₀ _ htot.ne']
        _ ≤ Sec7.G V ^ B * Sec7.G V ^ (N - 1 + B) * (Sec7.G U * (coeff y).toReal) := by
            gcongr
        _ = Sec7.G V ^ (B + (N - 1 + B)) * Sec7.G U * (coeff y).toReal := by rw [pow_add]; ring
        _ ≤ Sec7.G U * Sec7.G U * (coeff y).toReal := by
            gcongr
            · exact (coeff y).toReal_nonneg
        _ = Sec7.G U ^ 2 * (coeff y).toReal := by ring
    set S := UFloat.coeffSum coeff with hSdef
    have hS1 : S ≤ 1 := hPsum ▸ Finset.sum_le_sum fun y _ => (hb y).1
    have hS2 : 1 ≤ Sec7.G U ^ 2 * S := by
      rw [← hPsum, hSdef, UFloat.coeffSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => (hb y).2
    have hG2 := one_le_G_pow hU 2
    have hSpos : 0 < S := by
      by_contra h
      have : S ≤ 0 := not_lt.1 h
      nlinarith
    have hGN : Sec7.G U ^ 2 ≤ Sec7.G U ^ N := G_pow_mono hU hN2
    refine ⟨hSpos, uclose_iff.2 ⟨hU, hSpos.le, zero_le_one, by nlinarith [one_le_G_pow hU N],
      by nlinarith⟩, fun y => ?_, fun y => ⟨(hb y).1.trans ?_, (hb y).2⟩⟩
    swap
    · have h := Finset.single_le_sum (f := P) (fun y _ => hP0 y) (Finset.mem_univ y)
      rw [hPsum] at h; exact h
    have hcy := (coeff y).toReal_nonneg
    refine uclose_iff.2 ⟨hU, hP0 y, div_nonneg hcy hSpos.le, ?_, ?_⟩
    · calc P y ≤ Sec7.G U ^ 2 * (coeff y).toReal := (hb y).2
        _ ≤ Sec7.G U ^ 2 * ((coeff y).toReal / S) := by gcongr; exact le_div_self hcy hSpos hS1
    · rw [div_le_iff₀ hSpos]
      calc (coeff y).toReal ≤ P y := (hb y).1
        _ ≤ P y * (Sec7.G U ^ 2 * S) := le_mul_of_one_le_right (hP0 y) hS2
        _ = _ := by ring

end Rows


/-! ### The value of the constructed chain -/

section Value

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- **Correctness of every constructed chain**: same support as
the induced chain, and value within `τ` of the payoff. The transition perturbation costs at most
`4NCΓ_U(2) < τ/2` (Lemma 7.9 on the reward-shifted chains), and the reward perturbation at most
`CΓ_V(B) + τ/8 < 3τ/8`. -/
theorem builds_correct (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) {τ : ℚ} (hτ : 0 < τ) {B V U : ℕ}
    (I : ApproxInput U (game.InducedState σ))
    (hB : InducedApprox.Builds (game := game) G enc j τ B V I) :
    (∀ x y, 0 < (game.inducedChain σ j).P x y ↔ 0 < I.toReal.P x y) ∧
      |I.toReal.expectedMPR (game.initState σ) - game.payoff σ j| < τ := by
  obtain ⟨hprec, hsize, hrows⟩ := hB
  obtain ⟨hU, hUV, hγ1, hγ2, hγ3, hγ4⟩ := hprec
  set N := Fintype.card (game.InducedState σ) with hN
  obtain ⟨hR0, hR⟩ := induced_maxReward_spec G
  set R := InducedApprox.maxReward G with hRdef
  set c : ℝ := ((R + 1 : ℚ) : ℝ) with hc
  set C : ℝ := ((2 * R + 1 : ℚ) : ℝ) with hCdef
  have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
  have hcC : c = R + 1 ∧ C = 2 * R + 1 := by rw [hc, hCdef]; push_cast; exact ⟨rfl, rfl⟩
  have hV : 2 ≤ V := hU.trans hUV
  set ind := game.inducedChain σ j with hind
  -- per-row facts
  have hrow : ∀ x, (∀ y, UClose U 2 (game.inducedProb σ x y) (I.toReal.P x y)) ∧
      ∀ y, 0 < game.inducedProb σ x y →
        |(I.reward x y : ℝ) - game.inducedRewardMass σ j x y / game.inducedProb σ x y| ≤
          gamma V B * C + 1 / 2 ^ ApproxPrecision.ceilLog₂ (8 / τ) := by
    intro x
    obtain ⟨bounds, hbnd, hsingle, hmulti⟩ := hrows x
    have hb : ∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run := fun y => (hbnd y).1
    obtain ⟨-, -, hcl, -⟩ := row_spec hv hRep enc j x hU hUV hγ3 (fun y => hsize x y) bounds hb
      (I.row x).coeff hsingle hmulti
    refine ⟨hcl, fun y hy => ?_⟩
    have h := ((edgeInterval_spec hv hRep enc j x y hV (hsize x y) (hb y)).2 hy).2.2.2.2
    rw [← (hbnd y).2] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (gamma_nonneg hV B)) le_rfl)
    -- the shifted conditional reward is at most `C`
    have hab := abs_rewardMass_le hv hRep j x y
    have : game.inducedRewardMass σ j x y / game.inducedProb σ x y ≤ R := by
      rw [div_le_iff₀ hy]; exact (le_abs_self _).trans hab
    rw [show ((InducedApprox.maxReward G + 1 : ℚ) : ℝ) = c from rfl]
    linarith [hcC.1, hcC.2]
  have hsupp : ∀ x y, 0 < ind.P x y ↔ 0 < I.toReal.P x y := fun x y =>
    uclose_pos_iff ((hrow x).1 y)
  refine ⟨hsupp, ?_⟩
  -- conditional rewards on edges
  have hcond : ∀ x y, 0 < ind.P x y →
      ind.r x y = game.inducedRewardMass σ j x y / game.inducedProb σ x y ∧ ind.d x y = 1 ∧
      -(R : ℝ) ≤ ind.r x y ∧ ind.r x y ≤ R := fun x y h => by
    have hab := abs_rewardMass_le hv hRep j x y
    have h' : 0 < game.inducedProb σ x y := h
    refine ⟨rfl, Game.inducedChain_d_of_pos _ _ _ h', ?_, ?_⟩
    · change -(R : ℝ) ≤ game.inducedRewardMass σ j x y / game.inducedProb σ x y
      rw [le_div_iff₀ h']; linarith [neg_abs_le (game.inducedRewardMass σ j x y)]
    · change game.inducedRewardMass σ j x y / game.inducedProb σ x y ≤ R
      rw [div_le_iff₀ h']; exact (le_abs_self _).trans hab
  -- the exact shifted chain against the chain with rounded transitions
  set E := shiftChain ind c with hE
  let M1 : MarkovChain (game.InducedState σ) :=
    { P := I.toReal.P, r := fun x y => ind.r x y + c, d := fun _ _ => 1,
      P_nonneg := I.toReal.P_nonneg, P_row_sum := I.toReal.P_row_sum,
      d_pos := fun _ _ _ => one_pos }
  have hlab : ∀ x y, 0 < E.P x y → UClose U 0 (E.r x y) (M1.r x y) ∧
      UClose U 0 (E.d x y) (M1.d x y) := fun x y h => by
    obtain ⟨-, hd, h1, -⟩ := hcond x y h
    have hEr : E.r x y = ind.r x y + c := by
      change ind.r x y + c * ind.d x y = _; rw [hd, mul_one]
    have hEd : E.d x y = 1 := hd
    rw [hEr, hEd]
    exact ⟨uclose_refl hU (by linarith [hcC.1]), uclose_refl hU zero_le_one⟩
  have hErpos : ∀ x y, 0 < E.P x y → 0 < E.r x y := fun x y h => by
    obtain ⟨-, hd, h1, -⟩ := hcond x y h
    change 0 < ind.r x y + c * ind.d x y
    rw [hd, mul_one]; linarith [hcC.1]
  have hEC : ∀ x y, 0 < E.P x y → E.r x y / E.d x y ≤ C := fun x y h => by
    obtain ⟨-, hd, -, h2⟩ := hcond x y h
    change (ind.r x y + c * ind.d x y) / ind.d x y ≤ C
    rw [hd, mul_one, div_one]; linarith [hcC.1, hcC.2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.2 ⟨game.initState σ⟩
  have hη : 4 * (Fintype.card (game.InducedState σ) : ℝ) * gamma U 2 ≤ 1 :=
    calc 4 * (Fintype.card (game.InducedState σ) : ℝ) * gamma U 2
        ≤ 4 * (Fintype.card (game.InducedState σ) : ℝ) * (4 * (N : ℝ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h1 := abs_expectedMPR_sub_le_of_uclose E M1 (t := 2) (t' := 0) (C := C)
    (fun x y => (hrow x).1 y) hlab hErpos hEC hη (game.initState σ)
  have hg0 : gamma U (2 * 0) = 0 := by rw [gamma_eq]; simp
  rw [hg0, add_zero] at h1
  set M2 := shiftChain I.toReal c with hM2
  set a : ℝ := gamma V B * C + 1 / 2 ^ ApproxPrecision.ceilLog₂ (8 / τ) with ha
  have hra : ∀ x y, 0 < M1.P x y → |M2.r x y - M1.r x y| ≤ a := fun x y h => by
    have h' : 0 < ind.P x y := (hsupp x y).2 h
    obtain ⟨hr, -, -, -⟩ := hcond x y h'
    have := (hrow x).2 y h'
    change |((I.reward x y : ℝ) + c * 1) - (ind.r x y + c)| ≤ a
    rw [hr]
    rw [show ((I.reward x y : ℝ) + c * 1) - (game.inducedRewardMass σ j x y /
      game.inducedProb σ x y + c) = (I.reward x y : ℝ) - game.inducedRewardMass σ j x y /
      game.inducedProb σ x y by ring]
    exact this
  have h2 := expectedMPR_le_add (M := M1) (M' := M2) rfl rfl (a := a) (fun x y h => by
    have := (abs_le.1 (hra x y h)).2
    change M2.r x y ≤ M1.r x y + a * 1; linarith) (game.initState σ)
  have h3 := expectedMPR_le_add (M := M2) (M' := M1) rfl rfl (a := a) (fun x y h => by
    have := (abs_le.1 (hra x y h)).1
    change M1.r x y ≤ M2.r x y + a * 1; linarith) (game.initState σ)
  have hv2 : M2.expectedMPR (game.initState σ) = I.toReal.expectedMPR (game.initState σ) + c :=
    expectedMPR_shiftChain _ _ _
  have hvE : E.expectedMPR (game.initState σ) = game.payoff σ j + c :=
    expectedMPR_shiftChain _ _ _
  have ht : (1 : ℝ) / 2 ^ ApproxPrecision.ceilLog₂ (8 / τ) ≤ τ / 8 := by
    have h := le_two_pow_ceilLog₂ (8 / τ)
    have h' : ((8 / τ : ℚ) : ℝ) ≤ ((2 ^ ApproxPrecision.ceilLog₂ (8 / τ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hτR] at h'
    nlinarith
  have hCγ : (C : ℝ) * gamma V B < τ / 4 := hγ4
  have hγ2' : 4 * (N : ℝ) * C * gamma U 2 < τ / 2 := hγ2
  rw [abs_lt]
  constructor
  · rw [abs_le] at h1; nlinarith [h1.1, h1.2]
  · rw [abs_le] at h1; nlinarith [h1.1, h1.2]

end Value


/-! ### Tree sizes -/

section Sizes

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have := h a List.mem_cons_self
    nlinarith

theorem expression_size {X : Type} [Fintype X] {p : Distr X} (r : EncodedDistr p) (order : List X)
    (i : X) : (r.expression order i).size = 2 * order.length + 3 := by
  simp only [EncodedDistr.expression, size, sum_size, List.map_map]
  rw [show (size ∘ fun j => PositiveExpr.literal (r.row.coeff j).toReal) = fun _ => 1 from rfl]
  simp; ring

theorem termExpr_size (enc : ∀ j, EncodedStrategy (σ j)) (x y : game.InducedState σ)
    (t : Fin entries) :
    (termExpr G enc x y t).size ≤ 2 * entries + 5 + k * (2 * actions + 8) +
      2 * ∑ i, Fintype.card (σ i).Mem := by
  have hrow : (G.row (G.entry t).source (G.entry t).action).length ≤ entries := by
    unfold GameInput.row
    exact (List.length_filter_le _ _).trans (by simp)
  have hg : (InducedApprox.gameFactor (G := G) t).size =
      2 * (G.row (G.entry t).source (G.entry t).action).length + 3 := by
    simp only [InducedApprox.gameFactor, size, sum_size, List.map_map]
    rw [show (size ∘ fun q => PositiveExpr.literal ((G.entry q).coeff.number.value : ℝ)) =
      fun _ => 1 from rfl]
    simp; ring
  have hp : (PositiveExpr.product ((List.finRange k).map fun j =>
      (((enc j).act (x.2.1 j) (x.2.2 j)).expression (List.finRange actions)
        ((G.entry t).action j)).mul
      (((enc j).up (x.2.1 j) (x.2.2 j) ((G.entry t).action j)).expression Finset.univ.toList
        (y.2.1 j)))).size = k * (2 * actions + 8) + 2 * ∑ i, Fintype.card (σ i).Mem + 1 := by
    rw [product_size, List.map_map, List.length_map, List.length_finRange]
    have : (size ∘ fun j => (((enc j).act (x.2.1 j) (x.2.2 j)).expression (List.finRange actions)
        ((G.entry t).action j)).mul
        (((enc j).up (x.2.1 j) (x.2.2 j) ((G.entry t).action j)).expression Finset.univ.toList
          (y.2.1 j))) = fun j => 2 * actions + 2 * Fintype.card (σ j).Mem + 7 := by
      funext j
      simp only [Function.comp_apply, size, expression_size, List.length_finRange,
        Finset.length_toList, Finset.card_univ]
      ring
    have hs : ∑ j : Fin k, (2 * actions + 2 * Fintype.card (σ j).Mem + 7) =
        k * (2 * actions + 7) + 2 * ∑ j, Fintype.card (σ j).Mem := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [this, ← Fin.sum_univ_def, hs]
    ring
  simp only [termExpr, size]
  rw [hg, hp]
  omega

/-- **Tree sizes**: every expanded edge expression has at most `treeBound` nodes. -/
theorem edge_size (hv : G.Valid) (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k)
    (x y : game.InducedState σ) (p r : PositiveExpr)
    (h : InducedApprox.edge (game := game) G enc j x y = some (p, r)) :
    p.size ≤ InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem) ∧
      r.size ≤ InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem) := by
  set W := 2 * entries + 5 + k * (2 * actions + 8) + 2 * ∑ i, Fintype.card (σ i).Mem with hW
  set terms := InducedApprox.outcomes (game := game) G enc x y with hterms
  have hlen : terms.length ≤ entries := by
    classical
    rw [hterms, outcomes_eq]
    exact (List.length_filterMap_le _ _).trans (by simp)
  have hts : ∀ tw ∈ terms, tw.2.size ≤ W := fun tw htw => by
    rw [(outcomes_mem hv enc x y htw).2.1]; exact termExpr_size enc x y tw.1
  unfold InducedApprox.edge at h
  simp only [← hterms] at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hp : (PositiveExpr.sum (terms.map Prod.snd)).size ≤ terms.length * W + terms.length + 1 := by
    rw [sum_size, List.map_map, List.length_map]
    have := list_sum_map_le terms (size ∘ Prod.snd) W fun tw h => hts tw h
    omega
  have hm : (PositiveExpr.sum (terms.map fun x : Fin entries × PositiveExpr =>
      (PositiveExpr.literal (((G.reward ((G.entry x.1).reward j)).value +
        InducedApprox.maxReward G + 1 : ℚ) : ℝ)).mul x.2)).size ≤
      terms.length * (W + 2) + terms.length + 1 := by
    rw [sum_size, List.map_map, List.length_map]
    refine Nat.add_le_add_right (Nat.add_le_add_right (list_sum_map_le terms _ (W + 2) ?_) _) _
    intro tw h
    have := hts tw h
    show 1 + tw.2.size + 1 ≤ W + 2
    omega
  have hB : terms.length * (2 * W + 4) + 3 ≤ InducedApprox.treeBound entries actions
      (fun i => Fintype.card (σ i).Mem) := by
    unfold InducedApprox.treeBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 3
  refine ⟨le_trans hp (le_trans ?_ hB), ?_⟩
  · nlinarith
  · simp only [size]
    refine le_trans ?_ hB
    nlinarith

end Sizes


/-! ### The selected precisions -/

section Precision

theorem two_div_le_gamma_one {U : ℕ} (hU : 2 ≤ U) : (2 : ℝ) / 2 ^ U ≤ gamma U 1 := by
  have hε : (2 : ℝ) ^ (1 - (U : ℤ)) = 2 / 2 ^ U := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  have h1 := two_zpow_pos U
  have h2 := two_zpow_le_half hU
  rw [gamma_eq, pow_one, ← hε, G]
  rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  nlinarith

theorem two_pow_ge_of_ceilLog₂ {x : ℚ} {U : ℕ} (h : ApproxPrecision.ceilLog₂ x + 1 ≤ U) :
    2 * (x : ℝ) ≤ 2 ^ U := by
  have h1 := le_two_pow_ceilLog₂ x
  have h1' : (x : ℝ) ≤ 2 ^ ApproxPrecision.ceilLog₂ x := by exact_mod_cast h1
  calc 2 * (x : ℝ) ≤ 2 * 2 ^ ApproxPrecision.ceilLog₂ x := by linarith
    _ = 2 ^ (ApproxPrecision.ceilLog₂ x + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ U := pow_le_pow_right₀ (by norm_num) h

/-- **The precision choices satisfy the constraints of the proof.** -/
theorem precisions_spec {N B : ℕ} {C τ : ℚ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hτ : 0 < τ) :
    InducedApprox.Precisions N B (InducedApprox.outputPrecision N C τ)
      (InducedApprox.intervalPrecision N B (InducedApprox.outputPrecision N C τ) C τ) C τ := by
  set U := InducedApprox.outputPrecision N C τ with hUdef
  set V := InducedApprox.intervalPrecision N B U C τ with hVdef
  have hU1 : 1000 * (N + 1) ^ 2 ≤ U := le_max_left _ _
  have hU2 : ApproxPrecision.ceilLog₂ (64 * (N + 1) * C / τ) + 1 ≤ U := le_max_right _ _
  have hV1 : U + ApproxPrecision.ceilLog₂ (32 * (B + N + 1)) ≤ V := le_max_left _ _
  have hV2 : ApproxPrecision.ceilLog₂ (16 * B * C / τ) + 1 ≤ V := le_max_right _ _
  have hU : 2 ≤ U := by nlinarith
  have hUV : U ≤ V := by omega
  have hV : 2 ≤ V := hU.trans hUV
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h2U : (0 : ℝ) < 2 ^ U := by positivity
  have h2V : (0 : ℝ) < 2 ^ V := by positivity
  -- `2^U` dominates the polynomial in `N`
  have hUN : (32 : ℝ) * N ≤ 2 ^ U := by
    have : 32 * N ≤ 2 ^ U := by
      have := Nat.lt_two_pow_self (n := U); nlinarith
    exact_mod_cast this
  have hUτ : 2 * ((64 * (N + 1) * C / τ : ℚ) : ℝ) ≤ 2 ^ U := two_pow_ge_of_ceilLog₂ hU2
  push_cast at hUτ
  have hVτ : 2 * ((16 * B * C / τ : ℚ) : ℝ) ≤ 2 ^ V := two_pow_ge_of_ceilLog₂ hV2
  push_cast at hVτ
  have hVU : (32 : ℝ) * (B + N + 1) * 2 ^ U ≤ 2 ^ V := by
    have h1 := le_two_pow_ceilLog₂ ((32 * (B + N + 1) : ℕ) : ℚ)
    have h1' : ((32 * (B + N + 1) : ℕ) : ℝ) ≤ 2 ^ ApproxPrecision.ceilLog₂ (32 * (B + N + 1)) := by
      exact_mod_cast h1
    push_cast at h1'
    calc (32 : ℝ) * (B + N + 1) * 2 ^ U ≤ 2 ^ ApproxPrecision.ceilLog₂ (32 * (B + N + 1)) * 2 ^ U :=
          by gcongr
      _ = 2 ^ (U + ApproxPrecision.ceilLog₂ (32 * (B + N + 1))) := by rw [pow_add]; ring
      _ ≤ 2 ^ V := pow_le_pow_right₀ (by norm_num) hV1
  have hg2 : gamma U 2 ≤ 4 * ((2 : ℕ) : ℝ) / 2 ^ U := gamma_le hU (by
    have : (8 : ℝ) ≤ 2 ^ U := by linarith
    exact_mod_cast this)
  have hgB : gamma V B ≤ 4 * (B : ℝ) / 2 ^ V := gamma_le hV (by
    have : (4 : ℝ) * B ≤ 2 ^ V := by nlinarith
    exact_mod_cast this)
  have hgBN : gamma V (2 * (B + N + 1)) ≤ 4 * ((2 * (B + N + 1) : ℕ) : ℝ) / 2 ^ V :=
    gamma_le hV (by
      have : (4 : ℝ) * ((2 * (B + N + 1) : ℕ) : ℝ) ≤ 2 ^ V := by push_cast; nlinarith
      exact_mod_cast this)
  have hg1 := two_div_le_gamma_one hU
  push_cast at hg2 hgBN
  refine ⟨hU, hUV, ?_, ?_, ?_, ?_⟩
  · refine hg2.trans ?_
    rw [div_le_iff₀ h2U, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · calc 4 * (N : ℝ) * C * gamma U 2 ≤ 4 * N * C * (4 * 2 / 2 ^ U) := by gcongr
      _ = 32 * N * C / 2 ^ U := by ring
      _ < τ / 2 := by
          rw [div_lt_div_iff₀ h2U (by norm_num)]
          have : 2 * (64 * ((N : ℝ) + 1) * C / τ) * τ ≤ 2 ^ U * τ := by gcongr
          rw [show 2 * (64 * ((N : ℝ) + 1) * C / τ) * τ = 128 * (N + 1) * C by field_simp; ring] at this
          nlinarith
  · refine hgBN.trans ?_
    rw [div_le_iff₀ h2V]
    calc 4 * (2 * ((B : ℝ) + N + 1)) = 2 / 2 ^ U / 8 * (32 * (B + N + 1) * 2 ^ U) := by
          field_simp; ring
      _ ≤ gamma U 1 / 8 * 2 ^ V :=
          mul_le_mul (div_le_div_of_nonneg_right hg1 (by norm_num)) hVU (by positivity)
            (by linarith [gamma_nonneg hU 1])
  · calc (C : ℝ) * gamma V B ≤ C * (4 * B / 2 ^ V) := by gcongr
      _ = 4 * B * C / 2 ^ V := by ring
      _ < τ / 4 := by
          rw [div_lt_div_iff₀ h2V (by norm_num)]
          have : 2 * (16 * (B : ℝ) * C / τ) * τ ≤ 2 ^ V * τ := by gcongr
          rw [show 2 * (16 * (B : ℝ) * C / τ) * τ = 32 * B * C by field_simp; ring] at this
          nlinarith

end Precision


/-! ### Existence of the construction -/

section Exists

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- **The construction has a result** at the selected precisions. -/
theorem builds_exists (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) {τ : ℚ} (hτ : 0 < τ) :
    ∃ I : ApproxInput (InducedApprox.outputPrecision (Fintype.card (game.InducedState σ))
        (2 * InducedApprox.maxReward G + 1) τ) (game.InducedState σ),
      InducedApprox.Builds (game := game) G enc j τ
        (InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem))
        (InducedApprox.intervalPrecision (Fintype.card (game.InducedState σ))
          (InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem))
          (InducedApprox.outputPrecision (Fintype.card (game.InducedState σ))
            (2 * InducedApprox.maxReward G + 1) τ) (2 * InducedApprox.maxReward G + 1) τ) I := by
  set N := Fintype.card (game.InducedState σ) with hN
  set B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem) with hBdef
  set C : ℚ := 2 * InducedApprox.maxReward G + 1 with hCdef
  set U := InducedApprox.outputPrecision N C τ with hUdef
  set V := InducedApprox.intervalPrecision N B U C τ with hVdef
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.2 ⟨game.initState σ⟩
  have hB1 : 1 ≤ B := by simp only [hBdef, InducedApprox.treeBound]; omega
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hprec := precisions_spec hN1 hB1 hC1 hτ
  obtain ⟨hU, hUV, -, -, hγ3, -⟩ := hprec
  have hV : 2 ≤ V := hU.trans hUV
  have hsize : ∀ x y p r, InducedApprox.edge (game := game) G enc j x y = some (p, r) →
      p.size ≤ B ∧ r.size ≤ B := fun x y p r h => edge_size hv enc j x y p r h
  -- one row
  have hrow : ∀ x, ∃ bounds : game.InducedState σ → Interval V × ℚ,
      ∃ coeff : game.InducedState σ → UFloat U,
      (∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run) ∧
      ((∃! y, ((bounds y).1.lo).isZero = false) → ∀ y, coeff y ∈
        ((FloatArithmetic.relational U).literal (if ((bounds y).1.lo).isZero then 0 else 1)).run) ∧
      (¬ (∃! y, ((bounds y).1.lo).isZero = false) →
        ∃ order : List (game.InducedState σ), order.Nodup ∧ (∀ y, y ∈ order) ∧
          ∃ total : UFloat V,
            UFloat.RoundedSum UFloat.RoundsUp (order.map fun y => (bounds y).1.hi) total ∧
            0 < total.toReal ∧ ∀ y, UFloat.RoundsDown ((bounds y).1.lo.toReal / total.toReal)
              (coeff y)) := by
    intro x
    have hne : ∀ y, (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run.Nonempty := by
      intro y
      cases he : InducedApprox.edge (game := game) G enc j x y with
      | none => exact setM_run_pure_nonempty _
      | some pr =>
        obtain ⟨p, r⟩ := pr
        obtain ⟨hpg, hrg, -⟩ := (edge_spec hv hRep enc j x y).2 p r he
        exact setM_run_bind_nonempty (evaluate_spec hV p hpg).1 fun _ _ =>
          setM_run_bind_nonempty (evaluate_spec hV r hrg).1 fun _ _ => setM_run_pure_nonempty _
    choose bounds hb using hne
    refine ⟨bounds, ?_⟩
    by_cases hs : ∃! y, ((bounds y).1.lo).isZero = false
    · have hex : ∀ y, ∃ a : UFloat U, a ∈ ((FloatArithmetic.relational U).literal
          (if ((bounds y).1.lo).isZero then 0 else 1)).run := fun y =>
        roundsDown_exists (by omega) (by split_ifs <;> norm_num)
      choose coeff hcoeff using hex
      exact ⟨coeff, hb, fun _ => hcoeff, fun h => absurd hs h⟩
    · set order := (Finset.univ : Finset (game.InducedState σ)).toList with horder
      have hnd : order.Nodup := Finset.nodup_toList _
      have hcomp : ∀ y, y ∈ order := fun y => Finset.mem_toList.2 (Finset.mem_univ y)
      obtain ⟨total, htot⟩ := exists_roundedSum_up (u := V) (by omega)
        (order.map fun y => (bounds y).1.hi)
      have hhi : ∀ y, game.inducedProb σ x y ≤ ((bounds y).1.hi).toReal := fun y => by
        have hspec := edgeInterval_spec hv hRep enc j x y hV (hsize x y) (hb y)
        rcases (game.inducedProb_nonneg σ x y).eq_or_lt with h | h
        · rw [← h]; exact UFloat.toReal_nonneg _
        · exact (hspec.2 h).2.1
      have hpos : 0 < total.toReal := by
        obtain ⟨t1, -⟩ := roundedSumUp_bounds hV htot
        rw [List.map_map] at t1
        rw [list_sum_map_eq_sum hcomp hnd] at t1
        have : (1 : ℝ) ≤ ∑ y, (UFloat.toReal ∘ fun y => (bounds y).1.hi) y := by
          rw [← game.inducedProb_row_sum σ x]
          exact Finset.sum_le_sum fun y _ => hhi y
        linarith
      have hex : ∀ y, ∃ a : UFloat U, UFloat.RoundsDown
          (((bounds y).1.lo).toReal / total.toReal) a := fun y =>
        roundsDown_exists (by omega) (div_nonneg (UFloat.toReal_nonneg _) hpos.le)
      choose coeff hcoeff using hex
      exact ⟨coeff, hb, fun h => absurd h hs, fun _ => ⟨order, hnd, hcomp, total, htot, hpos,
        hcoeff⟩⟩
  choose bounds coeff hb hsingle hmulti using hrow
  have hrs := fun x => row_spec hv hRep enc j x hU hUV hγ3 (hsize x) (bounds x) (hb x) (coeff x)
    (hsingle x) (hmulti x)
  refine ⟨⟨fun x => ⟨coeff x, (hrs x).1, (hrs x).2.1⟩, fun x y => (bounds x y).2⟩,
    precisions_spec hN1 hB1 hC1 hτ, hsize, fun x => ⟨bounds x, fun y => ⟨hb x y, rfl⟩,
      hsingle x, hmulti x⟩⟩

end Exists


/-! ### Input sizes and lower bounds on edge probabilities -/

section Bounds

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}

theorem gameSize_facts (G : GameInput k states actions signals rewards entries) :
    k ≤ G.gameSize ∧ states ≤ G.gameSize ∧ actions ≤ G.gameSize ∧ signals ≤ G.gameSize ∧
      rewards ≤ G.gameSize ∧ entries ≤ G.gameSize ∧
      (∀ r, (G.reward r).bitSize ≤ G.gameSize) ∧
      (∀ t, (G.entry t).coeff.bitSize ≤ G.gameSize) := by
  have h1 : ∀ r, (G.reward r).bitSize ≤ (List.ofFn fun r => (G.reward r).bitSize).sum := fun r =>
    List.le_sum_of_mem (List.mem_ofFn.2 ⟨r, rfl⟩)
  have h2 : ∀ t, (G.entry t).coeff.bitSize ≤ (List.ofFn fun t => 1 + 2 * (1 + states.size) +
      k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize).sum :=
    fun t => le_trans (by omega) (List.le_sum_of_mem (List.mem_ofFn.2 ⟨t, rfl⟩))
  unfold GameInput.gameSize
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun r => ?_, fun t => ?_⟩
  · have := h1 r; omega
  · have := h2 t; omega

theorem payload_le_bitSize {X : Type} [Fintype X] {p : Distr X} (r : EncodedDistr p) (i : X) :
    (r.row.coeff i).payloadBits ≤ r.bitSize := by
  unfold EncodedDistr.bitSize
  have := Finset.single_le_sum (f := fun j => (r.row.coeff j).payloadBits)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem encoded_facts {A Sig : Type} [Fintype A] [Fintype Sig] {τs : FMStrategy A Sig}
    (enc : EncodedStrategy τs) :
    (∀ m s, (enc.act m s).bitSize ≤ enc.bitSize) ∧
      (∀ m s a, (enc.up m s a).bitSize ≤ enc.bitSize) ∧
      (Nonempty Sig → Fintype.card τs.Mem ≤ enc.bitSize) := by
  have hrow : ∀ m s, (enc.act m s).bitSize + ∑ a, (enc.up m s a).bitSize ≤
      ∑ m, ∑ s, ((enc.act m s).bitSize + ∑ a, (enc.up m s a).bitSize) := fun m s =>
    le_trans (Finset.single_le_sum (f := fun s => (enc.act m s).bitSize +
      ∑ a, (enc.up m s a).bitSize) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
      (Finset.single_le_sum (f := fun m => ∑ s, ((enc.act m s).bitSize +
        ∑ a, (enc.up m s a).bitSize)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m))
  unfold EncodedStrategy.bitSize
  refine ⟨fun m s => ?_, fun m s a => ?_, fun ⟨s0⟩ => ?_⟩
  · have := hrow m s; omega
  · have := hrow m s
    have := Finset.single_le_sum (f := fun a => (enc.up m s a).bitSize)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  · have : Fintype.card τs.Mem ≤ ∑ m, ∑ s, ((enc.act m s).bitSize +
        ∑ a, (enc.up m s a).bitSize) := by
      calc Fintype.card τs.Mem = ∑ _m : τs.Mem, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun m _ => by
            refine le_trans ?_ (Finset.single_le_sum (f := fun s => (enc.act m s).bitSize +
              ∑ a, (enc.up m s a).bitSize) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s0))
            simp only [EncodedDistr.bitSize]; omega
    omega

/-- A positive ANR probability is at least `2^{-(2^K + m)}` when the coefficient's payload has
at most `K` bits. -/
theorem anr_toDistr_ge {X : Type} [Fintype X] {u : ℕ} (a : ANR u X) (i : X)
    (hz : (a.coeff i).isZero = false) {K : ℕ} (hK : (a.coeff i).payloadBits ≤ K) :
    1 / (2 : ℝ) ^ (2 ^ K + Fintype.card X) ≤ a.toDistr i := by
  have hu : 2 ≤ u := a.sum_close.1
  have hS : UFloat.coeffSum a.coeff ≤ 2 ^ Fintype.card X := by
    obtain ⟨-, -, -, h, -⟩ := uclose_iff.1 a.sum_close
    calc UFloat.coeffSum a.coeff ≤ G u ^ Fintype.card X * 1 := h
      _ ≤ 2 ^ Fintype.card X := by
          rw [mul_one]; exact pow_le_pow_left₀ (G_pos hu).le (G_le_two hu) _
  have hSpos := a.sum_pos
  have hc : 1 / (2 : ℝ) ^ (2 ^ K) ≤ (a.coeff i).toReal := by
    cases hci : a.coeff i with
    | zero => rw [hci] at hz; simp [UFloat.isZero] at hz
    | positive m e h1 h2 =>
      rw [hci] at hK
      have he : e.natAbs < 2 ^ K := Nat.size_le.1 (by simp only [UFloat.payloadBits] at hK; omega)
      refine le_trans ?_ (toReal_ge_two_zpow (by omega) m e h1 h2)
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) he.le)
  change _ ≤ (a.coeff i).toReal / UFloat.coeffSum a.coeff
  rw [pow_add, le_div_iff₀ hSpos]
  calc 1 / ((2 : ℝ) ^ 2 ^ K * 2 ^ Fintype.card X) * UFloat.coeffSum a.coeff
      ≤ 1 / ((2 : ℝ) ^ 2 ^ K * 2 ^ Fintype.card X) * 2 ^ Fintype.card X := by gcongr
    _ = 1 / (2 : ℝ) ^ (2 ^ K) := by field_simp
    _ ≤ _ := hc

variable {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- A positive game probability is at least `2^{-(2^{|G|} + r^k s^k n)}`. -/
theorem probability_ge (hv : G.Valid) (hANR : G.HasANR) (t : Fin entries)
    (hpos : InducedApprox.coeffIsPositive (G.entry t).coeff = true) :
    1 / (2 : ℝ) ^ (2 ^ G.gameSize + rewards ^ k * signals ^ k * states) ≤ (G.probability t : ℝ) := by
  have hcl := hANR (G.entry t).source (G.entry t).action
  have hp : 2 ≤ G.precision := hcl.1
  have hrow := hv.2.1 (G.entry t).source (G.entry t).action
  have hrowR : (0 : ℝ) < (G.rowMass (G.entry t).source (G.entry t).action : ℝ) := by
    exact_mod_cast hrow
  have hM : (G.rowMass (G.entry t).source (G.entry t).action : ℝ) ≤
      2 ^ (rewards ^ k * signals ^ k * states) := by
    obtain ⟨-, -, -, h, -⟩ := uclose_iff.1 hcl
    calc _ ≤ Sec7.G G.precision ^ (rewards ^ k * signals ^ k * states) * 1 := h
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (G_pos hp).le (G_le_two hp) _
  have hc : 1 / (2 : ℝ) ^ (2 ^ G.gameSize) ≤ ((G.entry t).coeff.number.value : ℝ) := by
    have hbits := (gameSize_facts G).2.2.2.2.2.2.2 t
    cases hce : (G.entry t).coeff with
    | zero => rw [hce] at hpos; simp [InducedApprox.coeffIsPositive] at hpos
    | positive f e =>
      rw [hce] at hpos hbits
      simp only [InducedApprox.coeffIsPositive, bne_iff_ne, ne_eq] at hpos
      simp only [ANRCoeff.bitSize] at hbits
      have he : e.natAbs < 2 ^ G.gameSize := Nat.size_le.1 (by omega)
      simp only [ANRCoeff.number, InputNumber.value]
      push_cast
      have hf : (1 : ℝ) ≤ f := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hpos
      have h2 : (2 : ℝ) ^ (-(e.natAbs : ℤ)) ≤ 2 ^ (-e) :=
        zpow_le_zpow_right₀ (by norm_num) (by have := Int.le_natAbs (a := e); omega)
      calc 1 / (2 : ℝ) ^ (2 ^ G.gameSize) ≤ 2 ^ (-(e.natAbs : ℤ)) := by
            rw [zpow_neg, zpow_natCast, one_div]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) he.le)
        _ ≤ 2 ^ (-e) := h2
        _ ≤ f * 2 ^ (-e) := le_mul_of_one_le_left (by positivity) hf
  simp only [GameInput.probability]
  push_cast
  rw [pow_add, le_div_iff₀ hrowR]
  calc 1 / ((2 : ℝ) ^ 2 ^ G.gameSize * 2 ^ (rewards ^ k * signals ^ k * states)) *
      (G.rowMass (G.entry t).source (G.entry t).action : ℝ)
      ≤ 1 / ((2 : ℝ) ^ 2 ^ G.gameSize * 2 ^ (rewards ^ k * signals ^ k * states)) *
        2 ^ (rewards ^ k * signals ^ k * states) := by gcongr
    _ = 1 / (2 : ℝ) ^ (2 ^ G.gameSize) := by field_simp
    _ ≤ _ := hc

/-- **Positive induced probabilities are not too small.** -/
theorem inducedProb_ge (hv : G.Valid) (hANR : G.HasANR) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) {L : ℕ} (hgs : G.gameSize ≤ L)
    (henc : ∀ i, (enc i).bitSize ≤ L) (hact : actions ≤ L)
    (hmem : ∀ i, Fintype.card (σ i).Mem ≤ L) (hrsn : rewards ^ k * signals ^ k * states ≤ L ^ (2 * k + 1))
    (x y : game.InducedState σ) (hP : 0 < game.inducedProb σ x y) :
    1 / (2 : ℝ) ^ (2 ^ L + L ^ (2 * k + 1) + 2 * k * (2 ^ L + L)) ≤ game.inducedProb σ x y := by
  classical
  have hne : InducedApprox.outcomes (game := game) G enc x y ≠ [] := fun h =>
    hP.ne' ((outcomes_eq_nil_iff hv hRep enc x y).1 h)
  obtain ⟨tw, htw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hc, -, -, -⟩ := outcomes_mem hv enc x y htw
  set t := tw.1
  have htab : game.inducedProb σ x y = _ := Sec6.inducedProb_eq_table hRep σ x y
  have hb : (G.entry t).source = x.1 ∧ (G.entry t).target = y.1 ∧ (G.entry t).signal = y.2.2 :=
    ⟨hc.1, hc.2.1, hc.2.2.1⟩
  have hterm : (G.probability t : ℝ) * Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 ≤
      game.inducedProb σ x y := by
    rw [htab]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun t => if (G.entry t).source = x.1 ∧
      (G.entry t).target = y.1 ∧ (G.entry t).signal = y.2.2 then (G.probability t : ℝ) *
        Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 else 0) (fun t _ => by
          split_ifs
          · exact mul_nonneg (probability_nonneg hv t) (Game.jointProb_nonneg σ _ _ _ _)
          · exact le_rfl) (Finset.mem_univ t))
    simp only [ite_eq_left hb]
  set D := 2 ^ L + L with hD
  -- the game factor
  have hpr : 1 / (2 : ℝ) ^ (2 ^ L + L ^ (2 * k + 1)) ≤ (G.probability t : ℝ) := by
    refine le_trans ?_ (probability_ge hv hANR t hc.2.2.2.1)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) hgs) hrsn))
  -- the strategy factors
  have hfac : ∀ i, ((1 : ℝ) / 2 ^ D) ^ 2 ≤ (σ i).act (x.2.1 i) (x.2.2 i) ((G.entry t).action i) *
      (σ i).up (x.2.1 i) (x.2.2 i) ((G.entry t).action i) (y.2.1 i) := by
    intro i
    obtain ⟨h1, h2, -⟩ := encoded_facts (enc i)
    have ha := anr_toDistr_ge ((enc i).act (x.2.1 i) (x.2.2 i)).row ((G.entry t).action i)
      (hc.2.2.2.2 i).1 (K := L) ((payload_le_bitSize _ _).trans ((h1 _ _).trans (henc i)))
    have hu := anr_toDistr_ge ((enc i).up (x.2.1 i) (x.2.2 i) ((G.entry t).action i)).row (y.2.1 i)
      (hc.2.2.2.2 i).2 (K := L) ((payload_le_bitSize _ _).trans ((h2 _ _ _).trans (henc i)))
    rw [((enc i).act _ _).decodes] at ha
    rw [((enc i).up _ _ _).decodes] at hu
    have ha' : (1 : ℝ) / 2 ^ D ≤ (σ i).act (x.2.1 i) (x.2.2 i) ((G.entry t).action i) :=
      le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by rw [hD, Fintype.card_fin]; omega))) ha
    have hu' : (1 : ℝ) / 2 ^ D ≤ (σ i).up (x.2.1 i) (x.2.2 i) ((G.entry t).action i) (y.2.1 i) :=
      le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by have := hmem i; omega))) hu
    rw [sq]
    exact mul_le_mul ha' hu' (by positivity) ((σ i).act _ _ |>.nonneg _)
  have hJ : (((1 : ℝ) / 2 ^ D) ^ 2) ^ k ≤ Game.jointProb σ x.2.1 x.2.2 (G.entry t).action y.2.1 := by
    unfold Game.jointProb
    calc (((1 : ℝ) / 2 ^ D) ^ 2) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 2 ^ D) ^ 2 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hfac i
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul hpr hJ (by positivity)
    (probability_nonneg hv t)) hterm)
  rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, one_div_mul_one_div, ← pow_mul,
    ← pow_add]
  congr 2
  ring

theorem hasExponentBits_of_ge {U X K : ℕ} (hU : 1 ≤ U) (b : UFloat U) (hb1 : b.toReal ≤ 1)
    (hb2 : 0 < b.toReal → 1 / (2 : ℝ) ^ K ≤ b.toReal) (hX : U + K ≤ 2 ^ X) :
    b.HasExponentBits X := by
  cases b with
  | zero => trivial
  | positive m E h1 h2 =>
    have hpos : 0 < (UFloat.positive m E h1 h2 : UFloat U).toReal :=
      (UFloat_isZero_eq_false_iff _).1 rfl
    have hlo : (2 : ℝ) ^ (-(K : ℤ)) ≤ (UFloat.positive m E h1 h2 : UFloat U).toReal := by
      rw [zpow_neg, zpow_natCast, ← one_div]; exact hb2 hpos
    obtain ⟨e1, e2⟩ := exponent_bounds hU m E h1 h2 hlo hb1
    apply hasExponentBits_of_lt
    omega

theorem rewardBits_le {t a : ℕ} {z : ℚ} (hz : |z| ≤ 2 ^ a) :
    (InputNumber.binary (ApproxDyadic.floorTo t z).value).bitSize ≤ a + 2 * t + 4 := by
  set n := ⌊z * 2 ^ t⌋ with hn
  have hq : (ApproxDyadic.floorTo t z).value = Rat.divInt n ((2 ^ t : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]; simp [ApproxDyadic.floorTo, ApproxDyadic.value, hn]
  have hnb : n.natAbs < 2 ^ (a + t + 1) := by
    have h1 : (n : ℚ) ≤ z * 2 ^ t := Int.floor_le _
    have h2 : z * 2 ^ t < n + 1 := Int.lt_floor_add_one _
    have hzb := abs_le.1 hz
    have h3 : |(n : ℚ)| < 2 ^ (a + t) + 1 := by
      rw [abs_lt, pow_add]
      have : (0 : ℚ) < 2 ^ t := by positivity
      constructor <;> nlinarith
    have h4 : (n.natAbs : ℚ) < 2 ^ (a + t) + 1 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h3
    have h5 : n.natAbs < 2 ^ (a + t) + 1 := by exact_mod_cast h4
    have : 2 ^ (a + t) + 1 ≤ 2 ^ (a + t + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := a + t); omega
    omega
  have hden : (Rat.divInt n ((2 ^ t : ℕ) : ℤ)).den ≤ 2 ^ t := by
    have h := Rat.den_dvd n ((2 ^ t : ℕ) : ℤ)
    have : (Rat.divInt n ((2 ^ t : ℕ) : ℤ)).den ∣ 2 ^ t := by exact_mod_cast h
    exact Nat.le_of_dvd (Nat.two_pow_pos t) this
  have hnum : (Rat.divInt n ((2 ^ t : ℕ) : ℤ)).num.natAbs ≤ n.natAbs := by
    rcases eq_or_ne n 0 with h0 | h0
    · simp [h0]
    · exact Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natAbs_dvd_natAbs.2
        (Rat.num_dvd n (by positivity)))
  rw [hq]
  simp only [InputNumber.bitSize]
  have s1 : (Rat.divInt n ((2 ^ t : ℕ) : ℤ)).num.natAbs.size ≤ a + t + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hnum hnb)
  have s2 : (Rat.divInt n ((2 ^ t : ℕ) : ℤ)).den.size ≤ t + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hden (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

end Bounds

/-! ### Assembly -/

section Assembly

open FOR.ExFOR PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- The stored reward of an edge is the floor of a shifted value in `[-C, C]`; of a non-edge, `0`. -/
theorem edgeReward_spec (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) (x y : game.InducedState σ) {V : ℕ}
    (hV : 2 ≤ V) {τ : ℚ} {b : Interval V × ℚ}
    (hb : b ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
      (InducedApprox.edge (game := game) G enc j x y)).run) :
    b.2 = 0 ∨ ∃ z : ℚ, |z| ≤ 2 * InducedApprox.maxReward G + 1 ∧
      b.2 = (ApproxDyadic.floorTo (ApproxPrecision.ceilLog₂ (8 / τ)) z).value := by
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  cases he : InducedApprox.edge (game := game) G enc j x y with
  | none =>
    rw [he] at hb
    simp only [InducedApprox.edgeInterval, setM_mem_run_pure] at hb
    left; rw [hb]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain ⟨-, hrg, -, hppos, hrv⟩ := (edge_spec hv hRep enc j x y).2 p r he
    rw [he] at hb
    simp only [InducedApprox.edgeInterval, setM_mem_run_bind, setM_mem_run_pure] at hb
    obtain ⟨prob, -, reward, hreward, rfl⟩ := hb
    obtain ⟨-, hr⟩ := evaluate_spec hV r hrg
    obtain ⟨r1, -, -, -⟩ := hr reward hreward
    right
    refine ⟨reward.lo.toRat - (InducedApprox.maxReward G + 1), ?_, rfl⟩
    have hP : 0 < game.inducedProb σ x y := by rw [← (edge_spec hv hRep enc j x y).2 p r he |>.2.2.1]; exact hppos
    have hab := abs_rewardMass_le hv hRep j x y
    have hcond : game.inducedRewardMass σ j x y / game.inducedProb σ x y ≤ InducedApprox.maxReward G := by
      rw [div_le_iff₀ hP]; exact (le_abs_self _).trans hab
    have hlo0 := reward.lo.toReal_nonneg
    rw [hrv] at r1
    push_cast at r1
    have h1 : (reward.lo.toRat : ℝ) ≤ 2 * (InducedApprox.maxReward G : ℝ) + 1 := by
      rw [UFloat_toRat_cast]; linarith
    have h2 : (0 : ℝ) ≤ (reward.lo.toRat : ℝ) := by rw [UFloat_toRat_cast]; exact hlo0
    have h1' : reward.lo.toRat ≤ 2 * InducedApprox.maxReward G + 1 := by exact_mod_cast h1
    have h2' : 0 ≤ reward.lo.toRat := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith

/-- Arithmetic of the exponent budget. -/
theorem exponent_budget (U k L : ℕ) :
    U + (2 ^ L + L ^ (2 * k + 1) + 2 * k * (2 ^ L + L) + 2) ≤
      2 ^ (U + (2 * k + 2) * (L + 1) + 4) := by
  set M := L + 1 with hM
  set Z := 2 ^ U * 2 ^ ((2 * k + 2) * M) with hZ
  have hZ1 : 1 ≤ 2 ^ ((2 * k + 2) * M) := Nat.one_le_two_pow
  have hU1 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
  have hU' : U + 2 ≤ 2 * Z := by
    have : U + 2 ≤ 2 * 2 ^ U := by have := Nat.lt_two_pow_self (n := U); omega
    nlinarith
  have h2M : 2 ^ M * 2 ^ M ≤ Z := by
    have : 2 ^ M * 2 ^ M ≤ 2 ^ ((2 * k + 2) * M) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have hLp : 2 ^ L ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpM : 2 ^ M ≤ 2 ^ M * 2 ^ M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos M)
  have hLk : L ^ (2 * k + 1) ≤ Z := by
    have h1 : L ^ (2 * k + 1) ≤ (2 ^ M) ^ (2 * k + 1) :=
      Nat.pow_le_pow_left (by have := Nat.lt_two_pow_self (n := M); omega) _
    have h2 : (2 ^ M) ^ (2 * k + 1) ≤ 2 ^ ((2 * k + 2) * M) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have hk2 : k * (2 ^ L + L) ≤ Z := by
    have hk : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    have hLM : 2 ^ L + L ≤ 2 ^ M := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      have : 2 ^ L + 2 ^ L = 2 ^ M := by rw [hM, pow_succ]; ring
      omega
    have h1 : k * (2 ^ L + L) ≤ 2 ^ k * 2 ^ M := Nat.mul_le_mul hk hLM
    have h2 : 2 ^ k * 2 ^ M ≤ 2 ^ ((2 * k + 2) * M) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have h16 : 2 ^ (U + (2 * k + 2) * M + 4) = 16 * Z := by rw [hZ, pow_add, pow_add]; ring
  rw [h16]
  nlinarith

/-- Arithmetic of the final polynomial envelope. -/
theorem envelope {k L M N B U V : ℕ} (hM : M = L + 1) (hN : N ≤ M ^ (2 * k + 1))
    (hB : B ≤ 64 * M ^ 3) (hU : U ≤ 1000 * (N + 1) ^ 2 + N + 2 * L + 10)
    (hV : V ≤ U + 32 * (B + N + 1) + B + 2 * L + 7) (hk : k ≤ L) :
    B ≤ 20000 * M ^ (8 * k + 6) ∧ V ≤ 20000 * M ^ (8 * k + 6) ∧
      1 + N + U + N * N * (2 * U + (2 * k + 5) * M + 18) ≤ 20000 * M ^ (8 * k + 6) := by
  have hM1 : 1 ≤ M := by omega
  set P := M ^ (2 * k + 1) with hP
  have hMP : M ≤ P := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ P := Nat.pow_le_pow_right hM1 (by omega)
  have hP1 : 1 ≤ P := hM1.trans hMP
  have hE : M ^ (8 * k + 6) = P ^ 4 * M ^ 2 := by rw [hP, ← pow_mul, ← pow_add]; congr 1; ring
  have hE3 : M ^ 3 ≤ M ^ (8 * k + 6) := Nat.pow_le_pow_right hM1 (by omega)
  have hE43 : M ^ (4 * k + 3) ≤ M ^ (8 * k + 6) := Nat.pow_le_pow_right hM1 (by omega)
  have hP2' : P ^ 2 * M = M ^ (4 * k + 3) := by rw [hP, ← pow_mul, ← pow_succ]; congr 1; ring
  have hM3 : M ^ 3 ≤ P ^ 2 * M := by
    rw [hP2']; exact Nat.pow_le_pow_right hM1 (by omega)
  have hPM2 : P ^ 4 ≤ P ^ 4 * M ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hNP : N + 1 ≤ 2 * P := by omega
  set Q := P ^ 2 with hQ
  have hQ4 : P ^ 4 = Q * Q := by rw [hQ]; ring
  have hPQ : P ≤ Q := by rw [hQ, sq]; exact Nat.le_mul_of_pos_right _ hP1
  have hMM : M * M ≤ Q := by rw [hQ, sq]; exact Nat.mul_le_mul hMP hMP
  have hMQ : M ≤ Q := hMP.trans hPQ
  have hQM : Q ≤ Q * M := Nat.le_mul_of_pos_right _ hM1
  have hQQ : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ (hP1.trans hPQ)
  have hN2 : (N + 1) ^ 2 ≤ 4 * Q := by
    calc (N + 1) ^ 2 ≤ (2 * P) ^ 2 := Nat.pow_le_pow_left hNP 2
      _ = 4 * Q := by rw [hQ]; ring
  have hUP : U ≤ 4013 * Q := by omega
  have hkM : (2 * k + 5) * M ≤ 7 * Q := by
    have : (2 * k + 5) * M ≤ (7 * M) * M := Nat.mul_le_mul_right _ (by omega)
    have : (7 * M) * M = 7 * (M * M) := by ring
    omega
  have hE' : M ^ (8 * k + 6) = Q * Q * M ^ 2 := by rw [hE, hQ4]
  have hEQ : Q * Q ≤ M ^ (8 * k + 6) := by rw [hE']; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hP2'' : Q * M = M ^ (4 * k + 3) := hP2'
  refine ⟨by omega, ?_, ?_⟩
  · have : V ≤ 6198 * (Q * M) := by omega
    rw [hP2''] at this; omega
  · have hNN : N * N ≤ Q := by
      have := Nat.mul_le_mul hN hN
      rw [hQ, sq]; exact this.trans (le_of_eq rfl)
    have hX : 2 * U + (2 * k + 5) * M + 18 ≤ 8051 * Q := by omega
    have h1 : N * N * (2 * U + (2 * k + 5) * M + 18) ≤ Q * (8051 * Q) := Nat.mul_le_mul hNN hX
    have h2 : Q * (8051 * Q) = 8051 * (Q * Q) := by ring
    omega

theorem inv_le_two_pow_logb {τ : ℚ} (hτ : 0 < τ) :
    1 / τ ≤ 2 ^ ⌈Real.logb 2 (τ : ℝ)⁻¹⌉₊ := by
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  have h : ((τ : ℝ))⁻¹ ≤ (2 : ℝ) ^ ⌈Real.logb 2 (τ : ℝ)⁻¹⌉₊ := by
    calc ((τ : ℝ))⁻¹ = (2 : ℝ) ^ Real.logb 2 (τ : ℝ)⁻¹ :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (τ : ℝ)⁻¹⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  rw [one_div]
  exact_mod_cast h

end Assembly

/-- **Lemma 7.14** (Induced-chain input). -/
theorem lemma_7_14 : Statements.lemma_7_14_stmt := by
  intro k
  refine ⟨20000, 8 * k + 6, ?_⟩
  intro states actions signals rewards entries G game σ enc j τ hv hANR hRep hbin hτ hτ1
    N B C U V L
  obtain ⟨hk, hst, hac, hsg, hrw, hen, hrb, -⟩ := gameSize_facts G
  set T := ⌈Real.logb 2 (τ : ℝ)⁻¹⌉₊ with hT
  have hencL : ∀ i, (enc i).bitSize ≤ L := fun i => by
    have := Finset.single_le_sum (f := fun i => (enc i).bitSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    simp only [L]; omega
  have hgsL : G.gameSize ≤ L := by simp only [L]; omega
  have hTL : T ≤ L := by simp only [L]; omega
  have hL1 : 1 ≤ L := by
    have : 1 ≤ G.gameSize := by unfold FOR.ExFOR.GameInput.gameSize; omega
    omega
  set M := L + 1 with hM
  have hM1 : 1 ≤ M := by omega
  -- memory sizes
  have hmem : ∀ i, Fintype.card (σ i).Mem ≤ L := fun i =>
    ((encoded_facts (enc i)).2.2 ⟨G.initialSignal i⟩).trans (hencL i)
  -- the number of induced states
  have hNeq : N = states * (∏ i, Fintype.card (σ i).Mem) * signals ^ k := by
    change Fintype.card (Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals)) = _
    simp [Fintype.card_prod, Fintype.card_pi]
    ring
  have hprodM : ∏ i, Fintype.card (σ i).Mem ≤ M ^ k := by
    calc ∏ i, Fintype.card (σ i).Mem ≤ M ^ (Finset.univ : Finset (Fin k)).card :=
          Finset.prod_le_pow_card _ _ _ fun i _ => (hmem i).trans (by omega)
      _ = M ^ k := by simp
  have hN : N ≤ M ^ (2 * k + 1) := by
    rw [hNeq]
    calc states * (∏ i, Fintype.card (σ i).Mem) * signals ^ k ≤ M * M ^ k * M ^ k := by
          gcongr
          · omega
          · omega
      _ = M ^ (2 * k + 1) := by ring
  have hrsn : rewards ^ k * signals ^ k * states ≤ L ^ (2 * k + 1) := by
    calc rewards ^ k * signals ^ k * states ≤ L ^ k * L ^ k * L := by gcongr <;> omega
      _ = L ^ (2 * k + 1) := by ring
  -- the tree bound
  have hmemsum : ∑ i, Fintype.card (σ i).Mem ≤ L := by
    calc ∑ i, Fintype.card (σ i).Mem ≤ ∑ i, (enc i).bitSize := Finset.sum_le_sum fun i _ =>
          (encoded_facts (enc i)).2.2 ⟨G.initialSignal i⟩
      _ ≤ L := by simp only [L]; omega
  have hB : B ≤ 64 * M ^ 3 := by
    simp only [B, InducedApprox.treeBound]
    have h1 : entries ≤ M := by omega
    have h2 : 2 * entries + 5 + k * (2 * actions + 8) + 2 * ∑ j, Fintype.card (σ j).Mem ≤
        19 * M ^ 2 := by nlinarith
    nlinarith
  -- rewards, `C` and `τ`
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  have hRL : InducedApprox.maxReward G ≤ 2 ^ L := by
    unfold InducedApprox.maxReward
    refine foldl_le _ (fun C r hC => max_le hC ?_) _ 0 (by positivity)
    obtain ⟨q, hq⟩ := hbin r
    have h := abs_le_two_pow_bitSize q
    have hb := (hrb r).trans hgsL
    rw [hq] at hb ⊢
    simp only [FOR.ExFOR.InputNumber.value]
    exact h.trans (pow_le_pow_right₀ (by norm_num) hb)
  have hCL : C ≤ 2 ^ (L + 2) := by
    simp only [C, pow_add]; have : (1 : ℚ) ≤ 2 ^ L := one_le_pow₀ (by norm_num); linarith
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  have hτL : 1 / τ ≤ 2 ^ L := (inv_le_two_pow_logb hτ).trans (pow_le_pow_right₀ (by norm_num) hTL)
  -- the working precisions
  have hlog1 : ApproxPrecision.ceilLog₂ (64 * (N + 1) * C / τ) ≤ N + 2 * L + 9 := by
    apply ceilLog₂_le
    have hN1 : ((N : ℚ) + 1) ≤ 2 ^ (N + 1) := by
      have : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
      exact_mod_cast this.le
    calc 64 * ((N : ℚ) + 1) * C / τ = 64 * ((N : ℚ) + 1) * C * (1 / τ) := by ring
      _ ≤ 64 * 2 ^ (N + 1) * 2 ^ (L + 2) * 2 ^ L := by gcongr
      _ = 2 ^ (N + 2 * L + 9) := by ring
  have hU : U ≤ 1000 * (N + 1) ^ 2 + N + 2 * L + 10 := by
    simp only [U, InducedApprox.outputPrecision]; omega
  have hlog2 : ApproxPrecision.ceilLog₂ (32 * (B + N + 1)) ≤ 32 * (B + N + 1) := by
    apply ceilLog₂_le
    have : 32 * (B + N + 1) < 2 ^ (32 * (B + N + 1)) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hlog3 : ApproxPrecision.ceilLog₂ (16 * B * C / τ) ≤ B + 2 * L + 6 := by
    apply ceilLog₂_le
    have hB2 : (B : ℚ) ≤ 2 ^ B := by
      have : B < 2 ^ B := Nat.lt_two_pow_self
      exact_mod_cast this.le
    calc 16 * (B : ℚ) * C / τ = 16 * (B : ℚ) * C * (1 / τ) := by ring
      _ ≤ 16 * 2 ^ B * 2 ^ (L + 2) * 2 ^ L := by gcongr
      _ = 2 ^ (B + 2 * L + 6) := by ring
  have hV : V ≤ U + 32 * (B + N + 1) + B + 2 * L + 7 := by
    simp only [V, InducedApprox.intervalPrecision]; omega
  obtain ⟨hBe, hVe, hIe⟩ := envelope (k := k) hM hN hB hU hV (hk.trans hgsL)
  refine ⟨hBe, hVe, builds_exists hv hRep enc j hτ, fun I hI => ?_⟩
  obtain ⟨hsupp, hval⟩ := builds_correct hv hRep enc j hτ I hI
  refine ⟨hsupp, hval, ?_⟩
  -- the output size
  obtain ⟨hprec, hsize, hrows⟩ := hI
  obtain ⟨hU2, hUV, -, -, hγ3, -⟩ := hprec
  have hV2 : 2 ≤ V := hU2.trans hUV
  set X := U + (2 * k + 2) * M + 4 with hX
  set K := 2 ^ L + L ^ (2 * k + 1) + 2 * k * (2 ^ L + L) with hK
  have hKX : U + (K + 2) ≤ 2 ^ X := by
    have := exponent_budget U k L
    rw [hX, hK, hM]; omega
  -- the entries of the output
  have hentry : ∀ x y, ((I.row x).coeff y).payloadBits +
      (FOR.ExFOR.InputNumber.binary (I.reward x y)).bitSize ≤ 2 * U + (2 * k + 5) * M + 18 := by
    intro x y
    obtain ⟨bounds, hbnd, hsingle, hmulti⟩ := hrows x
    have hb : ∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run := fun y => (hbnd y).1
    obtain ⟨-, -, hcl, hcb⟩ := row_spec hv hRep enc j x hU2 hUV hγ3 (fun y => hsize x y) bounds hb
      (I.row x).coeff hsingle hmulti
    -- the coefficient
    have hpay : ((I.row x).coeff y).payloadBits ≤ 2 + U + X := by
      have hexp : ((I.row x).coeff y).HasExponentBits X := by
        refine hasExponentBits_of_ge (by omega) _ (hcb y).1 (fun hpos => ?_) hKX
        have hPpos : 0 < game.inducedProb σ x y := by
          have := (uclose_pos_iff (hcl y)).2 (div_pos hpos (I.row x).sum_pos)
          exact this
        have hPge := inducedProb_ge hv hANR hRep enc hgsL hencL (by omega) hmem hrsn x y hPpos
        have hG4 : Sec7.G U ^ 2 ≤ 4 := by
          have := G_le_two hU2; have := G_pos hU2; nlinarith
        have hc := (hcb y).2
        calc 1 / (2 : ℝ) ^ (K + 2) = 1 / (2 : ℝ) ^ K / 4 := by rw [pow_add]; ring
          _ ≤ game.inducedProb σ x y / 4 := by gcongr
          _ ≤ (Sec7.G U ^ 2 * ((I.row x).coeff y).toReal) / 4 := by gcongr
          _ ≤ (4 * ((I.row x).coeff y).toReal) / 4 := by gcongr
          _ = _ := by ring
      cases hcy : (I.row x).coeff y with
      | zero => simp only [UFloat.payloadBits]; omega
      | positive m E h1 h2 =>
        rw [hcy] at hexp
        simp only [UFloat.payloadBits]
        simp only [UFloat.HasExponentBits] at hexp
        omega
    -- the reward
    have hrew : (FOR.ExFOR.InputNumber.binary (I.reward x y)).bitSize ≤ 3 * L + 12 := by
      rw [(hbnd y).2]
      rcases edgeReward_spec hv hRep enc j x y hV2 (hb y) with h0 | ⟨z, hz, hzv⟩
      · rw [h0]; simp [FOR.ExFOR.InputNumber.bitSize]
      · rw [hzv]
        have ht : ApproxPrecision.ceilLog₂ (8 / τ) ≤ L + 3 := by
          apply ceilLog₂_le
          calc 8 / τ = 8 * (1 / τ) := by ring
            _ ≤ 8 * 2 ^ L := by gcongr
            _ = 2 ^ (L + 3) := by ring
        have := rewardBits_le (t := ApproxPrecision.ceilLog₂ (8 / τ)) (a := L + 2)
          (hz.trans hCL)
        omega
    have e1 : (2 * k + 5) * M = (2 * k + 2) * M + 3 * M := by ring
    rw [hX] at hpay
    omega
  -- the total
  have hsum : I.bitSize ≤ 1 + N + U + N * N * (2 * U + (2 * k + 5) * M + 18) := by
    unfold ApproxInput.bitSize
    have : ∑ x, ∑ y, (((I.row x).coeff y).payloadBits +
        (FOR.ExFOR.InputNumber.binary (I.reward x y)).bitSize) ≤
        ∑ _x : game.InducedState σ, ∑ _y : game.InducedState σ,
          (2 * U + (2 * k + 5) * M + 18) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [show Fintype.card (game.InducedState σ) = N from rfl] at this ⊢
    have e : N * (N * (2 * U + (2 * k + 5) * M + 18)) = N * N * (2 * U + (2 * k + 5) * M + 18) := by
      ring
    rw [e] at this
    exact Nat.add_le_add_left this _
  exact hsum.trans hIe

end FMS.Sec7

end
