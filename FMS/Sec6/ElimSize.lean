module

public import FMS.Sec6.ElimDegree
public import FMS.Sec6.Constants
public import FMS.Defs.ExFOR
public import FMS.Statements.Sec6

/-!
# Sizes of the §6 elimination constraints

`shape` is the size with every variable index charged one unit; `size ≤ (n + 1) * shape` in a
context of width `n`. Shapes of the snapshot constraints are polynomial in `N`, independent of
the variable layout.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

variable {n : ℕ}

def pshape (p : SparsePoly n) : ℕ :=
  1 + (p.terms.map fun t => 3 + t.1.num.natAbs.size + t.1.den.size + t.2.length).sum

def qshape : QFMatrix n → ℕ
  | .truth | .falsity => 1
  | .atom _ p q => 1 + pshape p + pshape q
  | .neg p => 1 + qshape p
  | .conj p q | .disj p q | .imp p q => 1 + qshape p + qshape q

theorem psize_le (p : SparsePoly n) : p.size ≤ (n + 1) * pshape p := by
  obtain ⟨terms⟩ := p
  simp only [SparsePoly.size, pshape]
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hf : (t.2.map fun i : Fin n => 1 + i.val.size).sum ≤ t.2.length * (n + 1) := by
      have := sum_map_le t.2 (fun i : Fin n => 1 + i.val.size) (n + 1) (fun i _ => by
        have := size_le_self' i.val; have := i.isLt; omega)
      simpa using this
    nlinarith

theorem qsize_le (p : QFMatrix n) : p.size ≤ (n + 1) * qshape p := by
  induction p with
  | truth | falsity => simp [QFMatrix.size, qshape]
  | atom op p q =>
    have := psize_le p; have := psize_le q
    simp only [QFMatrix.size, qshape]; nlinarith
  | neg p ih => simp only [QFMatrix.size, qshape]; nlinarith
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    simp only [QFMatrix.size, qshape]; nlinarith

@[simp] theorem qshape_truth : qshape (QFMatrix.truth : QFMatrix n) = 1 := rfl
@[simp] theorem qshape_falsity : qshape (QFMatrix.falsity : QFMatrix n) = 1 := rfl
@[simp] theorem qshape_conj (p q : QFMatrix n) : qshape (.conj p q) = 1 + qshape p + qshape q := rfl
@[simp] theorem qshape_disj (p q : QFMatrix n) : qshape (.disj p q) = 1 + qshape p + qshape q := rfl
@[simp] theorem qshape_imp (p q : QFMatrix n) : qshape (.imp p q) = 1 + qshape p + qshape q := rfl
@[simp] theorem qshape_neg (p : QFMatrix n) : qshape (.neg p) = 1 + qshape p := rfl
@[simp] theorem qshape_eq (p q : SparsePoly n) : qshape (eq p q) = 1 + pshape p + pshape q := rfl
@[simp] theorem qshape_lt (p q : SparsePoly n) : qshape (lt p q) = 1 + pshape p + pshape q := rfl
@[simp] theorem qshape_le (p q : SparsePoly n) : qshape (le p q) = 1 + pshape p + pshape q := rfl
@[simp] theorem qshape_casesOn (g y z : QFMatrix n) :
    qshape (casesOn g y z) = 1 + (1 + qshape g + qshape y) + (1 + (1 + qshape g) + qshape z) := rfl
@[simp] theorem qshape_ite (c : Prop) [Decidable c] (p q : QFMatrix n) :
    qshape (if c then p else q) = if c then qshape p else qshape q := by split_ifs <;> rfl
@[simp] theorem qshape_dite (c : Prop) [Decidable c] (p : c → QFMatrix n) (q : ¬ c → QFMatrix n) :
    qshape (if h : c then p h else q h) = if h : c then qshape (p h) else qshape (q h) := by
  split_ifs <;> rfl
@[simp] theorem qshape_allOf_nil : qshape (allOf ([] : List (QFMatrix n))) = 1 := rfl
@[simp] theorem qshape_allOf_cons (p : QFMatrix n) (ps : List (QFMatrix n)) :
    qshape (allOf (p :: ps)) = 1 + qshape p + qshape (allOf ps) := rfl
theorem qshape_allOf_ofFn {d : ℕ} (f : Fin d → QFMatrix n) :
    qshape (allOf (List.ofFn f)) = 1 + ∑ i, (1 + qshape (f i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, qshape_allOf_cons, ih, Fin.sum_univ_succ]; ring
@[simp] theorem qshape_relabel {m : ℕ} (f : Fin m → Fin n) (p : QFMatrix m) :
    qshape (p.relabel f) = qshape p := by
  induction p with
  | truth | falsity => rfl
  | atom op p q => simp [QFMatrix.relabel, qshape, pshape, SparsePoly.relabel, Function.comp_def]
  | neg p ih => simp [QFMatrix.relabel, qshape, ih]
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    simp [QFMatrix.relabel, qshape, ihp, ihq]

@[simp] theorem pshape_monomial (c : ℚ) (xs : List (Fin n)) :
    pshape (monomial c xs) = 4 + c.num.natAbs.size + c.den.size + xs.length := by
  simp [pshape, monomial]; ring
@[simp] theorem pshape_var (x : Fin n) : pshape (var x) = 7 := by simp [var]
@[simp] theorem pshape_constant (c : ℚ) :
    pshape (constant c : SparsePoly n) = 4 + c.num.natAbs.size + c.den.size := by
  simp [constant]
theorem pshape_sum (ps : List (SparsePoly n)) :
    pshape (sum ps) + ps.length = 1 + (ps.map pshape).sum := by
  induction ps with
  | nil => simp [pshape, sum]
  | cons p ps ih =>
    simp only [pshape, sum, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega
@[simp] theorem pshape_sum' (ps : List (SparsePoly n)) :
    pshape (sum ps) = 1 + (ps.map pshape).sum - ps.length := by
  have := pshape_sum ps; omega
theorem pshape_otherSum_var {N : ℕ} (z : Fin N) (f : Fin N → Fin n) :
    pshape (otherSum z fun x => var (f x)) ≤ 1 + 6 * N := by
  unfold otherSum
  have h := pshape_sum (((List.ofFn id).filter (· ≠ z)).map fun x => var (f x))
  simp only [List.map_map, Function.comp_def, pshape_var, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_map] at h
  have hl : ((List.ofFn (id : Fin N → Fin N)).filter (· ≠ z)).length ≤ N :=
    (List.length_filter_le _ _).trans (by simp)
  have : pshape (sum (((List.ofFn id).filter (· ≠ z)).map fun x => var (f x))) =
      1 + 6 * ((List.ofFn (id : Fin N → Fin N)).filter (· ≠ z)).length := by omega
  rw [this]; omega

theorem sum_le_card_mul {d : ℕ} (f : Fin d → ℕ) (B : ℕ) (h : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ d * B := by
  calc ∑ i, f i ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = d * B := by simp

theorem sum_sum_ite_le {N : ℕ} (z : Fin N) (a b c : ℕ) :
    ∑ x : Fin N, (1 + (1 + ∑ y : Fin N, (1 + if x = z then (if y = z then a else b) else c))) ≤
      N * (2 + N * (1 + a + b + c)) := by
  refine sum_le_card_mul _ _ fun x => ?_
  have := sum_le_card_mul (fun y : Fin N => 1 + if x = z then (if y = z then a else b) else c)
    (1 + a + b + c) (fun y => by split_ifs <;> omega)
  omega

theorem qshape_loopConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) :
    qshape (loopConstraints before after z) ≤ 600 * (N + 1) ^ 2 := by
  simp only [loopConstraints, qshape_allOf_cons, qshape_allOf_nil, qshape_allOf_ofFn,
    qshape_casesOn, qshape_conj, qshape_eq, qshape_lt, qshape_ite, qshape_truth,
    EdgeLabels.copy, EdgeLabels.zero, isOne, isZero, pshape_var, pshape_constant,
    pshape_monomial, pshape_sum', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  norm_num
  have h1 := pshape_otherSum_var z fun x => (before.edge z x).present
  have h2 := sum_sum_ite_le z 1 223 65
  nlinarith

theorem sum_ite_le {N : ℕ} (z : Fin N) (a c : ℕ) :
    ∑ x : Fin N, (1 + if x = z then a else c) ≤ N * (1 + a + c) :=
  sum_le_card_mul _ _ fun x => by split_ifs <;> omega

theorem sum_sum_ite2_le {N : ℕ} (z : Fin N) (a b c : ℕ) :
    ∑ x : Fin N, (1 + (1 + ∑ y : Fin N,
      (1 + if x = z ∧ y = z then a else if x = z ∨ y = z then b else c))) ≤
      N * (2 + N * (1 + a + b + c)) := by
  refine sum_le_card_mul _ _ fun x => ?_
  have := sum_le_card_mul (fun y : Fin N =>
    1 + if x = z ∧ y = z then a else if x = z ∨ y = z then b else c)
    (1 + a + b + c) (fun y => by split_ifs <;> omega)
  omega

theorem qshape_stateConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) :
    qshape (stateConstraints before after z) ≤ 2000 * (N + 1) ^ 2 := by
  simp only [stateConstraints, qshape_allOf_cons, qshape_allOf_nil, qshape_allOf_ofFn,
    qshape_casesOn, qshape_conj, qshape_disj, qshape_eq, qshape_lt, qshape_ite,
    EdgeLabels.copy, EdgeLabels.zero, isOne, isZero, pshape_var, pshape_constant,
    pshape_monomial, pshape_sum', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  norm_num
  have h1 := pshape_otherSum_var z fun x => (before.edge x z).present
  have h2 := pshape_otherSum_var z fun x => (before.edge z x).present
  set A := pshape (otherSum z fun x => var (before.edge x z).present)
  set B := pshape (otherSum z fun x => var (before.edge z x).present)
  have h3 := sum_ite_le z (1 + (1 + (15 + (1 + (6 + A) + (1 + (1 + B + 5) + 1))) + 14) +
    (1 + (1 + (15 + (1 + (6 + A) + (1 + (1 + B + 5) + 1)))) + 13)) 15
  have h4 := sum_sum_ite2_le z 154 110 475
  nlinarith

theorem qshape_scheduleConstraints {N : ℕ} (w : Fin (witnessWidth N) → Fin n) :
    qshape (scheduleConstraints w) ≤ 3000 * (N + 1) ^ 3 := by
  unfold scheduleConstraints
  rw [qshape_allOf_ofFn]
  have := sum_le_card_mul (fun t : Fin N => 1 + qshape (QFMatrix.conj (loopConstraints
      (snapshotAt w ⟨2 * t.val, by have := t.isLt; omega⟩)
      (snapshotAt w ⟨2 * t.val + 1, by have := t.isLt; omega⟩) t.rev)
    (if h : t.val + 1 < N then stateConstraints
      (snapshotAt w ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
      (snapshotAt w ⟨2 * t.val + 2, by omega⟩) t.rev else .truth)))
    (2 + 2600 * (N + 1) ^ 2) (fun t => by
      simp only [qshape_conj, qshape_dite]
      have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have := qshape_loopConstraints (snapshotAt w ⟨2 * t.val, by have := t.isLt; omega⟩)
        (snapshotAt w ⟨2 * t.val + 1, by have := t.isLt; omega⟩) t.rev
      split_ifs with h
      · have := qshape_stateConstraints (snapshotAt w ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
          (snapshotAt w ⟨2 * t.val + 2, by omega⟩) t.rev
        omega
      · simp; omega)
  nlinarith

theorem pshape_otherSum_le {N : ℕ} (z : Fin N) (f : Fin N → SparsePoly n) (B : ℕ)
    (h : ∀ x, pshape (f x) ≤ B) : pshape (otherSum z f) ≤ 1 + N * B := by
  unfold otherSum
  have h1 := pshape_sum (((List.ofFn id).filter (· ≠ z)).map f)
  have h2 := sum_map_le (((List.ofFn id).filter (· ≠ z)).map f) pshape B (by
    intro p hp; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact h x)
  have hl : ((List.ofFn (id : Fin N → Fin N)).filter (· ≠ z)).length ≤ N :=
    (List.length_filter_le _ _).trans (by simp)
  simp only [List.length_map] at h1 h2
  have : ((List.ofFn (id : Fin N → Fin N)).filter (· ≠ z)).length * B ≤ N * B :=
    Nat.mul_le_mul_right _ hl
  omega

theorem qshape_finalConstraints {N : ℕ} (hN : 0 < N) (w : Fin (witnessWidth N) → Fin n)
    (out : Fin n) : qshape (finalConstraints hN w out) ≤ 100 * (N + 1) := by
  simp only [finalConstraints, qshape_allOf_cons, qshape_allOf_nil, qshape_allOf_ofFn,
    qshape_conj, qshape_disj, qshape_eq, qshape_ite, qshape_truth, isOne, isZero, pshape_var,
    pshape_constant, pshape_monomial]
  norm_num
  have h1 := pshape_otherSum_le (⟨0, hN⟩ : Fin N) (fun x => monomial (1 : ℚ)
    [((snapshotAt w ⟨2 * N - 1, by omega⟩).edge ⟨0, hN⟩ x).present,
      ((snapshotAt w ⟨2 * N - 1, by omega⟩).edge ⟨0, hN⟩ x).prob, w (Fin.natAdd _ x)]) 9
    (fun x => by simp)
  have h2 := sum_ite_le (⟨0, hN⟩ : Fin N) 1 45
  nlinarith

theorem pshape_mk_map {α : Type*} (l : List α) (f : α → ℚ × List (Fin n)) :
    pshape (⟨l.map f⟩ : SparsePoly n) =
      1 + (l.map fun a => 3 + (f a).1.num.natAbs.size + (f a).1.den.size + (f a).2.length).sum := by
  simp [pshape, Function.comp_def]

theorem pshape_outcomes {α : Type*} (l : List α) (xs : α → List (Fin n)) (c : α → ℚ) (L : ℕ)
    (hc : ∀ a, c a = 1) (h : ∀ a, (xs a).length ≤ L) :
    pshape (⟨l.map fun a => (c a, xs a)⟩ : SparsePoly n) ≤ 1 + l.length * (5 + L) := by
  simp only [pshape, List.map_map, Function.comp_def, hc, Rat.num_one, Int.natAbs_one,
    Nat.size_one, Rat.den_one]
  have := sum_map_le l (fun a => 3 + 1 + 1 + (xs a).length) (5 + L) (fun a _ => by
    have := h a; omega)
  omega

theorem qshape_initialConstraints {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (snap : Snapshot (GameInput.stateCount (states := states) (signals := signals) b) n)
    (player : Fin k) :
    qshape (G.initialConstraints numbers b hb x c snap player) ≤
      500 * (GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 2 *
        (entries + 1) * (k + 1) := by
  set N := GameInput.stateCount (states := states) (signals := signals) b
  unfold GameInput.initialConstraints
  rw [qshape_allOf_ofFn]
  refine le_trans (Nat.add_le_add_left (sum_le_card_mul _
    (500 * (N + 1) * (entries + 1) * (k + 1)) fun src => ?_) 1) (by
      have hP : 1 ≤ (entries + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      change 1 + N * (500 * (N + 1) * (entries + 1) * (k + 1)) ≤ _
      nlinarith [hP])
  simp only [qshape_conj, isOne, qshape_eq, pshape_var, pshape_constant]
  rw [qshape_allOf_ofFn]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (sum_le_card_mul _ (200 * (entries + 1) * (k + 1)) fun dst => ?_) 1) _) _) (by
      have hP : 1 ≤ (entries + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      change _ ≤ 500 * (N + 1) * (entries + 1) * (k + 1)
      norm_num
      change 1 + (15 + (1 + N * (200 * (entries + 1) * (k + 1)))) ≤ _
      nlinarith [hP])
  simp only [qshape_allOf_cons, qshape_allOf_nil, qshape_eq, qshape_disj, qshape_conj,
    qshape_lt, qshape_imp, isOne, isZero, pshape_var, pshape_constant, pshape_monomial]
  rw [pshape_mk_map, pshape_mk_map]
  simp only [List.length_cons, length_flatten_pairs, Rat.num_one, Int.natAbs_one, Nat.size_one,
    Rat.den_one, Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero, List.map_const',
    List.sum_replicate, smul_eq_mul]
  set L := (List.filter (fun t => decide ((G.entry t).source =
      ((G.stateIndex b hb (G.stateCount_pos b hb)).symm src).1 ∧
    (G.entry t).target = ((G.stateIndex b hb (G.stateCount_pos b hb)).symm dst).1 ∧
      (G.entry t).signal = ((G.stateIndex b hb (G.stateCount_pos b hb)).symm dst).2.2))
    (List.ofFn id)).length
  have hL : L ≤ entries := (List.length_filter_le _ _).trans (by simp)
  have h1 := Nat.mul_le_mul_right (3 + 1 + 1 + (2 * k + 1)) hL
  have h2 := Nat.mul_le_mul_right (3 + 1 + 1 + (2 * k + 1 + 1)) hL
  simp only [List.length_nil] at *
  have h3 := Nat.zero_le (entries * k)
  ring_nf at h1 h2 h3 ⊢
  nlinarith [h1, h2, h3]

theorem qshape_payoffConstraints {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) →
      Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    qshape (G.payoffConstraints numbers b hb player x y w c) ≤
      4000 * (GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 3 *
        (entries + 1) * (k + 1) := by
  simp only [GameInput.payoffConstraints, qshape_allOf_cons, qshape_allOf_nil]
  have h1 := qshape_initialConstraints G numbers b hb x c (snapshotAt w ⟨0, by
    have := G.stateCount_pos b hb; omega⟩) player
  have h2 := qshape_scheduleConstraints w
  have h3 := qshape_finalConstraints (G.stateCount_pos b hb) w y
  have hP : 1 ≤ (entries + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN1 : 1 ≤ (GameInput.stateCount (states := states) (signals := signals) b) + 1 := by omega
  have e2 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 2 ≤ ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 := Nat.pow_le_pow_right hN1 (by omega)
  have e1 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ≤ ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 := by
    calc (GameInput.stateCount (states := states) (signals := signals) b) + 1 = ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hN1 (by omega)
  have e3 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 ≤ ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1)) := Nat.le_mul_of_pos_right _ hP
  have e4 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 2 * ((entries + 1) * (k + 1)) ≤ ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1)) :=
    Nat.mul_le_mul_right _ e2
  have e5 : 500 * ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 2 * ((entries + 1) * (k + 1)) =
      500 * (((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 2 * ((entries + 1) * (k + 1))) := by ring
  rw [mul_assoc] at h1 ⊢
  rw [e5] at h1
  rw [show 4000 * ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1)) =
    4000 * (((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1))) by ring]
  omega

theorem pshape_le_size (p : SparsePoly n) : pshape p ≤ p.size := by
  obtain ⟨terms⟩ := p
  simp only [SparsePoly.size, pshape]
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have : t.2.length ≤ (t.2.map fun i : Fin n => 1 + i.val.size).sum := by
      induction t.2 with
      | nil => simp
      | cons a l ih' => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    omega

theorem qshape_le_size (p : QFMatrix n) : qshape p ≤ p.size := by
  induction p with
  | truth | falsity => simp [QFMatrix.size, qshape]
  | atom op p q =>
    have := pshape_le_size p; have := pshape_le_size q
    simp only [QFMatrix.size, qshape]; omega
  | neg p ih => simp only [QFMatrix.size, qshape]; omega
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    simp only [QFMatrix.size, qshape]; omega

theorem size_exists_conj {n' w : ℕ} (p q : QFMatrix (n' + w)) (B₁ B₂ : ℕ)
    (h1 : qshape p ≤ B₁) (h2 : qshape q ≤ B₂) :
    (Formula.block (n := n') .ex w (.matrix (.conj p q))).size ≤
      1 + w + (1 + (1 + (n' + w + 1) * B₁ + (n' + w + 1) * B₂)) := by
  simp only [Formula.size, QFMatrix.size]
  have := (qsize_le p).trans (Nat.mul_le_mul_left _ h1)
  have := (qsize_le q).trans (Nat.mul_le_mul_left _ h2)
  omega

theorem pow_mono_le {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (h : a ≤ b) : m ^ a ≤ m ^ b :=
  Nat.pow_le_pow_right hm h

/-- **Lemma 6.3**, size and degree part. -/
theorem lemma_6_3_size : Statements.lemma_6_3_size_stmt := by
  intro k
  refine ⟨400000, 12, ?_⟩
  intro states actions signals rewards entries extra G numbers b hb i
  simp only []
  set n := G.inputSize b numbers + (GameInput.stateCount (states := states) (signals := signals) b)
  set m := n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  -- basic bounds by the input size
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ G.inputSize b numbers := by unfold GameInput.inputSize; omega
  have hbj (j : Fin k) : b j ≤ n := by
    have := le_sum_ofFn (fun i => 1 + b i) j
    have : (List.ofFn fun i => 1 + b i).sum ≤ G.inputSize b numbers := by
      unfold GameInput.inputSize; omega
    omega
  have hn0 : G.inputSize (fun _ => 0) numbers ≤ n := by
    have : (List.ofFn fun _ : Fin k => 1 + 0).sum ≤ (List.ofFn fun i => 1 + b i).sum := by
      simp only [List.sum_ofFn]
      exact Finset.sum_le_sum fun j _ => by omega
    have h2 : G.inputSize (fun _ => 0) numbers = G.gameSize + (List.ofFn fun _ : Fin k => 1 + 0).sum +
        (List.ofFn fun i => (numbers i).bitSize).sum := rfl
    have h3 : G.inputSize b numbers = G.gameSize + (List.ofFn fun i => 1 + b i).sum +
        (List.ofFn fun i => (numbers i).bitSize).sum := rfl
    omega
  have hk : k ≤ n := by omega
  have hs : signals ≤ n := by omega
  have ha : actions ≤ n := by omega
  have he : entries ≤ n := by omega
  have hN : (GameInput.stateCount (states := states) (signals := signals) b) ≤ n := by omega
  -- widths
  have hX : profileWidth signals actions b ≤ m ^ 5 := by
    unfold profileWidth stratWidth
    calc ∑ j, signals * b j * actions * (1 + b j) ≤ ∑ _j : Fin k, m * m * m * m := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hbj j
          have h1 : signals * b j ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          have h2 : signals * b j * actions ≤ m * m * m := Nat.mul_le_mul h1 (by omega)
          exact Nat.mul_le_mul h2 (by omega)
      _ = k * (m * m * m * m) := by simp
      _ ≤ m * (m * m * m * m) := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ 5 := by ring
  have hW : witnessWidth (GameInput.stateCount (states := states) (signals := signals) b) ≤ 11 * m ^ 3 := by
    unfold witnessWidth snapshotWidth
    have : (GameInput.stateCount (states := states) (signals := signals) b) ≤ m := by omega
    have h1 : (GameInput.stateCount (states := states) (signals := signals) b) * (GameInput.stateCount (states := states) (signals := signals) b) ≤ m * m := Nat.mul_le_mul this this
    have h2 : (GameInput.stateCount (states := states) (signals := signals) b) * (GameInput.stateCount (states := states) (signals := signals) b) * 4 ≤ m * m * 4 := by omega
    have h3 : (GameInput.stateCount (states := states) (signals := signals) b) * ((GameInput.stateCount (states := states) (signals := signals) b) * (GameInput.stateCount (states := states) (signals := signals) b) * 4) ≤ m * (m * m * 4) := Nat.mul_le_mul this h2
    calc 2 * (GameInput.stateCount (states := states) (signals := signals) b) * ((GameInput.stateCount (states := states) (signals := signals) b) + (GameInput.stateCount (states := states) (signals := signals) b) * (GameInput.stateCount (states := states) (signals := signals) b) * 4) + (GameInput.stateCount (states := states) (signals := signals) b) ≤ 2 * m * (m + m * m * 4) + m := by
          have := Nat.mul_le_mul (show 2 * (GameInput.stateCount (states := states) (signals := signals) b) ≤ 2 * m by omega) (show (GameInput.stateCount (states := states) (signals := signals) b) + (GameInput.stateCount (states := states) (signals := signals) b) * (GameInput.stateCount (states := states) (signals := signals) b) * 4 ≤ m + m * m * 4 by omega)
          omega
      _ ≤ 11 * m ^ 3 := by nlinarith
  have hC : G.constantWidth numbers ≤ 3 * m ^ 2 := by
    have := Const.width_le G numbers
    have : (G.inputSize (fun _ => 0) numbers + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have e2 : m ^ 2 ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have e3 : m ^ 3 ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have hPW : G.payoffWidth numbers b ≤ 16 * m ^ 5 := by
    unfold GameInput.payoffWidth
    have : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm1
    omega
  -- constants
  have hCM : (G.constantMatrix numbers).size ≤ 15625 * m ^ 6 := by
    have := Const.size_le G numbers
    have : (G.inputSize (fun _ => 0) numbers + 1) ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  -- the payoff constraints
  have hQ (n' : ℕ) (x : (j : Fin k) → Fin (stratWidth signals (b j) actions) → Fin n') (y : Fin n')
      (w : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) → Fin n') (c : Fin (G.constantWidth numbers) → Fin n') :
      qshape (G.payoffConstraints numbers b hb i x y w c) ≤ 4000 * m ^ 5 := by
    have h := qshape_payoffConstraints G numbers b hb i x y w c
    have h1 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (entries + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1)) ≤ m ^ 3 * (m * m) := Nat.mul_le_mul h1 h2
    have h4 : m ^ 3 * (m * m) = m ^ 5 := by ring
    rw [show 4000 * ((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * (entries + 1) * (k + 1) =
      4000 * (((GameInput.stateCount (states := states) (signals := signals) b) + 1) ^ 3 * ((entries + 1) * (k + 1))) by ring] at h
    omega
  have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm1
  have e6 : m ^ 6 ≤ m ^ 12 := pow_mono_le hm1 (by omega)
  have e5 : m ^ 5 ≤ m ^ 12 := pow_mono_le hm1 (by omega)
  have e10 : m ^ 10 ≤ m ^ 12 := pow_mono_le hm1 (by omega)
  have e11 : m ^ 11 ≤ m ^ 12 := pow_mono_le hm1 (by omega)
  refine ⟨by omega, by omega, ?_, ?_, degree_payoffConstraints _ _ _ _ _ _ _ _ _⟩
  · -- `Φᵢ`
    have h1 := qsize_le (G.payoffMatrix numbers b hb i)
    have h2 : qshape (G.payoffMatrix numbers b hb i) ≤ 4000 * m ^ 5 := hQ _ _ _ _ _
    have h3 : (G.payoffWidth numbers b + 1) * qshape (G.payoffMatrix numbers b hb i) ≤
        (17 * m ^ 5) * (4000 * m ^ 5) := Nat.mul_le_mul (by omega) h2
    have h4 : (17 * m ^ 5) * (4000 * m ^ 5) = 68000 * m ^ 10 := by ring
    omega
  · -- `Valᵢ`
    unfold GameInput.valueFormula
    refine le_trans (size_exists_conj _ _ (15625 * m ^ 6) (4000 * m ^ 5) ?_ (hQ _ _ _ _ _)) ?_
    · rw [qshape_relabel]; exact (qshape_le_size _).trans hCM
    · have hZ : profileWidth signals actions b + 1 + (G.constantWidth numbers +
          witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) + 1 ≤
          17 * m ^ 5 := by
        have := hPW; unfold GameInput.payoffWidth at this; omega
      have h1 := Nat.mul_le_mul_right (15625 * m ^ 6) hZ
      have h2 := Nat.mul_le_mul_right (4000 * m ^ 5) hZ
      have h3 : 17 * m ^ 5 * (15625 * m ^ 6) = 265625 * m ^ 11 := by ring
      have h4 : 17 * m ^ 5 * (4000 * m ^ 5) = 68000 * m ^ 10 := by ring
      have hw : G.constantWidth numbers +
          witnessWidth (GameInput.stateCount (states := states) (signals := signals) b) ≤
          16 * m ^ 5 := by have := hPW; unfold GameInput.payoffWidth at this; omega
      omega

end FMS.Sec6

end
