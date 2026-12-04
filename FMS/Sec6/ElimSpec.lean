module

public import FMS.Defs.ExFOR

/-!
# Reading the §6 elimination constraints

Realisation lemmas for the syntax of `FMS/Defs/ExFORElimination.lean`: each constraint family
is equivalent to an explicit proposition about the values read from a snapshot.
-/

@[expose] public section

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

variable {n : ℕ}

@[simp] theorem elim_realize_monomial (c : ℚ) (xs : List (Fin n)) (v : Fin n → ℝ) :
    (monomial c xs).realize v = (c : ℝ) * (xs.map v).prod := by
  simp [monomial, SparsePoly.realize]

@[simp] theorem realize_var' (x : Fin n) (v : Fin n → ℝ) : (var x).realize v = v x :=
  realize_var x v

@[simp] theorem realize_constant' (c : ℚ) (v : Fin n → ℝ) : (constant c).realize v = (c : ℝ) :=
  realize_constant c v

@[simp] theorem elim_realize_sum (ps : List (SparsePoly n)) (v : Fin n → ℝ) :
    (sum ps).realize v = (ps.map fun p => p.realize v).sum := by
  induction ps with
  | nil => simp [sum, SparsePoly.realize]
  | cons p ps ih =>
    simp only [sum, SparsePoly.realize, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem sum_filter_map {α : Type*} (l : List α) (q : α → Bool) (g : α → ℝ) :
    ((l.filter q).map g).sum = (l.map fun x => if q x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : q a <;> simp [h, ih]

@[simp] theorem realize_otherSum {N : ℕ} (z : Fin N) (f : Fin N → SparsePoly n)
    (v : Fin n → ℝ) :
    (otherSum z f).realize v = ∑ x ∈ Finset.univ.erase z, (f x).realize v := by
  simp only [otherSum, elim_realize_sum, List.map_map]
  rw [sum_filter_map]
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_erase_eq_sub (Finset.mem_univ z)]
  simp [Finset.sum_ite, Finset.filter_ne']

theorem realize_mk (l : List (ℚ × List (Fin n))) (v : Fin n → ℝ) :
    (⟨l⟩ : SparsePoly n).realize v = (l.map fun t => (t.1 : ℝ) * (t.2.map v).prod).sum := rfl

@[simp] theorem realize_eq (p q : SparsePoly n) (v : Fin n → ℝ) :
    (eq p q).realize v ↔ p.realize v = q.realize v := Iff.rfl
@[simp] theorem realize_lt (p q : SparsePoly n) (v : Fin n → ℝ) :
    (lt p q).realize v ↔ p.realize v < q.realize v := Iff.rfl
@[simp] theorem realize_le (p q : SparsePoly n) (v : Fin n → ℝ) :
    (le p q).realize v ↔ p.realize v ≤ q.realize v := Iff.rfl

@[simp] theorem realize_casesOn (g y z : QFMatrix n) (v : Fin n → ℝ) :
    (casesOn g y z).realize v ↔ (g.realize v ∧ y.realize v) ∨ (¬ g.realize v ∧ z.realize v) :=
  Iff.rfl

@[simp] theorem realize_allOf' (v : Fin n → ℝ) (ps : List (QFMatrix n)) :
    (allOf ps).realize v ↔ ∀ p ∈ ps, p.realize v := realize_allOf v ps

/-- The values of one snapshot. -/
structure SnapVal (N : ℕ) where
  e : Fin N → ℝ
  pe : Fin N → Fin N → ℝ
  p : Fin N → Fin N → ℝ
  r : Fin N → Fin N → ℝ
  d : Fin N → Fin N → ℝ

/-- Read a snapshot's values from a valuation. -/
def readSnap {N : ℕ} (snap : Snapshot N n) (v : Fin n → ℝ) : SnapVal N where
  e x := v (snap.state x)
  pe x y := v (snap.edge x y).present
  p x y := v (snap.edge x y).prob
  r x y := v (snap.edge x y).reward
  d x y := v (snap.edge x y).duration

@[simp] theorem realize_ite (c : Prop) [Decidable c] (A B : QFMatrix n) (v : Fin n → ℝ) :
    (if c then A else B).realize v ↔ if c then A.realize v else B.realize v := by
  split_ifs <;> rfl

@[simp] theorem realize_truth (v : Fin n → ℝ) : (QFMatrix.truth : QFMatrix n).realize v := trivial
@[simp] theorem realize_conj (A B : QFMatrix n) (v : Fin n → ℝ) :
    (QFMatrix.conj A B).realize v ↔ A.realize v ∧ B.realize v := Iff.rfl
@[simp] theorem realize_disj (A B : QFMatrix n) (v : Fin n → ℝ) :
    (QFMatrix.disj A B).realize v ↔ A.realize v ∨ B.realize v := Iff.rfl
@[simp] theorem realize_imp (A B : QFMatrix n) (v : Fin n → ℝ) :
    (QFMatrix.imp A B).realize v ↔ (A.realize v → B.realize v) := Iff.rfl
@[simp] theorem realize_neg (A : QFMatrix n) (v : Fin n → ℝ) :
    (QFMatrix.neg A).realize v ↔ ¬ A.realize v := Iff.rfl

variable {N : ℕ}

open Classical in
/-- Explicit form of `loopConstraints` (TeX loop elimination at `z`). -/
def LoopSpec (A B : SnapVal N) (z : Fin N) : Prop :=
  (∀ x, B.e x = A.e x) ∧
  ((0 < ∑ x ∈ Finset.univ.erase z, A.pe z x ∧
      (B.pe z z = 0 ∧ B.p z z = 0 ∧ B.r z z = 0 ∧ B.d z z = 0)) ∨
    (¬ 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x ∧
      (B.pe z z = 1 ∧ B.p z z = A.p z z ∧ B.r z z = A.r z z ∧ B.d z z = A.d z z))) ∧
  (∀ x y, x ≠ z → (B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧
      B.d x y = A.d x y)) ∧
  ∀ y, y ≠ z → B.pe z y = A.pe z y ∧
    (((A.pe z z = 1 ∧ B.pe z z = 0) ∧
      (B.p z y - B.p z y * A.p z z = A.p z y ∧
        B.r z y - B.r z y * A.p z z = A.r z y - A.r z y * A.p z z + A.p z z * A.r z z ∧
        B.d z y - B.d z y * A.p z z = A.d z y - A.d z y * A.p z z + A.p z z * A.d z z)) ∨
     (¬ (A.pe z z = 1 ∧ B.pe z z = 0) ∧
      (B.p z y = A.p z y ∧ B.r z y = A.r z y ∧ B.d z y = A.d z y)))

theorem realize_loopConstraints (before after : Snapshot N n) (z : Fin N) (v : Fin n → ℝ) :
    (loopConstraints before after z).realize v ↔
      LoopSpec (readSnap before v) (readSnap after v) z := by
  simp [loopConstraints, LoopSpec, readSnap, EdgeLabels.copy, EdgeLabels.zero, isOne, isZero,
    List.mem_ofFn, ← sub_eq_add_neg]
  intro _ _
  constructor
  · intro h
    refine ⟨fun x y hx => by simpa [hx] using h x y, fun y hy => by
      have := h z y; simp only [↓reduceIte] at this; simpa using this hy⟩
  · rintro ⟨h1, h2⟩ x y
    split_ifs with hx
    · subst hx; exact fun hy => h2 y hy
    · exact h1 x y hx

/-- The guard under which the state step keeps `z`: present, entered, and without exit. -/
def KeepGuard (A : SnapVal N) (z : Fin N) : Prop :=
  A.e z = 1 ∧ 0 < ∑ x ∈ Finset.univ.erase z, A.pe x z ∧ ∑ x ∈ Finset.univ.erase z, A.pe z x = 0

/-- Explicit form of one edge constraint of `stateConstraints` between two other states. -/
def StateEdgeSpec (A B : SnapVal N) (z x y : Fin N) : Prop :=
  ((B.e z = 0 ∧ (A.pe x y = 1 ∨ A.pe x z = 1 ∧ A.pe z y = 1)) ∧ B.pe x y = 1 ∨
    ¬(B.e z = 0 ∧ (A.pe x y = 1 ∨ A.pe x z = 1 ∧ A.pe z y = 1)) ∧ B.pe x y = A.pe x y) ∧
  ((B.e z = 0 ∧ A.pe x z = 1 ∧ A.pe z y = 1) ∧
    (A.pe x y = 1 ∧
      (B.p x y = A.p x y + A.p x z * A.p z y ∧
        B.r x y * B.p x y = A.p x y * A.r x y + (A.p x z * (A.p z y * A.r x z) +
          A.p x z * (A.p z y * A.r z y)) ∧
        B.d x y * B.p x y = A.p x y * A.d x y + (A.p x z * (A.p z y * A.d x z) +
          A.p x z * (A.p z y * A.d z y))) ∨
     ¬ A.pe x y = 1 ∧
      (B.p x y = A.p x z * A.p z y ∧ B.r x y = A.r x z + A.r z y ∧
        B.d x y = A.d x z + A.d z y)) ∨
   ¬(B.e z = 0 ∧ A.pe x z = 1 ∧ A.pe z y = 1) ∧
    (B.p x y = A.p x y ∧ B.r x y = A.r x y ∧ B.d x y = A.d x y))

/-- Explicit form of `stateConstraints` (TeX state elimination at `z`). -/
def StateSpec (A B : SnapVal N) (z : Fin N) : Prop :=
  (∀ x, if x = z then (KeepGuard A z ∧ B.e z = 1 ∨ ¬ KeepGuard A z ∧ B.e z = 0)
    else B.e x = A.e x) ∧
  ∀ x y, if x = z ∧ y = z then
      (B.e z = 1 ∧ (B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧
        B.d x y = A.d x y)) ∨
      (¬ B.e z = 1 ∧ (B.pe x y = 0 ∧ B.p x y = 0 ∧ B.r x y = 0 ∧ B.d x y = 0))
    else if x = z ∨ y = z then
      (B.e z = 1 ∧ (B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧
        B.d x y = A.d x y)) ∨ (¬ B.e z = 1 ∧ B.pe x y = 0)
    else StateEdgeSpec A B z x y

theorem realize_stateConstraints (before after : Snapshot N n) (z : Fin N) (v : Fin n → ℝ) :
    (stateConstraints before after z).realize v ↔
      StateSpec (readSnap before v) (readSnap after v) z := by
  simp [stateConstraints, StateSpec, StateEdgeSpec, KeepGuard, readSnap, EdgeLabels.copy,
    EdgeLabels.zero, isOne, isZero, List.mem_ofFn]

/-- Explicit form of `finalConstraints`, with `start = 0`. -/
def FinalSpec (B : SnapVal N) (start : Fin N) (val : Fin N → ℝ) (y : ℝ) : Prop :=
  y = val start ∧
  ((B.pe start start = 1 ∧ val start * B.d start start = B.r start start) ∨
    (B.pe start start = 0 ∧
      val start = ∑ x ∈ Finset.univ.erase start, B.pe start x * (B.p start x * val x))) ∧
  ∀ x, x ≠ start → ((B.e x = 1 ∧ val x * B.d x x = B.r x x) ∨ B.e x = 0)

theorem realize_finalConstraints (hN : 0 < N) (w : Fin (witnessWidth N) → Fin n) (out : Fin n)
    (v : Fin n → ℝ) :
    (finalConstraints hN w out).realize v ↔
      FinalSpec (readSnap (snapshotAt w ⟨2 * N - 1, by omega⟩) v) ⟨0, hN⟩
        (fun x => v (w (Fin.natAdd _ x))) (v out) := by
  simp [finalConstraints, FinalSpec, readSnap, isOne, isZero, List.mem_ofFn]

namespace GameInput

variable {k states actions signals rewards entries extra : ℕ}
  (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
  (b : Fin k → ℕ) (hb : ∀ i, 0 < b i)
  (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
  (c : Fin (G.constantWidth numbers) → Fin n)

/-- The table entries contributing to the first-snapshot edge `src → dst`. -/
def initOutcomes (src dst : Fin (GameInput.stateCount (states := states) (signals := signals) b)) :
    List (Fin entries) :=
  let number := G.stateIndex b hb (G.stateCount_pos b hb)
  let (v, _, _) := number.symm src
  let (v', _, s') := number.symm dst
  (List.ofFn id).filter fun t =>
    let o := G.entry t
    o.source = v ∧ o.target = v' ∧ o.signal = s'

/-- The factors of one entry's term at the first snapshot. -/
def initFactors (src dst : Fin (GameInput.stateCount (states := states) (signals := signals) b))
    (t : Fin entries) : List (Fin n) :=
  let number := G.stateIndex b hb (G.stateCount_pos b hb)
  let (_, m, s) := number.symm src
  let (_, m', _) := number.symm dst
  let o := G.entry t
  c (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
    [x i (actionIndex (s i) (m i) (o.action i)),
      x i (updateIndex (s i) (m i) (o.action i) (m' i))]).flatten

/-- Explicit form of `initialConstraints`, in terms of the polynomials of each edge. -/
def InitSpec (B : SnapVal (GameInput.stateCount (states := states) (signals := signals) b))
    (P R : Fin (GameInput.stateCount (states := states) (signals := signals) b) →
      Fin (GameInput.stateCount (states := states) (signals := signals) b) → ℝ) : Prop :=
  ∀ src, B.e src = 1 ∧ ∀ dst,
    B.p src dst = P src dst ∧
    ((0 < B.p src dst ∧ B.pe src dst = 1) ∨ (B.p src dst = 0 ∧ B.pe src dst = 0)) ∧
    B.d src dst = 1 ∧ B.r src dst * B.p src dst = R src dst ∧
    (B.p src dst = 0 → B.r src dst = 0)

theorem realize_initialConstraints
    (snap : Snapshot (GameInput.stateCount (states := states) (signals := signals) b) n)
    (player : Fin k) (v : Fin n → ℝ) :
    (G.initialConstraints numbers b hb x c snap player).realize v ↔
      InitSpec b (readSnap snap v)
        (fun src dst => ((initOutcomes G b hb src dst).map fun t =>
          (((initFactors G numbers b hb x c src dst t).map v).prod)).sum)
        (fun src dst => ((initOutcomes G b hb src dst).map fun t =>
          v (c (G.rewardIndex numbers ((G.entry t).reward player))) *
            (((initFactors G numbers b hb x c src dst t).map v).prod)).sum) := by
  simp [FMS.FOR.ExFOR.GameInput.initialConstraints, InitSpec, readSnap, isOne, isZero, List.mem_ofFn, initOutcomes,
    initFactors, realize_mk, Function.comp_def]

end GameInput

end FMS.Sec6
