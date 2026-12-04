module

public import FMS.Defs.FOR
public import FMS.Defs.Strategy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# §6 strategy coordinates

The construction uses explicitly numbered action and signal alphabets. The innermost label
selects either the action probability or the probability of updating to a given mode.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

variable {n : ℕ}

/-- A rational monomial given by its coefficient and factors. -/
def monomial (c : ℚ) (xs : List (Fin n)) : SparsePoly n := ⟨[(c, xs)]⟩

def constant (c : ℚ) : SparsePoly n := monomial c []
theorem realize_constant (c : ℚ) (v : Fin n → ℝ) :
    (constant c).realize v = (c : ℝ) := by
  simp [constant, monomial, SparsePoly.realize]

def var (x : Fin n) : SparsePoly n := monomial 1 [x]

theorem realize_var (x : Fin n) (v : Fin n → ℝ) : (var x).realize v = v x := by
  simp [var, monomial, SparsePoly.realize]

def sum (ps : List (SparsePoly n)) : SparsePoly n :=
  ⟨ps.flatMap SparsePoly.terms⟩

def eq (p q : SparsePoly n) : QFMatrix n := .atom .eq p q
def lt (p q : SparsePoly n) : QFMatrix n := .atom .lt p q
def le (p q : SparsePoly n) : QFMatrix n := .atom .le p q

def allOf (ps : List (QFMatrix n)) : QFMatrix n := ps.foldr .conj .truth

/-- A two-row case distinction, with complementary guards. -/
def casesOn (guard yes no : QFMatrix n) : QFMatrix n :=
  .disj (.conj guard yes) (.conj (.neg guard) no)

theorem realize_allOf (v : Fin n → ℝ) (ps : List (QFMatrix n)) :
    (allOf ps).realize v ↔ ∀ p ∈ ps, p.realize v := by
  induction ps <;> simp_all [allOf, QFMatrix.realize]

def rowSum {d : ℕ} (x : Fin d → Fin n) : SparsePoly n :=
  ⟨List.ofFn fun j => (1, [x j])⟩

theorem realize_rowSum {d : ℕ} (x : Fin d → Fin n) (v : Fin n → ℝ) :
    (rowSum x).realize v = ∑ j, v (x j) := by
  simp [rowSum, SparsePoly.realize, List.map_ofFn, List.sum_ofFn]

/-- Number of coordinates in the paper's order of factors, with signals denoted by `s`. -/
def stratWidth (s b a : ℕ) : ℕ := s * b * a * (1 + b)

/-- The last coordinate is the action label (left) or the next mode (right). -/
def stratIndex (s b a : ℕ) :
    ((Fin s × Fin b) × Fin a) × (Fin 1 ⊕ Fin b) ≃ Fin (stratWidth s b a) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr
    finSumFinEquiv).trans finProdFinEquiv

def actionIndex {s b a : ℕ} (signal : Fin s) (mode : Fin b) (act : Fin a) :
    Fin (stratWidth s b a) :=
  stratIndex s b a (((signal, mode), act), .inl 0)

def updateIndex {s b a : ℕ} (signal : Fin s) (mode : Fin b) (act : Fin a) (next : Fin b) :
    Fin (stratWidth s b a) :=
  stratIndex s b a (((signal, mode), act), .inr next)

/-- A stochastic row. The paper explicitly includes the upper bound for action rows. -/
def stochasticRow {d : ℕ} (upper : Bool) (x : Fin d → Fin n) : QFMatrix n :=
  .conj (eq (rowSum x) (constant 1))
    (allOf (List.ofFn fun j =>
      let nonneg := le (constant 0) (var (x j))
      if upper then .conj nonneg (le (var (x j)) (constant 1)) else nonneg))

/-- `Stratᵢ`. Width zero at a zero memory bound cannot specify an initial mode. -/
def strat (s b a : ℕ) : QFMatrix (stratWidth s b a) :=
  if b = 0 then .falsity else
    allOf (List.ofFn fun signal : Fin s => allOf (List.ofFn fun mode : Fin b =>
      .conj (stochasticRow true (actionIndex signal mode))
        (allOf (List.ofFn fun act : Fin a =>
          stochasticRow false (updateIndex signal mode act)))))

theorem realize_stochasticRow {d : ℕ} (upper : Bool) (x : Fin d → Fin n) (v : Fin n → ℝ) :
    (stochasticRow upper x).realize v →
      (∀ j, 0 ≤ v (x j)) ∧ ∑ j, v (x j) = 1 := by
  simp only [stochasticRow, eq, QFMatrix.realize, Comparison.realize, realize_rowSum,
    realize_constant, Rat.cast_one, realize_allOf]
  rintro ⟨hs, hr⟩
  refine ⟨fun j => ?_, hs⟩
  have h := hr _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  cases upper
  · simpa [QFMatrix.realize, le, Comparison.realize, realize_var, realize_constant] using h
  · exact (show 0 ≤ v (x j) ∧ v (x j) ≤ 1 from by
      simpa [QFMatrix.realize, le, Comparison.realize, realize_var, realize_constant] using h).1

theorem realize_strat_pos {s b a : ℕ} (x : Fin (stratWidth s b a) → ℝ)
    (h : (strat s b a).realize x) : 0 < b := by
  by_contra hn
  have hb : b = 0 := by omega
  simp [strat, hb, QFMatrix.realize] at h

theorem realize_strat_rows {s b a : ℕ} (x : Fin (stratWidth s b a) → ℝ)
    (h : (strat s b a).realize x) (signal : Fin s) (mode : Fin b) :
    (stochasticRow true (actionIndex signal mode)).realize x ∧
      ∀ act : Fin a, (stochasticRow false (updateIndex signal mode act)).realize x := by
  have hb := Nat.ne_of_gt (realize_strat_pos x h)
  simp only [strat, ite_eq_right hb, realize_allOf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, QFMatrix.realize] at h
  exact h signal mode

/-- Decode a satisfying valuation. The initial mode is the paper's mode 1. -/
def decodeStrategy {s b a : ℕ} (x : Fin (stratWidth s b a) → ℝ)
    (h : (strat s b a).realize x) : FMStrategy (Fin a) (Fin s) where
  Mem := Fin b
  m₀ := ⟨0, realize_strat_pos x h⟩
  act m signal :=
    let row := realize_stochasticRow true _ x (realize_strat_rows x h signal m).1
    ⟨fun act => x (actionIndex signal m act), row.1, row.2⟩
  up m signal act :=
    let row := realize_stochasticRow false _ x ((realize_strat_rows x h signal m).2 act)
    ⟨fun next => x (updateIndex signal m act next), row.1, row.2⟩

/-- Encode a labelled table, including the table of any implementation already on `Fin b`. -/
def encodeStrategy {s b a : ℕ} (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) (j : Fin (stratWidth s b a)) : ℝ :=
  let (((signal, mode), action), kind) := (stratIndex s b a).symm j
  match kind with
  | .inl _ => act mode signal action
  | .inr next => up mode signal action next

/-- An embedding of the implementation's modes that puts its initial mode first. -/
structure InitialLabel {s a : ℕ} (τ : FMStrategy (Fin a) (Fin s)) (b : ℕ) where
  embed : τ.Mem ↪ Fin b
  initial : (embed τ.m₀).val = 0

/-- Choose a labelling of any bounded implementation, putting its initial mode first. -/
noncomputable def initialLabelOfBound {s b a : ℕ} (τ : FMStrategy (Fin a) (Fin s))
    (h : τ ∈ boundedStrategies b) : InitialLabel τ b := by
  let embed := (Fintype.equivFin τ.Mem).toEmbedding.trans (Fin.castLEEmb h)
  let first : Fin b := ⟨0, Nat.zero_lt_of_lt (embed τ.m₀).isLt⟩
  refine ⟨embed.trans (Equiv.swap (embed τ.m₀) first).toEmbedding, ?_⟩
  change (Equiv.swap (embed τ.m₀) first (embed τ.m₀)).val = 0
  rw [Equiv.swap_apply_left]

/-- Push a stochastic update forward, assigning zero mass outside the image. -/
noncomputable def padUpdate {M : Type} [Fintype M] {b : ℕ} (label : M ↪ Fin b)
    (row : Distr M) : Distr (Fin b) where
  prob next := ∑ m, if label m = next then row m else 0
  nonneg next := Finset.sum_nonneg fun m _ => by split_ifs <;> simp [row.nonneg]
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp [row.sum_eq_one]

/-- Pad an implementation using its initial mode's rows at unreachable source modes. -/
noncomputable def padStrategy {s b a : ℕ} (τ : FMStrategy (Fin a) (Fin s))
    (label : InitialLabel τ b) : FMStrategy (Fin a) (Fin s) := by
  classical
  let source (m : Fin b) : τ.Mem :=
    if h : ∃ u, label.embed u = m then h.choose else τ.m₀
  exact {
    Mem := Fin b
    m₀ := label.embed τ.m₀
    act := fun m => τ.act (source m)
    up := fun m signal act => padUpdate label.embed (τ.up (source m) signal act) }

/-- Encode any bounded implementation given its initial-mode-preserving labelling. -/
noncomputable def encodePadded {s b a : ℕ} (τ : FMStrategy (Fin a) (Fin s))
    (label : InitialLabel τ b) : Fin (stratWidth s b a) → ℝ :=
  let padded := padStrategy τ label
  encodeStrategy padded.act padded.up

def profileWidth {k : ℕ} (s a : ℕ) (b : Fin k → ℕ) : ℕ :=
  ∑ i, stratWidth s (b i) a

def profileIndex {k s a : ℕ} (b : Fin k → ℕ) :
    (Σ i : Fin k, Fin (stratWidth s (b i) a)) ≃ Fin (profileWidth s a b) :=
  finSigmaFinEquiv

def stratProfile {k : ℕ} (s a : ℕ) (b : Fin k → ℕ) : QFMatrix (profileWidth s a b) :=
  allOf (List.ofFn fun i =>
    (strat s (b i) a).relabel fun j => profileIndex b ⟨i, j⟩)

/-- Decode the profile from its separate player valuations. -/
def decodeProfile {k s a : ℕ} {b : Fin k → ℕ}
    (x : ∀ i, Fin (stratWidth s (b i) a) → ℝ)
    (h : ∀ i, (strat s (b i) a).realize (x i)) : FMProfile k (Fin a) (Fin s) :=
  fun i => decodeStrategy (x i) (h i)

/-- Decode an assignment in the combined profile context. -/
def decodeProfileAssignment {k s a : ℕ} {b : Fin k → ℕ}
    (x : Fin (profileWidth s a b) → ℝ)
    (h : (stratProfile s a b).realize x) : FMProfile k (Fin a) (Fin s) :=
  decodeProfile (fun i j => x (profileIndex b ⟨i, j⟩)) (by
    simpa only [stratProfile, realize_allOf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, QFMatrix.realize_relabel, Function.comp_def] using h)

/-- Encode a profile using a labelling for each player's memory. -/
noncomputable def encodeProfile {k s a : ℕ} {b : Fin k → ℕ}
    (σ : FMProfile k (Fin a) (Fin s)) (label : ∀ i, InitialLabel (σ i) (b i))
    (j : Fin (profileWidth s a b)) : ℝ :=
  let ⟨i, x⟩ := (profileIndex b).symm j
  encodePadded (σ i) (label i) x

/-- Encode a profile from its membership in `B(b)`. -/
noncomputable def encodeBoundedProfile {k s a : ℕ} {b : Fin k → ℕ}
    (σ : FMProfile k (Fin a) (Fin s)) (h : σ ∈ boundedProfiles b) :
    Fin (profileWidth s a b) → ℝ :=
  encodeProfile σ fun i => initialLabelOfBound (σ i) (h i)

end FMS.FOR.ExFOR

end
