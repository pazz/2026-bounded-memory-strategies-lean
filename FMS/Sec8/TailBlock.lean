module

public import FMS.Defs.Applications.ParitySentence
public import FMS.Statements.Sec8.ParityExact
public import FMS.Sec6.NashSentence

/-!
# The tail payoff block inside larger formulas

`tail_payoff_formula_stmt` (frozen, `FMS/Statements/Sec8/ParityExact.lean`) states correctness of
the tail payoff formula in its standalone layout `(x, y, w, c)` (`payoffMatrixWith`). The §6
sentences and the response formula of Lemma 7.6 use the block with other variable maps. The
block is built from variables, monomials, sums and connectives only, so it is natural in the
variable maps (`tailPayoffConstraints_relabel`): with maps `f ∘ x, f y, f ∘ w, f ∘ c` it is the
relabelling by `f` of the block with maps `x, y, w, c`. Composing with the standalone layout gives
the per-valuation soundness and completeness used by the §6/§7 arguments
(`tailBlock_sound`, `tailBlock_complete`), in the form of `payoffConstraints_sound` and
`payoffConstraints_complete`.
-/

@[expose] public section

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR

/-! ### Relabelling the building blocks -/

section Relabel

variable {n m : ℕ} (f : Fin n → Fin m)

theorem relabel_var (x : Fin n) : (var x).relabel f = var (f x) := rfl

theorem relabel_constant (c : ℚ) : (constant c : SparsePoly n).relabel f = constant c := rfl

theorem relabel_monomial (c : ℚ) (xs : List (Fin n)) :
    (monomial c xs).relabel f = monomial c (xs.map f) := rfl

theorem relabel_sum (ps : List (SparsePoly n)) :
    (sum ps).relabel f = sum (ps.map (SparsePoly.relabel f)) := by
  simp only [sum, SparsePoly.relabel, List.map_flatMap, List.flatMap_map]

theorem relabel_poly_mk (ts : List (ℚ × List (Fin n))) :
    (⟨ts⟩ : SparsePoly n).relabel f = ⟨ts.map fun t => (t.1, t.2.map f)⟩ := rfl

theorem relabel_eq (p q : SparsePoly n) : (eq p q).relabel f = eq (p.relabel f) (q.relabel f) :=
  rfl

theorem relabel_lt (p q : SparsePoly n) : (lt p q).relabel f = lt (p.relabel f) (q.relabel f) :=
  rfl

theorem relabel_le (p q : SparsePoly n) : (le p q).relabel f = le (p.relabel f) (q.relabel f) :=
  rfl

theorem relabel_isOne (i : Fin n) : (isOne i).relabel f = isOne (f i) := rfl

theorem relabel_isZero (i : Fin n) : (isZero i).relabel f = isZero (f i) := rfl

theorem relabel_conj (p q : QFMatrix n) : (QFMatrix.conj p q).relabel f =
    .conj (p.relabel f) (q.relabel f) := rfl

theorem relabel_disj (p q : QFMatrix n) : (QFMatrix.disj p q).relabel f =
    .disj (p.relabel f) (q.relabel f) := rfl

theorem relabel_imp (p q : QFMatrix n) : (QFMatrix.imp p q).relabel f =
    .imp (p.relabel f) (q.relabel f) := rfl

theorem relabel_truth : (QFMatrix.truth : QFMatrix n).relabel f = .truth := rfl

theorem relabel_falsity : (QFMatrix.falsity : QFMatrix n).relabel f = .falsity := rfl

theorem relabel_allOf (ps : List (QFMatrix n)) :
    (allOf ps).relabel f = allOf (ps.map (QFMatrix.relabel f)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [allOf, List.foldr_cons, List.map_cons] at ih ⊢; rw [← ih]; rfl

theorem relabel_anyOf (ps : List (QFMatrix n)) :
    (anyOf ps).relabel f = anyOf (ps.map (QFMatrix.relabel f)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [anyOf, List.foldr_cons, List.map_cons] at ih ⊢; rw [← ih]; rfl

theorem relabel_casesOn (g p q : QFMatrix n) :
    (casesOn g p q).relabel f = casesOn (g.relabel f) (p.relabel f) (q.relabel f) := rfl

theorem relabel_boolFlag (g : QFMatrix n) (i : Fin n) :
    (boolFlag g i).relabel f = boolFlag (g.relabel f) (f i) := rfl

/-- A tail witness with every coordinate mapped by `f`. -/
def _root_.FMS.FOR.ExFOR.TailWitness.map {N R : ℕ} (tw : TailWitness N R n) : TailWitness N R m where
  lab x y ρ := f (tw.lab x y ρ)
  reach s x y := f (tw.reach s x y)
  bottom x := f (tw.bottom x)
  out y ρ := f (tw.out y ρ)
  occ x ρ := f (tw.occ x ρ)
  value x := f (tw.value x)

theorem tailWitnessAt_comp {N R : ℕ} (w : Fin (tailWitnessWidth N R) → Fin n) :
    tailWitnessAt (f ∘ w) = (tailWitnessAt w).map f := rfl

theorem relabel_present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R) :
    (tw.present x y ρ).relabel f = (tw.map f).present x y ρ := rfl

theorem relabel_closureConstraints {N R : ℕ} (tw : TailWitness N R n) :
    (closureConstraints tw).relabel f = closureConstraints (tw.map f) := by
  simp only [closureConstraints, relabel_conj, relabel_allOf, List.map_ofFn, Function.comp_def,
    relabel_boolFlag, relabel_anyOf, relabel_isOne, relabel_present, apply_ite (QFMatrix.relabel f)]
  rfl

theorem relabel_componentConstraints {N R : ℕ} (tw : TailWitness N R n) :
    (componentConstraints tw).relabel f = componentConstraints (tw.map f) := by
  simp only [componentConstraints, relabel_allOf, List.map_cons, List.map_nil, List.map_ofFn,
    Function.comp_def, relabel_boolFlag, relabel_anyOf, relabel_isOne, relabel_present,
    relabel_imp, relabel_conj]
  rfl

theorem relabel_extremumValue {N R : ℕ} (tw : TailWitness N R n) (x : Fin N)
    (const : Fin R → Fin n) (bound : ∀ {n : ℕ}, Fin n → Fin n → QFMatrix n)
    (hbound : ∀ a b : Fin n, (bound a b).relabel f = bound (f a) (f b)) :
    (extremumValue tw x const bound).relabel f =
      extremumValue (tw.map f) x (f ∘ const) bound := by
  simp only [extremumValue, relabel_disj, relabel_conj, relabel_allOf, relabel_anyOf,
    List.map_ofFn, Function.comp_def, relabel_isZero, relabel_isOne, relabel_imp, relabel_eq,
    relabel_var, hbound]
  rfl

end Relabel

section GameRelabel

variable {k states actions signals rewards entries : ℕ}
  (G : GameInput k states actions signals rewards entries) {n m : ℕ} (f : Fin n → Fin m)

theorem relabel_labelConstraints {extra : ℕ} (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n) :
    (G.labelConstraints numbers b hb player x c tw).relabel f =
      G.labelConstraints numbers b hb player (fun i j => f (x i j)) (f ∘ c) (tw.map f) := by
  simp only [GameInput.labelConstraints, relabel_allOf, List.map_ofFn, Function.comp_def,
    relabel_eq, relabel_var, relabel_poly_mk, List.map_map, List.map_cons, List.map_flatten,
    List.map_nil, TailWitness.map]

theorem relabel_componentValue {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (tw : TailWitness N rewards n)
    (x : Fin N) :
    (G.componentValue kind numbers c tw x).relabel f =
      G.componentValue kind numbers (f ∘ c) (tw.map f) x := by
  cases kind
  · simp only [GameInput.componentValue, relabel_casesOn, relabel_anyOf, relabel_allOf,
      List.map_map, Function.comp_def, relabel_conj, relabel_isOne, relabel_isZero]
    rfl
  · exact relabel_extremumValue f tw x _ (fun val r => le (var val) (var r)) (fun _ _ => rfl)
  · exact relabel_extremumValue f tw x _ (fun val r => le (var r) (var val)) (fun _ _ => rfl)

theorem relabel_valueConstraints {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (hN : 0 < N)
    (tw : TailWitness N rewards n) (y : Fin n) :
    (G.valueConstraints kind numbers c hN tw y).relabel f =
      G.valueConstraints kind numbers (f ∘ c) hN (tw.map f) (f y) := by
  simp only [GameInput.valueConstraints, relabel_conj, relabel_eq, relabel_var, relabel_allOf,
    List.map_ofFn, Function.comp_def, relabel_casesOn, relabel_isOne, relabel_componentValue,
    relabel_sum, relabel_monomial, List.map_cons, List.map_nil]
  rfl

/-- **Naturality of the tail payoff block** in its variable maps. -/
theorem relabel_tailPayoffConstraints {extra : ℕ} (kind : TailKind)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    (G.tailPayoffConstraints kind numbers b hb player x y w c).relabel f =
      G.tailPayoffConstraints kind numbers b hb player (fun i j => f (x i j)) (f y) (f ∘ w)
        (f ∘ c) := by
  simp only [GameInput.tailPayoffConstraints, relabel_allOf, List.map_cons, List.map_nil,
    relabel_labelConstraints, relabel_closureConstraints, relabel_componentConstraints,
    relabel_valueConstraints, tailWitnessAt_comp]

end GameRelabel



end FMS.Sec8

end
