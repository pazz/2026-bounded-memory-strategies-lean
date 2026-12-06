module

public import FMS.Defs.Applications.ParitySentence
public import FMS.Defs.Applications.WeightedEL

/-!
# Exact sentences for weighted Emerson–Lei conditions

Paper, Section 8.1 (revised version):

> By this observation, the only other ingredient is to characterise reachability in the support
> graph of the induced chain. We keep transitions with different rewards distinct and write
> `p_e` for the probability of transition `e`, so the tests `p_e > 0` determine the support
> graph. With auxiliary Boolean variables, we express reachability by `⌈log₂ N⌉` rounds of
> squaring the reflexive closure of its adjacency relation […]. A state `v` lies in a BSCC if
> every state reachable from `v` can reach `v`. In that case, the atom for `x` holds if a
> positive-probability transition with reward `x` for player `j` starts at a state reachable
> from `v`.
> Now give every transition inside a BSCC `B` the reward `c_j(B)`, and every other transition
> reward `0`. The expected mean payoff of this auxiliary chain is `𝔼^σ[f_j]` […]. For
> Theorem 3.2, the formulas of §6 now have rewards defined by Boolean combinations of polynomial
> constraints instead of constants, and remain of polynomial size.

`GameInput.welPayoffConstraints cond` is the tail payoff formula of
`Defs/Applications/ParitySentence.lean` with the component value replaced by a weighted
Emerson–Lei condition `cond player` (one condition per player, `cond : Fin k → WELCondition`).
Everything up to the `occ` flags is reused verbatim: `labelConstraints` (`lab`, the tests
`p_e > 0`), `closureConstraints` (`reach`, squaring), `componentConstraints` (`bottom`, `out`,
`occ`). For a bottom state `x`, `occ x ρ = 1` iff reward literal `ρ` of the payoff player lies on a
supported internal transition of the BSCC of `x`, i.e. iff `ρ`'s value is in `R_j(B)`.

## The witness (`WELWitness`, `welWitnessAt`)

The tail witness (`TailWitness`, width `tailWitnessWidth N R`) followed by `N · ℓ` Booleans
`sat x i`, where `ℓ = welTermCount cond` is the largest number of terms of a player's condition.
Terms past the end of a condition are padded with `(0, ff)` (`WELCondition.termAt`).

* `sat x i` is pinned on **every** state `x` by `boolFlag (⟦φ_i⟧ at x) (sat x i)` (`welSatConstraints`),
  so the witness stays unique for each valid profile, as for the tail witness;
* the formula `φ_i` is translated by `labelMatrix` with the atom for the value `q` read as
  `welAtom tw x q = ⋁_{ρ : value of literal ρ = q} occ x ρ = 1`. Literals with equal values (not
  excluded unless `G.Valid`) are therefore treated as one reward, as on the semantic side, where
  `Inf_j` is a set of values (`Game.infLabels`). An atom whose value is no reward literal is `false`;
* on a bottom state, `value x = ∑_{i<ℓ} w_i · sat x i` (`welComponentValue`, degree 1, the weights
  are rational coefficients of the polynomial; they are not constants of `𝒞_G`);
* elsewhere the first-step equations, and `y = value 0`, exactly as in `valueConstraints`
  (`valueConstraintsWith` is `valueConstraints` with the component value as a parameter;
  `valueConstraints_eq_with` is `rfl`).

## Sentences

`welBlock cond b : PayoffBlock`, `welValueFormula`, `welNashSentence`, `welThresholdSentence`
(player 1's payoff, so only `cond 0` matters; the threshold sentence still takes a family for
uniformity). The strategy variables, `𝒞_G` and the prenex layout are those of §6
(`nashSentenceWith_*` lemmas in `PayoffSentence.lean`).

## Shape (proved here)

* `welWitnessWidth_le`: width `≤ 6 (N+1)³ (R+1) + N ℓ`;
* `welPayoffConstraints_degree_le`: degree `≤ max 2 (2k+1)`, as for the tail formula;
* `size_labelMatrix_le`: the translation of `φ` has size `≤ φ.size · (M + 1)` when every atom
  matrix has size `≤ M`. An atom matrix `welAtom` is a disjunction of at most `rewards` tests
  `occ = 1`, whatever the bit length of the atom value;
The correctness of the weighted block is
`wel_payoff_formula_stmt` (`FMS/Statements/Sec8/WeightedEL.lean`).
-/

@[expose] public section

namespace FMS.FOR.ExFOR

variable {n : ℕ}

/-! ### Formulas as matrices -/

/-- Translate a label formula, with a matrix for each atom. -/
def labelMatrix {α : Type} (atomM : α → QFMatrix n) : LabelFormula α → QFMatrix n
  | .tt => .truth
  | .ff => .falsity
  | .atom a => atomM a
  | .neg φ => .neg (labelMatrix atomM φ)
  | .conj φ ψ => .conj (labelMatrix atomM φ) (labelMatrix atomM ψ)
  | .disj φ ψ => .disj (labelMatrix atomM φ) (labelMatrix atomM ψ)

theorem realize_labelMatrix {α : Type} (v : Fin n → ℝ) (atomM : α → QFMatrix n) (val : α → Bool)
    (h : ∀ a, (atomM a).realize v ↔ val a = true) (φ : LabelFormula α) :
    (labelMatrix atomM φ).realize v ↔ φ.eval val = true := by
  induction φ with
  | tt => simp [labelMatrix, LabelFormula.eval, QFMatrix.realize]
  | ff => simp [labelMatrix, LabelFormula.eval, QFMatrix.realize]
  | atom a => exact h a
  | neg φ ih => simp [labelMatrix, LabelFormula.eval, QFMatrix.realize, ih]
  | conj φ ψ ih₁ ih₂ => simp [labelMatrix, LabelFormula.eval, QFMatrix.realize, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => simp [labelMatrix, LabelFormula.eval, QFMatrix.realize, ih₁, ih₂]

theorem degree_labelMatrix_le {α : Type} {d : ℕ} (atomM : α → QFMatrix n)
    (h : ∀ a, (atomM a).degree ≤ d) (φ : LabelFormula α) : (labelMatrix atomM φ).degree ≤ d := by
  induction φ with
  | tt | ff => exact Nat.zero_le _
  | atom a => exact h a
  | neg φ ih => exact ih
  | conj φ ψ ih₁ ih₂ | disj φ ψ ih₁ ih₂ => exact max_le ih₁ ih₂

/-! ### Witness layout -/

/-- `ℓ`: the largest number of terms of a player's condition. -/
def welTermCount {k : ℕ} (cond : Fin k → WELCondition) : ℕ :=
  Finset.univ.sup fun j => (cond j).length

theorem length_le_welTermCount {k : ℕ} (cond : Fin k → WELCondition) (j : Fin k) :
    (cond j).length ≤ welTermCount cond :=
  Finset.le_sup (f := fun j => (cond j).length) (Finset.mem_univ j)

/-- Witness width: the tail witness and `N · ℓ` formula flags. -/
def welWitnessWidth (N R ℓ : ℕ) : ℕ := tailWitnessWidth N R + N * ℓ

/-- The named coordinates of a weighted Emerson–Lei witness. -/
structure WELWitness (N R ℓ n : ℕ) where
  /-- Labelled masses, reachability, bottom, `out`, `occ` and values, as for the tail formula. -/
  tail : TailWitness N R n
  /-- `sat x i = 1` iff the `i`-th formula holds for the labels occurring from `x` (Boolean). -/
  sat : Fin N → Fin ℓ → Fin n

/-- Split a witness block: the tail witness first, then the flags `sat`. -/
def welWitnessAt {N R ℓ : ℕ} (w : Fin (welWitnessWidth N R ℓ) → Fin n) : WELWitness N R ℓ n where
  tail := tailWitnessAt fun i => w (Fin.castAdd _ i)
  sat x i := w (Fin.natAdd _ (finProdFinEquiv (x, i)))

theorem welWitnessWidth_le (N R ℓ : ℕ) :
    welWitnessWidth N R ℓ ≤ 6 * (N + 1) ^ 3 * (R + 1) + N * ℓ :=
  Nat.add_le_add_right (tailWitnessWidth_le N R) _

/-! ### Constraints -/

/-- `valueConstraints` with the component value `cv x` at bottom states as a parameter. -/
def valueConstraintsWith {N R : ℕ} (cv : Fin N → QFMatrix n) (hN : 0 < N)
    (tw : TailWitness N R n) (y : Fin n) : QFMatrix n :=
  .conj (eq (var y) (var (tw.value ⟨0, hN⟩)))
    (allOf (List.ofFn fun x : Fin N =>
      ExFOR.casesOn (isOne (tw.bottom x)) (cv x)
        (eq (var (tw.value x)) (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
          monomial 1 [tw.lab x z ρ, tw.value z]))))))

/-- Component value at a bottom state: `value x = ∑_{i<ℓ} wᵢ · sat x i`. -/
def welComponentValue (C : WELCondition) {N R ℓ : ℕ} (ww : WELWitness N R ℓ n) (x : Fin N) :
    QFMatrix n :=
  eq (var (ww.tail.value x)) (sum (List.ofFn fun i : Fin ℓ => monomial (C.termAt i).1 [ww.sat x i]))

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- The atom `q ∈ Inf_j` at state `x`: some reward literal with value `q` occurs from `x`. -/
def welAtom {N : ℕ} (tw : TailWitness N rewards n) (x : Fin N) (q : ℚ) : QFMatrix n :=
  anyOf (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ => (G.reward ρ).value = q).map
    fun ρ => isOne (tw.occ x ρ))

/-- The formula flags, on every state. -/
def welSatConstraints (C : WELCondition) {N ℓ : ℕ} (ww : WELWitness N rewards ℓ n) : QFMatrix n :=
  allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun i : Fin ℓ =>
    boolFlag (labelMatrix (G.welAtom ww.tail x) (C.termAt i).2) (ww.sat x i)))

/-- The payoff formula for the weighted Emerson–Lei conditions `cond`, in the interface of
`payoffConstraints`. -/
def welPayoffConstraints {extra : ℕ} (cond : Fin k → WELCondition)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (welWitnessWidth (stateCount (states := states) (signals := signals) b) rewards
      (welTermCount cond)) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) : QFMatrix n :=
  let ww := welWitnessAt w
  allOf [G.labelConstraints numbers b hb player x c ww.tail, closureConstraints ww.tail,
    componentConstraints ww.tail, G.welSatConstraints (cond player) ww,
    valueConstraintsWith (welComponentValue (cond player) ww) (G.stateCount_pos b hb) ww.tail y]

/-- The weighted Emerson–Lei payoff formula as an exchangeable payoff block. -/
def welBlock (cond : Fin k → WELCondition) (b : Fin k → ℕ) : G.PayoffBlock b where
  width := welWitnessWidth (stateCount (states := states) (signals := signals) b) rewards
    (welTermCount cond)
  constraints numbers hb player x y w c := G.welPayoffConstraints cond numbers b hb player x y w c

/-- `Valᵢ` for weighted Emerson–Lei conditions: `∃ c w, 𝒞_G(c) ∧ Ψᵢ(x, y, w; c)`. -/
def welValueFormula {extra : ℕ} (cond : Fin k → WELCondition) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k) :
    Formula (profileWidth signals actions b + 1) :=
  G.valueFormulaWith numbers b (G.welBlock cond b) hb player

/-- The §6 Nash sentence with the weighted Emerson–Lei payoff formula. -/
def welNashSentence (cond : Fin k → WELCondition) (b : Fin k → ℕ) (θ ε : InputNumber) :
    Sentence :=
  G.nashSentenceWith b (G.welBlock cond b) θ ε

/-- The §6 threshold sentence with the weighted Emerson–Lei payoff formula (first player's
payoff). `cond 0` determines the payoff constraints; `cond 1` can still change the witness
width and padding, because the block is sized for the larger term count. -/
def welThresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (cond : Fin 2 → WELCondition) (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  G.thresholdSentenceWith b (G.welBlock cond b) θ ε

end GameInput

/-! ### Degree and size -/

namespace WELDegree

variable {d : ℕ}

private theorem allOf_le {ps : List (QFMatrix n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (allOf ps).degree ≤ d := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih => exact max_le (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem anyOf_le {ps : List (QFMatrix n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (anyOf ps).degree ≤ d := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih => exact max_le (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem allOf_ofFn_le {m : ℕ} {f : Fin m → QFMatrix n} (h : ∀ i, (f i).degree ≤ d) :
    (allOf (List.ofFn f)).degree ≤ d :=
  allOf_le fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i

private theorem poly_le_iff (p : SparsePoly n) :
    p.degree ≤ d ↔ ∀ t ∈ p.terms, t.2.length ≤ d := by
  obtain ⟨l⟩ := p
  simp only [SparsePoly.degree]
  induction l with
  | nil => simp
  | cons t l ih => simp [List.foldr_cons, max_le_iff, ih]

private theorem monomial_le {c : ℚ} {xs : List (Fin n)} (h : xs.length ≤ d) :
    (monomial c xs).degree ≤ d := by
  simp [poly_le_iff, monomial, h]

private theorem sum_le {ps : List (SparsePoly n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (sum ps).degree ≤ d := by
  simp only [poly_le_iff, sum, List.mem_flatMap] at h ⊢
  rintro t ⟨p, hp, ht⟩
  exact h p hp t ht

private theorem atom_le {op : Comparison} {p q : SparsePoly n} (hp : p.degree ≤ d)
    (hq : q.degree ≤ d) : (QFMatrix.atom op p q).degree ≤ d := max_le hp hq

private theorem isOne_le {f : Fin n} (h1 : 1 ≤ d) : (isOne f).degree ≤ d :=
  atom_le (monomial_le (by simpa using h1)) (monomial_le (by simp))

private theorem flag_le {g : QFMatrix n} {f : Fin n} (hg : g.degree ≤ d) (h1 : 1 ≤ d) :
    (boolFlag g f).degree ≤ d := by
  have hv : (var f).degree ≤ d := monomial_le (by simpa using h1)
  have hc (q : ℚ) : (constant q : SparsePoly n).degree ≤ d := monomial_le (by simp)
  exact max_le (max_le hg (atom_le hv (hc 1))) (max_le hg (atom_le hv (hc 0)))

/-- Public form of `allOf_le`, for the top-level degree lemma. -/
theorem allOf_le' {ps : List (QFMatrix n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (allOf ps).degree ≤ d :=
  allOf_le h

theorem welComponentValue_degree_le (C : WELCondition) {N R ℓ : ℕ} (ww : WELWitness N R ℓ n)
    (x : Fin N) : (welComponentValue C ww x).degree ≤ 1 :=
  atom_le (monomial_le (by simp)) (sum_le fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact monomial_le (by simp))

theorem valueConstraintsWith_degree_le {N R : ℕ} (cv : Fin N → QFMatrix n) (hN : 0 < N)
    (tw : TailWitness N R n) (y : Fin n) (hcv : ∀ x, (cv x).degree ≤ 2) :
    (valueConstraintsWith cv hN tw y).degree ≤ 2 := by
  have hv (i : Fin n) : (var i).degree ≤ 2 := monomial_le (by simp)
  refine max_le (atom_le (hv _) (hv _)) (allOf_ofFn_le fun x => ?_)
  refine max_le (max_le (isOne_le (by omega)) (hcv x))
    (max_le (isOne_le (by omega)) (atom_le (hv _) ?_))
  exact sum_le fun p hp => by
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hp
    exact sum_le fun q hq => by
      obtain ⟨ρ, rfl⟩ := List.mem_ofFn.mp hq
      exact monomial_le (by simp)

theorem welAtom_degree_le {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) {N : ℕ}
    (tw : TailWitness N rewards n) (x : Fin N) (q : ℚ) : (G.welAtom tw x q).degree ≤ 1 :=
  anyOf_le fun p hp => by
    simp only [List.mem_map] at hp
    obtain ⟨ρ, _, rfl⟩ := hp
    exact isOne_le le_rfl

theorem welSatConstraints_degree_le {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (C : WELCondition) {N ℓ : ℕ}
    (ww : WELWitness N rewards ℓ n) : (G.welSatConstraints C ww).degree ≤ 1 :=
  allOf_ofFn_le fun x => allOf_ofFn_le fun _ =>
    flag_le (degree_labelMatrix_le _ (welAtom_degree_le G ww.tail x) _) le_rfl

end WELDegree

open WELDegree in
/-- The weighted Emerson–Lei payoff formula has degree at most `max 2 (2k+1)`, as the tail
formula. -/
theorem GameInput.welPayoffConstraints_degree_le
    {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (cond : Fin k → WELCondition)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (welWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards (welTermCount cond)) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    (G.welPayoffConstraints cond numbers b hb player x y w c).degree ≤ max 2 (2 * k + 1) := by
  unfold GameInput.welPayoffConstraints
  refine WELDegree.allOf_le' ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact (G.labelConstraints_degree_le numbers b hb player x c _).trans (le_max_right _ _)
  · exact (TailDegree.closureConstraints_degree_le _).trans (by omega)
  · exact (TailDegree.componentConstraints_degree_le _).trans (by omega)
  · exact (welSatConstraints_degree_le G _ _).trans (by omega)
  · exact (valueConstraintsWith_degree_le _ _ _ y fun x =>
      (welComponentValue_degree_le _ _ x).trans (by omega)).trans (le_max_left _ _)

end FMS.FOR.ExFOR

end
