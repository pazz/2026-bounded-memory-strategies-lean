module

public import FMS.Sec7.SmallProbs

/-!
# Lemma 7.6, the existential response formula

The formula in the proof of Lemma 7.6. Its variables are the constants of `𝒞_G`
and two *slots*, each holding a profile valuation, a payoff and a payoff witness. Slot `0`
is the response profile `σ[i ↦ τ]`, slot `1` the profile `ρ` whose payoff enters the
threshold. A player's strategy in a slot is either free or *fixed*: its coordinates are then
determined by equations `x_j · S = a_j` from the coefficients `a_j` of its ANR rows, given as
extra binary numbers (`.scaled` literals) and fixed by `𝒞_G` with repeated squaring
(`BRData.numbers`). The last conjunct compares `y₀` with `κ y₁ + θ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec7.BestResponse

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries : ℕ}

/-! ### Layout -/

section Layout

/-- Width of a profile valuation. -/
abbrev Xw (_G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) : ℕ :=
  profileWidth signals actions b
/-- Width of a payoff witness. -/
abbrev Ww (_G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) : ℕ :=
  witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
/-- Width of a slot: profile, payoff, witness. -/
abbrev Sw (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) : ℕ :=
  Xw G b + (1 + Ww G b)

/-- The parameters of the formula. -/
structure BRData (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) where
  /-- The binary part of the threshold. -/
  θ : InputNumber
  /-- The ANR coefficients of the fixed strategies, per slot and profile coordinate. -/
  coef : Fin 2 → Fin (Xw G b) → InputNumber
  /-- Which players are fixed in each slot. -/
  fixed : Fin 2 → Fin k → Bool
  /-- Whose payoff each slot computes. -/
  pl : Fin 2 → Fin k
  /-- The weight of slot `1`'s payoff in the threshold. -/
  κ : ℚ
  /-- Compare `y₀ > κ y₁ + θ` (`true`) or `y₀ < κ y₁ + θ` (`false`). -/
  up : Bool

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (D : BRData G b)

/-- The extra numbers: `θ`, then the coefficients of both slots. -/
def BRData.numbers : Fin (2 * Xw G b + 1) → InputNumber :=
  Fin.cons D.θ fun q => D.coef (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

theorem BRData.numbers_zero : D.numbers 0 = D.θ := rfl

theorem BRData.numbers_succ (s : Fin 2) (p : Fin (Xw G b)) :
    D.numbers (Fin.succ (finProdFinEquiv (s, p))) = D.coef s p := by
  simp only [BRData.numbers, Fin.cons_succ, Equiv.symm_apply_apply]

/-- Width of the constant block. -/
abbrev Cw : ℕ := G.constantWidth D.numbers
/-- Number of variables. -/
abbrev nW : ℕ := Cw D + 2 * Sw G b

def cI (j : Fin (Cw D)) : Fin (nW D) := Fin.castAdd _ j
def slotI (s : Fin 2) (q : Fin (Sw G b)) : Fin (nW D) := Fin.natAdd _ (finProdFinEquiv (s, q))
def pI (s : Fin 2) (p : Fin (Xw G b)) : Fin (nW D) := slotI D s (Fin.castAdd _ p)
def xI (s : Fin 2) (l : Fin k) (r : Fin (stratWidth signals (b l) actions)) : Fin (nW D) :=
  pI D s (profileIndex b ⟨l, r⟩)
def yI (s : Fin 2) : Fin (nW D) := slotI D s (Fin.natAdd (Xw G b) (Fin.castAdd (Ww G b) 0))
def wI (s : Fin 2) (j : Fin (Ww G b)) : Fin (nW D) :=
  slotI D s (Fin.natAdd (Xw G b) (Fin.natAdd 1 j))
def θI : Fin (nW D) := cI D (G.extraIndex D.numbers 0)
def kI (s : Fin 2) (p : Fin (Xw G b)) : Fin (nW D) :=
  cI D (G.extraIndex D.numbers (Fin.succ (finProdFinEquiv (s, p))))

/-- `x_{r j} · ∑_{j'} a_{r j'} = a_{r j}` on one row `r`. -/
def fixRow (s : Fin 2) (l : Fin k) {d : ℕ} (r : Fin d → Fin (stratWidth signals (b l) actions)) :
    QFMatrix (nW D) :=
  allOf (List.ofFn fun j => eq (sum (List.ofFn fun j' =>
      monomial 1 [xI D s l (r j), kI D s (profileIndex b ⟨l, r j'⟩)]))
    (var (kI D s (profileIndex b ⟨l, r j⟩))))

/-- The fixing equations on all rows of player `l` in slot `s`. -/
def fixStrat (s : Fin 2) (l : Fin k) : QFMatrix (nW D) :=
  allOf (List.ofFn fun sg : Fin signals => allOf (List.ofFn fun m : Fin (b l) =>
    .conj (fixRow D s l (actionIndex sg m))
      (allOf (List.ofFn fun a : Fin actions => fixRow D s l (updateIndex sg m a)))))

/-- One slot: a profile, its fixed players, and the payoff constraints. -/
def slotMatrix (hb : ∀ i, 0 < b i) (s : Fin 2) : QFMatrix (nW D) :=
  allOf [(stratProfile signals actions b).relabel (pI D s),
    allOf (List.ofFn fun l => if D.fixed s l then fixStrat D s l else .truth),
    G.payoffConstraints D.numbers b hb (D.pl s) (xI D s) (yI D s) (wI D s) (cI D)]

/-- The threshold comparison. -/
def compareM : QFMatrix (nW D) :=
  let rhs := sum [monomial D.κ [yI D 1], var (θI D)]
  if D.up then lt rhs (var (yI D 0)) else lt (var (yI D 0)) rhs

/-- The matrix of the response formula. -/
def matrix (hb : ∀ i, 0 < b i) : QFMatrix (nW D) :=
  allOf [(G.constantMatrix D.numbers).relabel (cI D), slotMatrix D hb 0, slotMatrix D hb 1,
    compareM D]

/-- The existential response sentence. -/
def sentence (hb : ∀ i, 0 < b i) : Sentence :=
  .block .ex (nW D) (.matrix ((matrix D hb).relabel (Fin.cast (Nat.zero_add _).symm)))

end Layout

/-! ### Realisation -/

section Realize

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (D : BRData G b)

theorem relabel_cast_realize {n : ℕ} (M : QFMatrix n) (x : Fin n → ℝ) :
    (M.relabel (Fin.cast (Nat.zero_add n).symm)).realize (Fin.append Fin.elim0 x) ↔
      M.realize x := by
  rw [QFMatrix.realize_relabel]
  have : (Fin.append Fin.elim0 x ∘ Fin.cast (Nat.zero_add n).symm : Fin n → ℝ) = x := by
    funext q
    simp only [Function.comp_apply]
    rw [show (Fin.cast (Nat.zero_add n).symm q : Fin (0 + n)) = Fin.natAdd 0 q from
      Fin.ext (by simp), Fin.append_right]
  rw [this]

theorem realize_sentence (hb : ∀ i, 0 < b i) :
    Sentence.realize (sentence D hb) ↔ ∃ v, (matrix D hb).realize v := by
  simp only [Sentence.realize, sentence, Formula.realize]
  exact exists_congr fun v => relabel_cast_realize _ v

theorem realize_matrix (hb : ∀ i, 0 < b i) (v : Fin (nW D) → ℝ) :
    (matrix D hb).realize v ↔
      (G.constantMatrix D.numbers).realize (v ∘ cI D) ∧ (slotMatrix D hb 0).realize v ∧
        (slotMatrix D hb 1).realize v ∧ (compareM D).realize v := by
  simp only [matrix, realize_allOf', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, QFMatrix.realize_relabel]

theorem realize_slotMatrix (hb : ∀ i, 0 < b i) (s : Fin 2) (v : Fin (nW D) → ℝ) :
    (slotMatrix D hb s).realize v ↔
      (stratProfile signals actions b).realize (v ∘ pI D s) ∧
        (∀ l, D.fixed s l = true → (fixStrat D s l).realize v) ∧
        (G.payoffConstraints D.numbers b hb (D.pl s) (xI D s) (yI D s) (wI D s) (cI D)).realize v := by
  simp only [slotMatrix, realize_allOf', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, QFMatrix.realize_relabel, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun l => ?_) Iff.rfl)
  by_cases h : D.fixed s l = true <;> simp [h]

theorem realize_compareM (v : Fin (nW D) → ℝ) :
    (compareM D).realize v ↔
      if D.up then (D.κ : ℝ) * v (yI D 1) + v (θI D) < v (yI D 0)
      else v (yI D 0) < (D.κ : ℝ) * v (yI D 1) + v (θI D) := by
  unfold compareM
  cases D.up <;> simp

/-- The real coefficients of player `l` in slot `s`. -/
noncomputable def cv (s : Fin 2) (l : Fin k) (r : Fin (stratWidth signals (b l) actions)) : ℝ :=
  ((D.coef s (profileIndex b ⟨l, r⟩)).value : ℝ)

/-- The fixing equations on one row. -/
def RowEq {n d : ℕ} (c y : Fin n → ℝ) (r : Fin d → Fin n) : Prop :=
  ∀ j, y (r j) * ∑ j', c (r j') = c (r j)

/-- The fixing equations on all rows of a strategy valuation. -/
def FixRows {s b a : ℕ} (c y : Fin (stratWidth s b a) → ℝ) : Prop :=
  (∀ sg m, RowEq c y (actionIndex (b := b) (a := a) sg m)) ∧
    ∀ sg m act, RowEq c y (updateIndex (s := s) (a := a) sg m act)

theorem realize_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) (v : Fin (nW D) → ℝ) :
    (fixRow D s l r).realize v ↔
      RowEq (fun p => v (kI D s (profileIndex b ⟨l, p⟩))) (v ∘ xI D s l) r := by
  simp only [fixRow, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_eq, elim_realize_sum, List.map_ofFn, Function.comp_def,
    elim_realize_monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Rat.cast_one, one_mul, List.sum_ofFn, realize_var', RowEq]
  refine forall_congr' fun j => ?_
  rw [Finset.mul_sum]

theorem realize_fixStrat (s : Fin 2) (l : Fin k) (v : Fin (nW D) → ℝ) :
    (fixStrat D s l).realize v ↔
      FixRows (fun p => v (kI D s (profileIndex b ⟨l, p⟩))) (v ∘ xI D s l) := by
  simp only [fixStrat, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_conj, realize_fixRow, FixRows]
  exact ⟨fun h => ⟨fun sg m => (h sg m).1, fun sg m a => (h sg m).2 a⟩,
    fun h sg m => ⟨h.1 sg m, fun a => h.2 sg m a⟩⟩

end Realize

/-! ### Fixed strategies -/

theorem rowEq_unique {n d : ℕ} {c x y : Fin n → ℝ} {r : Fin d → Fin n}
    (hpos : 0 < ∑ j, c (r j)) (hx : RowEq c x r) (hy : RowEq c y r) (j : Fin d) :
    y (r j) = x (r j) := by
  have h := (hy j).trans (hx j).symm
  exact mul_right_cancel₀ hpos.ne' h

/-- The coefficients `c` represent the strategy valuation `x`: every row has a positive
coefficient sum and `x` satisfies the fixing equations. -/
def CoefRep {s b a : ℕ} (c x : Fin (stratWidth s b a) → ℝ) : Prop :=
  (∀ sg m, 0 < ∑ j, c (actionIndex (b := b) (a := a) sg m j)) ∧
    (∀ sg m act, 0 < ∑ j, c (updateIndex (s := s) (a := a) sg m act j)) ∧ FixRows c x

theorem stratIndex_cases {s b a : ℕ} (p : Fin (stratWidth s b a)) :
    (∃ sg m j, p = actionIndex (b := b) (a := a) sg m j) ∨
      ∃ sg m act j, p = updateIndex (s := s) (a := a) sg m act j := by
  obtain ⟨⟨⟨⟨sg, m⟩, act⟩, kind⟩, rfl⟩ := (stratIndex s b a).surjective p
  rcases kind with z | next
  · obtain rfl : z = 0 := Subsingleton.elim _ _
    exact Or.inl ⟨sg, m, act, rfl⟩
  · exact Or.inr ⟨sg, m, act, next, rfl⟩

theorem eq_of_fixRows {s b a : ℕ} {c x y : Fin (stratWidth s b a) → ℝ} (hc : CoefRep c x)
    (hy : FixRows c y) : y = x := by
  funext p
  rcases stratIndex_cases p with ⟨sg, m, j, rfl⟩ | ⟨sg, m, act, j, rfl⟩
  · exact rowEq_unique (hc.1 sg m) (hc.2.2.1 sg m) (hy.1 sg m) j
  · exact rowEq_unique (hc.2.1 sg m act) (hc.2.2.2 sg m act) (hy.2 sg m act) j

/-! ### Soundness and completeness -/

section Semantics

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (D : BRData G b) {game : Game k (Fin states) (Fin actions) (Fin signals)}

theorem const_values (hv : G.Valid) (c : Fin (Cw D) → ℝ)
    (hc : (G.constantMatrix D.numbers).realize c) :
    c (G.extraIndex D.numbers 0) = D.θ.value ∧
      (∀ s p, c (G.extraIndex D.numbers (Fin.succ (finProdFinEquiv (s, p)))) =
        (D.coef s p).value) ∧
      (∀ t, c (G.probIndex D.numbers t) = G.probability t) ∧
      (∀ r, c (G.rewardIndex D.numbers r) = (G.reward r).value) := by
  obtain ⟨hp, -, hr, hext⟩ :=
    (exFO_constants k states actions signals rewards entries _ G D.numbers hv).2.1 c hc
  refine ⟨by rw [hext 0, D.numbers_zero], fun s p => by rw [hext, D.numbers_succ], hp, hr⟩

theorem slot_sound (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (v : Fin (nW D) → ℝ) (hc : (G.constantMatrix D.numbers).realize (v ∘ cI D)) (s : Fin 2)
    (hs : (slotMatrix D hb s).realize v) :
    ∃ hx : (stratProfile signals actions b).realize (v ∘ pI D s),
      (∀ l, D.fixed s l = true → FixRows (cv D s l) (v ∘ xI D s l)) ∧
        v (yI D s) = game.payoff (decodeProfileAssignment _ hx) (D.pl s) := by
  obtain ⟨hx, hfix, hpay⟩ := (realize_slotMatrix D hb s v).1 hs
  obtain ⟨-, hk, hp, hr⟩ := const_values D hv _ hc
  refine ⟨hx, fun l hl => ?_, ?_⟩
  · have h := (realize_fixStrat D s l v).1 (hfix l hl)
    have hcv : (fun p => v (kI D s (profileIndex b ⟨l, p⟩))) = cv D s l := by
      funext p; exact hk s _
    rwa [hcv] at h
  · exact payoffConstraints_sound D.numbers hb hx (D.pl s) (xI D s) (yI D s) (wI D s) (cI D)
      hRep v (fun _ _ => rfl) (fun t => hp t) (fun r => hr r) hpay

theorem matrix_sound (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (v : Fin (nW D) → ℝ) (h : (matrix D hb).realize v) :
    (∀ s, ∃ hx : (stratProfile signals actions b).realize (v ∘ pI D s),
      (∀ l, D.fixed s l = true → FixRows (cv D s l) (v ∘ xI D s l)) ∧
        v (yI D s) = game.payoff (decodeProfileAssignment _ hx) (D.pl s)) ∧
      (if D.up then (D.κ : ℝ) * v (yI D 1) + D.θ.value < v (yI D 0)
        else v (yI D 0) < (D.κ : ℝ) * v (yI D 1) + D.θ.value) := by
  obtain ⟨hc, h0, h1, hcmp⟩ := (realize_matrix D hb v).1 h
  have hθ : v (θI D) = D.θ.value := (const_values D hv _ hc).1
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s
    · exact slot_sound D hv hRep hb v hc 0 h0
    · exact slot_sound D hv hRep hb v hc 1 h1
  · rw [realize_compareM, hθ] at hcmp
    exact hcmp

theorem matrix_complete (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (x : Fin 2 → Fin (Xw G b) → ℝ) (hx : ∀ s, (stratProfile signals actions b).realize (x s))
    (hfix : ∀ s l, D.fixed s l = true →
      FixRows (cv D s l) (fun r => x s (profileIndex b ⟨l, r⟩)))
    (hcmp : if D.up then
        (D.κ : ℝ) * game.payoff (decodeProfileAssignment (x 1) (hx 1)) (D.pl 1) + D.θ.value <
          game.payoff (decodeProfileAssignment (x 0) (hx 0)) (D.pl 0)
      else game.payoff (decodeProfileAssignment (x 0) (hx 0)) (D.pl 0) <
          (D.κ : ℝ) * game.payoff (decodeProfileAssignment (x 1) (hx 1)) (D.pl 1) +
            D.θ.value) :
    ∃ v, (matrix D hb).realize v := by
  classical
  set cc := Const.canonical G D.numbers
  have hcc : (G.constantMatrix D.numbers).realize cc := Const.realize_canonical G D.numbers hv
  obtain ⟨hθ, hk, hp, hr⟩ := const_values D hv cc hcc
  let y (s : Fin 2) : ℝ := game.payoff (decodeProfileAssignment (x s) (hx s)) (D.pl s)
  choose wv hwv using fun s => payoffConstraints_complete D.numbers hb (hx s) (D.pl s)
    (xI D s) (yI D s) (wI D s) (cI D) hRep (game := game)
  let sv (s : Fin 2) : Fin (Sw G b) → ℝ := Fin.append (x s) (Fin.append (fun _ : Fin 1 => y s) (wv s))
  let v : Fin (nW D) → ℝ :=
    Fin.append cc (fun q => sv (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
  have vc (j) : v (cI D j) = cc j := by simp [v, cI]
  have vs (s q) : v (slotI D s q) = sv s q := by
    simp only [v, slotI, Fin.append_right, Equiv.symm_apply_apply]
  have vp (s p) : v (pI D s p) = x s p := by simp [pI, vs, sv]
  have vy (s) : v (yI D s) = y s := by simp [yI, vs, sv]
  have vw (s j) : v (wI D s j) = wv s j := by simp [wI, vs, sv]
  have hvc : v ∘ cI D = cc := funext vc
  have hvp (s) : v ∘ pI D s = x s := funext (vp s)
  have hslot (s : Fin 2) : (slotMatrix D hb s).realize v := by
    refine (realize_slotMatrix D hb s v).2 ⟨by rw [hvp]; exact hx s, fun l hl => ?_, ?_⟩
    · rw [realize_fixStrat]
      have h1 : (fun p => v (kI D s (profileIndex b ⟨l, p⟩))) = cv D s l := by
        funext p; simp only [kI, vc]; exact hk s _
      have h2 : v ∘ xI D s l = fun r => x s (profileIndex b ⟨l, r⟩) := by
        funext r; simp only [Function.comp_apply, xI, vp]
      rw [h1, h2]; exact hfix s l hl
    · exact hwv s v (vw s) (fun i j => vp s _) (fun t => by rw [vc]; exact hp t)
        (fun r => by rw [vc]; exact hr r) (vy s)
  refine ⟨v, (realize_matrix D hb v).2 ⟨by rw [hvc]; exact hcc, hslot 0, hslot 1, ?_⟩⟩
  rw [realize_compareM, vy, vy]
  simp only [θI, vc, hθ]
  exact hcmp

end Semantics

/-! ### Degree and size -/

section Size

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (D : BRData G b)

theorem degree_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) : (fixRow D s l r).degree ≤ 2 := by
  unfold fixRow
  refine deg_allOf_ofFn fun j => deg_eq ?_ (pdeg_var (by omega))
  rw [sum, SparsePoly.degree_le_iff]
  simp [List.mem_flatMap, List.mem_ofFn, monomial]

theorem degree_fixStrat (s : Fin 2) (l : Fin k) : (fixStrat D s l).degree ≤ 2 := by
  unfold fixStrat
  exact deg_allOf_ofFn fun sg => deg_allOf_ofFn fun m =>
    deg_conj (degree_fixRow D s l _) (deg_allOf_ofFn fun a => degree_fixRow D s l _)

theorem degree_stratProfile : (stratProfile signals actions b).degree ≤ 1 := by
  unfold stratProfile
  exact deg_allOf_ofFn fun i => deg_relabel (degree_strat _ _ _)

theorem degree_matrix (hb : ∀ i, 0 < b i) : (matrix D hb).degree ≤ max 3 (2 * k + 2) := by
  have hslot (s : Fin 2) : (slotMatrix D hb s).degree ≤ max 3 (2 * k + 2) := by
    unfold slotMatrix
    refine deg_allOf_cons (deg_relabel (degree_stratProfile.trans (by omega)))
      (deg_allOf_cons (deg_allOf_ofFn fun l => ?_)
        (deg_allOf_cons (degree_payoffConstraints _ _ _ _ _ _ _ _ _) deg_allOf_nil))
    split_ifs
    · exact (degree_fixStrat D s l).trans (by omega)
    · exact deg_truth
  unfold matrix
  refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
    (deg_allOf_cons (hslot 0) (deg_allOf_cons (hslot 1) (deg_allOf_cons ?_ deg_allOf_nil)))
  unfold compareM
  have h1 : (sum [monomial D.κ [yI D 1], var (θI D)]).degree ≤ max 3 (2 * k + 2) :=
    pdeg_sum_cons (pdeg_monomial (by simp)) (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)
  split_ifs
  · exact deg_lt h1 (pdeg_var (by omega))
  · exact deg_lt (pdeg_var (by omega)) h1

theorem matrixDegree_sentence (hb : ∀ i, 0 < b i) :
    (sentence D hb).matrixDegree ≤ max 3 (2 * k + 2) := by
  simp only [sentence, Formula.matrixDegree]
  exact deg_relabel (degree_matrix D hb)

theorem qshape_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) :
    qshape (fixRow D s l r) ≤ 1 + d * (10 + 7 * d) := by
  unfold fixRow
  refine (qshape_allOf_ofFn_le _ (9 + 7 * d) fun j => ?_).trans (by nlinarith)
  rw [qshape_eq, pshape_var]
  have h := pshape_sum (List.ofFn fun j' =>
    (monomial 1 [xI D s l (r j), kI D s (profileIndex b ⟨l, r j'⟩)] : SparsePoly (nW D)))
  simp only [List.map_ofFn, Function.comp_def, pshape_monomial, List.length_ofFn,
    List.sum_ofFn, List.length_cons, List.length_nil] at h
  simp only [Rat.num_one, Int.natAbs_one, Nat.size_one, Rat.den_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

theorem qshape_fixStrat (s : Fin 2) (l : Fin k) {M : ℕ} (hM : 1 ≤ M) (hs : signals ≤ M)
    (hbl : b l ≤ M) (ha : actions ≤ M) : qshape (fixStrat D s l) ≤ 43 * M ^ 5 := by
  have hrow {d : ℕ} (hd : d ≤ M) (r : Fin d → Fin (stratWidth signals (b l) actions)) :
      qshape (fixRow D s l r) ≤ 18 * M ^ 2 := by
    refine (qshape_fixRow D s l r).trans ?_
    have : d * (10 + 7 * d) ≤ M * (10 + 7 * M) := Nat.mul_le_mul hd (by omega)
    nlinarith
  unfold fixStrat
  have e2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  have e3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by omega)
  have e4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  have e1 : M ≤ M ^ 2 := by nlinarith
  refine (qshape_allOf_ofFn_le _ (41 * M ^ 4) fun sg => ?_).trans ?_
  · refine (qshape_allOf_ofFn_le _ (39 * M ^ 3) fun m => ?_).trans ?_
    · rw [qshape_conj]
      have h1 := hrow ha (actionIndex sg m)
      have h2 := qshape_allOf_ofFn_le _ (18 * M ^ 2) fun a => hrow hbl (updateIndex sg m a)
      have h3 : actions * (1 + 18 * M ^ 2) ≤ M * (1 + 18 * M ^ 2) := Nat.mul_le_mul_right _ ha
      have h4 : M * (1 + 18 * M ^ 2) = M + 18 * M ^ 3 := by ring
      omega
    · have h3 : b l * (1 + 39 * M ^ 3) ≤ M * (1 + 39 * M ^ 3) := Nat.mul_le_mul_right _ hbl
      have h4 : M * (1 + 39 * M ^ 3) = M + 39 * M ^ 4 := by ring
      omega
  · have h3 : signals * (1 + 41 * M ^ 4) ≤ M * (1 + 41 * M ^ 4) := Nat.mul_le_mul_right _ hs
    have h4 : M * (1 + 41 * M ^ 4) = M + 41 * M ^ 5 := by ring
    omega

theorem input_le (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    {extra : ℕ} (numbers : Fin extra → InputNumber) :
    let n := G.inputSize b numbers
    k ≤ n ∧ signals ≤ n ∧ actions ≤ n ∧ ∀ l, b l ≤ n := by
  intro n
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ n := by unfold n GameInput.inputSize; omega
  refine ⟨by omega, by omega, by omega, fun l => ?_⟩
  have := le_sum_ofFn (fun i => 1 + b i) l
  have : (List.ofFn fun i => 1 + b i).sum ≤ n := by unfold n GameInput.inputSize; omega
  omega

theorem qshape_compareM (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) :
    qshape (compareM D) ≤ 30 := by
  unfold compareM
  split_ifs <;>
  · simp only [qshape_lt, pshape_sum', pshape_monomial, pshape_var, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega

theorem sentence_size_le_aux (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) {P : ℕ} (core : CoreBounds G D.numbers b P)
    (hnP : G.inputSize b D.numbers + 1 ≤ P) :
    (sentence D hb).size ≤ 22000000 * P ^ 7 := by
  have hP := core.one_le
  obtain ⟨hk, hs, ha, hbl⟩ := input_le G b D.numbers
  have p56 : P ^ 5 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by omega)
  have p26 : P ^ 2 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by omega)
  have p16 : P ^ 1 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by omega)
  have p67 : P ^ 6 ≤ P ^ 7 := Nat.pow_le_pow_right hP (by omega)
  have p17 : P ^ 1 ≤ P ^ 7 := Nat.pow_le_pow_right hP (by omega)
  have p1 : P ^ 1 = P := pow_one P
  have hslot (s : Fin 2) : qshape (slotMatrix D hb s) ≤ 335000 * P ^ 6 := by
    simp only [slotMatrix, qshape_allOf_cons, qshape_allOf_nil, qshape_relabel]
    have h1 : qshape (stratProfile signals actions b) ≤ 1 + k * (1 + 328125 * P ^ 5) := by
      unfold stratProfile
      exact qshape_allOf_ofFn_le _ _ fun i => by rw [qshape_relabel]; exact core.qstrat i
    have h2 : qshape (allOf (List.ofFn fun l =>
        if D.fixed s l then fixStrat D s l else (QFMatrix.truth : QFMatrix (nW D)))) ≤
        1 + k * (1 + 43 * P ^ 5) := by
      refine qshape_allOf_ofFn_le _ _ fun l => ?_
      split_ifs
      · exact qshape_fixStrat D s l hP (by omega) (by have := hbl l; omega) (by omega)
      · simp only [qshape_truth]; have := Nat.one_le_pow 5 P hP; omega
    have h3 := core.qpay hb (D.pl s) _ (xI D s) (yI D s) (wI D s) (cI D)
    have h4 : k * (1 + 328125 * P ^ 5) ≤ P * (1 + 328125 * P ^ 5) := Nat.mul_le_mul_right _ (by omega)
    have h5 : k * (1 + 43 * P ^ 5) ≤ P * (1 + 43 * P ^ 5) := Nat.mul_le_mul_right _ (by omega)
    have e1 : P * (1 + 328125 * P ^ 5) = P ^ 1 + 328125 * P ^ 6 := by ring
    have e2 : P * (1 + 43 * P ^ 5) = P ^ 1 + 43 * P ^ 6 := by ring
    omega
  have hm : qshape (matrix D hb) ≤ 700000 * P ^ 6 := by
    simp only [matrix, qshape_allOf_cons, qshape_allOf_nil, qshape_relabel]
    have := hslot 0
    have := hslot 1
    have := qshape_compareM D hκ
    have := core.qconst
    have := Nat.one_le_pow 6 P hP
    omega
  have hW : nW D + 1 ≤ 30 * P := by
    have := core.C_le; have := core.X_le; have := core.W_le
    simp only [nW, Cw, Sw, Xw, Ww]
    omega
  simp only [sentence, Formula.size]
  have hr := size_relabel_le_shape (Fin.cast (Nat.zero_add (nW D)).symm) (matrix D hb)
  rw [show 0 + nW D + 1 = nW D + 1 by omega] at hr
  have hmul := Nat.mul_le_mul hW hm
  have e3 : 30 * P * (700000 * P ^ 6) = 21000000 * P ^ 7 := by ring
  omega

theorem sentence_size_le (hb : ∀ i, 0 < b i) (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) :
    (sentence D hb).size ≤ 22000000 * ((G.inputSize b D.numbers +
      GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 7 :=
  sentence_size_le_aux D hb hκ (coreBounds G D.numbers b)
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))

theorem inputSize_numbers_le {B : ℕ} (hB : ∀ s p, (D.coef s p).bitSize ≤ B) :
    G.inputSize b D.numbers ≤ G.inputSize b ![D.θ] + 2 * Xw G b * B := by
  have h1 : (List.ofFn fun i => (D.numbers i).bitSize).sum =
      D.θ.bitSize + ∑ q : Fin (2 * Xw G b),
        (D.coef (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).bitSize := by
    rw [List.sum_ofFn, Fin.sum_univ_succ]
    rfl
  have h2 : ∑ q : Fin (2 * Xw G b),
      (D.coef (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).bitSize ≤
        2 * Xw G b * B := sum_le_card_mul _ _ fun q => hB _ _
  have h3 : (List.ofFn fun i => ((![D.θ] : Fin 1 → InputNumber) i).bitSize).sum =
      D.θ.bitSize := by simp
  simp only [GameInput.inputSize] at h3 ⊢
  omega

theorem profileWidth_le (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) {extra : ℕ} (numbers : Fin extra → InputNumber) :
    profileWidth signals actions b ≤ (G.inputSize b numbers + 1) ^ 5 := by
  obtain ⟨hk, hs, ha, hbl⟩ := input_le G b numbers
  set m := G.inputSize b numbers + 1
  have hsw (j : Fin k) : stratWidth signals (b j) actions ≤ m ^ 4 := by
    unfold stratWidth
    have := hbl j
    have h1 : signals * b j ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have h2 : signals * b j * actions ≤ m * m * m := Nat.mul_le_mul h1 (by omega)
    calc signals * b j * actions * (1 + b j) ≤ m * m * m * m := Nat.mul_le_mul h2 (by omega)
      _ = m ^ 4 := by ring
  unfold profileWidth
  calc ∑ j, stratWidth signals (b j) actions ≤ ∑ _j : Fin k, m ^ 4 :=
        Finset.sum_le_sum fun j _ => hsw j
    _ = k * m ^ 4 := by simp
    _ ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = m ^ 5 := by ring

/-- The size of the response sentence, polynomially in the input size and a bound `B` on the
bit sizes of the coefficients. -/
theorem sentence_size_poly (hb : ∀ i, 0 < b i) (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2)
    {B : ℕ} (hB : ∀ s p, (D.coef s p).bitSize ≤ B) :
    (sentence D hb).size ≤
      (22000000 * 5 ^ 35) * (G.inputSize b ![D.θ] + B + 1) ^ (35 * (2 * k + 6)) := by
  set n₀ := G.inputSize b ![D.θ]
  set m := n₀ + B + 1
  have hm : 1 ≤ m := by omega
  have hX : Xw G b ≤ m ^ 5 :=
    (profileWidth_le G b ![D.θ]).trans (Nat.pow_le_pow_left (by omega) 5)
  have hn := inputSize_numbers_le D hB
  have hN : GameInput.stateCount (states := states) (signals := signals) b ≤ m ^ (2 * k + 1) :=
    (stateCount_le G b ![D.θ]).trans (Nat.pow_le_pow_left (by omega) _)
  have e6 : m ^ 6 ≤ m ^ (2 * k + 6) := Nat.pow_le_pow_right hm (by omega)
  have e1 : m ^ (2 * k + 1) ≤ m ^ (2 * k + 6) := Nat.pow_le_pow_right hm (by omega)
  have e0 : m ≤ m ^ 6 := Nat.le_self_pow (by norm_num) m
  have e0' : 1 ≤ m ^ (2 * k + 6) := Nat.one_le_pow _ _ hm
  have hXB : 2 * Xw G b * B ≤ 2 * m ^ 6 := by
    have := Nat.mul_le_mul hX (show B ≤ m by omega)
    have e : m ^ 5 * m = m ^ 6 := by ring
    nlinarith
  have hQ : G.inputSize b D.numbers +
      GameInput.stateCount (states := states) (signals := signals) b + 1 ≤
        5 * m ^ (2 * k + 6) := by omega
  refine (sentence_size_le D hb hκ).trans ?_
  have h5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ 5) 7
  have e : ((5 * m ^ (2 * k + 6)) ^ 5) ^ 7 = 5 ^ 35 * m ^ (35 * (2 * k + 6)) := by
    rw [← pow_mul, mul_pow, ← pow_mul, show (2 * k + 6) * (5 * 7) = 35 * (2 * k + 6) by ring]
  rw [e] at h5
  calc 22000000 * (_ ^ 5) ^ 7 ≤ 22000000 * (5 ^ 35 * m ^ (35 * (2 * k + 6))) :=
        Nat.mul_le_mul_left _ h5
    _ = _ := (Nat.mul_assoc _ _ _).symm

end Size

end FMS.Sec7.BestResponse



end
