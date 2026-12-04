module

public import FMS.Sec8.BlockSentence
public import FMS.Sec7.BestResponse

/-!
# Lemma 7.6 with an exchangeable payoff block

The existential response formula of Lemma 7.6 (`FMS/Sec7/BestResponseFormula.lean`) with the
mean-payoff block replaced by an arbitrary payoff block `P`, correct for a payoff function `pay`
(`BlockCorrect`) that is invariant under simulations (`SimInvariant`). The formula data
(`Sec7.BestResponse.BRData`, `mkData`) and the coefficient lemmas are reused; the layout, the
matrix, its semantics and its size are redone with the slot width `X + 1 + P.width`.

The size bound (`sentence_size_poly`) assumes the block has the degree and shape bounds of the
mean-payoff block (`BlockBounds`): degree at most `max 3 (2k+2)`, width at most `11 P₀` and shape
at most `4000 P₀` for `P₀ = (n + N + 1)^5`, `n` the input size and `N` the number of chain states.
With these the constants of Lemma 7.6 are unchanged (`Sec7.BestResponse.smallExp`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.GBR

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7
open FMS.Sec7.BestResponse (BRData Xw Cw cv RowEq FixRows CoefRep eq_of_fixRows const_values
  relabel_cast_realize degree_stratProfile input_le)

variable {k states actions signals rewards entries : ℕ}

/-! ### Layout -/

section Layout

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (P : G.PayoffBlock b) (D : BRData G b)

/-- Width of a slot: profile, payoff, witness. -/
abbrev Sw : ℕ := Xw G b + (1 + P.width)
/-- Number of variables. -/
abbrev nW : ℕ := Cw D + 2 * Sw P

def cI (j : Fin (Cw D)) : Fin (nW P D) := Fin.castAdd _ j
def slotI (s : Fin 2) (q : Fin (Sw P)) : Fin (nW P D) := Fin.natAdd _ (finProdFinEquiv (s, q))
def pI (s : Fin 2) (p : Fin (Xw G b)) : Fin (nW P D) := slotI P D s (Fin.castAdd _ p)
def xI (s : Fin 2) (l : Fin k) (r : Fin (stratWidth signals (b l) actions)) : Fin (nW P D) :=
  pI P D s (profileIndex b ⟨l, r⟩)
def yI (s : Fin 2) : Fin (nW P D) := slotI P D s (Fin.natAdd (Xw G b) (Fin.castAdd P.width 0))
def wI (s : Fin 2) (j : Fin P.width) : Fin (nW P D) :=
  slotI P D s (Fin.natAdd (Xw G b) (Fin.natAdd 1 j))
def θI : Fin (nW P D) := cI P D (G.extraIndex D.numbers 0)
def kI (s : Fin 2) (p : Fin (Xw G b)) : Fin (nW P D) :=
  cI P D (G.extraIndex D.numbers (Fin.succ (finProdFinEquiv (s, p))))

/-- `x_{r j} · ∑_{j'} a_{r j'} = a_{r j}` on one row `r`. -/
def fixRow (s : Fin 2) (l : Fin k) {d : ℕ} (r : Fin d → Fin (stratWidth signals (b l) actions)) :
    QFMatrix (nW P D) :=
  allOf (List.ofFn fun j => eq (sum (List.ofFn fun j' =>
      monomial 1 [xI P D s l (r j), kI P D s (profileIndex b ⟨l, r j'⟩)]))
    (var (kI P D s (profileIndex b ⟨l, r j⟩))))

/-- The fixing equations on all rows of player `l` in slot `s`. -/
def fixStrat (s : Fin 2) (l : Fin k) : QFMatrix (nW P D) :=
  allOf (List.ofFn fun sg : Fin signals => allOf (List.ofFn fun m : Fin (b l) =>
    .conj (fixRow P D s l (actionIndex sg m))
      (allOf (List.ofFn fun a : Fin actions => fixRow P D s l (updateIndex sg m a)))))

/-- One slot: a profile, its fixed players, and the payoff block. -/
def slotMatrix (hb : ∀ i, 0 < b i) (s : Fin 2) : QFMatrix (nW P D) :=
  allOf [(stratProfile signals actions b).relabel (pI P D s),
    allOf (List.ofFn fun l => if D.fixed s l then fixStrat P D s l else .truth),
    P.constraints D.numbers hb (D.pl s) (xI P D s) (yI P D s) (wI P D s) (cI P D)]

/-- The threshold comparison. -/
def compareM : QFMatrix (nW P D) :=
  let rhs := sum [monomial D.κ [yI P D 1], var (θI P D)]
  if D.up then lt rhs (var (yI P D 0)) else lt (var (yI P D 0)) rhs

/-- The matrix of the response formula. -/
def matrix (hb : ∀ i, 0 < b i) : QFMatrix (nW P D) :=
  allOf [(G.constantMatrix D.numbers).relabel (cI P D), slotMatrix P D hb 0, slotMatrix P D hb 1,
    compareM P D]

/-- The existential response sentence. -/
def sentence (hb : ∀ i, 0 < b i) : Sentence :=
  .block .ex (nW P D) (.matrix ((matrix P D hb).relabel (Fin.cast (Nat.zero_add _).symm)))

end Layout

/-! ### Realisation -/

section Realize

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  (P : G.PayoffBlock b) (D : BRData G b)

theorem realize_sentence (hb : ∀ i, 0 < b i) :
    Sentence.realize (sentence P D hb) ↔ ∃ v, (matrix P D hb).realize v := by
  simp only [Sentence.realize, sentence, Formula.realize]
  exact exists_congr fun v => relabel_cast_realize _ v

theorem realize_matrix (hb : ∀ i, 0 < b i) (v : Fin (nW P D) → ℝ) :
    (matrix P D hb).realize v ↔
      (G.constantMatrix D.numbers).realize (v ∘ cI P D) ∧ (slotMatrix P D hb 0).realize v ∧
        (slotMatrix P D hb 1).realize v ∧ (compareM P D).realize v := by
  simp only [matrix, realize_allOf', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, QFMatrix.realize_relabel]

theorem realize_slotMatrix (hb : ∀ i, 0 < b i) (s : Fin 2) (v : Fin (nW P D) → ℝ) :
    (slotMatrix P D hb s).realize v ↔
      (stratProfile signals actions b).realize (v ∘ pI P D s) ∧
        (∀ l, D.fixed s l = true → (fixStrat P D s l).realize v) ∧
        (P.constraints D.numbers hb (D.pl s) (xI P D s) (yI P D s) (wI P D s)
          (cI P D)).realize v := by
  simp only [slotMatrix, realize_allOf', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, QFMatrix.realize_relabel, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun l => ?_) Iff.rfl)
  by_cases h : D.fixed s l = true <;> simp [h]

theorem realize_compareM (v : Fin (nW P D) → ℝ) :
    (compareM P D).realize v ↔
      if D.up then (D.κ : ℝ) * v (yI P D 1) + v (θI P D) < v (yI P D 0)
      else v (yI P D 0) < (D.κ : ℝ) * v (yI P D 1) + v (θI P D) := by
  unfold compareM
  cases D.up <;> simp

theorem realize_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) (v : Fin (nW P D) → ℝ) :
    (fixRow P D s l r).realize v ↔
      RowEq (fun p => v (kI P D s (profileIndex b ⟨l, p⟩))) (v ∘ xI P D s l) r := by
  simp only [fixRow, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_eq, elim_realize_sum, List.map_ofFn, Function.comp_def,
    elim_realize_monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Rat.cast_one, one_mul, List.sum_ofFn, realize_var', RowEq]
  refine forall_congr' fun j => ?_
  rw [Finset.mul_sum]

theorem realize_fixStrat (s : Fin 2) (l : Fin k) (v : Fin (nW P D) → ℝ) :
    (fixStrat P D s l).realize v ↔
      FixRows (fun p => v (kI P D s (profileIndex b ⟨l, p⟩))) (v ∘ xI P D s l) := by
  simp only [fixStrat, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_conj, realize_fixRow, FixRows]
  exact ⟨fun h => ⟨fun sg m => (h sg m).1, fun sg m a => (h sg m).2 a⟩,
    fun h sg m => ⟨h.1 sg m, fun a => h.2 sg m a⟩⟩

end Realize

/-! ### Soundness and completeness -/

section Semantics

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} (D : BRData G b)
  {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}

theorem slot_sound (hv : G.Valid) (hB : BlockCorrect G b P pay) (hb : ∀ i, 0 < b i)
    (v : Fin (nW P D) → ℝ) (hc : (G.constantMatrix D.numbers).realize (v ∘ cI P D)) (s : Fin 2)
    (hs : (slotMatrix P D hb s).realize v) :
    ∃ hx : (stratProfile signals actions b).realize (v ∘ pI P D s),
      (∀ l, D.fixed s l = true → FixRows (cv D s l) (v ∘ xI P D s l)) ∧
        v (yI P D s) = pay (decodeProfileAssignment _ hx) (D.pl s) := by
  obtain ⟨hx, hfix, hpay⟩ := (realize_slotMatrix P D hb s v).1 hs
  obtain ⟨-, hk, -, -⟩ := const_values D hv _ hc
  refine ⟨hx, fun l hl => ?_, ?_⟩
  · have h := (realize_fixStrat P D s l v).1 (hfix l hl)
    have hcv : (fun p => v (kI P D s (profileIndex b ⟨l, p⟩))) = cv D s l := by
      funext p; exact hk s _
    rwa [hcv] at h
  · exact hB.sound D.numbers hb (D.pl s) (xI P D s) (yI P D s) (wI P D s) (cI P D) v _ hx
      (fun _ _ => rfl) hc hpay

theorem matrix_sound (hv : G.Valid) (hB : BlockCorrect G b P pay) (hb : ∀ i, 0 < b i)
    (v : Fin (nW P D) → ℝ) (h : (matrix P D hb).realize v) :
    (∀ s, ∃ hx : (stratProfile signals actions b).realize (v ∘ pI P D s),
      (∀ l, D.fixed s l = true → FixRows (cv D s l) (v ∘ xI P D s l)) ∧
        v (yI P D s) = pay (decodeProfileAssignment _ hx) (D.pl s)) ∧
      (if D.up then (D.κ : ℝ) * v (yI P D 1) + D.θ.value < v (yI P D 0)
        else v (yI P D 0) < (D.κ : ℝ) * v (yI P D 1) + D.θ.value) := by
  obtain ⟨hc, h0, h1, hcmp⟩ := (realize_matrix P D hb v).1 h
  have hθ : v (θI P D) = D.θ.value := (const_values D hv _ hc).1
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s
    · exact slot_sound D hv hB hb v hc 0 h0
    · exact slot_sound D hv hB hb v hc 1 h1
  · rw [realize_compareM, hθ] at hcmp
    exact hcmp

theorem matrix_complete (hv : G.Valid) (hB : BlockCorrect G b P pay) (hb : ∀ i, 0 < b i)
    (x : Fin 2 → Fin (Xw G b) → ℝ) (hx : ∀ s, (stratProfile signals actions b).realize (x s))
    (hfix : ∀ s l, D.fixed s l = true →
      FixRows (cv D s l) (fun r => x s (profileIndex b ⟨l, r⟩)))
    (hcmp : if D.up then
        (D.κ : ℝ) * pay (decodeProfileAssignment (x 1) (hx 1)) (D.pl 1) + D.θ.value <
          pay (decodeProfileAssignment (x 0) (hx 0)) (D.pl 0)
      else pay (decodeProfileAssignment (x 0) (hx 0)) (D.pl 0) <
          (D.κ : ℝ) * pay (decodeProfileAssignment (x 1) (hx 1)) (D.pl 1) + D.θ.value) :
    ∃ v, (matrix P D hb).realize v := by
  classical
  set cc := Const.canonical G D.numbers
  have hcc : (G.constantMatrix D.numbers).realize cc := Const.realize_canonical G D.numbers hv
  obtain ⟨hθ, hk, -, -⟩ := const_values D hv cc hcc
  let y (s : Fin 2) : ℝ := pay (decodeProfileAssignment (x s) (hx s)) (D.pl s)
  choose wv hwv using fun s => hB.complete D.numbers hb (D.pl s)
    (xI P D s) (yI P D s) (wI P D s) (cI P D) (x s) (hx s)
  let sv (s : Fin 2) : Fin (Sw P) → ℝ :=
    Fin.append (x s) (Fin.append (fun _ : Fin 1 => y s) (wv s))
  let v : Fin (nW P D) → ℝ :=
    Fin.append cc (fun q => sv (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
  have vc (j) : v (cI P D j) = cc j := by simp [v, cI]
  have vs (s q) : v (slotI P D s q) = sv s q := by
    simp only [v, slotI, Fin.append_right, Equiv.symm_apply_apply]
  have vp (s p) : v (pI P D s p) = x s p := by simp [pI, vs, sv]
  have vy (s) : v (yI P D s) = y s := by simp [yI, vs, sv]
  have vw (s j) : v (wI P D s j) = wv s j := by simp [wI, vs, sv]
  have hvc : v ∘ cI P D = cc := funext vc
  have hvp (s) : v ∘ pI P D s = x s := funext (vp s)
  have hslot (s : Fin 2) : (slotMatrix P D hb s).realize v := by
    refine (realize_slotMatrix P D hb s v).2 ⟨by rw [hvp]; exact hx s, fun l hl => ?_, ?_⟩
    · rw [realize_fixStrat]
      have h1 : (fun p => v (kI P D s (profileIndex b ⟨l, p⟩))) = cv D s l := by
        funext p; simp only [kI, vc]; exact hk s _
      have h2 : v ∘ xI P D s l = fun r => x s (profileIndex b ⟨l, r⟩) := by
        funext r; simp only [Function.comp_apply, xI, vp]
      rw [h1, h2]; exact hfix s l hl
    · exact hwv s v (vw s) (fun i j => vp s _) (by rw [hvc]; exact hcc) (vy s)
  refine ⟨v, (realize_matrix P D hb v).2 ⟨by rw [hvc]; exact hcc, hslot 0, hslot 1, ?_⟩⟩
  rw [realize_compareM, vy, vy]
  simp only [θI, vc, hθ]
  exact hcmp

end Semantics

/-! ### Degree and size -/

/-- Degree, width and shape bounds of a payoff block, as for the mean-payoff block
(`degree_payoffConstraints`, `CoreBounds`). -/
structure BlockBounds (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (P₀ : ℕ) : Prop where
  width_le : P.width ≤ 11 * P₀
  degree_le : ∀ {n extra : ℕ} (numbers : Fin extra → InputNumber) (hb : ∀ i, 0 < b i)
    (i : Fin k) (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n) (yI : Fin n)
    (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n),
    (P.constraints numbers hb i xI yI wI cI).degree ≤ max 3 (2 * k + 2)
  qshape_le : ∀ {n extra : ℕ} (numbers : Fin extra → InputNumber) (hb : ∀ i, 0 < b i)
    (i : Fin k) (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n) (yI : Fin n)
    (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n),
    qshape (P.constraints numbers hb i xI yI wI cI) ≤ 4000 * P₀

section Size

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} (D : BRData G b)

theorem degree_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) : (fixRow P D s l r).degree ≤ 2 := by
  unfold fixRow
  refine deg_allOf_ofFn fun j => deg_eq ?_ (pdeg_var (by omega))
  rw [sum, SparsePoly.degree_le_iff]
  simp [List.mem_flatMap, List.mem_ofFn, monomial]

theorem degree_fixStrat (s : Fin 2) (l : Fin k) : (fixStrat P D s l).degree ≤ 2 := by
  unfold fixStrat
  exact deg_allOf_ofFn fun sg => deg_allOf_ofFn fun m =>
    deg_conj (degree_fixRow D s l _) (deg_allOf_ofFn fun a => degree_fixRow D s l _)

theorem degree_matrix {P₀ : ℕ} (hP : BlockBounds G b P P₀) (hb : ∀ i, 0 < b i) :
    (matrix P D hb).degree ≤ max 3 (2 * k + 2) := by
  have hslot (s : Fin 2) : (slotMatrix P D hb s).degree ≤ max 3 (2 * k + 2) := by
    unfold slotMatrix
    refine deg_allOf_cons (deg_relabel (degree_stratProfile.trans (by omega)))
      (deg_allOf_cons (deg_allOf_ofFn fun l => ?_)
        (deg_allOf_cons (hP.degree_le _ _ _ _ _ _ _) deg_allOf_nil))
    split_ifs
    · exact (degree_fixStrat D s l).trans (by omega)
    · exact deg_truth
  unfold matrix
  refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
    (deg_allOf_cons (hslot 0) (deg_allOf_cons (hslot 1) (deg_allOf_cons ?_ deg_allOf_nil)))
  unfold compareM
  have h1 : (sum [monomial D.κ [yI P D 1], var (θI P D)]).degree ≤ max 3 (2 * k + 2) :=
    pdeg_sum_cons (pdeg_monomial (by simp)) (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)
  split_ifs
  · exact deg_lt h1 (pdeg_var (by omega))
  · exact deg_lt (pdeg_var (by omega)) h1

theorem matrixDegree_sentence {P₀ : ℕ} (hP : BlockBounds G b P P₀) (hb : ∀ i, 0 < b i) :
    (sentence P D hb).matrixDegree ≤ max 3 (2 * k + 2) := by
  simp only [sentence, Formula.matrixDegree]
  exact deg_relabel (degree_matrix D hP hb)

theorem qshape_fixRow (s : Fin 2) (l : Fin k) {d : ℕ}
    (r : Fin d → Fin (stratWidth signals (b l) actions)) :
    qshape (fixRow P D s l r) ≤ 1 + d * (10 + 7 * d) := by
  unfold fixRow
  refine (qshape_allOf_ofFn_le _ (9 + 7 * d) fun j => ?_).trans (by nlinarith)
  rw [qshape_eq, pshape_var]
  have h := pshape_sum (List.ofFn fun j' =>
    (monomial 1 [xI P D s l (r j), kI P D s (profileIndex b ⟨l, r j'⟩)] : SparsePoly (nW P D)))
  simp only [List.map_ofFn, Function.comp_def, pshape_monomial, List.length_ofFn,
    List.sum_ofFn, List.length_cons, List.length_nil] at h
  simp only [Rat.num_one, Int.natAbs_one, Nat.size_one, Rat.den_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

theorem qshape_fixStrat (s : Fin 2) (l : Fin k) {M : ℕ} (hM : 1 ≤ M) (hs : signals ≤ M)
    (hbl : b l ≤ M) (ha : actions ≤ M) : qshape (fixStrat P D s l) ≤ 43 * M ^ 5 := by
  have hrow {d : ℕ} (hd : d ≤ M) (r : Fin d → Fin (stratWidth signals (b l) actions)) :
      qshape (fixRow P D s l r) ≤ 18 * M ^ 2 := by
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

theorem qshape_compareM (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) :
    qshape (compareM P D) ≤ 30 := by
  unfold compareM
  split_ifs <;>
  · simp only [qshape_lt, pshape_sum', pshape_monomial, pshape_var, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega

theorem sentence_size_le_aux (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) {P₀ : ℕ} (core : CoreBounds G D.numbers b P₀)
    (hP : BlockBounds G b P P₀) (hnP : G.inputSize b D.numbers + 1 ≤ P₀) :
    (sentence P D hb).size ≤ 22000000 * P₀ ^ 7 := by
  have hP1 := core.one_le
  obtain ⟨hk, hs, ha, hbl⟩ := input_le G b D.numbers
  have p56 : P₀ ^ 5 ≤ P₀ ^ 6 := Nat.pow_le_pow_right hP1 (by omega)
  have p26 : P₀ ^ 2 ≤ P₀ ^ 6 := Nat.pow_le_pow_right hP1 (by omega)
  have p16 : P₀ ^ 1 ≤ P₀ ^ 6 := Nat.pow_le_pow_right hP1 (by omega)
  have p67 : P₀ ^ 6 ≤ P₀ ^ 7 := Nat.pow_le_pow_right hP1 (by omega)
  have p17 : P₀ ^ 1 ≤ P₀ ^ 7 := Nat.pow_le_pow_right hP1 (by omega)
  have p1 : P₀ ^ 1 = P₀ := pow_one P₀
  have hX := core.X_le
  have hk' := core.k_le
  have hslot (s : Fin 2) : qshape (slotMatrix P D hb s) ≤ 335000 * P₀ ^ 6 := by
    simp only [slotMatrix, qshape_allOf_cons, qshape_allOf_nil, qshape_relabel]
    have h1 : qshape (stratProfile signals actions b) ≤ 1 + k * (1 + 328125 * P₀ ^ 5) := by
      unfold stratProfile
      exact qshape_allOf_ofFn_le _ _ fun i => by rw [qshape_relabel]; exact core.qstrat i
    have h2 : qshape (allOf (List.ofFn fun l =>
        if D.fixed s l then fixStrat P D s l else (QFMatrix.truth : QFMatrix (nW P D)))) ≤
        1 + k * (1 + 43 * P₀ ^ 5) := by
      refine qshape_allOf_ofFn_le _ _ fun l => ?_
      split_ifs
      · exact qshape_fixStrat D s l hP1 (by omega) (by have := hbl l; omega) (by omega)
      · simp only [qshape_truth]; have := Nat.one_le_pow 5 P₀ hP1; omega
    have h3 := hP.qshape_le D.numbers hb (D.pl s) (xI P D s) (yI P D s) (wI P D s) (cI P D)
    have h4 : k * (1 + 328125 * P₀ ^ 5) ≤ P₀ * (1 + 328125 * P₀ ^ 5) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : k * (1 + 43 * P₀ ^ 5) ≤ P₀ * (1 + 43 * P₀ ^ 5) := Nat.mul_le_mul_right _ (by omega)
    have e1 : P₀ * (1 + 328125 * P₀ ^ 5) = P₀ ^ 1 + 328125 * P₀ ^ 6 := by ring
    have e2 : P₀ * (1 + 43 * P₀ ^ 5) = P₀ ^ 1 + 43 * P₀ ^ 6 := by ring
    omega
  have hm : qshape (matrix P D hb) ≤ 700000 * P₀ ^ 6 := by
    simp only [matrix, qshape_allOf_cons, qshape_allOf_nil, qshape_relabel]
    have := hslot 0
    have := hslot 1
    have := qshape_compareM (P := P) D hκ
    have := core.qconst
    have := Nat.one_le_pow 6 P₀ hP1
    omega
  have hW : nW P D + 1 ≤ 30 * P₀ := by
    have := core.C_le; have := core.X_le; have := hP.width_le
    simp only [nW, Cw, Sw, Xw]
    omega
  simp only [sentence, Formula.size]
  have hr := size_relabel_le_shape (Fin.cast (Nat.zero_add (nW P D)).symm) (matrix P D hb)
  rw [show 0 + nW P D + 1 = nW P D + 1 by omega] at hr
  have hmul := Nat.mul_le_mul hW hm
  have e3 : 30 * P₀ * (700000 * P₀ ^ 6) = 21000000 * P₀ ^ 7 := by ring
  omega

end Size

section SizePoly

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} (D : BRData G b)

/-- `BlockBounds` at the parameter of `coreBounds`, for every list of extra numbers. -/
def UniformBounds (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) : Prop :=
  ∀ {extra : ℕ} (numbers : Fin extra → InputNumber), BlockBounds G b P
    ((G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b
      + 1) ^ 5)

theorem sentence_size_le (hP : UniformBounds G b P) (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) :
    (sentence P D hb).size ≤ 22000000 * ((G.inputSize b D.numbers +
      GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 7 :=
  sentence_size_le_aux D hb hκ (coreBounds G D.numbers b) (hP D.numbers)
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))

/-- The size of the response sentence, polynomially in the input size and a bound `B` on the
bit sizes of the coefficients (`Sec7.BestResponse.sentence_size_poly`). -/
theorem sentence_size_poly (hP : UniformBounds G b P) (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2)
    {B : ℕ} (hB : ∀ s p, (D.coef s p).bitSize ≤ B) :
    (sentence P D hb).size ≤
      (22000000 * 5 ^ 35) * (G.inputSize b ![D.θ] + B + 1) ^ (35 * (2 * k + 6)) := by
  set n₀ := G.inputSize b ![D.θ]
  set m := n₀ + B + 1
  have hm : 1 ≤ m := by omega
  have hX : Xw G b ≤ m ^ 5 :=
    (Sec7.BestResponse.profileWidth_le G b ![D.θ]).trans (Nat.pow_le_pow_left (by omega) 5)
  have hn := Sec7.BestResponse.inputSize_numbers_le D hB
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
  refine (sentence_size_le D hP hb hκ).trans ?_
  have h5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ 5) 7
  have e : ((5 * m ^ (2 * k + 6)) ^ 5) ^ 7 = 5 ^ 35 * m ^ (35 * (2 * k + 6)) := by
    rw [← pow_mul, mul_pow, ← pow_mul, show (2 * k + 6) * (5 * 7) = 35 * (2 * k + 6) by ring]
  rw [e] at h5
  calc 22000000 * (_ ^ 5) ^ 7 ≤ 22000000 * (5 ^ 35 * m ^ (35 * (2 * k + 6))) :=
        Nat.mul_le_mul_left _ h5
    _ = _ := (Nat.mul_assoc _ _ _).symm

end SizePoly

/-! ### Lemma 6.5 for the response sentence -/

section Small

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b}

theorem small_solution {C : ℕ} (hF : FORBound C) (D : BRData G b) (hP : UniformBounds G b P)
    (hb : ∀ i, 0 < b i) (h : ∃ v, (matrix P D hb).realize v) :
    ∃ v, (matrix P D hb).realize v ∧ ∀ q, v q = 0 ∨
      ((2 : ℝ) ^ witnessExponent C (max 3 (2 * k + 2)) (3 * (sentence P D hb).size + 1)
        [(.ex, nW P D)])⁻¹ ≤ |v q| := by
  have hreal := (Sentence.realize_clearDenominators _).2 ((realize_sentence P D hb).2 h)
  have hmb := (sentence P D hb).matrixBounds_clearDenominators le_rfl
    (matrixDegree_sentence D (hP D.numbers) hb) le_rfl
  have hp : (sentence P D hb).clearDenominators = .block .ex (nW P D)
      (Formula.matrix ((matrix P D hb).relabel (Fin.cast (Nat.zero_add _).symm))).clearDenominators :=
    rfl
  rw [hp] at hreal hmb
  have hW : 1 ≤ nW P D := by simp only [nW, Sw]; omega
  obtain ⟨x, hx, hbd⟩ := hF (nW P D) _ _ _ _
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]; omega)
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]) hmb hreal
  refine ⟨x, (relabel_cast_realize _ x).1 ((Formula.realize_clearDenominators _ _).1 hx),
    fun q => ?_⟩
  rcases hbd q with h0 | ⟨hlo, -⟩
  · exact Or.inl h0
  · right
    simpa [Formula.prefixBlocks, Formula.clearDenominators, zpow_neg, zpow_natCast] using hlo

end Small

/-! ### The formula data of two bounded profiles -/

section Data

open FMS.Sec7.BestResponse (mkData coefRep_mkData coeffBits_mkData)

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}
  {u : ℕ} {θ : InputNumber}
  {Q : Fin 2 → FMProfile k (Fin actions) (Fin signals)} {hQ : ∀ s, Q s ∈ boundedProfiles b}
  {F : Fin 2 → Fin k → Bool} {pl : Fin 2 → Fin k} {κ : ℚ} {up : Bool}

theorem mkData_complete (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay)
    (hb : ∀ i, 0 < b i)
    (hrep : ∀ s l, F s l = true → (Q s l).IsUBitRepresented u (b l))
    (hcmp : if up then (κ : ℝ) * pay (Q 1) (pl 1) + θ.value < pay (Q 0) (pl 0)
      else pay (Q 0) (pl 0) < (κ : ℝ) * pay (Q 1) (pl 1) + θ.value) :
    ∃ v, (matrix P (mkData G b u θ Q hQ F pl κ up) hb).realize v := by
  classical
  have hx (s : Fin 2) := ((lemma_6_1_profile k signals actions b).2.2 (Q s) (hQ s)).1
  have hpay (s : Fin 2) (l' : Fin k) :
      pay (decodeProfileAssignment _ (hx s)) l' = pay (Q s) l' :=
    hsim (Q s) _ (fun l =>
      (simulationPadded (Q s l) _ (realize_encodePadded _ _)).congrRight
        (decodeProfileAssignment_apply _ (hx s) l
          (NashLayout.block_encodeBoundedProfile (hQ s) l) _).symm) l'
  refine matrix_complete _ hv hB hb (fun s => encodeBoundedProfile (Q s) (hQ s)) hx
    (fun s l hl => ?_) ?_
  · rw [NashLayout.block_encodeBoundedProfile (hQ s) l]
    exact (coefRep_mkData hrep hl).2.2
  · rw [hpay, hpay]
    exact hcmp

theorem mkData_sound (hv : G.Valid) (hB : BlockCorrect G b P pay) (hb : ∀ i, 0 < b i)
    (hrep : ∀ s l, F s l = true → (Q s l).IsUBitRepresented u (b l))
    (v : Fin (nW P (mkData G b u θ Q hQ F pl κ up)) → ℝ)
    (hm : (matrix P (mkData G b u θ Q hQ F pl κ up) hb).realize v) :
    ∃ d : Fin 2 → FMProfile k (Fin actions) (Fin signals),
      (∀ s l, F s l = true → Nonempty (Simulation (Q s l) (d s l))) ∧
      (∀ s l, d s l ∈ boundedStrategies (b l) ∧ ValuesIn (d s l) (Set.range v)) ∧
      (if up then (κ : ℝ) * pay (d 1) (pl 1) + θ.value < pay (d 0) (pl 0)
        else pay (d 0) (pl 0) < (κ : ℝ) * pay (d 1) (pl 1) + θ.value) := by
  obtain ⟨hslots, hcmp⟩ := matrix_sound _ hv hB hb v hm
  choose hx hfix hy using hslots
  refine ⟨fun s => decodeProfileAssignment _ (hx s), fun s l hl => ?_, fun s l => ⟨?_, ?_⟩, ?_⟩
  · have heq := eq_of_fixRows (coefRep_mkData hrep hl) (hfix s l hl)
    exact ⟨(simulationPadded (Q s l) _ (realize_encodePadded _ _)).congrRight
      (decodeProfileAssignment_apply _ (hx s) l heq _).symm⟩
  · exact (lemma_6_1_profile k signals actions b).2.1 _ (hx s) l
  · have hblk := ((lemma_6_1_profile k signals actions b).1 _).1 (hx s) l
    beta_reduce
    rw [decodeProfileAssignment_apply _ (hx s) l rfl hblk]
    refine (valuesIn_decodeStrategy _ hblk).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
  · rw [hy 0, hy 1] at hcmp
    exact hcmp

end Data

/-! ### A response with lower-bounded probabilities -/

section Response

open FMS.Sec7.BestResponse (mkData coeffBits_mkData smallExp witnessExponent_single_le)

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}

/-- `Sec7.BestResponse.slot_one_data` for the payoff `pay`. -/
theorem slot_one_data {u : ℕ} {i j : Fin k} {σ : FMProfile k (Fin actions) (Fin signals)}
    {θ : InputNumber} {t : ℝ} {τ : FMStrategy (Fin actions) (Fin signals)}
    (hπ₀ : Function.update σ i τ ∈ boundedProfiles b)
    (ht : t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = pay ρ l + θ.value) :
    ∃ (π₁ : FMProfile k (Fin actions) (Fin signals)) (_ : π₁ ∈ boundedProfiles b)
      (F₁ : Fin k → Bool) (pl₁ : Fin k) (κ : ℚ),
      (∀ l, F₁ l = true → (π₁ l).IsUBitRepresented u (b l)) ∧ (κ = 0 ∨ ∀ l, F₁ l = true) ∧
        κ.num.natAbs.size + κ.den.size ≤ 2 ∧ t = (κ : ℝ) * pay π₁ pl₁ + θ.value := by
  rcases ht with ht | ⟨ρ, l, hρ, ht⟩
  · exact ⟨_, hπ₀, fun _ => false, j, 0, fun l h => absurd h (by simp), Or.inl rfl, by simp,
      by simp [ht]⟩
  · exact ⟨ρ, fun l => (hρ l).1, fun _ => true, l, 1, fun l _ => hρ l, Or.inr fun _ => rfl,
      by simp, by simp [ht]⟩

/-- **The small response** (`Sec7.BestResponse.exists_small_response` for the block `P`). -/
theorem exists_small_response {CF : ℕ} (hF : FORBound CF) (hv : G.Valid)
    (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) (hP : UniformBounds G b P)
    (hb : ∀ l, 0 < b l) (u : ℕ) (i j : Fin k)
    (σ : FMProfile k (Fin actions) (Fin signals)) (θ : InputNumber) (t : ℝ)
    (hσ : ∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l))
    (ht : t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = pay ρ l + θ.value)
    (up : Bool) {τ : FMStrategy (Fin actions) (Fin signals)} (hτ : τ ∈ boundedStrategies (b i))
    (hcmp : if up then t < pay (Function.update σ i τ) j
      else pay (Function.update σ i τ) j < t) :
    ∃ τ' ∈ boundedStrategies (b i),
      Statements.positiveProbsAtLeast τ'
        ((2 : ℝ) ^ 2 ^ smallExp k CF (G.inputSize b ![θ]) u)⁻¹ ∧
      (if up then t < pay (Function.update σ i τ') j
        else pay (Function.update σ i τ') j < t) := by
  classical
  have hπ₀ : Function.update σ i τ ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; exact hτ
    · rw [Function.update_of_ne hl]; exact (hσ l hl).1
  obtain ⟨π₁, hπ₁, F₁, pl₁, κ, hrep₁, hκ0, hκ, rfl⟩ :=
    slot_one_data (pay := pay) (u := u) (j := j) hπ₀ ht
  have hQ : ∀ s, (![Function.update σ i τ, π₁] : Fin 2 → FMProfile k (Fin actions) (Fin signals))
      s ∈ boundedProfiles b := fun s => by
    fin_cases s
    · exact hπ₀
    · exact hπ₁
  have hrep : ∀ s l, (![fun l => decide (l ≠ i), F₁] : Fin 2 → Fin k → Bool) s l = true →
      ((![Function.update σ i τ, π₁] : Fin 2 → FMProfile k (Fin actions) (Fin signals)) s
        l).IsUBitRepresented u (b l) := by
    intro s l hl
    fin_cases s
    · have hl' : l ≠ i := by simpa using hl
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Function.update_of_ne hl']
      exact hσ l hl'
    · exact hrep₁ l hl
  have hcmp₀ : if up then (κ : ℝ) * pay π₁ pl₁ + θ.value <
        pay (Function.update σ i τ) j
      else pay (Function.update σ i τ) j < (κ : ℝ) * pay π₁ pl₁ + θ.value :=
    hcmp
  obtain ⟨v, hm, hsmall⟩ := small_solution hF _ hP hb
    (mkData_complete (P := P) (pl := ![j, pl₁]) (κ := κ) (θ := θ) (up := up) hv hB hsim hb hrep
      hcmp₀)
  obtain ⟨d, hsimd, hbd, hcmp'⟩ := mkData_sound hv hB hb hrep v hm
  have hpay0 : pay (d 0) j = pay (Function.update σ i (d 0 i)) j := by
    refine hsim (Function.update σ i (d 0 i)) (d 0) (fun l => ?_) j
    by_cases hl : l = i
    · subst hl
      exact Simulation.ofEq (Function.update_self ..)
    · refine (hsimd 0 l (by simpa using hl)).some.congrLeft ?_
      simp [Function.update_of_ne hl]
  have hpay1 : (κ : ℝ) * pay (d 1) pl₁ = κ * pay π₁ pl₁ := by
    rcases hκ0 with h0 | hall
    · simp [h0]
    · rw [hsim _ _ (fun l => (hsimd 1 l (hall l)).some) pl₁]
      rfl
  refine ⟨d 0 i, (hbd 0 i).1,
    positiveProbsAtLeast_of_valuesIn (hbd 0 i).2 (range_small ?_ hsmall), ?_⟩
  · have hsz := sentence_size_poly
      (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) hP hb hκ
      (B := 2 * u + 4) (fun s p => coeffBits_mkData s p)
    have hw : nW P (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) ≤
        (sentence P (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up)
          hb).size := by
      simp only [sentence, Formula.size]
      omega
    refine (witnessExponent_single_le CF _ _ _ hw).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold smallExp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz) 1
  · rw [← hpay0]
    have e1 : (![j, pl₁] : Fin 2 → Fin k) 1 = pl₁ := rfl
    have e0 : (![j, pl₁] : Fin 2 → Fin k) 0 = j := rfl
    rw [e1, e0, hpay1] at hcmp'
    exact hcmp'

end Response

end FMS.Sec8.GBR

end
