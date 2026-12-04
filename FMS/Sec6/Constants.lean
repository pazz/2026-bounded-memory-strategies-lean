module

public import FMS.Sec6.Strategy

/-!
# Input-constant encoding (unlabelled paragraph of Section 6)

* `realize_numberMatrix_iff`: a number circuit holds iff its output is the number's value and
  its auxiliary coordinates are the canonical squared powers `seed^(2^l)` and partial products
  `seed^(|e| mod 2^(l+1))` (induction along the chain, using
  `|e| mod 2^(l+1) = |e| mod 2^l + testBit |e| l · 2^l` and `|e| < 2^(size |e|)`).
* `Const.canonical` is the unique solution of `𝒞_G` (`Const.eq_canonical`,
  `Const.realize_canonical`): the probability coordinates are fixed by the normalisation
  equations since row sums are positive.
* Size: the width is at most `3 (n+1)^2` and the size at most `15625 (n+1)^6` for
  `n = inputSize`, because each circuit has at most `n` links and mantissa bits.
-/

@[expose] public section

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

/-! ### Generic realisation and degree lemmas -/

theorem realize_monomial {n : ℕ} (c : ℚ) (xs : List (Fin n)) (v : Fin n → ℝ) :
    (monomial c xs).realize v = (c : ℝ) * (xs.map v).prod := by
  simp [monomial, SparsePoly.realize]

theorem realize_sum {n : ℕ} (ps : List (SparsePoly n)) (v : Fin n → ℝ) :
    (sum ps).realize v = (ps.map fun p => p.realize v).sum := by
  induction ps with
  | nil => simp [sum, SparsePoly.realize]
  | cons p ps ih =>
    simp only [sum, SparsePoly.realize, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem SparsePoly.degree_le_iff {n : ℕ} (p : SparsePoly n) (d : ℕ) :
    p.degree ≤ d ↔ ∀ term ∈ p.terms, term.2.length ≤ d := by
  obtain ⟨terms⟩ := p
  simp only [SparsePoly.degree]
  induction terms with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem degree_allOf_le {n : ℕ} (ps : List (QFMatrix n)) (d : ℕ)
    (h : ∀ p ∈ ps, p.degree ≤ d) : (allOf ps).degree ≤ d := by
  induction ps with
  | nil => simp [allOf, QFMatrix.degree]
  | cons p ps ih =>
    simp only [allOf, List.foldr_cons, QFMatrix.degree, max_le_iff] at ih ⊢
    exact ⟨h p (by simp), ih fun q hq => h q (by simp [hq])⟩

/-! ### One number circuit -/

/-- The seed of the squaring chain. -/
def seed (q : InputNumber) : ℚ := if q.exponent < 0 then 2 else 1 / 2

theorem value_eq_seed (q : InputNumber) :
    q.value = q.mantissa * seed q ^ q.exponent.natAbs := by
  cases q with
  | binary v => simp [InputNumber.value, InputNumber.mantissa, InputNumber.exponent]
  | scaled f e =>
    simp only [InputNumber.value, InputNumber.mantissa, InputNumber.exponent, seed]
    congr 1
    by_cases he : e < 0
    · simp only [he, ↓reduceIte]
      rw [show -e = (e.natAbs : ℤ) by omega, zpow_natCast]
    · simp only [he, ↓reduceIte]
      rw [show -e = -(e.natAbs : ℤ) by omega, zpow_neg, zpow_natCast, one_div, inv_pow]

theorem bits_cases (q : InputNumber) :
    q.bits = 0 ∨ (q.bits = q.exponent.natAbs.size) := by
  cases q with
  | binary v => simp [InputNumber.bits]
  | scaled f e =>
    simp only [InputNumber.bits, InputNumber.exponent]
    split_ifs <;> simp

theorem value_of_bits_eq_zero (q : InputNumber) (h : q.bits = 0) : q.value = q.mantissa := by
  cases q with
  | binary v => rfl
  | scaled f e =>
    simp only [InputNumber.bits] at h
    simp only [InputNumber.value, InputNumber.mantissa]
    split_ifs at h with hf
    · simp [hf]
    · have : e = 0 := by simpa [Nat.size_eq_zero] using h
      simp [this]

/-- The canonical values of the auxiliary coordinates: the squared powers and the
partial products. -/
noncomputable def auxValue (q : InputNumber) (l : ℕ) (kind : Fin 2) : ℝ :=
  if kind = 0 then ((seed q : ℚ) : ℝ) ^ (2 ^ l)
  else ((seed q : ℚ) : ℝ) ^ (q.exponent.natAbs % 2 ^ (l + 1))

theorem mod_two_pow_succ' (N l : ℕ) :
    N % 2 ^ (l + 1) = N % 2 ^ l + (if N.testBit l then 2 ^ l else 0) := by
  rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
  cases N.testBit l <;> simp

theorem realize_numberMatrix_iff {n : ℕ} (q : InputNumber) (out : Fin n)
    (aux : Fin q.bits → Fin 2 → Fin n) (v : Fin n → ℝ) :
    (GameInput.numberMatrix q out aux).realize v ↔
      v out = (q.value : ℝ) ∧ ∀ l kind, v (aux l kind) = auxValue q l.val kind := by
  unfold GameInput.numberMatrix
  by_cases hb : 0 < q.bits
  swap
  · have h0 : q.bits = 0 := by omega
    simp only [hb, ↓reduceDIte, QFMatrix.realize, eq, Comparison.realize, realize_var,
      realize_constant,
      value_of_bits_eq_zero q h0]
    constructor
    · intro h; exact ⟨h, fun l => absurd l.isLt (by omega)⟩
    · exact fun h => h.1
  simp only [hb, ↓reduceDIte]
  have hN : q.bits = q.exponent.natAbs.size := (bits_cases q).resolve_left hb.ne'
  set N := q.exponent.natAbs with hNdef
  set σ : ℝ := ((seed q : ℚ) : ℝ) with hσ
  have hseed : (((if q.exponent < 0 then (2 : ℚ) else 1 / 2 : ℚ)) : ℝ) = σ := rfl
  have hval : (q.value : ℝ) = (q.mantissa : ℝ) * σ ^ (N % 2 ^ q.bits) := by
    rw [hN, Nat.mod_eq_of_lt (Nat.lt_size_self _), value_eq_seed]
    push_cast; rfl
  have hA0 : ∀ l : Fin q.bits, auxValue q l.val 0 = σ ^ (2 ^ l.val) := fun l => by
    simp [auxValue, hσ]
  have hA1 : ∀ l : Fin q.bits, auxValue q l.val 1 = σ ^ (N % 2 ^ (l.val + 1)) := fun l => by
    simp [auxValue, hσ, hNdef]
  simp only [QFMatrix.realize, eq, Comparison.realize, realize_var, realize_monomial,
    realize_allOf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, apply_dite (QFMatrix.realize v), realize_constant, hseed,
    Rat.cast_one, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    apply_ite (List.map v), apply_ite List.prod]
  have hfin2 : ∀ kind : Fin 2, kind = 0 ∨ kind = 1 := fun kind => by fin_cases kind <;> simp
  constructor
  · rintro ⟨hout, hrows⟩
    have key : ∀ m (hm : m < q.bits), v (aux ⟨m, hm⟩ 0) = σ ^ (2 ^ m) ∧
        v (aux ⟨m, hm⟩ 1) = σ ^ (N % 2 ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h := hrows ⟨0, hm⟩
        simp only [lt_irrefl, ↓reduceDIte] at h
        rw [h.2, h.1, mod_two_pow_succ']
        refine ⟨by simp, ?_⟩
        split_ifs <;> simp [Nat.mod_one]
      | succ m ih =>
        intro hm
        have h := hrows ⟨m + 1, hm⟩
        have hp := ih (by omega)
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at h
        rw [h.1, hp.1]
        refine ⟨by rw [← pow_two, ← pow_mul, pow_succ], ?_⟩
        rw [h.2, hp.2, h.1, hp.1, mod_two_pow_succ' N (m + 1)]
        split_ifs
        · ring
        · simp
    refine ⟨?_, fun l kind => ?_⟩
    · rw [hout, (key _ _).2, hval, Nat.sub_add_cancel hb]
    · rcases hfin2 kind with rfl | rfl
      · rw [hA0, (key l.val l.isLt).1]
      · rw [hA1, (key l.val l.isLt).2]
  · rintro ⟨hout, hl⟩
    have h0 : ∀ m (hm : m < q.bits), v (aux ⟨m, hm⟩ 0) = σ ^ (2 ^ m) := fun m hm => by
      rw [hl ⟨m, hm⟩ 0, hA0]
    have h1 : ∀ m (hm : m < q.bits), v (aux ⟨m, hm⟩ 1) = σ ^ (N % 2 ^ (m + 1)) := fun m hm => by
      rw [hl ⟨m, hm⟩ 1, hA1]
    refine ⟨?_, fun ⟨m, hm⟩ => ?_⟩
    · rw [hout, h1, hval, Nat.sub_add_cancel hb]
    · rcases m with _ | m
      · simp only [lt_irrefl, ↓reduceDIte]
        rw [h0, h1, mod_two_pow_succ']
        refine ⟨by simp, ?_⟩
        split_ifs <;> simp [Nat.mod_one]
      · simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [h0, h0, h1, h1, mod_two_pow_succ' N (m + 1)]
        refine ⟨by rw [← pow_two, ← pow_mul, pow_succ], ?_⟩
        split_ifs
        · ring
        · simp

theorem degree_numberMatrix {n : ℕ} (q : InputNumber) (out : Fin n)
    (aux : Fin q.bits → Fin 2 → Fin n) : (GameInput.numberMatrix q out aux).degree ≤ 2 := by
  unfold GameInput.numberMatrix
  by_cases hb : 0 < q.bits
  · simp only [hb, ↓reduceDIte, QFMatrix.degree, eq, max_le_iff]
    refine ⟨⟨by simp [SparsePoly.degree_le_iff, var, monomial],
      by simp [SparsePoly.degree_le_iff, monomial]⟩, degree_allOf_le _ _ ?_⟩
    simp only [List.mem_ofFn]
    rintro _ ⟨l, rfl⟩
    by_cases hl : 0 < l.val
    · simp only [hl, ↓reduceDIte, QFMatrix.degree, max_le_iff]
      refine ⟨⟨by simp [SparsePoly.degree_le_iff, var, monomial],
        by simp [SparsePoly.degree_le_iff, monomial]⟩,
        ⟨by simp [SparsePoly.degree_le_iff, var, monomial], ?_⟩⟩
      simp only [SparsePoly.degree_le_iff, monomial, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.length_cons]
      split_ifs <;> simp
    · simp only [hl, ↓reduceDIte, QFMatrix.degree, max_le_iff]
      refine ⟨⟨by simp [SparsePoly.degree_le_iff, var, monomial],
        by simp [SparsePoly.degree_le_iff, constant, monomial]⟩,
        ⟨by simp [SparsePoly.degree_le_iff, var, monomial], ?_⟩⟩
      simp only [SparsePoly.degree_le_iff, monomial, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq]
      split_ifs <;> simp
  · simp [hb, QFMatrix.degree, eq, SparsePoly.degree_le_iff, var, monomial, constant]

/-! ### The constant system -/

namespace Const

variable {k states actions signals rewards entries extra : ℕ}
variable (G : GameInput k states actions signals rewards entries)
variable (numbers : Fin extra → InputNumber)

theorem rawNumber_coeff (t : Fin entries) :
    G.rawNumber numbers (Fin.castAdd _ t) = (G.entry t).coeff.number := by
  simp [GameInput.rawNumber]

theorem rawNumber_reward (r : Fin rewards) :
    G.rawNumber numbers (Fin.natAdd entries (Fin.castAdd extra r)) = G.reward r := by
  simp [GameInput.rawNumber]

theorem rawNumber_extra (i : Fin extra) :
    G.rawNumber numbers (Fin.natAdd entries (Fin.natAdd rewards i)) = numbers i := by
  simp [GameInput.rawNumber]

/-- The auxiliary block of the canonical solution. -/
noncomputable def auxVal (z : Σ j : Fin (entries + (rewards + extra)),
    Fin ((G.rawNumber numbers j).bits * 2)) : ℝ :=
  auxValue (G.rawNumber numbers z.1) (finProdFinEquiv.symm z.2).1.val (finProdFinEquiv.symm z.2).2

/-- The canonical solution of `𝒞_G`. -/
noncomputable def canonical : Fin (G.constantWidth numbers) → ℝ :=
  Fin.append (fun t => (G.probability t : ℝ))
    (Fin.append (fun j => ((G.rawNumber numbers j).value : ℝ))
      (fun z => Const.auxVal G numbers (finSigmaFinEquiv.symm z)))

theorem canonical_prob (t : Fin entries) :
    Const.canonical G numbers (G.probIndex numbers t) = G.probability t := by
  simp [Const.canonical, GameInput.probIndex]

theorem canonical_raw (j : Fin (entries + (rewards + extra))) :
    Const.canonical G numbers (G.rawIndex numbers j) = (G.rawNumber numbers j).value := by
  simp [Const.canonical, GameInput.rawIndex]

theorem canonical_aux (j : Fin (entries + (rewards + extra)))
    (l : Fin (G.rawNumber numbers j).bits) (kind : Fin 2) :
    Const.canonical G numbers (G.auxIndex numbers j l kind) =
      auxValue (G.rawNumber numbers j) l.val kind := by
  simp only [Const.canonical, GameInput.auxIndex, Fin.append_right]
  erw [Fin.append_right]
  simp only [Const.auxVal]
  rw [Equiv.symm_apply_apply]
  simp

theorem realize_constantMatrix_iff (c : Fin (G.constantWidth numbers) → ℝ) :
    (G.constantMatrix numbers).realize c ↔
      (∀ j, (GameInput.numberMatrix (G.rawNumber numbers j) (G.rawIndex numbers j)
        (G.auxIndex numbers j)).realize c) ∧
      ∀ t, ((G.row (G.entry t).source (G.entry t).action).map fun u =>
        c (G.probIndex numbers t) * c (G.coeffIndex numbers u)).sum =
          c (G.coeffIndex numbers t) := by
  simp only [GameInput.constantMatrix, QFMatrix.realize, realize_allOf, List.mem_ofFn,
    forall_exists_index,
    forall_apply_eq_imp_iff, eq, Comparison.realize, realize_sum, List.map_map,
    Function.comp_def, realize_monomial, realize_var, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Rat.cast_one, one_mul]

theorem coeff_of_realize (c : Fin (G.constantWidth numbers) → ℝ)
    (h : (G.constantMatrix numbers).realize c) (t : Fin entries) :
    c (G.coeffIndex numbers t) = ((G.entry t).coeff.number.value : ℝ) := by
  have := (((realize_numberMatrix_iff _ _ _ c).mp
    (((Const.realize_constantMatrix_iff G numbers c).mp h).1 (Fin.castAdd _ t))).1)
  rw [rawNumber_coeff] at this
  exact this

theorem eq_canonical (hv : G.Valid) (c : Fin (G.constantWidth numbers) → ℝ)
    (h : (G.constantMatrix numbers).realize c) : c = Const.canonical G numbers := by
  have h' := (Const.realize_constantMatrix_iff G numbers c).mp h
  have hraw := fun j => (realize_numberMatrix_iff _ _ _ c).mp (h'.1 j)
  funext i
  refine Fin.addCases (fun t => ?_) (fun i => Fin.addCases (fun j => ?_) (fun z => ?_) i) i
  · -- normalised probabilities
    have hn := h'.2 t
    change c (G.probIndex numbers t) = Const.canonical G numbers (G.probIndex numbers t)
    rw [Const.canonical_prob]
    simp only [coeff_of_realize G numbers c h] at hn
    rw [List.sum_map_mul_left] at hn
    have hpos := hv.2.1 (G.entry t).source (G.entry t).action
    have hmass : ((G.row (G.entry t).source (G.entry t).action).map
        fun u => ((G.entry u).coeff.number.value : ℝ)).sum =
          (G.rowMass (G.entry t).source (G.entry t).action : ℝ) := by
      simp [GameInput.rowMass, Rat.cast_list_sum, List.map_map, Function.comp_def]
    rw [hmass] at hn
    simp only [GameInput.probability, Rat.cast_div]
    rw [← hn, mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]
  · change c (G.rawIndex numbers j) = Const.canonical G numbers (G.rawIndex numbers j)
    rw [Const.canonical_raw, (hraw j).1]
  · obtain ⟨⟨j, p⟩, rfl⟩ := finSigmaFinEquiv.surjective z
    obtain ⟨⟨l, kind⟩, rfl⟩ := finProdFinEquiv.surjective p
    change c (G.auxIndex numbers j l kind) = Const.canonical G numbers (G.auxIndex numbers j l kind)
    rw [Const.canonical_aux, (hraw j).2]

theorem realize_canonical (hv : G.Valid) : (G.constantMatrix numbers).realize
    (Const.canonical G numbers) := by
  rw [Const.realize_constantMatrix_iff]
  refine ⟨fun j => (realize_numberMatrix_iff _ _ _ _).mpr
    ⟨Const.canonical_raw G numbers j, fun l kind => Const.canonical_aux G numbers j l kind⟩,
    fun t => ?_⟩
  have hc : ∀ u, Const.canonical G numbers (G.coeffIndex numbers u) =
      ((G.entry u).coeff.number.value : ℝ) := fun u => by
    rw [GameInput.coeffIndex, Const.canonical_raw, Const.rawNumber_coeff]
  simp only [hc, Const.canonical_prob, List.sum_map_mul_left]
  have hmass : ((G.row (G.entry t).source (G.entry t).action).map
      fun u => ((G.entry u).coeff.number.value : ℝ)).sum =
        (G.rowMass (G.entry t).source (G.entry t).action : ℝ) := by
    simp [GameInput.rowMass, Rat.cast_list_sum, List.map_map, Function.comp_def]
  have hpos := hv.2.1 (G.entry t).source (G.entry t).action
  rw [hmass]
  simp only [GameInput.probability, Rat.cast_div]
  rw [div_mul_cancel₀ _ (by exact_mod_cast hpos.ne')]

theorem degree_constantMatrix : (G.constantMatrix numbers).degree ≤ 2 := by
  simp only [GameInput.constantMatrix, QFMatrix.degree, max_le_iff]
  refine ⟨degree_allOf_le _ _ ?_, degree_allOf_le _ _ ?_⟩
  · simp only [List.mem_ofFn]
    rintro _ ⟨j, rfl⟩
    exact degree_numberMatrix _ _ _
  · simp only [List.mem_ofFn]
    rintro _ ⟨t, rfl⟩
    simp only [QFMatrix.degree, eq, max_le_iff]
    refine ⟨?_, by simp [SparsePoly.degree_le_iff, var, monomial]⟩
    simp only [SparsePoly.degree_le_iff, sum, monomial, List.mem_flatMap, List.mem_map]
    rintro _ ⟨_, ⟨u, _, rfl⟩, hterm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    subst hterm
    simp

end Const

theorem exFO_constants : Statements.exFO_constants_stmt := by
  intro k states actions signals rewards entries extra G numbers hv
  refine ⟨⟨Const.canonical G numbers, Const.realize_canonical G numbers hv,
    fun c hc => Const.eq_canonical G numbers hv c hc⟩, fun c hc => ?_,
    Const.degree_constantMatrix G numbers⟩
  obtain rfl := Const.eq_canonical G numbers hv c hc
  refine ⟨fun t => Const.canonical_prob G numbers t, fun t => ?_, fun r => ?_, fun i => ?_⟩
  · rw [GameInput.coeffIndex, Const.canonical_raw, Const.rawNumber_coeff]
  · rw [GameInput.rewardIndex, Const.canonical_raw, Const.rawNumber_reward]
  · rw [GameInput.extraIndex, Const.canonical_raw, Const.rawNumber_extra]

/-! ### Size -/

theorem le_sum_ofFn {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : f i ≤ (List.ofFn f).sum := by
  rw [List.sum_ofFn]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem card_le_sum_ofFn {m : ℕ} (f : Fin m → ℕ) (h : ∀ i, 1 ≤ f i) : m ≤ (List.ofFn f).sum := by
  rw [List.sum_ofFn]
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => h i

/-- Coefficient bits of the mantissa. -/
def mantissaSize (q : InputNumber) : ℕ := q.mantissa.num.natAbs.size + q.mantissa.den.size

theorem bits_le_bitSize (q : InputNumber) : q.bits ≤ q.bitSize := by
  cases q with
  | binary v => simp [InputNumber.bits]
  | scaled f e =>
    simp only [InputNumber.bits, InputNumber.bitSize]
    split_ifs <;> omega

theorem mantissaSize_le_bitSize (q : InputNumber) : mantissaSize q ≤ q.bitSize := by
  cases q <;> simp only [mantissaSize, InputNumber.mantissa, InputNumber.bitSize] <;> omega

theorem coeff_bits_le (c : ANRCoeff) :
    c.number.bits ≤ c.bitSize ∧ mantissaSize c.number ≤ c.bitSize := by
  cases c with
  | zero =>
    simp [ANRCoeff.number, InputNumber.bits, mantissaSize, InputNumber.mantissa,
      ANRCoeff.bitSize]
  | positive f e =>
    simp only [ANRCoeff.number, InputNumber.bits, mantissaSize, InputNumber.mantissa,
      ANRCoeff.bitSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.size_one]
    constructor
    · split_ifs <;> omega
    · omega

theorem size_monomial_le {W : ℕ} (c : ℚ) (xs : List (Fin W)) :
    (monomial c xs).size ≤ 4 + (c.num.natAbs.size + c.den.size) + xs.length * (1 + W) := by
  simp only [monomial, SparsePoly.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := sum_map_le xs (fun i => 1 + i.val.size) (1 + W) (fun i _ => by
    have := size_le_self' i.val; have := i.isLt; omega)
  omega

theorem size_sum_le {W : ℕ} (ps : List (SparsePoly W)) :
    (sum ps).size ≤ 1 + (ps.map SparsePoly.size).sum := by
  induction ps with
  | nil => simp [sum, SparsePoly.size]
  | cons p ps ih =>
    simp only [sum, SparsePoly.size, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem size_var_le {W : ℕ} (x : Fin W) : (var x).size ≤ 8 + W := by
  rw [size_var]; have := size_le_self' x.val; have := x.isLt; omega

theorem size_numberMatrix_le {W : ℕ} (q : InputNumber) (out : Fin W)
    (aux : Fin q.bits → Fin 2 → Fin W) :
    (GameInput.numberMatrix q out aux).size ≤
      30 + 3 * W + mantissaSize q + q.bits * (60 + 6 * W) := by
  unfold GameInput.numberMatrix
  by_cases hb : 0 < q.bits
  · simp only [hb, ↓reduceDIte, QFMatrix.size, eq]
    have h0 := size_var_le out
    have h1 := size_monomial_le q.mantissa [aux ⟨q.bits - 1, by omega⟩ 1]
    refine (Nat.add_le_add_left (size_allOf_ofFn_le _ (59 + 6 * W) fun l => ?_) _).trans ?_
    · by_cases hl : 0 < l.val
      · simp only [hl, ↓reduceDIte, QFMatrix.size]
        have := size_var_le (aux l 0)
        have := size_var_le (aux l 1)
        have := size_monomial_le (1 : ℚ) [aux ⟨l.val - 1, by omega⟩ 0, aux ⟨l.val - 1, by omega⟩ 0]
        have := size_monomial_le (1 : ℚ) (aux ⟨l.val - 1, by omega⟩ 1 ::
          if q.exponent.natAbs.testBit l.val then [aux l 0] else [])
        have hlen : (aux ⟨l.val - 1, by omega⟩ 1 ::
          if q.exponent.natAbs.testBit l.val then [aux l 0] else []).length ≤ 2 := by
          split_ifs <;> simp
        simp only [List.length_cons, List.length_nil, Rat.num_one, Int.natAbs_one, Nat.size_one,
          Rat.den_one] at *
        nlinarith
      · simp only [hl, ↓reduceDIte, QFMatrix.size]
        have := size_var_le (aux l 0)
        have := size_var_le (aux l 1)
        have hs : (if q.exponent < 0 then (2 : ℚ) else 1 / 2).num.natAbs.size +
            (if q.exponent < 0 then (2 : ℚ) else 1 / 2).den.size = 3 := by
          split_ifs <;> decide +kernel
        have := size_monomial_le (W := W) (if q.exponent < 0 then (2 : ℚ) else 1 / 2) []
        have := size_monomial_le (1 : ℚ)
          (if q.exponent.natAbs.testBit l.val then [aux l 0] else [])
        have hlen : (if q.exponent.natAbs.testBit l.val then [aux l 0] else []).length ≤ 1 := by
          split_ifs <;> simp
        simp only [constant, List.length_nil, Rat.num_one, Int.natAbs_one, Nat.size_one,
          Rat.den_one, hs, zero_mul] at *
        nlinarith
    · simp only [mantissaSize] at *
      simp only [List.length_cons, List.length_nil] at h1
      nlinarith
  · simp only [hb, ↓reduceDIte, QFMatrix.size, eq]
    have := size_var_le out
    have := size_monomial_le (W := W) q.mantissa []
    simp only [constant, mantissaSize, List.length_nil, zero_mul] at *
    omega

namespace Const

variable {k states actions signals rewards entries extra : ℕ}
variable (G : GameInput k states actions signals rewards entries)
variable (numbers : Fin extra → InputNumber)

theorem row_length_le (v : Fin states) (a : Fin k → Fin actions) :
    (G.row v a).length ≤ entries := by
  unfold GameInput.row
  exact (List.length_filter_le _ _).trans (by simp)

theorem input_bounds :
    entries + (rewards + extra) ≤ G.inputSize (fun _ => 0) numbers ∧
    ∀ j, (G.rawNumber numbers j).bits ≤ G.inputSize (fun _ => 0) numbers ∧
      mantissaSize (G.rawNumber numbers j) ≤ G.inputSize (fun _ => 0) numbers := by
  have hextra := card_le_sum_ofFn (fun i => (numbers i).bitSize) (fun i => by
    cases numbers i <;> simp [InputNumber.bitSize] <;> omega)
  unfold GameInput.inputSize GameInput.gameSize
  refine ⟨by omega, fun j => ?_⟩
  refine Fin.addCases (fun t => ?_) (fun j => Fin.addCases (fun r => ?_) (fun i => ?_) j) j
  · rw [rawNumber_coeff]
    have h1 := coeff_bits_le (G.entry t).coeff
    have h2 := le_sum_ofFn (fun t => 1 + 2 * (1 + states.size) +
      k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize) t
    omega
  · rw [rawNumber_reward]
    have h1 := bits_le_bitSize (G.reward r)
    have h1' := mantissaSize_le_bitSize (G.reward r)
    have h2 := le_sum_ofFn (fun r => (G.reward r).bitSize) r
    omega
  · rw [rawNumber_extra]
    have h1 := bits_le_bitSize (numbers i)
    have h1' := mantissaSize_le_bitSize (numbers i)
    have h2 := le_sum_ofFn (fun i => (numbers i).bitSize) i
    omega

theorem width_le :
    G.constantWidth numbers ≤ 3 * (G.inputSize (fun _ => 0) numbers + 1) ^ 2 := by
  obtain ⟨hR, hj⟩ := input_bounds G numbers
  set n := G.inputSize (fun _ => 0) numbers
  have hraw : G.rawWidth numbers ≤ (entries + (rewards + extra)) * (2 * n) := by
    unfold GameInput.rawWidth
    calc ∑ j, (G.rawNumber numbers j).bits * 2 ≤ ∑ _j : Fin (entries + (rewards + extra)), 2 * n :=
          Finset.sum_le_sum fun j _ => by have := (hj j).1; omega
      _ = _ := by simp
  unfold GameInput.constantWidth
  have : (entries + (rewards + extra)) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right _ hR
  nlinarith

theorem size_le :
    (G.constantMatrix numbers).size ≤ 15625 * (G.inputSize (fun _ => 0) numbers + 1) ^ 6 := by
  obtain ⟨hR, hj⟩ := input_bounds G numbers
  have hW := width_le G numbers
  set n := G.inputSize (fun _ => 0) numbers
  set W := G.constantWidth numbers
  set Y := W + n + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hB1 : ∀ j, (GameInput.numberMatrix (G.rawNumber numbers j) (G.rawIndex numbers j)
      (G.auxIndex numbers j)).size ≤ 100 * Y ^ 2 := by
    intro j
    have := size_numberMatrix_le (G.rawNumber numbers j) (G.rawIndex numbers j)
      (G.auxIndex numbers j)
    have h1 := (hj j).1
    have h2 := (hj j).2
    have : (G.rawNumber numbers j).bits * (60 + 6 * W) ≤ n * (60 + 6 * W) :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  have hB2 : ∀ t : Fin entries,
      (eq (sum ((G.row (G.entry t).source (G.entry t).action).map fun u =>
        monomial 1 [G.probIndex numbers t, G.coeffIndex numbers u]))
        (var (G.coeffIndex numbers t))).size ≤ 20 * Y ^ 2 := by
    intro t
    simp only [eq, QFMatrix.size]
    have h1 := size_sum_le ((G.row (G.entry t).source (G.entry t).action).map fun u =>
        monomial 1 [G.probIndex numbers t, G.coeffIndex numbers u])
    have h2 := sum_map_le ((G.row (G.entry t).source (G.entry t).action).map fun u =>
        monomial (1 : ℚ) [G.probIndex numbers t, G.coeffIndex numbers u]) SparsePoly.size
        (6 + 2 * (1 + W)) (by
          intro p hp
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
          have := size_monomial_le (1 : ℚ) [G.probIndex numbers t, G.coeffIndex numbers u]
          simpa using this)
    have h3 := size_var_le (G.coeffIndex numbers t)
    have h4 := row_length_le G (G.entry t).source (G.entry t).action
    simp only [List.length_map] at h2
    have h5 : (G.row (G.entry t).source (G.entry t).action).length * (6 + 2 * (1 + W)) ≤
        n * (6 + 2 * (1 + W)) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hA := size_allOf_ofFn_le _ _ hB1
  have hB := size_allOf_ofFn_le _ _ hB2
  have hA' := bound_step (c := 100) (j := 2) (le_refl _)
    (show entries + (rewards + extra) ≤ Y by omega) hY1
  have hB' := bound_step (c := 20) (j := 2) (le_refl _) (show entries ≤ Y by omega) hY1
  have hYle : Y ≤ 5 * (n + 1) ^ 2 := by nlinarith
  have hY3 : Y ^ 3 ≤ 125 * (n + 1) ^ 6 := by
    calc Y ^ 3 ≤ (5 * (n + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hYle 3
      _ = 125 * (n + 1) ^ 6 := by rw [mul_pow, ← pow_mul]; norm_num
  have h1 : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY1
  simp only [GameInput.constantMatrix, QFMatrix.size]
  nlinarith

end Const

theorem exFO_constants_size : Statements.exFO_constants_size_stmt := by
  refine ⟨15625, 6, fun k states actions signals rewards entries extra G numbers =>
    ⟨(Const.width_le G numbers).trans ?_, Const.size_le G numbers⟩⟩
  have : 1 ≤ (G.inputSize (fun _ => 0) numbers + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h : (G.inputSize (fun _ => 0) numbers + 1) ^ 6 =
      (G.inputSize (fun _ => 0) numbers + 1) ^ 2 * (G.inputSize (fun _ => 0) numbers + 1) ^ 4 := by
    rw [← pow_add]
  rw [h]
  nlinarith

end FMS.Sec6

end
