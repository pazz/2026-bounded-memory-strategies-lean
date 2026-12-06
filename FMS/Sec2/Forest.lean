module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The forest expansion of killed determinants (Lemma 7.9)

For a matrix `P : Matrix S S ℝ` whose rows sum to `1` on an *interior* `p : S → Prop`, the
*killed matrix* is `K = I - P[p,p]` (`killedMatrix`). Expanding each row of `K` as
`∑ⱼ P(i,j) (eᵢ - [j interior] eⱼ)` (`det_eq_sum_choices`, multilinearity of `det`) writes

* `det K = ∑_{f : p → S} (∏ᵢ P(i, f i)) · det V_f` (`det_killedMatrix`) and
* `cramer K b x = ∑_f (∏ᵢ P(i, f i)) · det V_f · h_f(x)` (`cramer_killedMatrix`) for the
  right-hand side `bᵢ = ∑ⱼ P(i,j) [j boundary] g(j)`,

where `V_f = choiceMatrix p f` is the matrix of the deterministic choice `f` of one successor
per interior state and `h_f = exitValue p f g` is the boundary value at the exit point of the
orbit of `f` (zero on a non-exiting orbit). `det V_f ∈ {0, 1}` (`det_choiceMatrix_nonneg`), so
both are polynomials with nonnegative coefficients, of degree `card p`, in the entries of `P`
(the forest formula, [Sol2003, Lemma 2], [Freidlin–Wentzell, Lemma 6.3.3]).
`det K > 0` when every interior state reaches the boundary (`det_killedMatrix_pos`, by the
maximum principle `le_zero_of_harmonic`). `sum_prod_le_pow` is the elementary comparison of
such polynomials under a relative perturbation of the entries [Sol2003, Lemma 7].
-/

@[expose] public section

namespace FMS.MarkovChain

open Matrix Finset

/-! ### Multilinear row expansion -/

section RowExpansion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Row expansion.** If row `i` of `A` is `∑ⱼ a(i,j) • R(i,j)`, then
`det A = ∑_f (∏ᵢ a(i, f i)) · det (fun i => R(i, f i))`. -/
theorem det_eq_sum_choices (A : Matrix ι ι ℝ) (a : ι → κ → ℝ) (R : ι → κ → ι → ℝ)
    (h : ∀ i, A i = ∑ j, a i j • R i j) :
    A.det = ∑ f : ι → κ, (∏ i, a i (f i)) * (Matrix.of fun i => R i (f i)).det := by
  have hA : A = fun i => ∑ j, a i j • R i j := funext h
  rw [hA]
  change (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap
    (fun i => ∑ j, a i j • R i j) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

end RowExpansion

/-- If `A *ᵥ v = b` then `cramer A b = det A • v` (also when `A` is singular). -/
theorem cramer_eq_det_smul_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v b : ι → ℝ} (h : A *ᵥ v = b) : A.cramer b = A.det • v := by
  rw [cramer_eq_adjugate_mulVec, ← h, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-! ### Deterministic choices -/

section Choice

variable {S : Type*} [Fintype S] [DecidableEq S] (p : S → Prop) [DecidablePred p]

/-- The killed matrix `I - P[p,p]` on the interior `p`. -/
def killedMatrix (P : Matrix S S ℝ) : Matrix {x // p x} {x // p x} ℝ :=
  Matrix.of fun i k => (if i = k then 1 else 0) - P i k

/-- The killed matrix of the deterministic choice `f` of a successor for each interior state:
row `i` is `eᵢ - [f i interior] e_{f i}`. -/
def choiceMatrix (f : {x // p x} → S) : Matrix {x // p x} {x // p x} ℝ :=
  Matrix.of fun i k => (if i = k then 1 else 0) - (if f i = k.val then 1 else 0)

/-- The choice `f` extended by the identity on the boundary. -/
def succExt (f : {x // p x} → S) (s : S) : S := if h : p s then f ⟨s, h⟩ else s

/-- The orbit of `s` under `f` reaches the boundary. -/
def Exits (f : {x // p x} → S) (s : S) : Prop := ∃ n, ¬ p ((succExt p f)^[n] s)

open Classical in
/-- The boundary value `g` at the exit point of the orbit of `s` under `f`; zero if the orbit
never exits. -/
noncomputable def exitValue (f : {x // p x} → S) (g : S → ℝ) (s : S) : ℝ :=
  if h : Exits p f s then g ((succExt p f)^[Nat.find h] s) else 0

variable {p}

theorem succExt_of_not {f : {x // p x} → S} {s : S} (h : ¬ p s) : succExt p f s = s := by
  simp [succExt, h]

theorem succExt_of_p {f : {x // p x} → S} {s : S} (h : p s) : succExt p f s = f ⟨s, h⟩ := by
  simp [succExt, h]

theorem iterate_succExt_of_not {f : {x // p x} → S} {s : S} (h : ¬ p s) (n : ℕ) :
    (succExt p f)^[n] s = s :=
  Function.iterate_fixed (succExt_of_not h) n

/-- Once the orbit has left the interior it stays put. -/
theorem iterate_succExt_eq {f : {x // p x} → S} {s : S} {a b : ℕ}
    (ha : ¬ p ((succExt p f)^[a] s)) (hab : a ≤ b) :
    (succExt p f)^[b] s = (succExt p f)^[a] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply, iterate_succExt_of_not ha]

theorem iterate_succExt_exit_unique {f : {x // p x} → S} {s : S} {a b : ℕ}
    (ha : ¬ p ((succExt p f)^[a] s)) (hb : ¬ p ((succExt p f)^[b] s)) :
    (succExt p f)^[a] s = (succExt p f)^[b] s := by
  rcases le_total a b with h | h
  · exact (iterate_succExt_eq ha h).symm
  · exact iterate_succExt_eq hb h

theorem exitValue_eq {f : {x // p x} → S} (g : S → ℝ) {s : S} {n : ℕ}
    (h : ¬ p ((succExt p f)^[n] s)) : exitValue p f g s = g ((succExt p f)^[n] s) := by
  classical
  have hex : Exits p f s := ⟨n, h⟩
  simp only [exitValue, hex, ↓reduceDIte]
  rw [iterate_succExt_exit_unique (Nat.find_spec hex) h]

theorem exits_iff_succ {f : {x // p x} → S} {s : S} (hs : p s) :
    Exits p f s ↔ Exits p f (f ⟨s, hs⟩) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hs hn
    | succ n =>
      refine ⟨n, ?_⟩
      rwa [Function.iterate_succ_apply, succExt_of_p hs] at hn
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rwa [Function.iterate_succ_apply, succExt_of_p hs]

theorem exitValue_succ {f : {x // p x} → S} (g : S → ℝ) {s : S} (hs : p s) :
    exitValue p f g s = exitValue p f g (f ⟨s, hs⟩) := by
  classical
  by_cases hex : Exits p f s
  · obtain ⟨n, hn⟩ := (exits_iff_succ hs).1 hex
    have hn' : ¬ p ((succExt p f)^[n + 1] s) := by
      rwa [Function.iterate_succ_apply, succExt_of_p hs]
    rw [exitValue_eq g hn', exitValue_eq g hn, Function.iterate_succ_apply, succExt_of_p hs]
  · have hex' : ¬ Exits p f (f ⟨s, hs⟩) := fun h => hex ((exits_iff_succ hs).2 h)
    simp only [exitValue, hex, hex', ↓reduceDIte]

theorem exitValue_nonneg {f : {x // p x} → S} {g : S → ℝ} (hg : ∀ s, 0 ≤ g s) (s : S) :
    0 ≤ exitValue p f g s := by
  unfold exitValue
  split_ifs
  · exact hg _
  · exact le_rfl

/-- A sum over `S` of a function supported on the interior is a sum over the interior. -/
theorem sum_dite_subtype {β : Type*} [AddCommMonoid β] (F : {x // p x} → β) :
    ∑ j : S, (if h : p j then F ⟨j, h⟩ else 0) = ∑ k : {x // p x}, F k := by
  set f : S → β := fun j => if h : p j then F ⟨j, h⟩ else 0
  calc ∑ j, f j = ∑ j ∈ univ.filter p, f j :=
        (Finset.sum_filter_of_ne fun j _ h => by_contra fun hp => h (by simp [f, hp])).symm
    _ = ∑ a : {x // p x}, f a := Finset.sum_subtype _ (by simp) _
    _ = ∑ k : {x // p x}, F k := Finset.sum_congr rfl fun k _ => by simp [f, k.2]

/-- `(V_f h)(i) = h(i) - [f i interior] h(f i)`. -/
theorem choiceMatrix_mulVec (f : {x // p x} → S) (v : {x // p x} → ℝ) (i : {x // p x}) :
    (choiceMatrix p f *ᵥ v) i = v i - (if h : p (f i) then v ⟨f i, h⟩ else 0) := by
  simp only [mulVec, dotProduct, choiceMatrix, of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨f i, h⟩]
    · simp
    · intro k hk
      exact ite_eq_right_iff.2 fun hfk => absurd (Subtype.ext hfk.symm) hk
  · refine Finset.sum_eq_zero fun k _ => ?_
    exact ite_eq_right_iff.2 fun hfk => absurd (hfk ▸ k.2) h

/-- `V_f h_f = b_f`, where `b_f(i) = g(f i)` if `f i` is a boundary state and `0` otherwise. -/
theorem choiceMatrix_mulVec_exitValue (f : {x // p x} → S) (g : S → ℝ) :
    choiceMatrix p f *ᵥ (fun i => exitValue p f g i) =
      fun i => if p (f i) then 0 else g (f i) := by
  funext i
  rw [choiceMatrix_mulVec]
  split_ifs with h
  · rw [exitValue_succ g i.2]
    simp
  · have h1 : ¬ p ((succExt p f)^[1] i) := by
      simpa [succExt_of_p i.2] using h
    rw [exitValue_eq g h1]
    simp [succExt_of_p i.2]

/-- If some orbit of `f` never exits, `det V_f = 0`: the indicator of the non-exiting states
is in the kernel. -/
theorem det_choiceMatrix_of_not_exits {f : {x // p x} → S} {i : {x // p x}}
    (hi : ¬ Exits p f i) : (choiceMatrix p f).det = 0 := by
  classical
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun k => if Exits p f k then 0 else 1, ?_, ?_⟩
  · intro h
    have := congrFun h i
    simp [hi] at this
  · funext k
    rw [choiceMatrix_mulVec, Pi.zero_apply]
    by_cases h : p (f k)
    · have he := exits_iff_succ (f := f) k.2
      simp only [Subtype.coe_eta] at he
      simp only [h, ↓reduceDIte, ← he, sub_self]
    · have : Exits p f k := ⟨1, by simpa [succExt_of_p k.2] using h⟩
      simp [this, h]

/-- An interior fixed point of `f` never exits. -/
theorem not_exits_of_fixed {f : {x // p x} → S} {i : {x // p x}} (hfi : f i = i.val) :
    ¬ Exits p f i := by
  rintro ⟨n, hn⟩
  have hfix : succExt p f i = i := by rw [succExt_of_p i.2]; exact hfi
  rw [Function.iterate_fixed hfix] at hn
  exact hn i.2

/-- If every orbit of `f` exits, `det V_f = 1`: in the Leibniz expansion, a nonidentity
permutation with a nonzero product would strictly increase the exit time along every moved
index. -/
theorem det_choiceMatrix_of_exits {f : {x // p x} → S} (h : ∀ i : {x // p x}, Exits p f i) :
    (choiceMatrix p f).det = 1 := by
  classical
  let ρ : {x // p x} → ℕ := fun i => Nat.find (h i)
  have hρ : ∀ i k : {x // p x}, f k = i.val → ρ i < ρ k := by
    intro i k hfk
    have hk : ¬ p ((succExt p f)^[ρ k] k) := Nat.find_spec (h k)
    obtain ⟨m, hm⟩ : ∃ m, ρ k = m + 1 := by
      rcases hρk : ρ k with _ | m
      · rw [hρk] at hk; exact absurd k.2 hk
      · exact ⟨m, rfl⟩
    rw [hm, Function.iterate_succ_apply, succExt_of_p k.2, hfk] at hk
    have : ρ i ≤ m := Nat.find_min' (h i) hk
    omega
  rw [det_apply', Finset.sum_eq_single (1 : Equiv.Perm {x // p x})]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id]
    refine Finset.prod_eq_one fun i _ => ?_
    have hne : f i ≠ i.val := fun hfi => not_exits_of_fixed hfi (h i)
    simp [choiceMatrix, hne]
  · intro σ _ hσ
    by_contra hprod
    have hne := right_ne_zero_of_mul hprod
    rw [Finset.prod_ne_zero_iff] at hne
    have hle : ∀ i, ρ i ≤ ρ (σ i) := by
      intro i
      by_cases hi : σ i = i
      · rw [hi]
      · have := hne i (mem_univ _)
        simp only [choiceMatrix, of_apply, hi, ↓reduceIte, zero_sub, ne_eq, neg_eq_zero,
          ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
        exact (hρ i (σ i) this).le
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h'
      exact hσ (Equiv.ext fun i => by_contra fun hi => h' ⟨i, hi⟩)
    have hlt : ∑ i, ρ i < ∑ i, ρ (σ i) := by
      refine Finset.sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ _, ?_⟩
      have := hne i (mem_univ _)
      simp only [choiceMatrix, of_apply, hi, ↓reduceIte, zero_sub, ne_eq, neg_eq_zero,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
      exact hρ i (σ i) this
    rw [Equiv.sum_comp σ ρ] at hlt
    exact lt_irrefl _ hlt
  · simp

theorem det_choiceMatrix_nonneg (f : {x // p x} → S) : 0 ≤ (choiceMatrix p f).det := by
  by_cases h : ∀ i : {x // p x}, Exits p f i
  · rw [det_choiceMatrix_of_exits h]; exact zero_le_one
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [det_choiceMatrix_of_not_exits hi]

/-! ### The forest expansion of the killed matrix -/

variable (P : Matrix S S ℝ)

/-- **Forest expansion of the killed determinant**:
`det (I - P[p,p]) = ∑_f det V_f · ∏ᵢ P(i, f i)`. -/
theorem det_killedMatrix (hrow : ∀ i, p i → ∑ j, P i j = 1) :
    (killedMatrix p P).det =
      ∑ f : {x // p x} → S, (choiceMatrix p f).det * ∏ i : {x // p x}, P i (f i) := by
  rw [det_eq_sum_choices _ (fun (i : {x // p x}) (j : S) => P i j)
    (fun (i : {x // p x}) (j : S) (k : {x // p x}) =>
      (if i = k then 1 else 0) - (if j = k.val then 1 else 0))]
  · exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  · intro i
    funext k
    simp only [killedMatrix, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hrow _ i.2, one_mul]
    simp

/-- **Forest expansion of the Cramer numerator** for the boundary data `g`:
`cramer (I - P[p,p]) b x = ∑_f det V_f · h_f(x) · ∏ᵢ P(i, f i)` with
`bᵢ = ∑ⱼ P(i,j) [j boundary] g(j)`. -/
theorem cramer_killedMatrix (hrow : ∀ i, p i → ∑ j, P i j = 1) (g : S → ℝ) (x : {x // p x}) :
    (killedMatrix p P).cramer (fun i => ∑ j, P i j * (if p j then 0 else g j)) x =
      ∑ f : {x // p x} → S,
        ((choiceMatrix p f).det * exitValue p f g x) * ∏ i : {x // p x}, P i (f i) := by
  rw [cramer_apply, det_eq_sum_choices _ (fun (i : {x // p x}) (j : S) => P i j)
    (fun (i : {x // p x}) (j : S) (k : {x // p x}) => if k = x then (if p j then 0 else g j)
      else (if i = k then 1 else 0) - (if j = k.val then 1 else 0))]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_comm]
    congr 1
    have hM : (Matrix.of fun i k => if k = x then (if p (f i) then 0 else g (f i))
        else (if i = k then 1 else 0) - (if f i = k.val then (1 : ℝ) else 0)) =
        (choiceMatrix p f).updateCol x (fun i => if p (f i) then 0 else g (f i)) := by
      ext i k
      simp [updateCol_apply, choiceMatrix]
    rw [hM, ← cramer_apply, cramer_eq_det_smul_of_mulVec_eq (choiceMatrix_mulVec_exitValue f g)]
    rfl
  · intro i
    funext k
    simp only [updateCol_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = x
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte, killedMatrix, of_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hrow _ i.2, one_mul]
      simp

/-! ### Positivity of the killed determinant -/

/-- **Maximum principle.** A function that is harmonic on the interior `p`, nonpositive on the
boundary, where every interior state reaches the boundary, is nonpositive. -/
theorem le_zero_of_harmonic {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, p i → ∑ j, P i j = 1) {v : S → ℝ}
    (hharm : ∀ i, p i → v i = ∑ j, P i j * v j) (hout : ∀ i, ¬ p i → v i ≤ 0)
    (hreach : ∀ i, p i → ∃ y, ¬ p y ∧ Relation.ReflTransGen (fun a b => 0 < P a b) i y)
    (i : S) : v i ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ v ⟨i, Finset.mem_univ _⟩
  have hmpos : 0 < v m := hpos.trans_le (hm i (mem_univ _))
  have hpm : ∀ a, v a = v m → p a := fun a ha =>
    by_contra fun hna => by linarith [hout a hna]
  have hclosed : ∀ a b, v a = v m → 0 < P a b → v b = v m := by
    intro a b ha hab
    have hpa := hpm a ha
    have h1 := hharm a hpa
    by_contra hne
    have hlt : v b < v m := lt_of_le_of_ne (hm b (mem_univ _)) hne
    have : ∑ j, P a j * v j < ∑ j, P a j * v m := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left (hm j (mem_univ _)) (hP a j)
      · exact ⟨b, mem_univ _, mul_lt_mul_of_pos_left hlt hab⟩
    rw [← Finset.sum_mul, hrow a hpa, one_mul, ← h1, ha] at this
    exact lt_irrefl _ this
  obtain ⟨y, hy, hpath⟩ := hreach m (hpm m rfl)
  have : v y = v m := by
    clear hy
    induction hpath with
    | refl => rfl
    | tail _ hbc ih => exact hclosed _ _ ih hbc
  exact hy (hpm y this)

/-- The killed matrix is nonsingular when every interior state reaches the boundary. -/
theorem det_killedMatrix_ne_zero (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, p i → ∑ j, P i j = 1)
    (hreach : ∀ i, p i → ∃ y, ¬ p y ∧ Relation.ReflTransGen (fun a b => 0 < P a b) i y) :
    (killedMatrix p P).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set v : S → ℝ := fun s => if h : p s then w ⟨s, h⟩ else 0 with hv
  have hsum : ∀ i (c : ℝ), ∑ j, P i j * (c * v j) = c * ∑ k : {x // p x}, P i k * w k := by
    intro i c
    rw [← sum_dite_subtype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j <;> simp [hv, hj]; ring
  have hharm : ∀ c : ℝ, ∀ i, p i → c * v i = ∑ j, P i j * (c * v j) := by
    intro c i hi
    have := congrFun hw ⟨i, hi⟩
    simp only [mulVec, dotProduct, killedMatrix, of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Pi.zero_apply] at this
    rw [hsum]
    simp only [hv, hi, ↓reduceDIte]
    rw [sub_eq_zero] at this
    rw [this]
  have hle : ∀ c : ℝ, ∀ i, c * v i ≤ 0 := fun c =>
    le_zero_of_harmonic hP hrow (hharm c) (fun i hi => by simp [hv, hi]) hreach
  apply hw0
  funext k
  have h1 := hle 1 k
  have h2 := hle (-1) k
  simp only [hv, k.2, ↓reduceDIte, Subtype.coe_eta] at h1 h2
  simp only [Pi.zero_apply]
  linarith

/-- The forest expansion has nonnegative terms, so `det (I - P[p,p]) > 0` when every interior
state reaches the boundary. -/
theorem det_killedMatrix_pos (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, p i → ∑ j, P i j = 1)
    (hreach : ∀ i, p i → ∃ y, ¬ p y ∧ Relation.ReflTransGen (fun a b => 0 < P a b) i y) :
    0 < (killedMatrix p P).det := by
  refine lt_of_le_of_ne ?_ (det_killedMatrix_ne_zero P hP hrow hreach).symm
  rw [det_killedMatrix P hrow]
  exact Finset.sum_nonneg fun f _ => mul_nonneg (det_choiceMatrix_nonneg f)
    (Finset.prod_nonneg fun i _ => hP _ _)

end Choice

/-! ### Comparison under relative perturbation -/

/-- **[Sol2003, Lemma 7], one direction.** A polynomial with nonnegative coefficients whose
monomials are products `∏ᵢ Q(i, f i)` grows by at most `L ^ card ι` when every entry does by
at most `L`. -/
theorem sum_prod_le_pow {ι κ : Type*} [Fintype ι] (s : Finset (ι → κ)) (c : (ι → κ) → ℝ)
    (hc : ∀ f, 0 ≤ c f) {Q Q' : ι → κ → ℝ} (hQ' : ∀ i j, 0 ≤ Q' i j) {L : ℝ}
    (h : ∀ i j, Q' i j ≤ L * Q i j) :
    ∑ f ∈ s, c f * ∏ i, Q' i (f i) ≤ L ^ Fintype.card ι * ∑ f ∈ s, c f * ∏ i, Q i (f i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  calc c f * ∏ i, Q' i (f i) ≤ c f * ∏ i, (L * Q i (f i)) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hQ' i (f i))
          fun i _ => h i (f i)) (hc f)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring

/-! ### The Markov chain tree theorem on a closed communicating class -/

section Tree

variable {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (q : S → Prop)
  [DecidablePred q]

/-- The tree weight `A_c = det (I - P[q ∖ {c}])` of `c` in the class `q`: by
`det_killedMatrix` it is the total weight of the spanning forests of `q ∖ {c}` directed towards
`c`, i.e. of the spanning trees of `q` directed towards `c` ([AT1989]). -/
noncomputable def treeWeight (c : S) : ℝ := (killedMatrix (fun x => q x ∧ x ≠ c) P).det

variable {P q}

theorem sum_subtype_eq_one_of_closed (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hclosed : ∀ i j, q i → 0 < P i j → q j) {i : S} (hi : q i) :
    ∑ k : {x // q x}, P i k = 1 := by
  rw [← sum_dite_subtype (p := q) (fun k => P i k), ← hrow i]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : q j
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    exact (le_antisymm (le_of_not_gt fun h => hj (hclosed i j hi h)) (hP i j)).symm

/-- On a closed communicating class, the kernel of `I - P[q,q]` consists of the constants. -/
theorem killedMatrix_kernel_const (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hclosed : ∀ i j, q i → 0 < P i j → q j)
    (hconn : ∀ i j, q i → q j → Relation.ReflTransGen (fun a b => 0 < P a b) i j)
    {w : {x // q x} → ℝ} (hw : killedMatrix q P *ᵥ w = 0) (a c : {x // q x}) : w a = w c := by
  have heq : ∀ i : {x // q x}, w i = ∑ k : {x // q x}, P i k * w k := by
    intro i
    have := congrFun hw i
    simp only [mulVec, dotProduct, killedMatrix, of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Pi.zero_apply] at this
    linarith
  have key : ∀ σ : ℝ, ∀ s, (if h : q s then σ * (w ⟨s, h⟩ - w c) else 0) ≤ 0 := by
    intro σ
    refine le_zero_of_harmonic (p := fun x => q x ∧ x ≠ c.val) hP (fun i _ => hrow i)
      ?_ ?_ ?_
    · rintro i ⟨hi, -⟩
      simp only [mul_dite, mul_zero]
      rw [sum_dite_subtype (p := q) (fun k => P i k * (σ * (w k - w c)))]
      simp only [hi, ↓reduceDIte]
      have h1 := sum_subtype_eq_one_of_closed hP hrow hclosed hi
      have h2 : w ⟨i, hi⟩ = ∑ k : {x // q x}, P i k * w k := heq ⟨i, hi⟩
      have h3 : ∑ k : {x // q x}, P i k * (σ * (w k - w c)) =
          σ * (∑ k : {x // q x}, P i k * w k) - σ * w c * ∑ k : {x // q x}, P i k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3, h1, ← h2]
      ring
    · intro i hi
      by_cases hq : q i
      · have hic : i = c.val := by
          by_contra hne
          exact hi ⟨hq, hne⟩
        subst hic
        simp
      · simp [hq]
    · rintro i ⟨hi, -⟩
      exact ⟨c, fun h => h.2 rfl, hconn i c hi c.2⟩
  have h1 := key 1 a
  have h2 := key (-1) a
  simp only [a.2, ↓reduceDIte, Subtype.coe_eta] at h1 h2
  linarith

variable (P q) in
/-- The diagonal cofactor of `I - P[q,q]` at `c` is the tree weight of `c`. -/
theorem adjugate_killedMatrix_diag (c : {x // q x}) :
    adjugate (killedMatrix q P) c c = treeWeight P q c := by
  rw [adjugate_apply, twoBlockTriangular_det' _ (fun k => k = c)]
  · rw [show treeWeight P q c = 1 * treeWeight P q c from (one_mul _).symm]
    congr 1
    · have : Subsingleton {k // k = c} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
      convert det_eq_elem_of_subsingleton (toSquareBlockProp
        ((killedMatrix q P).updateRow c (Pi.single c 1)) fun k => k = c)
        (⟨c, rfl⟩ : {k // k = c}) using 1
      · congr!
      · show (1 : ℝ) = ((killedMatrix q P).updateRow c (Pi.single c 1)) c c
        rw [updateRow_self, Pi.single_eq_same]
    rw [treeWeight]
    let e : {a : {x // q x} // ¬ a = c} ≃ {x // q x ∧ x ≠ c.val} :=
      { toFun := fun a => ⟨a.1.1, a.1.2, fun h => a.2 (Subtype.ext h)⟩
        invFun := fun b => ⟨⟨b.1, b.2.1⟩, fun h => b.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun a => rfl
        right_inv := fun b => rfl }
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext a b
    simp only [toSquareBlockProp, toBlock, submatrix_apply, updateRow_apply, a.2,
      ↓reduceIte, killedMatrix, of_apply]
    by_cases h : a = b
    · subst h
      simp
      rfl
    · have h1 : ¬ (a.1 = b.1) := fun h2 => h (Subtype.ext h2)
      have h2 : ¬ e a = e b := fun h3 => h (e.injective h3)
      simp only [h1, h2, ↓reduceIte]
      rfl
  · intro i hi j hj
    subst hi
    simp [updateRow_apply, hj]

/-- **Markov chain tree theorem** on a closed communicating class `q`: the tree weights are
stationary, `∑_{i ∈ q} A_i P(i,j) = A_j` for `j ∈ q`. -/
theorem treeWeight_stationary (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hclosed : ∀ i j, q i → 0 < P i j → q j)
    (hconn : ∀ i j, q i → q j → Relation.ReflTransGen (fun a b => 0 < P a b) i j)
    (j : S) (hj : q j) :
    ∑ i : {x // q x}, treeWeight P q i * P i j = treeWeight P q j := by
  set L := killedMatrix q P
  have hdet : L.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1
      ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨j, hj⟩), ?_⟩
    funext k
    simp only [L, mulVec, dotProduct, killedMatrix, of_apply, mul_one, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
    rw [sum_subtype_eq_one_of_closed hP hrow hclosed k.2, sub_self]
  have hcol : ∀ i k : {x // q x}, adjugate L i k = adjugate L k k := by
    intro i k
    refine killedMatrix_kernel_const hP hrow hclosed hconn (w := fun i => adjugate L i k) ?_ i k
    funext a
    have := congrFun (congrFun (mul_adjugate L) a) k
    rw [hdet, zero_smul] at this
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have h0 := congrFun (congrFun (adjugate_mul L) ⟨j, hj⟩) ⟨j, hj⟩
  rw [hdet, zero_smul] at h0
  have h3 : ∑ k : {x // q x}, treeWeight P q k *
      ((if k = ⟨j, hj⟩ then 1 else 0) - P k j) = (adjugate L * L) ⟨j, hj⟩ ⟨j, hj⟩ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol, adjugate_killedMatrix_diag]
    rfl
  rw [h0, Matrix.zero_apply] at h3
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h3
  linarith

/-- Tree weights are positive on a closed communicating class. -/
theorem treeWeight_pos (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hconn : ∀ i j, q i → q j → Relation.ReflTransGen (fun a b => 0 < P a b) i j)
    {c : S} (hc : q c) : 0 < treeWeight P q c :=
  det_killedMatrix_pos P hP (fun i _ => hrow i) fun i hi =>
    ⟨c, fun h => h.2 rfl, hconn i c hi.1 hc⟩

end Tree

end FMS.MarkovChain

end
