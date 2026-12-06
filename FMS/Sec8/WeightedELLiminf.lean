module

public import FMS.Defs.Applications.WeightedEL
public import FMS.Sec8.LiminfBits

/-!
# Liminf as a weighted Emerson–Lei condition

The weights are successive differences between sorted rewards. The indicator at a
reward tests that no smaller reward occurs infinitely often. A nonemptiness guard
makes the value zero on the empty label set, matching the tail evaluator.
-/

@[expose] public section

namespace FMS

namespace LabelFormula

variable {α : Type}

/-- Conjunction of a list, `tt` for the empty list. -/
def allOf (l : List (LabelFormula α)) : LabelFormula α := l.foldr conj tt

/-- Disjunction of a list, `ff` for the empty list. -/
def anyOf (l : List (LabelFormula α)) : LabelFormula α := l.foldr disj ff

@[simp] theorem eval_allOf (v : α → Bool) (l : List (LabelFormula α)) :
    (allOf l).eval v = true ↔ ∀ φ ∈ l, φ.eval v = true := by
  induction l <;> simp_all [allOf, eval]

@[simp] theorem eval_anyOf (v : α → Bool) (l : List (LabelFormula α)) :
    (anyOf l).eval v = true ↔ ∃ φ ∈ l, φ.eval v = true := by
  induction l <;> simp_all [anyOf, eval]

section Holds

variable [DecidableEq α] (S : Finset α)

theorem holds_allOf (l : List (LabelFormula α)) :
    (allOf l).holds S = true ↔ ∀ φ ∈ l, φ.holds S = true :=
  eval_allOf _ l

theorem holds_anyOf (l : List (LabelFormula α)) :
    (anyOf l).holds S = true ↔ ∃ φ ∈ l, φ.holds S = true :=
  eval_anyOf _ l

end Holds

end LabelFormula

namespace WELCondition

open LabelFormula

variable (C : WELCondition)

/-- Every formula conjoined with `g`. -/
def guard (g : LabelFormula ℚ) : WELCondition := ⟨C.terms.map fun t => (t.1, conj g t.2)⟩

theorem valueQ_guard (g : LabelFormula ℚ) (S : Finset ℚ) :
    (C.guard g).valueQ S = if g.holds S then C.valueQ S else 0 := by
  obtain ⟨ts⟩ := C
  simp only [valueQ, guard]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, termsValue_cons, ih]
    rw [show (conj g t.2).holds S = (g.holds S && t.2.holds S) from rfl]
    rcases Bool.eq_false_or_eq_true (g.holds S) with hg | hg <;> simp [hg]

/-- The telescoping terms `(x_k − x_{k−1}, ind x_k)` for consecutive elements of a list. -/
def stepTerms (ind : ℚ → LabelFormula ℚ) : List ℚ → List (ℚ × LabelFormula ℚ)
  | a :: b :: l => (b - a, ind b) :: stepTerms ind (b :: l)
  | _ => []

/-- `x₁ + ∑_{k ≥ 2} (x_k − x_{k−1}) · ind x_k`; the constant `x₁` is the weight of `tt`. -/
def stepCondition (ind : ℚ → LabelFormula ℚ) (xs : List ℚ) : WELCondition :=
  ⟨(xs.headD 0, tt) :: stepTerms ind xs⟩

theorem termsValue_stepTerms_zero (ind : ℚ → LabelFormula ℚ) (S : Finset ℚ) :
    ∀ (a : ℚ) (l : List ℚ), (∀ b ∈ l, (ind b).holds S = false) →
      termsValue (stepTerms ind (a :: l)) S = 0
  | _, [], _ => rfl
  | a, b :: l, h => by
    have hz := termsValue_stepTerms_zero ind S b l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb : (ind b).holds S = false := h b (by simp)
    simp only [stepTerms, termsValue_cons]
    rw [hb, hz]
    simp

theorem termsValue_stepTerms (ind : ℚ → LabelFormula ℚ) (S : Finset ℚ) (μ : ℚ) :
    ∀ (a : ℚ) (l : List ℚ), (a :: l).Pairwise (· < ·) → μ ∈ a :: l →
      (∀ b ∈ l, (ind b).holds S = decide (b ≤ μ)) →
      a + termsValue (stepTerms ind (a :: l)) S = μ
  | a, [], _, hμ, _ => by
    have h : μ = a := by simpa using hμ
    show a + termsValue [] S = μ
    rw [termsValue_nil, add_zero, h]
  | a, b :: l, hp, hμ, hind => by
    rcases List.mem_cons.1 hμ with h | hμ'
    · have hz : termsValue (stepTerms ind (a :: b :: l)) S = 0 :=
        termsValue_stepTerms_zero ind S a (b :: l) fun c hc => by
          rw [hind c hc, h]
          simpa using List.rel_of_pairwise_cons hp hc
      rw [hz, h, add_zero]
    · have hbμ : b ≤ μ := by
        rcases List.mem_cons.1 hμ' with h | hμl
        · exact le_of_eq h.symm
        · exact (List.rel_of_pairwise_cons hp.of_cons hμl).le
      have ih := termsValue_stepTerms ind S μ b l hp.of_cons hμ'
        fun c hc => hind c (List.mem_cons_of_mem _ hc)
      have hb : (ind b).holds S = true := by rw [hind b (by simp)]; exact decide_eq_true hbμ
      simp only [stepTerms, termsValue_cons]
      rw [hb, ite_eq_left rfl]
      linarith

/-- `⋀_{y ∈ xs, y < x} y ∉ Inf`: the paper's `ψ_k` for `x = x_k`. -/
def liminfIndicator (xs : List ℚ) (x : ℚ) : LabelFormula ℚ :=
  allOf ((xs.filter fun y => y < x).map fun y => neg (atom y))

/-- `⋁_{x ∈ xs} x ∈ Inf`. -/
def nonemptyFormula (xs : List ℚ) : LabelFormula ℚ := anyOf (xs.map atom)

/-- The paper's liminf representation `x₁ + ∑_{k≥2} (x_k − x_{k−1}) ψ_k`. -/
def liminfPaperOn (xs : List ℚ) : WELCondition := stepCondition (liminfIndicator xs) xs

/-- Liminf, guarded so that the value is `0` when no label occurs. -/
def liminfOn (xs : List ℚ) : WELCondition := (liminfPaperOn xs).guard (nonemptyFormula xs)

theorem holds_nonemptyFormula {xs : List ℚ} {S : Finset ℚ} (hS : ∀ x ∈ S, x ∈ xs) :
    (nonemptyFormula xs).holds S = true ↔ S.Nonempty := by
  rw [nonemptyFormula, holds_anyOf]
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hφ
    exact ⟨x, by simpa [LabelFormula.holds, LabelFormula.eval] using h⟩
  · rintro ⟨x, hx⟩
    exact ⟨atom x, List.mem_map.2 ⟨x, hS x hx, rfl⟩, by simpa [LabelFormula.holds, LabelFormula.eval] using hx⟩

theorem holds_liminfIndicator {xs : List ℚ} {S : Finset ℚ} (hS : ∀ x ∈ S, x ∈ xs)
    (hne : S.Nonempty) (x : ℚ) :
    (liminfIndicator xs x).holds S = decide (x ≤ S.min' hne) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.le_min'_iff, liminfIndicator, holds_allOf]
  constructor
  · intro h y hy
    by_contra hlt
    have := h (neg (atom y))
      (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hS y hy, by simpa using hlt⟩, rfl⟩)
    simp [LabelFormula.holds, LabelFormula.eval, hy] at this
  · intro h φ hφ
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hφ
    have hlt : y < x := by simpa using (List.mem_filter.1 hy).2
    have hyS : y ∉ S := fun hyS => absurd (h y hyS) (not_le.2 hlt)
    simpa [LabelFormula.holds, LabelFormula.eval] using hyS

/-- Value of a step condition at the point `μ ∈ xs` that its indicators select. -/
theorem valueQ_stepCondition {ind : ℚ → LabelFormula ℚ} {xs : List ℚ} {S : Finset ℚ} {μ : ℚ}
    (hxs : xs.Pairwise (· < ·)) (hμ : μ ∈ xs) (hind : ∀ b ∈ xs, (ind b).holds S = decide (b ≤ μ)) :
    (stepCondition ind xs).valueQ S = μ := by
  obtain _ | ⟨a, l⟩ := xs
  · simp at hμ
  · have h0 : (stepCondition ind (a :: l)).valueQ S = a + termsValue (stepTerms ind (a :: l)) S := by
      simp [stepCondition, valueQ, LabelFormula.holds, LabelFormula.eval]
    rw [h0]
    exact termsValue_stepTerms ind S μ a l hxs hμ fun b hb => hind b (List.mem_cons_of_mem _ hb)

theorem valueQ_liminfPaperOn {xs : List ℚ} {S : Finset ℚ} (hxs : xs.Pairwise (· < ·))
    (hS : ∀ x ∈ S, x ∈ xs) (hne : S.Nonempty) :
    (liminfPaperOn xs).valueQ S = S.min' hne :=
  valueQ_stepCondition hxs (hS _ (S.min'_mem hne)) fun b _ => holds_liminfIndicator hS hne b

theorem valueQ_liminfOn {xs : List ℚ} {S : Finset ℚ} (hxs : xs.Pairwise (· < ·))
    (hS : ∀ x ∈ S, x ∈ xs) :
    (liminfOn xs).valueQ S = if h : S.Nonempty then S.min' h else 0 := by
  rw [liminfOn, valueQ_guard]
  by_cases hne : S.Nonempty
  · rw [dite_eq_left hne, ite_eq_left ((holds_nonemptyFormula hS).2 hne)]
    exact valueQ_liminfPaperOn hxs hS hne
  · rw [dite_eq_right hne, ite_eq_right fun hg => hne ((holds_nonemptyFormula hS).1 hg)]

theorem pairwise_lt_sort (R : Finset ℚ) : (R.sort).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort R)

theorem mem_sort_of_subset {R S : Finset ℚ} (hS : S ⊆ R) : ∀ x ∈ S, x ∈ R.sort :=
  fun x hx => by simpa using hS hx

/-- Liminf over the reward set `R`. -/
def liminf (R : Finset ℚ) : WELCondition := liminfOn R.sort

theorem valueQ_liminf {R S : Finset ℚ} (hS : S ⊆ R) :
    (liminf R).valueQ S = if h : S.Nonempty then S.min' h else 0 :=
  valueQ_liminfOn (pairwise_lt_sort R) (mem_sort_of_subset hS)

end WELCondition

namespace Game

variable {k : ℕ} {S A Sig : Type*}
variable [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

omit [DecidableEq S] [DecidableEq Sig] in
theorem infLabels_subset (j : Fin k) (labels : Finset (Fin k → G.rewards)) :
    G.infLabels j labels ⊆ G.rewards := by
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hx
  exact (r j).2

omit [DecidableEq S] [DecidableEq Sig] in
theorem liminfValue_eq_welValue (j : Fin k) (labels : Finset (Fin k → G.rewards)) :
    G.liminfValue j labels = G.welValue j (WELCondition.liminf G.rewards) labels := by
  rw [welValue, WELCondition.valueQ_liminf (G.infLabels_subset j labels), liminfValue]
  by_cases h : labels.Nonempty
  · have h' : (G.infLabels j labels).Nonempty := by simpa [infLabels] using h
    rw [dite_eq_left h, dite_eq_left h']
    exact Finset.inf'_comp_eq_image (f := fun r : Fin k → G.rewards => (r j : ℚ)) h id
  · have h' : ¬ (G.infLabels j labels).Nonempty := by simpa [infLabels] using h
    rw [dite_eq_right h, dite_eq_right h']

theorem liminfPayoff_eq_welPayoff (j : Fin k) :
    G.liminfPayoff σ j = G.welPayoff σ j (WELCondition.liminf G.rewards) := by
  rw [liminfPayoff_eq_tailPayoff, welPayoff]
  simp only [liminfValue_eq_welValue]

end Game

end FMS


namespace FMS.WELCondition

open LabelFormula

private theorem bitSize_allOf_le (fs : List (LabelFormula ℚ)) (B : ℕ)
    (h : ∀ f ∈ fs, f.bitSize ratBits ≤ B) :
    (allOf fs).bitSize ratBits ≤ 1 + fs.length * (B + 1) := by
  induction fs with
  | nil => simp [allOf, LabelFormula.bitSize]
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht := ih fun g hg => h g (by simp [hg])
    change 1 + f.bitSize ratBits + (allOf fs).bitSize ratBits ≤ _
    rw [List.length_cons, Nat.add_mul]
    omega

private theorem bitSize_anyOf_le (fs : List (LabelFormula ℚ)) (B : ℕ)
    (h : ∀ f ∈ fs, f.bitSize ratBits ≤ B) :
    (anyOf fs).bitSize ratBits ≤ 1 + fs.length * (B + 1) := by
  induction fs with
  | nil => simp [anyOf, LabelFormula.bitSize]
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht := ih fun g hg => h g (by simp [hg])
    change 1 + f.bitSize ratBits + (anyOf fs).bitSize ratBits ≤ _
    rw [List.length_cons, Nat.add_mul]
    omega

private theorem length_stepTerms_le (ind : ℚ → LabelFormula ℚ) :
    ∀ xs, (stepTerms ind xs).length ≤ xs.length
  | [] => by simp [stepTerms]
  | [_] => by simp [stepTerms]
  | a :: b :: xs => by
    simpa [stepTerms] using Nat.succ_le_succ (length_stepTerms_le ind (b :: xs))

private theorem mem_stepTerms (ind : ℚ → LabelFormula ℚ) :
    ∀ {xs t}, t ∈ stepTerms ind xs → ∃ a ∈ xs, ∃ b ∈ xs, t = (b - a, ind b)
  | [], _, h => by simp [stepTerms] at h
  | [_], _, h => by simp [stepTerms] at h
  | a :: b :: xs, t, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_stepTerms ind ht
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

/-- The guarded liminf representation has at most one term per reward plus a constant term,
and each term tests at most twice the number of rewards. -/
theorem liminf_size_le (R : Finset ℚ) {m B : ℕ} (hm : R.card ≤ m)
    (hB : ∀ q ∈ R, ratBits q ≤ B) :
    (liminf R).size ≤ (m + 1) * (4 * B + 5 + 2 * (m * (B + 3) + 1)) := by
  let xs := R.sort
  have hm' : xs.length ≤ m := by simpa [xs] using hm
  have hbit : ∀ q ∈ xs, ratBits q ≤ B := fun q h => hB q (by simpa [xs] using h)
  have hguard : (nonemptyFormula xs).bitSize ratBits ≤ 1 + m * (B + 3) := by
    refine (bitSize_anyOf_le _ (B + 2) ?_).trans ?_
    · intro f hf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      have := hbit q hq
      simp only [LabelFormula.bitSize]
      omega
    · simp only [List.length_map]
      gcongr
  have hind (x : ℚ) : (liminfIndicator xs x).bitSize ratBits ≤ 1 + m * (B + 3) := by
    refine (bitSize_allOf_le _ (B + 2) ?_).trans ?_
    · intro f hf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      have := hbit q (List.mem_of_mem_filter hq)
      simp only [LabelFormula.bitSize]
      omega
    · simp only [List.length_map]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hm')) _
  have hhead : ratBits (xs.headD 0) ≤ 4 * B + 4 := by
    cases h : xs with
    | nil => norm_num [ratBits, FMS.FOR.ExFOR.InputNumber.bitSize]
    | cons q qs =>
      have := hbit q (by simp [h])
      simp only [List.headD_cons]
      omega
  change ((((xs.headD 0, tt) :: stepTerms (liminfIndicator xs) xs).map
    (fun t => (t.1, conj (nonemptyFormula xs) t.2))).map
      (fun t => ratBits t.1 + t.2.bitSize ratBits)).sum ≤ _
  rw [List.map_map]
  refine (FMS.Sec6.sum_map_le _ _ (4 * B + 5 + 2 * (m * (B + 3) + 1)) ?_).trans ?_
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [Function.comp_apply, LabelFormula.bitSize]
      omega
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_stepTerms _ ht
      have hw := FMS.Sec8.Liminf.bitSize_sub_le' b a
      change ratBits (b - a) ≤ 2 * (ratBits b + ratBits a) at hw
      have ha' := hbit a ha
      have hb' := hbit b hb
      have hi := hind b
      change ratBits (b - a) + (1 + (nonemptyFormula xs).bitSize ratBits +
        (liminfIndicator xs b).bitSize ratBits) ≤ _
      omega
  · have := length_stepTerms_le (liminfIndicator xs) xs
    simp only [List.length_cons]
    exact Nat.mul_le_mul_right _ (by omega)

end FMS.WELCondition

end
