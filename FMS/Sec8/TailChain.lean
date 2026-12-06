module

public import FMS.Sec8.Tail
public import FMS.Sec7.SolanOriginal

/-!
# Chain facts for the exact tail payoff formula

Generic facts used by `FMS/Sec8/TailFormula.lean`:

* **Bounded paths.** `PathLen E l a b` (a path of length exactly `l` along `E`) and
  `PathWithin E m a b` (length at most `m`). Paths of length at most `2m` are the composites of
  two paths of length at most `m` (`pathWithin_double`), and every reachable state is reached by
  a path shorter than the number of states (`exists_pathLen_lt_card`, by cutting out a repeated
  state). So `s` squaring rounds starting from `I ∪ E` compute the paths of length `≤ 2^s`, and
  `N.size` rounds compute reachability.
* **BSCC membership** is "every reachable state reaches back" (`isRecurrent_iff`).
* **Uniqueness of the first-step system** (`eq_of_firstStep`): two functions that agree on the
  recurrent states and satisfy `u x = ∑_y P(x,y) u y` on the transient states are equal
  (maximum principle; every state reaches a recurrent one).
* **The tail payoff as a BSCC sum** (`Game.tailChain_expectedMPR_eq`):
  `𝔼_s[MPR of tailChain] = ∑_C ℙ_s(Reach C) · cv(componentLabels C)`, from `tailChain_MPR_eq`
  and the a.s. absorption in a BSCC, as in `expectedMPR_eq_sum`. The function
  `Game.tailValue` on the right is `cv(componentLabels C)` on each BSCC `C`
  (`tailValue_of_mem`) and satisfies the first-step equations on transient states
  (`tailValue_firstStep`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

/-! ### Bounded paths -/

section Paths

variable {S : Type*} (E : S → S → Prop)

/-- A path of length exactly `l` from `a` to `b` along `E`. -/
def PathLen (l : ℕ) (a b : S) : Prop :=
  ∃ p : ℕ → S, p 0 = a ∧ p l = b ∧ ∀ i < l, E (p i) (p (i + 1))

/-- A path of length at most `m` from `a` to `b` along `E`. -/
def PathWithin (m : ℕ) (a b : S) : Prop := ∃ l ≤ m, PathLen E l a b

variable {E}

theorem pathLen_zero {a b : S} : PathLen E 0 a b ↔ a = b := by
  constructor
  · rintro ⟨p, h0, h1, -⟩; exact h0.symm.trans h1
  · rintro rfl; exact ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem pathLen_one {a b : S} : PathLen E 1 a b ↔ E a b := by
  constructor
  · rintro ⟨p, h0, h1, he⟩; have := he 0 Nat.one_pos; rwa [h0, zero_add, h1] at this
  · intro h
    refine ⟨fun i => if i = 0 then a else b, rfl, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using h

theorem pathLen_add {l l' : ℕ} {a c : S} :
    PathLen E (l + l') a c ↔ ∃ b, PathLen E l a b ∧ PathLen E l' b c := by
  constructor
  · rintro ⟨p, h0, h1, he⟩
    refine ⟨p l, ⟨p, h0, rfl, fun i hi => he i (by omega)⟩,
      ⟨fun i => p (i + l), by simp, by dsimp only; rw [Nat.add_comm]; exact h1, fun i hi => ?_⟩⟩
    have := he (i + l) (by omega)
    dsimp only
    rwa [show i + 1 + l = i + l + 1 by omega]
  · rintro ⟨b, ⟨p, h0, h1, he⟩, ⟨q, g0, g1, ge⟩⟩
    refine ⟨fun i => if i ≤ l then p i else q (i - l), by simp [h0], ?_, fun i hi => ?_⟩
    all_goals dsimp only
    · by_cases hl' : l' = 0
      · subst hl'; simp [h1, ← g0, g1]
      · rw [ite_eq_right (by omega), show l + l' - l = l' by omega, g1]
    · by_cases h1i : i + 1 ≤ l
      · rw [ite_eq_left (by omega), ite_eq_left h1i]; exact he i (by omega)
      · by_cases hil : i = l
        · subst hil
          rw [ite_eq_left le_rfl, ite_eq_right h1i, h1, show i + 1 - i = 0 + 1 by omega, ← g0]
          exact ge 0 (by omega)
        · rw [ite_eq_right (by omega), ite_eq_right h1i, show i + 1 - l = i - l + 1 by omega]
          exact ge (i - l) (by omega)

theorem pathWithin_one {a b : S} : PathWithin E 1 a b ↔ a = b ∨ E a b := by
  constructor
  · rintro ⟨l, hl, h⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · exact Or.inl (pathLen_zero.mp h)
    · exact Or.inr (pathLen_one.mp h)
  · rintro (rfl | h)
    · exact ⟨0, Nat.zero_le _, pathLen_zero.mpr rfl⟩
    · exact ⟨1, le_rfl, pathLen_one.mpr h⟩

theorem pathWithin_double {m : ℕ} {a c : S} :
    PathWithin E (2 * m) a c ↔ ∃ b, PathWithin E m a b ∧ PathWithin E m b c := by
  constructor
  · rintro ⟨l, hl, h⟩
    rw [show l = min l m + (l - min l m) by omega] at h
    obtain ⟨b, h1, h2⟩ := pathLen_add.mp h
    exact ⟨b, ⟨_, min_le_right _ _, h1⟩, ⟨_, by omega, h2⟩⟩
  · rintro ⟨b, ⟨l, hl, h1⟩, ⟨l', hl', h2⟩⟩
    exact ⟨l + l', by omega, pathLen_add.mpr ⟨b, h1, h2⟩⟩

theorem reflTransGen_of_pathLen {l : ℕ} {a b : S} (h : PathLen E l a b) :
    Relation.ReflTransGen E a b := by
  induction l generalizing b with
  | zero => rw [pathLen_zero.mp h]
  | succ l ih =>
    obtain ⟨c, h1, h2⟩ := pathLen_add.mp h
    exact (ih h1).tail (pathLen_one.mp h2)

theorem exists_pathLen_of_reflTransGen {a b : S} (h : Relation.ReflTransGen E a b) :
    ∃ l, PathLen E l a b := by
  induction h with
  | refl => exact ⟨0, pathLen_zero.mpr rfl⟩
  | tail _ hbc ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l + 1, pathLen_add.mpr ⟨_, hl, pathLen_one.mpr hbc⟩⟩

/-- Cutting out a repeated state shortens a path. -/
theorem pathLen_shortcut {l i j : ℕ} {a b : S} (p : ℕ → S) (h0 : p 0 = a) (h1 : p l = b)
    (he : ∀ t < l, E (p t) (p (t + 1))) (hij : i < j) (hj : j ≤ l) (heq : p i = p j) :
    PathLen E (l - (j - i)) a b := by
  refine ⟨fun t => if t ≤ i then p t else p (t + (j - i)), by simp [h0], ?_, fun t ht => ?_⟩
  all_goals dsimp only
  · by_cases hl : l - (j - i) ≤ i
    · rw [ite_eq_left hl]
      rw [show l - (j - i) = i by omega, heq, show j = l by omega, h1]
    · rw [ite_eq_right hl, show l - (j - i) + (j - i) = l by omega, h1]
  · by_cases h1t : t + 1 ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left h1t]; exact he t (by omega)
    · by_cases hti : t = i
      · subst hti
        rw [ite_eq_left le_rfl, ite_eq_right h1t, heq, show t + 1 + (j - t) = j + 1 by omega]
        exact he j (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right h1t, show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact he _ (by omega)

/-- Every reachable state is reached by a path shorter than the number of states. -/
theorem exists_pathLen_lt_card [Fintype S] {a b : S} (h : Relation.ReflTransGen E a b) :
    ∃ l < Fintype.card S, PathLen E l a b := by
  classical
  have hex := exists_pathLen_of_reflTransGen h
  let l := Nat.find hex
  have hl : PathLen E l a b := Nat.find_spec hex
  refine ⟨l, ?_, hl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨p, h0, h1, he⟩ := hl
  have hcard : Fintype.card S < Fintype.card (Fin (l + 1)) := by simp; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (l + 1) => p t) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
  · have := Nat.find_min hex (show l - (j.val - i.val) < l by omega)
    exact this (pathLen_shortcut p h0 h1 he hij (by omega) heq)
  · have := Nat.find_min hex (show l - (i.val - j.val) < l by omega)
    exact this (pathLen_shortcut p h0 h1 he hij (by omega) heq.symm)

theorem reflTransGen_iff_pathWithin [Fintype S] {m : ℕ} (hm : Fintype.card S ≤ m) {a b : S} :
    Relation.ReflTransGen E a b ↔ PathWithin E m a b := by
  constructor
  · intro h
    obtain ⟨l, hl, h⟩ := exists_pathLen_lt_card h
    exact ⟨l, by omega, h⟩
  · rintro ⟨l, -, h⟩
    exact reflTransGen_of_pathLen h

end Paths

/-! ### BSCC membership and the first-step system -/

namespace MarkovChainFacts

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S] (M : FMS.MarkovChain S)

/-- A state is recurrent iff every state reachable from it reaches it back. -/
theorem isRecurrent_iff (x : S) :
    M.IsRecurrent x ↔ ∀ y, M.Reachable x y → M.Reachable y x := by
  constructor
  · rintro ⟨C, hC, hx⟩ y hy
    exact hC.2.2 y (M.mem_of_isBSCC_reachable hC hx hy) x hx
  · intro h
    refine ⟨{y | M.Reachable x y}, ⟨⟨x, Relation.ReflTransGen.refl⟩,
      fun i hi j hij => Relation.ReflTransGen.tail (b := i) hi hij, fun i hi j hj => ?_⟩,
      Relation.ReflTransGen.refl⟩
    exact (h i hi).trans hj

/-- **Uniqueness of the first-step system.** Two functions that agree on the recurrent states
and are harmonic on the transient states are equal. -/
theorem eq_of_firstStep {u v : S → ℝ} (hrec : ∀ s, M.IsRecurrent s → u s = v s)
    (hu : ∀ s, ¬ M.IsRecurrent s → u s = ∑ y, M.P s y * u y)
    (hv : ∀ s, ¬ M.IsRecurrent s → v s = ∑ y, M.P s y * v y) : u = v := by
  -- the difference is `≤ 0`, by the maximum principle; apply it twice
  have key : ∀ u v : S → ℝ, (∀ s, M.IsRecurrent s → u s = v s) →
      (∀ s, ¬ M.IsRecurrent s → u s = ∑ y, M.P s y * u y) →
      (∀ s, ¬ M.IsRecurrent s → v s = ∑ y, M.P s y * v y) → ∀ s, u s - v s ≤ 0 := by
    intro u v hrec hu hv s
    set w : S → ℝ := fun s => u s - v s
    obtain ⟨y0, -, hy0⟩ := Finset.exists_max_image univ w ⟨s, mem_univ s⟩
    set m := w y0
    have hwm : ∀ z, w z ≤ m := fun z => hy0 z (mem_univ z)
    by_contra hpos
    push Not at hpos
    have hm : 0 < m := lt_of_lt_of_le hpos (hwm s)
    have hharm : ∀ z, ¬ M.IsRecurrent z → w z = ∑ y, M.P z y * w y := by
      intro z hz
      simp only [w, mul_sub, Finset.sum_sub_distrib, ← hu z hz, ← hv z hz]
    have hstep : ∀ z, w z = m → ¬ M.IsRecurrent z ∧ ∀ j, M.Edge z j → w j = m := by
      intro z hz
      have hzt : ¬ M.IsRecurrent z := fun hr => by
        have : w z = 0 := by simp only [w, hrec z hr, sub_self]
        linarith
      refine ⟨hzt, fun j hj => ?_⟩
      by_contra hne
      have hlt : w j < m := lt_of_le_of_ne (hwm j) hne
      have : w z < m := by
        calc w z = ∑ y, M.P z y * w y := hharm z hzt
          _ < ∑ y, M.P z y * m := Finset.sum_lt_sum
              (fun y _ => mul_le_mul_of_nonneg_left (hwm y) (M.P_nonneg z y))
              ⟨j, mem_univ j, mul_lt_mul_of_pos_left hlt hj⟩
          _ = m := by rw [← Finset.sum_mul, M.P_row_sum, one_mul]
      exact absurd hz this.ne
    have hreach : ∀ z, M.Reachable y0 z → w z = m := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hbc ih => exact (hstep _ ih).2 _ hbc
    obtain ⟨C, hC, c, hcC, hc⟩ := M.exists_isBSCC_reachable y0
    exact (hstep c (hreach c hc)).1 ⟨C, hC, hcC⟩
  funext s
  have h1 := key u v hrec hu hv s
  have h2 := key v u (fun s hs => (hrec s hs).symm) hv hu s
  linarith

end MarkovChainFacts

end FMS.Sec8

/-! ### The tail payoff as a sum over BSCCs -/

namespace FMS.Game

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  [DecidableEq S] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- `∑_C ℙ_s(Reach C) · cv(componentLabels C)` over the BSCCs `C` of the induced chain. -/
noncomputable def tailValue (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    (s : G.InducedState σ) : ℝ :=
  ∑ C : (G.inducedChain σ j).BSCC,
    (G.inducedChain σ j).reachProb s C.val * cv (G.componentLabels σ C.val)

/-- The expected mean payoff of `tailChain` from any state is `tailValue`. -/
theorem tailChain_expectedMPR_eq (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    (s : G.InducedState σ) :
    (G.tailChain σ j cv).expectedMPR s = G.tailValue σ j cv s := by
  set J := G.inducedChain σ j
  set T := G.tailChain σ j cv
  have hrun : T.runMeasure s = J.runMeasure s := rfl
  have hae : ∀ᵐ ω ∂(J.runMeasure s), T.MPR ω =
      ∑ C : J.BSCC, (MarkovChain.reachEvent C.val).indicator 1 ω *
        cv (G.componentLabels σ C.val) := by
    filter_upwards [J.ae_exists_reach_isBSCC s, J.ae_edge s] with ω hex he
    obtain ⟨C0, k0, hk0⟩ := hex
    have hstay := J.mem_of_isBSCC_of_le C0.2 he hk0
    rw [Finset.sum_eq_single C0, Set.indicator_of_mem
      (show ω ∈ MarkovChain.reachEvent C0.val from ⟨k0, hk0⟩), Pi.one_apply, one_mul]
    · exact G.tailChain_MPR_eq σ j cv C0.2 he hstay
    · intro C _ hne
      rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨k1, hk1⟩
      exact hne (Subtype.ext (J.eq_of_isBSCC_of_mem C.2 C0.2
        (J.mem_of_isBSCC_of_le C.2 he hk1 _ (le_max_left k1 k0))
        (hstay _ (le_max_right k1 k0))))
    · intro h
      exact absurd (mem_univ _) h
  rw [MarkovChain.expectedMPR, hrun, integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [integral_mul_const, integral_indicator_one (MarkovChain.measurableSet_reachEvent _),
      MarkovChain.reachProb, measureReal_def]
  · intro C _
    exact ((integrable_const (1 : ℝ)).indicator
      (MarkovChain.measurableSet_reachEvent _)).mul_const _

/-- The tail payoff is `tailValue` at the initial state. -/
theorem tailPayoff_eq_tailValue (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ) :
    G.tailPayoff σ j cv = G.tailValue σ j cv (G.initState σ) :=
  G.tailChain_expectedMPR_eq σ j cv _

/-- On a BSCC `C`, `tailValue` is the component value of `C`. -/
theorem tailValue_of_mem (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    {C : Set (G.InducedState σ)} (hC : (G.inducedChain σ j).IsBSCC C) {s : G.InducedState σ}
    (hs : s ∈ C) : G.tailValue σ j cv s = cv (G.componentLabels σ C) := by
  have hrec : (G.inducedChain σ j).IsRecurrent s := ⟨C, hC, hs⟩
  let C' : (G.inducedChain σ j).BSCC := ⟨C, hC⟩
  refine (Finset.sum_eq_single C' ?_ ?_).trans ?_
  · intro D _ hne
    rw [Sec7.reachProb_of_recurrent _ D.2 hrec, Set.indicator_of_notMem, zero_mul]
    intro hsD
    exact hne (Subtype.ext ((G.inducedChain σ j).eq_of_isBSCC_of_mem D.2 hC hsD hs))
  · intro h; exact absurd (mem_univ _) h
  · change (G.inducedChain σ j).reachProb s C * _ = _
    rw [Sec7.reachProb_of_mem _ hs, one_mul]

/-- On a transient state, `tailValue` satisfies the first-step equation. -/
theorem tailValue_firstStep (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    {s : G.InducedState σ} (hs : ¬ (G.inducedChain σ j).IsRecurrent s) :
    G.tailValue σ j cv s =
      ∑ y, (G.inducedChain σ j).P s y * G.tailValue σ j cv y := by
  have hC : ∀ C : (G.inducedChain σ j).BSCC, s ∉ C.val := fun C h => hs ⟨C.val, C.2, h⟩
  simp only [tailValue]
  simp_rw [Sec7.reachProb_harmonic _ _ (hC _), Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun C _ => ?_
  ring

end FMS.Game

end
