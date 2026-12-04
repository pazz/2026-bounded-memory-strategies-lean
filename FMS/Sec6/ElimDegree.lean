module

public import FMS.Sec6.Constants
public import FMS.Sec6.Elimination

/-!
# Degrees of the §6 elimination constraints

`Φᵢ` has degree at most `max 3 (2k+2)`: the first-snapshot reward equations have degree
`2k+2`, the merged labels and the final values degree `3`, everything else degree `≤ 2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

variable {n : ℕ} {d : ℕ}

theorem deg_conj {p q : QFMatrix n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (QFMatrix.conj p q).degree ≤ d := max_le hp hq
theorem deg_disj {p q : QFMatrix n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (QFMatrix.disj p q).degree ≤ d := max_le hp hq
theorem deg_imp {p q : QFMatrix n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (QFMatrix.imp p q).degree ≤ d := max_le hp hq
theorem deg_neg {p : QFMatrix n} (hp : p.degree ≤ d) : (QFMatrix.neg p).degree ≤ d := hp
theorem deg_truth : (QFMatrix.truth : QFMatrix n).degree ≤ d := Nat.zero_le _
theorem deg_falsity : (QFMatrix.falsity : QFMatrix n).degree ≤ d := Nat.zero_le _
theorem deg_atom {op : Comparison} {p q : SparsePoly n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (QFMatrix.atom op p q).degree ≤ d := max_le hp hq
theorem deg_eq {p q : SparsePoly n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (eq p q).degree ≤ d := max_le hp hq
theorem deg_lt {p q : SparsePoly n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (lt p q).degree ≤ d := max_le hp hq
theorem deg_le {p q : SparsePoly n} (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (le p q).degree ≤ d := max_le hp hq
theorem deg_casesOn {g y z : QFMatrix n} (hg : g.degree ≤ d) (hy : y.degree ≤ d)
    (hz : z.degree ≤ d) : (casesOn g y z).degree ≤ d :=
  max_le (max_le hg hy) (max_le hg hz)
theorem deg_allOf_nil : (allOf ([] : List (QFMatrix n))).degree ≤ d := Nat.zero_le _
theorem deg_allOf_cons {p : QFMatrix n} {ps : List (QFMatrix n)} (hp : p.degree ≤ d)
    (hps : (allOf ps).degree ≤ d) : (allOf (p :: ps)).degree ≤ d := max_le hp hps
theorem deg_allOf_ofFn {m : ℕ} {f : Fin m → QFMatrix n} (h : ∀ i, (f i).degree ≤ d) :
    (allOf (List.ofFn f)).degree ≤ d :=
  degree_allOf_le _ _ fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i
theorem deg_ite {c : Prop} [Decidable c] {p q : QFMatrix n} (hp : p.degree ≤ d)
    (hq : q.degree ≤ d) : (if c then p else q).degree ≤ d := by split_ifs <;> assumption
theorem deg_dite {c : Prop} [Decidable c] {p : c → QFMatrix n} {q : ¬c → QFMatrix n}
    (hp : ∀ h, (p h).degree ≤ d) (hq : ∀ h, (q h).degree ≤ d) :
    (if h : c then p h else q h).degree ≤ d := by split_ifs with h; exacts [hp h, hq h]
theorem deg_relabel {m : ℕ} {f : Fin m → Fin n} {p : QFMatrix m} (hp : p.degree ≤ d) :
    (p.relabel f).degree ≤ d := by
  induction p with
  | truth | falsity => exact Nat.zero_le _
  | atom op p q =>
    simp only [QFMatrix.relabel, QFMatrix.degree, max_le_iff] at hp ⊢
    simp only [SparsePoly.degree_le_iff, SparsePoly.relabel, List.mem_map] at hp ⊢
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨t, ht, rfl⟩ <;> simp only [List.length_map]
    exacts [hp.1 t ht, hp.2 t ht]
  | neg p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    simp only [QFMatrix.relabel, QFMatrix.degree, max_le_iff] at hp ⊢
    exact ⟨ihp hp.1, ihq hp.2⟩

theorem pdeg_monomial {c : ℚ} {xs : List (Fin n)} (h : xs.length ≤ d := by simp) :
    (monomial c xs).degree ≤ d := by
  simp [SparsePoly.degree_le_iff, monomial, h]
theorem pdeg_var {x : Fin n} (h : 1 ≤ d := by omega) : (var x).degree ≤ d := pdeg_monomial (by simpa)
theorem pdeg_constant {c : ℚ} : (constant c : SparsePoly n).degree ≤ d := pdeg_monomial (by simp)
theorem pdeg_sum_nil : (sum ([] : List (SparsePoly n))).degree ≤ d := by
  simp [SparsePoly.degree_le_iff, sum]
theorem pdeg_sum_cons {p : SparsePoly n} {ps : List (SparsePoly n)} (hp : p.degree ≤ d)
    (hps : (sum ps).degree ≤ d) : (sum (p :: ps)).degree ≤ d := by
  simp only [SparsePoly.degree_le_iff, sum, List.flatMap_cons, List.mem_append] at hp hps ⊢
  rintro t (ht | ht)
  exacts [hp t ht, hps t ht]
theorem pdeg_sum_map {α : Type*} {l : List α} {f : α → SparsePoly n}
    (h : ∀ a ∈ l, (f a).degree ≤ d) : (sum (l.map f)).degree ≤ d := by
  induction l with
  | nil => exact pdeg_sum_nil
  | cons a l ih =>
    exact pdeg_sum_cons (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem pdeg_mk {l : List (ℚ × List (Fin n))} (h : ∀ t ∈ l, t.2.length ≤ d) :
    (⟨l⟩ : SparsePoly n).degree ≤ d := (SparsePoly.degree_le_iff _ _).mpr h

theorem pdeg_otherSum {N : ℕ} {z : Fin N} {f : Fin N → SparsePoly n} (h : ∀ x, (f x).degree ≤ d) :
    (otherSum z f).degree ≤ d := pdeg_sum_map fun x _ => h x

/-- A brute-force degree bound tactic for the §6 constraint syntax. -/
macro "deg_tac" : tactic => `(tactic| repeat' (first | with_reducible apply deg_conj | with_reducible apply deg_disj | with_reducible apply deg_imp | with_reducible apply deg_neg | with_reducible apply deg_truth | with_reducible apply deg_casesOn | with_reducible apply deg_eq | with_reducible apply deg_lt | with_reducible apply deg_le | with_reducible apply deg_allOf_nil | with_reducible apply deg_allOf_cons | with_reducible apply deg_allOf_ofFn | with_reducible apply deg_ite | with_reducible apply deg_dite | with_reducible apply pdeg_sum_nil | with_reducible apply pdeg_sum_cons | with_reducible apply pdeg_constant | with_reducible exact pdeg_var | with_reducible exact pdeg_monomial | with_reducible apply pdeg_otherSum | (intro _) | decide))

theorem degree_loopConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) :
    (loopConstraints before after z).degree ≤ 3 := by
  simp only [loopConstraints, EdgeLabels.copy, EdgeLabels.zero, isOne, isZero]
  deg_tac

theorem degree_stateConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) :
    (stateConstraints before after z).degree ≤ 3 := by
  simp only [stateConstraints, EdgeLabels.copy, EdgeLabels.zero, isOne, isZero]
  deg_tac

theorem length_flatten_pairs {m : ℕ} {α : Type*} (f g : Fin m → α) :
    ((List.ofFn fun i => [f i, g i]).flatten).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]
    simp; ring

theorem degree_finalConstraints {N : ℕ} (hN : 0 < N) (w : Fin (witnessWidth N) → Fin n)
    (out : Fin n) : (finalConstraints hN w out).degree ≤ 3 := by
  simp only [finalConstraints, isOne, isZero]
  deg_tac

theorem degree_initialConstraints {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (snap : Snapshot (GameInput.stateCount (states := states) (signals := signals) b) n)
    (player : Fin k) :
    (G.initialConstraints numbers b hb x c snap player).degree ≤ max 3 (2 * k + 2) := by
  simp only [GameInput.initialConstraints, isOne, isZero]
  deg_tac
  all_goals
    apply pdeg_mk
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, _, rfl⟩ := ht
    simp only [List.length_cons, length_flatten_pairs]
    omega

theorem degree_scheduleConstraints {N : ℕ} (w : Fin (witnessWidth N) → Fin n) :
    (scheduleConstraints w).degree ≤ 3 := by
  apply deg_allOf_ofFn
  intro t
  apply deg_conj (degree_loopConstraints _ _ _)
  apply deg_dite (fun _ => degree_stateConstraints _ _ _) (fun _ => deg_truth)

theorem degree_payoffConstraints {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) →
      Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    (G.payoffConstraints numbers b hb player x y w c).degree ≤ max 3 (2 * k + 2) := by
  simp only [GameInput.payoffConstraints]
  refine deg_allOf_cons (degree_initialConstraints _ _ _ _ _ _ _ _)
    (deg_allOf_cons ((degree_scheduleConstraints _).trans (le_max_left _ _))
      (deg_allOf_cons ((degree_finalConstraints _ _ _).trans (le_max_left _ _)) deg_allOf_nil))

theorem degree_strat (s b a : ℕ) : (strat s b a).degree ≤ 1 := by
  unfold strat
  split_ifs
  · exact deg_falsity
  · simp only [stochasticRow, rowSum]
    deg_tac
    all_goals
      apply pdeg_mk
      intro t ht
      simp only [List.mem_ofFn] at ht
      obtain ⟨u, rfl⟩ := ht
      simp

end FMS.Sec6

end
