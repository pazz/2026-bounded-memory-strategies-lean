module

public import FMS.Sec2.Cycles
public import FMS.Sec5.LoopElim
public import FMS.Sec5.StateElim
public import FMS.Statements.Sec5.Procedure

/-!
# Value of the elimination procedure (Section 5.3)

* **Terminal chains** (`expectedMPR_terminal`). If every state other than `s` is absorbing
  and `s` is absorbing or has no self-loop, then every successor of `s` is absorbing, so
  almost surely a run from `s` sits in one absorbing state `j = ω 1` from time `1` on. Its
  mean-payoff ratio is then `r(j,j)/d(j,j)`, and the one-step Markov property gives
  `𝔼_s[MPR] = ∑ⱼ P(s,j) r(j,j)/d(j,j)`, which is `terminalValue`.
* **The procedure** (`procedureWithOrder_value`). Strong induction on the number of states.
  A recursive round applies Lemma 5.13 (`lemma_5_13`, when a loop is removed) and
  Lemma 5.10 (`lemma_5_10`); the base case applies Lemma 5.13 for the optional final
  loop elimination at the start and then the terminal formula.
* **The rational version** (`valueQ_eq`). `QChain.valueWithOrder` casts to
  `(procedureWithOrder M.toReal …).value` for the same order, by the same induction, using
  the cast lemmas `QChain.toReal_eliminateState`, `QChain.toReal_eliminateLoop` and
  `QChain.toReal_terminalValue`.
* **Example 5.1** (`running_example_value`). One state elimination (the paper's state `3`,
  index `2`) by Lemma 5.10 leaves the start with one edge to an absorbing state with loop
  labels `(5/2, 3/2)`, and the terminal formula gives `5/3`.
-/

@[expose] public section

namespace FMS

open MeasureTheory Filter Topology

namespace MarkovChain

universe u

section Terminal

variable {S : Type u} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-- A run that stays in `j` from time `1` on has mean-payoff ratio `r(j,j)/d(j,j)`. -/
theorem MPR_of_eventually_const {ω : ℕ → S} {j : S} (hω : ∀ n, 1 ≤ n → ω n = j)
    (hd : 0 < M.d j j) : M.MPR ω = M.r j j / M.d j j := by
  have edgeSum (L : S → S → ℝ) (N : ℕ) :
      ∑ i ∈ Finset.range (N + 1), L (ω i) (ω (i + 1)) = L (ω 0) j + N * L j j := by
    rw [Finset.sum_range_succ']
    have htail (k : ℕ) : ω (k + 1) = j := hω _ (by omega)
    simp [htail, add_comm (L (ω 0) j)]
  have hlim : Tendsto (fun N : ℕ => M.cumReward ω (N + 1) / M.cumDuration ω (N + 1)) atTop
      (𝓝 (M.r j j / M.d j j)) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have h1 : Tendsto (fun N : ℕ => M.r (ω 0) j * (N : ℝ)⁻¹ + M.r j j) atTop
        (𝓝 (M.r j j)) := by simpa using (hinv.const_mul (M.r (ω 0) j)).add_const (M.r j j)
    have h2 : Tendsto (fun N : ℕ => M.d (ω 0) j * (N : ℝ)⁻¹ + M.d j j) atTop
        (𝓝 (M.d j j)) := by simpa using (hinv.const_mul (M.d (ω 0) j)).add_const (M.d j j)
    refine (h1.div h2 hd.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Pi.div_apply]
    rw [cumReward, cumDuration, edgeSum M.r, edgeSum M.d]
    field_simp
  have hlim' : Tendsto (fun N : ℕ => M.cumReward ω N / M.cumDuration ω N) atTop
      (𝓝 (M.r j j / M.d j j)) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim
  exact hlim'.liminf_eq

/-- In a chain where every state other than `s` is absorbing and `s` is absorbing or has no
self-loop, every successor of `s` is absorbing. -/
theorem absorbing_of_edge_terminal {s : S} (hOther : ∀ i, i ≠ s → M.IsAbsorbing i)
    (hdiag : M.P s s = 0 ∨ M.IsAbsorbing s) {j : S} (hj : 0 < M.P s j) : M.IsAbsorbing j := by
  by_cases hjs : j = s
  · subst hjs
    rcases hdiag with h | h
    · rw [h] at hj; exact absurd hj (lt_irrefl 0)
    · exact h
  · exact hOther j hjs

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Terminal formula** of §5.3. -/
theorem expectedMPR_terminal (s : S) (hOther : ∀ i, i ≠ s → M.IsAbsorbing i)
    (hdiag : M.P s s = 0 ∨ M.IsAbsorbing s) : M.expectedMPR s = M.terminalValue s := by
  set g : S → ℝ := fun j => M.r j j / M.d j j with hg
  -- almost surely the run is constant from time `1` on, in an absorbing state
  have hae : ∀ᵐ ω ∂(M.runMeasure s), M.MPR ω = g (ω 1) := by
    filter_upwards [M.ae_zero s, M.ae_edge s] with ω h0 he
    have habs : M.IsAbsorbing (ω 1) :=
      M.absorbing_of_edge_terminal hOther hdiag (by simpa [h0] using he 0)
    have hconst : ∀ n, 1 ≤ n → ω n = ω 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih =>
        by_contra hne
        have hedge := he n
        rw [ih] at hedge
        exact M.not_edge_of_absorbing habs hne hedge
    exact M.MPR_of_eventually_const hconst (M.d_pos _ _ (by rw [habs]; exact one_pos))
  have hint : M.expectedMPR s = ∑ j, M.P s j * g j := by
    rw [expectedMPR, integral_congr_ae hae]
    have h := M.integral_step s 0 (fun _ j => g j)
    simp only [zero_add] at h
    rw [h]
    have h0 : (fun ω : ℕ → S => ∑ j, M.P (ω 0) j * g j) =ᵐ[M.runMeasure s]
        fun _ => ∑ j, M.P s j * g j := by
      filter_upwards [M.ae_zero s] with ω h0 using by rw [h0]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  rw [hint, terminalValue]
  split_ifs with habs
  · -- `s` is absorbing: the whole row is at `s`
    rw [Finset.sum_eq_single s]
    · rw [habs, one_mul]
    · intro j _ hjs
      have := M.not_edge_of_absorbing habs hjs
      rw [Edge, not_lt] at this
      rw [le_antisymm this (M.P_nonneg s j), zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  · rcases hdiag with h | h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), h, zero_mul, zero_add]
    · exact absurd h habs

end Terminal

end MarkovChain

namespace Sec5

open MarkovChain

universe u

/-- The value of a result built directly on the state type `T` is the terminal formula. -/
private theorem value_mk {S : Type u} [Fintype S] [DecidableEq S] {s : S}
    {T : Type u} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (C : MarkovChain T) (st : T) (ι : T ↪ S) (hι : ι st = s) (k : ℕ)
    (hk : k ≤ 2 * Fintype.card S - 1) (hab : ∀ i, i ≠ st → C.IsAbsorbing i)
    (hsd : C.P st st = 0 ∨ C.IsAbsorbing st) :
    (ProcedureResult.mk (s := s) T C st ι hι k hk hab hsd).value = C.expectedMPR st :=
  (C.expectedMPR_terminal st hab hsd).symm

private theorem value_aux : ∀ (N : ℕ) (T : Type u) [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T], Fintype.card T = N →
    ∀ (M : MarkovChain T) (s : T) (order : List T) (complete : ∀ i, i ∈ order),
    (M.procedureWithOrder s order complete).value = M.expectedMPR s := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T _ _ _ _ hN M s order complete
  rw [procedureWithOrder]
  split
  · split
    · next hloop =>
      exact (value_mk _ _ _ _ _ _ _ _).trans (lemma_5_13 T M s hloop.1 hloop.2 s).symm
    · exact value_mk _ _ _ _ _ _ _ _
  · next n hfind =>
    have hn : n ≠ s ∧ M.P n n < 1 := by
      have h := List.find?_some hfind
      exact of_decide_eq_true h
    have hLt : Fintype.card {i // i ≠ n} < N :=
      hN ▸ Fintype.card_subtype_lt (x := n) (by simp)
    have key : ∀ (M' : MarkovChain T) (hz : M'.P n n = 0), M'.expectedMPR s = M.expectedMPR s →
        ((M'.eliminateState n hz).procedureWithOrder ⟨s, Ne.symm hn.1⟩ (survivingOrder order n)
          (mem_survivingOrder order complete n)).value = M.expectedMPR s := by
      intro M' hz hM'
      rw [ih _ hLt _ rfl, ← hM']
      exact (lemma_5_10 T M' n hz ⟨s, Ne.symm hn.1⟩).symm
    refine key _ _ ?_
    by_cases hp : 0 < M.P n n
    · rw [dite_eq_left hp]
      exact (lemma_5_13 T M n hp hn.2 s).symm
    · rw [dite_eq_right hp]

theorem procedureWithOrder_value : Statements.procedureWithOrder_value_stmt.{u} := by
  intro St _ _ _ _ M s order complete
  exact value_aux _ St rfl M s order complete

theorem procedure_value : Statements.procedure_value_stmt.{u} := by
  intro St _ _ _ _ M s
  exact procedureWithOrder_value St M s _ _

/-- The rational procedure casts to the real one, for the same order. -/
private theorem valueWithOrder_cast : ∀ (N : ℕ) (T : Type u) [Fintype T] [DecidableEq T],
    Fintype.card T = N → ∀ (M : QChain T) (s : T) (order : List T) (complete : ∀ i, i ∈ order),
    ((M.valueWithOrder s order complete : ℚ) : ℝ) =
      (M.toReal.procedureWithOrder s order complete).value := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T _ _ hN M s order complete
  have hlt : ∀ i, (M.toReal.P i i < 1 ↔ M.P i i < 1) := fun i => by
    change ((M.P i i : ℚ) : ℝ) < 1 ↔ _
    exact_mod_cast Iff.rfl
  have hpos (i : T) : (0 : ℝ) < M.toReal.P i i ↔ 0 < M.P i i := by
    change (0 : ℝ) < ((M.P i i : ℚ) : ℝ) ↔ _
    exact_mod_cast Iff.rfl
  have hpred : (fun i => decide (i ≠ s ∧ M.toReal.P i i < 1)) =
      fun i => decide (i ≠ s ∧ M.P i i < 1) := by
    funext i
    exact decide_eq_decide.mpr (and_congr Iff.rfl (hlt i))
  rw [procedureWithOrder]
  split
  · next hR =>
    rw [hpred] at hR
    rw [QChain.valueWithOrder]
    split
    · next hQ =>
      dsimp only
      split_ifs with h1 h2 h2
      · show _ = MarkovChain.terminalValue _ s
        rw [QChain.toReal_terminalValue, QChain.toReal_eliminateLoop]
      · exact absurd ⟨(hpos s).mpr h1.1, (hlt s).mpr h1.2⟩ h2
      · exact absurd ⟨(hpos s).mp h2.1, (hlt s).mp h2.2⟩ h1
      · exact QChain.toReal_terminalValue _ s
    · next n hQ =>
      rw [hR] at hQ
      exact absurd hQ (by simp)
  · next n hR =>
    rw [hpred] at hR
    rw [QChain.valueWithOrder]
    split
    · next hQ =>
      rw [hR] at hQ
      exact absurd hQ (by simp)
    · next n' hQ =>
      rw [hR] at hQ
      cases hQ
      have hn : n ≠ s ∧ M.P n n < 1 := by
        have h := List.find?_some hR
        exact of_decide_eq_true h
      have hLt : Fintype.card {i // i ≠ n} < N :=
        hN ▸ Fintype.card_subtype_lt (x := n) (by simp)
      have key : ∀ (A : QChain T) (hA : A.P n n = 0) (B : MarkovChain T) (hB : B.P n n = 0),
          A.toReal = B →
          ((A.eliminateState n hA).valueWithOrder ⟨s, Ne.symm hn.1⟩ (survivingOrder order n)
            (mem_survivingOrder order complete n) : ℝ) =
          ((B.eliminateState n hB).procedureWithOrder ⟨s, Ne.symm hn.1⟩ (survivingOrder order n)
            (mem_survivingOrder order complete n)).value := by
        intro A hA B hB hAB
        subst B
        rw [ih _ hLt _ rfl, QChain.toReal_eliminateState]
      dsimp only
      refine key _ _ _ _ ?_
      by_cases hp : 0 < M.P n n
      · rw [dite_eq_left hp, dite_eq_left ((hpos n).mpr hp), QChain.toReal_eliminateLoop]
      · rw [dite_eq_right hp, dite_eq_right (fun h => hp ((hpos n).mp h))]

theorem valueQ_eq : Statements.valueQ_eq_stmt := by
  intro n M s
  rw [valueQ, valueWithOrder_cast _ _ rfl]
  exact procedureWithOrder_value _ M.toReal s _ _

/-- Example 5.1 by one elimination: removing the paper's state `3` (index `2`, no self-loop)
leaves `0 → 1` with probability `1` and an absorbing loop at `1` with reward `5/2` and
duration `3/2`. -/
theorem running_example_value : Statements.running_example_value_stmt := by
  have h2 : Examples.runningExample.P 2 2 = 0 := by simp [Examples.runningExample]
  set E := Examples.runningExample.eliminateState 2 h2 with hE
  let a : {i : Fin 3 // i ≠ 2} := ⟨0, by decide⟩
  let b : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
  have hP : ∀ i j : {i : Fin 3 // i ≠ 2}, E.P i j =
      Examples.runningExample.P i j + Examples.runningExample.P i 2 *
        Examples.runningExample.P 2 j := fun _ _ => rfl
  have hPaa : E.P a a = 0 := by
    rw [hP]; simp [a, Examples.runningExample]
  have hPab : E.P a b = 1 := by
    rw [hP]; simp [a, b, Examples.runningExample]
  have hPbb : E.P b b = 1 := by
    rw [hP]; norm_num [b, Examples.runningExample]
  have hr : E.r b b = 5 / 2 := by
    change Examples.runningExample.stateElimLabel 2 _ b b = _
    norm_num [MarkovChain.stateElimLabel, MarkovChain.stateElimProb, b,
      Examples.runningExample]
  have hd : E.d b b = 3 / 2 := by
    change Examples.runningExample.stateElimLabel 2 _ b b = _
    norm_num [MarkovChain.stateElimLabel, MarkovChain.stateElimProb, b,
      Examples.runningExample]
  have hcases : ∀ i : {i : Fin 3 // i ≠ 2}, i = a ∨ i = b := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hi
  have hOther : ∀ i, i ≠ a → E.IsAbsorbing i := by
    intro i hi
    rcases hcases i with rfl | rfl
    · exact absurd rfl hi
    · exact hPbb
  show Examples.runningExample.expectedMPR (a : Fin 3) = 5 / 3
  rw [lemma_5_10 _ Examples.runningExample 2 h2 a, ← hE,
    E.expectedMPR_terminal a hOther (Or.inl hPaa), terminalValue,
    ite_eq_right (by rw [IsAbsorbing, hPaa]; norm_num)]
  have herase : (Finset.univ.erase a) = {b} := by decide
  rw [herase, Finset.sum_singleton, hPab, hr, hd]
  norm_num

end Sec5

end FMS

end
