module

public import FMS.Defs.Elimination
public import FMS.Defs.MeanPayoff

/-!
# The real-valued elimination procedure (§5.3)

At each round, the procedure takes the first nonabsorbing state other than the start
from an exhaustive list. Removing a state restricts both the state type and the list,
preserving the order of the survivors. The default real procedure chooses an enumeration
of the finite state set. An explicit enumeration is also accepted, so the rational
procedure can be compared with the real procedure using the same order.

Each recursive call uses the literal subtype returned by `eliminateState`, so its
mean-payoff preservation lemma applies directly. The result carries the surviving start,
the embedding back into the initial states, the number of elementary eliminations, and
the terminal diagonal conditions. Recursion decreases the cardinality of the current
state type. The one optional loop removal at the start happens in the base case.

## Intended statement

For every finite `S` with decidable equality and
`[MeasurableSpace S] [MeasurableSingletonClass S]`, every `M : MarkovChain S` and
every `s : S`, `(M.procedure s).value = M.expectedMPR s`.
A stronger induction statement can quantify over the enumeration in
`procedureWithOrder`. The terminal formula uses only the surviving states.
-/

@[expose] public section

namespace FMS.MarkovChain

universe u

section Order

variable {S : Type u} [DecidableEq S]

/-- Keep the enumeration order on the subtype produced by a state elimination. -/
def survivingOrder (order : List S) (n : S) : List {i // i ≠ n} :=
  order.filterMap fun i => if h : i ≠ n then some ⟨i, h⟩ else none

theorem mem_survivingOrder (order : List S) (complete : ∀ i, i ∈ order) (n : S)
    (i : {i // i ≠ n}) : i ∈ survivingOrder order n := by
  exact List.mem_filterMap.mpr ⟨i.val, complete i.val, by simp [i.property]⟩

end Order

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- Terminal chain, tracked start and elementary elimination count from a run of §5.3. -/
structure ProcedureResult (s : S) where
  State : Type u
  [fintype : Fintype State]
  [decEq : DecidableEq State]
  chain : MarkovChain State
  start : State
  intoOriginal : State ↪ S
  start_eq : intoOriginal start = s
  steps : ℕ
  steps_le : steps ≤ 2 * Fintype.card S - 1
  absorbing_other : ∀ i, i ≠ start → chain.IsAbsorbing i
  start_diagonal : chain.P start start = 0 ∨ chain.IsAbsorbing start

attribute [instance] ProcedureResult.fintype ProcedureResult.decEq

/-- The two branches of the §5.3 value formula for a terminal chain. -/
noncomputable def terminalValue (M : MarkovChain S) (s : S) : ℝ := by
  classical
  exact if M.IsAbsorbing s then M.r s s / M.d s s
  else ∑ i ∈ Finset.univ.erase s, M.P s i * (M.r i i / M.d i i)

/-- Read the terminal mean-payoff ratio from the surviving start and absorbing states. -/
noncomputable def ProcedureResult.value {s : S} (out : ProcedureResult s) : ℝ :=
  out.chain.terminalValue out.start

variable (M : MarkovChain S)

/-- A state with no positive self-loop already has zero diagonal. -/
theorem diagonal_eq_zero_of_not_pos (s : S) (h : ¬ 0 < M.P s s) : M.P s s = 0 :=
  le_antisymm (le_of_not_gt h) (M.P_nonneg s s)

/-- Removing a loop changes transition probabilities only in its own row. -/
theorem eliminateLoop_P_of_ne {n i : S} (j : S) (h : i ≠ n)
    (hloop : 0 < M.P n n) (hexit : M.P n n < 1) :
    (M.eliminateLoop n hloop hexit).P i j = M.P i j := by
  simp [eliminateLoop, h, row]

/-- Run §5.3 with the first eligible state in the supplied exhaustive order. -/
noncomputable def procedureWithOrder {T : Type u} [Fintype T] [DecidableEq T]
    (M : MarkovChain T) (s : T)
    (order : List T) (complete : ∀ i, i ∈ order) : ProcedureResult s := by
  classical
  let eligible := fun i => decide (i ≠ s ∧ M.P i i < 1)
  match hfind : order.find? eligible with
  | none =>
    have hOther (i : T) (hi : i ≠ s) : M.IsAbsorbing i := by
      have h := List.find?_eq_none.mp hfind i (complete i)
      exact le_antisymm (M.P_le_one i i) (le_of_not_gt fun hlt =>
        h (by simpa [eligible] using And.intro hi hlt))
    have hCard : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨s⟩
    if hloop : 0 < M.P s s ∧ M.P s s < 1 then
      exact
        { State := T
          chain := M.eliminateLoop s hloop.1 hloop.2
          start := s
          intoOriginal := Function.Embedding.refl T
          start_eq := rfl
          steps := 1
          steps_le := by omega
          absorbing_other := fun i hi => by
            simpa only [IsAbsorbing, M.eliminateLoop_P_of_ne i hi hloop.1 hloop.2] using hOther i hi
          start_diagonal := Or.inl (M.eliminateLoop_P_self s hloop.1 hloop.2) }
    else
      exact
        { State := T
          chain := M
          start := s
          intoOriginal := Function.Embedding.refl T
          start_eq := rfl
          steps := 0
          steps_le := Nat.zero_le _
          absorbing_other := hOther
          start_diagonal := by
            by_cases hp : 0 < M.P s s
            · exact Or.inr (le_antisymm (M.P_le_one s s) (le_of_not_gt fun hlt => hloop ⟨hp, hlt⟩))
            · exact Or.inl (M.diagonal_eq_zero_of_not_pos s hp) }
  | some n =>
    have hn : n ≠ s ∧ M.P n n < 1 := by
      have h : eligible n = true := List.find?_some hfind
      exact of_decide_eq_true h
    let noLoop := if hp : 0 < M.P n n then M.eliminateLoop n hp hn.2 else M
    have hzero : noLoop.P n n = 0 := by
      by_cases hp : 0 < M.P n n
      · simpa only [noLoop, dite_eq_left hp] using M.eliminateLoop_P_self n hp hn.2
      · simpa only [noLoop, dite_eq_right hp] using M.diagonal_eq_zero_of_not_pos n hp
    let start : {i // i ≠ n} := ⟨s, Ne.symm hn.1⟩
    let out := procedureWithOrder (T := {i : T // i ≠ n}) (noLoop.eliminateState n hzero) start
      (survivingOrder order n) (mem_survivingOrder order complete n)
    have hLt : Fintype.card {i // i ≠ n} < Fintype.card T :=
      Fintype.card_subtype_lt (x := n) (by simp)
    have hPos : 0 < Fintype.card {i // i ≠ n} := Fintype.card_pos_iff.mpr ⟨start⟩
    have hCount := out.steps_le
    let loopSteps : ℕ := if 0 < M.P n n then 1 else 0
    have hLoopSteps : loopSteps ≤ 1 := by dsimp only [loopSteps]; split <;> decide
    exact
      { State := out.State
        fintype := out.fintype
        decEq := out.decEq
        chain := out.chain
        start := out.start
        intoOriginal := out.intoOriginal.trans (Function.Embedding.subtype _)
        start_eq := congrArg Subtype.val out.start_eq
        steps := out.steps + 1 + loopSteps
        steps_le := by omega
        absorbing_other := out.absorbing_other
        start_diagonal := out.start_diagonal }
termination_by Fintype.card T
decreasing_by all_goals exact Fintype.card_subtype_lt (x := n) (by simp)

/-- Run §5.3 using a chosen enumeration of the state space. -/
noncomputable def procedure (s : S) : ProcedureResult s :=
  M.procedureWithOrder s Finset.univ.toList (by simp)

/-- An absorbing state has no edge to another state. -/
theorem not_edge_of_absorbing {i j : S} (hi : M.IsAbsorbing i) (hj : j ≠ i) :
    ¬ M.Edge i j := by
  have hsum : M.exitProb i = 0 := by rw [M.exitProb_eq, hi]; simp
  have hle : M.P i j ≤ M.exitProb i :=
    Finset.single_le_sum (f := fun k : {k // k ≠ i} => M.P i k)
      (fun k _ => M.P_nonneg i k) (Finset.mem_univ ⟨j, hj⟩)
  rw [hsum] at hle
  exact not_lt_of_ge hle

omit [DecidableEq S] in
/-- Each bottom component in the terminal chain consists of one absorbing state. -/
theorem ProcedureResult.bscc_singleton {s : S} (out : ProcedureResult s)
    (C : Set out.State) (hC : out.chain.IsBSCC C) :
    ∃ i, C = {i} ∧ out.chain.IsAbsorbing i := by
  have hReach {i j : out.State} (hi : out.chain.IsAbsorbing i)
      (h : out.chain.Reachable i j) : j = i := by
    induction h with
    | refl => rfl
    | tail _ hedge ih =>
      subst ih
      by_contra hne
      exact out.chain.not_edge_of_absorbing hi hne hedge
  have hAbs : ∃ i ∈ C, out.chain.IsAbsorbing i := by
    obtain ⟨i, hi⟩ := hC.1
    by_cases his : i = out.start
    · subst i
      rcases out.start_diagonal with hz | ha
      · obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
          (fun j _ => out.chain.P_nonneg out.start j)).mp
          (by rw [out.chain.P_row_sum]; exact one_pos)
        have hjs : j ≠ out.start := by
          rintro rfl
          rw [hz] at hj
          exact (lt_irrefl _ hj)
        exact ⟨j, hC.2.1 out.start hi j hj, out.absorbing_other j hjs⟩
      · exact ⟨out.start, hi, ha⟩
    · exact ⟨i, hi, out.absorbing_other i his⟩
  obtain ⟨i, hi, ha⟩ := hAbs
  exact ⟨i, Set.Subset.antisymm (fun j hj => hReach ha (hC.2.2 i hi j hj))
    (Set.singleton_subset_iff.mpr hi), ha⟩

end FMS.MarkovChain

end
