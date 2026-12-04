module

public import FMS.Defs.Distr
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation

/-!
# Finite Markov chains with rewards and durations

Paper, opening of §5 (before Equation (1)):

> To simplify notation, we will assume that a Markov chain `M` has states `S = {1,…,n}` and
> for every edge from states `i` to `j`, let `P(i,j)` and `r(i,j) ∈ ℝ` be the associated
> probability and reward respectively. Each edge from `i` to `j`, that is, each pair with
> `P(i,j) > 0`, also has a duration `d(i,j) > 0`. For use in the formulas below, rewards and
> durations on absent edges are assigned dummy value zero. Positivity is required only on
> edges with positive probability.

and, after Equation (1), the notions BSCC / recurrent / transient / absorbing.

## Design choices

* **State type.** An arbitrary `Fintype S` with `DecidableEq S`, not `Fin n`. The paper's
  `{1,…,n}` is "to simplify notation". In Lean, eliminating state `n` (Definition 5.8)
  gives a chain on the subtype `{x // x ≠ n}`, and the induced chain of a profile lives on a
  product type; both are `Fintype`s but not literally `Fin m`. A chain on `Fin n` is a
  special case (`S := Fin n`).
* **Numbers.** Probabilities, rewards and durations are real. §7 perturbs probabilities
  by real factors and §6 treats them as real variables. The executable version
  (`FMS.Defs.QChain`) is a separate `ℚ`-valued structure with a cast into this one.
* **Transitions** are a `Matrix S S ℝ` (row index = source), so that Mathlib's matrix API and
  `Matrix.rowStochastic` apply (`P_mem_rowStochastic`). The two conditions are stored as
  separate fields because the §5 constructions (state/loop elimination) prove them entrywise.
* **Rewards and durations** are total functions `S → S → ℝ`. Durations are required to be
  positive exactly on edges (`d_pos`), as in the paper.
* **Deviation (harmless):** the paper's convention "rewards and durations on absent edges are
  assigned dummy value zero" is *not* a field. Off-support labels never influence the mean
  payoff (runs using an absent edge have probability zero), and not enforcing it saves the
  elimination constructions a proof obligation. Where a statement needs the convention
  it can assume `M.LabelsVanishOffSupport`.
-/

@[expose] public section

namespace FMS

/-- A finite Markov chain with edge rewards and positive edge durations (§5 of the paper):
`P i j` is the probability of the edge `i → j`, `r i j` its reward and `d i j` its duration.
Durations are positive on every edge with positive probability. -/
structure MarkovChain (S : Type*) [Fintype S] [DecidableEq S] where
  /-- Transition probabilities `P(i,j)`; row `i` is the distribution of the successor of `i`. -/
  P : Matrix S S ℝ
  /-- Edge rewards `r(i,j)`. -/
  r : S → S → ℝ
  /-- Edge durations `d(i,j)`. -/
  d : S → S → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j, P i j = 1
  /-- "Each edge from `i` to `j`, that is, each pair with `P(i,j) > 0`, also has a
  duration `d(i,j) > 0`." -/
  d_pos : ∀ i j, 0 < P i j → 0 < d i j

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

theorem P_mem_rowStochastic : M.P ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨M.P_nonneg, M.P_row_sum⟩

theorem P_le_one (i j : S) : M.P i j ≤ 1 :=
  Matrix.le_one_of_mem_rowStochastic M.P_mem_rowStochastic

/-- Row `i` of the transition matrix as a distribution. -/
def row (i : S) : Distr S := ⟨M.P i, M.P_nonneg i, M.P_row_sum i⟩

/-- The paper's convention that rewards and durations on absent edges are zero. Not part of
`MarkovChain` (see the module docstring); available as a hypothesis where needed. -/
def LabelsVanishOffSupport : Prop := ∀ i j, M.P i j = 0 → M.r i j = 0 ∧ M.d i j = 0

/-- `i → j` is an edge: `P(i,j) > 0`. -/
def Edge (i j : S) : Prop := 0 < M.P i j

/-- `j` is reachable from `i` in the positive-probability transition graph (in zero or more
steps). -/
def Reachable (i j : S) : Prop := Relation.ReflTransGen M.Edge i j

/-- A *bottom strongly connected component* (BSCC): "a strongly connected component of its
positive-probability transition graph with no outgoing edge". We state it as a nonempty set
that is closed under edges and in which every state reaches every other; such a set is
automatically a maximal strongly connected set. -/
def IsBSCC (C : Set S) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j, M.Edge i j → j ∈ C) ∧ (∀ i ∈ C, ∀ j ∈ C, M.Reachable i j)

/-- "A state `i` is *recurrent* if it belongs to a BSCC". -/
def IsRecurrent (i : S) : Prop := ∃ C, M.IsBSCC C ∧ i ∈ C

/-- A state is *transient* if it is not recurrent. -/
def IsTransient (i : S) : Prop := ¬ M.IsRecurrent i

/-- "It is *absorbing* if `P(i,i) = 1`." -/
def IsAbsorbing (i : S) : Prop := M.P i i = 1

end MarkovChain

end FMS

end
