module

public import FMS.Defs.Induced

/-!
# Label-sensitive evaluation for finite-memory parity, liminf and limsup

The endpoint chain supplies the support graph and the measure of its BSCCs.
Individual reward vectors keep their own masses, even at coincident endpoints.
The auxiliary mean-payoff chain assigns the component payoff to internal
supported edges and zero elsewhere. Agreement with the path objectives is a
separate recurrence argument.
-/

@[expose] public section

open Filter

namespace FMS

/-- Largest infinitely recurring priority for a path whose priorities are in C. -/
noncomputable def parityObjective (C : Finset ℕ) (priority : ℕ → ℕ) : ℝ := by
  classical
  exact if Even ((C.filter fun c => ∀ n, ∃ t ≥ n, priority t = c).sup id) then 1 else 0

namespace Game

variable {k : ℕ} {S A Sig : Type*}
variable [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- Joint mass of moving between two induced states and emitting the given reward vector. -/
noncomputable def labelledMass (x y : G.InducedState σ) (r : Fin k → G.rewards) : ℝ :=
  ∑ a : Fin k → A, jointProb σ x.2.1 x.2.2 a y.2.1 * G.trans x.1 a (r, y.2.2, y.1)

/-- Reward vectors supported on internal transitions of a component. -/
noncomputable def componentLabels (C : Set (G.InducedState σ)) : Finset (Fin k → G.rewards) := by
  classical
  exact Finset.univ.filter fun r => ∃ x ∈ C, ∃ y ∈ C, 0 < G.labelledMass σ x y r

/-- Reward labels occurring on a BSCC. Keep the quantity zero off supported internal edges. -/
noncomputable def tailChain (j : Fin k) (componentValue : Finset (Fin k → G.rewards) → ℝ) :
    MarkovChain (G.InducedState σ) := by
  classical
  let M := G.inducedChain σ j
  exact { M with
    r := fun x y =>
      if h : M.Edge x y ∧ ∃ C, M.IsBSCC C ∧ x ∈ C ∧ y ∈ C then
        componentValue (G.componentLabels σ (Classical.choose h.2))
      else 0 }

/-- Expected component payoff from the initial induced state. -/
noncomputable def tailPayoff (j : Fin k) (componentValue : Finset (Fin k → G.rewards) → ℝ) : ℝ :=
  (G.tailChain σ j componentValue).expectedMPR (G.initState σ)

/-- Every supported priority is a nonnegative integer. -/
def HasNaturalPriorities : Prop :=
  ∀ s a r t y, 0 < G.trans s a (r, t, y) → ∀ i, ∃ n : ℕ, (r i : ℚ) = n

/-- Component parity uses the maximum supported priority, with even winning. -/
noncomputable def parityPayoff (j : Fin k) : ℝ :=
  G.tailPayoff σ j fun labels =>
    if Even (labels.sup fun r => ((r j : ℚ).floor).toNat) then 1 else 0

noncomputable def liminfPayoff (j : Fin k) : ℝ :=
  G.tailPayoff σ j fun labels => sInf ((fun r : Fin k → G.rewards => (r j : ℝ)) '' ↑labels)

noncomputable def limsupPayoff (j : Fin k) : ℝ :=
  G.tailPayoff σ j fun labels => sSup ((fun r : Fin k → G.rewards => (r j : ℝ)) '' ↑labels)

end Game
end FMS

end
