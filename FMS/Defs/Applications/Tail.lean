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

/-- State space for the Markov law on realised rather than averaged labels.
The initial state carries no incoming reward. -/
abbrev LabelledState := G.InducedState σ × Option (Fin k → G.rewards)

/-- The lifted chain preserves the reward responsible for every transition.
It can be used with the existing trajectory measure without private-history semantics. -/
noncomputable def labelledChain (j : Fin k) : MarkovChain (G.LabelledState σ) where
  P x y := y.2.elim 0 (G.labelledMass σ x.1 y.1)
  r _ y := y.2.elim 0 (fun r => (r j : ℝ))
  d _ y := if y.2.isSome then 1 else 0
  P_nonneg x y := by
    rcases y with ⟨y, _ | r⟩
    · exact le_rfl
    · exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ a).nonneg _)
  P_row_sum x := by
    change (∑ y : G.LabelledState σ, y.2.elim 0 (G.labelledMass σ x.1 y.1)) = 1
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add]
    have h (y : G.InducedState σ) : ∑ r, G.labelledMass σ x.1 y r = G.inducedProb σ x.1 y := by
      unfold labelledMass inducedProb
      rw [Finset.sum_comm]
    simpa only [h] using G.inducedProb_row_sum σ x.1
  d_pos x y h := by
    rcases y with ⟨y, _ | r⟩
    · exact False.elim (lt_irrefl (0 : ℝ) h)
    · simp

/-- The initial state for the realised-label chain. -/
def labelledStart : G.LabelledState σ := (G.initState σ, none)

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
