module

public import FMS.Defs.MeanPayoff
public import Mathlib.Probability.Process.HittingTime

/-!
# Return cycles and summaries (§5)

A hitting time takes values in `WithTop ℕ`. Return-cycle totals are real random variables
with value zero on runs that never return. The §5 cycle formula and summary only use their
expectations from recurrent states, where almost-sure return and integrability are proof
obligations. Reach events include time zero.

For summaries of chains on different types, embeddings into a common type specify which
states the chains share. This handles both removal of states and the auxiliary states in
the paper's state-elimination proof.
-/

@[expose] public section

namespace FMS.MarkovChain

open MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The least strictly positive time at which the run enters `C`, or `⊤` if it never
does (Definition 5.2). -/
noncomputable def firstPositiveHit (C : Set S) : (ℕ → S) → WithTop ℕ :=
  hittingAfter (fun k ω => ω k) C 1

/-- Reward up to the first positive hit of `t`, with value zero on a run that never hits. -/
noncomputable def cycleReward (M : MarkovChain S) (t : S) (ω : ℕ → S) : ℝ :=
  M.cumReward ω ((firstPositiveHit {t} ω).untopD 0)

/-- Duration up to the first positive hit of `t`, with value zero on a run that never hits. -/
noncomputable def cycleDuration (M : MarkovChain S) (t : S) (ω : ℕ → S) : ℝ :=
  M.cumDuration ω ((firstPositiveHit {t} ω).untopD 0)

/-- The event of visiting `C` at some time, including the initial state. -/
def reachEvent (C : Set S) : Set (ℕ → S) := {ω | ∃ k, ω k ∈ C}

/-- The bottom strongly connected components of the positive-probability graph. -/
def BSCC (M : MarkovChain S) := {C : Set S // M.IsBSCC C}

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [DecidableEq S] in
theorem measurableSet_reachEvent (C : Set S) : MeasurableSet (reachEvent C) := by
  have h : reachEvent C = ⋃ k : ℕ, (fun ω : ℕ → S => ω k) ⁻¹' C := by
    ext ω
    simp [reachEvent]
  rw [h]
  exact MeasurableSet.iUnion fun k => (measurable_pi_apply k) C.to_countable.measurableSet

omit [DecidableEq S] in
theorem measurable_firstPositiveHit (C : Set S) : Measurable (firstPositiveHit C) := by
  have h : Adapted (Filtration.const (ι := ℕ) _ le_rfl) (fun k (ω : ℕ → S) => ω k) :=
    fun k => measurable_pi_apply k
  exact (h.isStoppingTime_hittingAfter C.to_countable.measurableSet).measurable'

omit [DecidableEq S] in
private theorem measurable_atFirstHit (C : Set S) {f : (ℕ → S) → ℕ → ℝ}
    (hf : ∀ n, Measurable (fun ω => f ω n)) :
    Measurable (fun ω => f ω ((firstPositiveHit C ω).untopD 0)) :=
  (measurable_from_prod_countable_left (f := fun p => f p.1 p.2) hf).comp
    (measurable_id.prodMk ((measurable_of_countable (fun n : WithTop ℕ => n.untopD 0)).comp
      (measurable_firstPositiveHit C)))

theorem measurable_cycleReward (M : MarkovChain S) (t : S) : Measurable (M.cycleReward t) :=
  measurable_atFirstHit {t} M.measurable_cumReward

theorem measurable_cycleDuration (M : MarkovChain S) (t : S) : Measurable (M.cycleDuration t) :=
  measurable_atFirstHit {t} M.measurable_cumDuration

/-- Probability of ever visiting `C` when started at `s`. -/
noncomputable def reachProb (M : MarkovChain S) (s : S) (C : Set S) : ℝ :=
  (M.runMeasure s (reachEvent C)).toReal

/-- Expected reward accumulated up to the first return to `s`. -/
noncomputable def expectedCycleReward (M : MarkovChain S) (s : S) : ℝ :=
  ∫ ω, M.cycleReward s ω ∂(M.runMeasure s)

/-- Expected duration accumulated up to the first return to `s`. -/
noncomputable def expectedCycleDuration (M : MarkovChain S) (s : S) : ℝ :=
  ∫ ω, M.cycleDuration s ω ∂(M.runMeasure s)

/-- Ratio of expected reward to expected duration of the return cycle from `s`.
The paper uses this ratio at recurrent states. -/
noncomputable def cycleRatio (M : MarkovChain S) (s : S) : ℝ :=
  M.expectedCycleReward s / M.expectedCycleDuration s

variable {T A : Type*} [Fintype T] [DecidableEq T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- `M'` is a summary of `M` relative to the given state embeddings (Definition 5.5).
The paired BSCCs have the same nonempty intersection with the shared states, have the
same reach probabilities from shared states, and preserve return-cycle ratios there. -/
def IsSummary (M' : MarkovChain T) (M : MarkovChain S) (e : S ↪ A) (e' : T ↪ A) : Prop :=
  ∃ f : M.BSCC ≃ M'.BSCC,
    (∀ C, (e '' C.val ∩ Set.range e').Nonempty ∧
      e '' C.val ∩ Set.range e' = e' '' (f C).val ∩ Set.range e) ∧
    (∀ C s t, e s = e' t → M.reachProb s C.val = M'.reachProb t (f C).val) ∧
    (∀ s t, e s = e' t → M.IsRecurrent s → M.cycleRatio s = M'.cycleRatio t)

end FMS.MarkovChain

end
