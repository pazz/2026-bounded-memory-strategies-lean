module

public import FMS.Defs.MarkovChain
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Order.LiminfLimsup

/-!
# Runs of a Markov chain and the expected mean-payoff ratio

Paper, Equation (1):

> We define the *mean-payoff ratio* of an infinite play `ρ = s₀s₁…` as the limit inferior of
> the ratio of total reward to total duration of expanding prefixes:
> `MPR(ρ) ≝ liminf_{N→∞} (∑_{i=0}^{N-1} r(sᵢ,sᵢ₊₁)) / (∑_{i=0}^{N-1} d(sᵢ,sᵢ₊₁))`

The quantity the paper computes is `𝔼^M_s[MPR]`, the expectation of this per-run liminf under
the distribution of runs of `M` from `s` (Example 5.1, Lemmas 5.3 and 5.10, …). With all durations `1` it is the expected mean payoff `𝔼[LMP]` of
Section 2.

## Design choices

* **Expectation of the liminf, not liminf of expectations.** `expectedMPR` is
  `∫ ω, MPR ω ∂(runMeasure s)`, literally the paper's `𝔼_s[MPR]`. A "matrix form"
  `liminf_N 𝔼[∑ r] / 𝔼[∑ d]` would be a different number when there are several BSCCs with
  different reward/duration ratios and non-unit durations, so it is not used as the
  definition. That the liminf is a.s. a limit, and the Cesàro/matrix formula for unit
  durations, are results to prove, not definitions.
* **Runs** are `ℕ → S` with the measure built by Mathlib's Ionescu-Tulcea construction
  `ProbabilityTheory.Kernel.trajMeasure`, started from the Dirac measure at `s` and iterating
  the one-step kernel `i ↦ P(i,·)`. This is the measure on `S^ω` that §5 uses for hitting
  times, return cycles and reach probabilities (Definition 5.2).
* **Measurable structure.** Definitions that need measures assume
  `[MeasurableSpace S] [MeasurableSingletonClass S]` (for a finite `S` this is the discrete
  σ-algebra). `Fin n`, subtypes, products and finite Pi types have such instances.
* **Junk values.** `MPR` is real-valued and uses Mathlib's `Filter.liminf` on `ℝ`, which is
  meaningful for bounded sequences. Along every run that only uses edges (`P > 0`) the ratio
  is bounded by `max |r| / min d` over edges, so junk values (division by a zero duration on
  an absent edge, unbounded ratios) can only occur on a null set of runs and do not affect
  `expectedMPR`. For `N = 0` the ratio is `0/0 = 0`, which does not affect the liminf.
-/

@[expose] public section

namespace FMS

open MeasureTheory ProbabilityTheory Filter

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-! ### Rewards and durations along a run (no measure needed) -/

/-- Total reward of the first `N` steps of the run `ω = s₀s₁…`:
`∑_{i=0}^{N-1} r(sᵢ,sᵢ₊₁)`. -/
def cumReward (ω : ℕ → S) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, M.r (ω i) (ω (i + 1))

/-- Total duration of the first `N` steps of the run `ω`: `∑_{i=0}^{N-1} d(sᵢ,sᵢ₊₁)`. -/
def cumDuration (ω : ℕ → S) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, M.d (ω i) (ω (i + 1))

/-- The mean-payoff ratio `MPR(ρ)` of a run (Equation (1)): the limit inferior of total reward
over total duration of expanding prefixes. -/
noncomputable def MPR (ω : ℕ → S) : ℝ :=
  liminf (fun N => M.cumReward ω N / M.cumDuration ω N) atTop

/-! ### The distribution of runs -/

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem measurable_cumReward (N : ℕ) : Measurable fun ω : ℕ → S => M.cumReward ω N :=
  Finset.measurable_sum _ fun i _ => by
    have h : Measurable (Function.uncurry M.r) := measurable_of_countable _
    fun_prop

theorem measurable_cumDuration (N : ℕ) : Measurable fun ω : ℕ → S => M.cumDuration ω N :=
  Finset.measurable_sum _ fun i _ => by
    have h : Measurable (Function.uncurry M.d) := measurable_of_countable _
    fun_prop

/-- `MPR` is measurable (so `expectedMPR` is the integral of a measurable function; its
integrability is proved separately). -/
theorem measurable_MPR : Measurable M.MPR :=
  Measurable.liminf fun N => (M.measurable_cumReward N).div (M.measurable_cumDuration N)

/-- The one-step Markov kernel `i ↦ P(i,·)`. -/
noncomputable def stepKernel : Kernel S S :=
  Kernel.ofFunOfCountable fun i => (M.row i).toPMF.toMeasure

instance : IsMarkovKernel M.stepKernel :=
  ⟨fun i => by
    change IsProbabilityMeasure (M.row i).toPMF.toMeasure
    infer_instance⟩

/-- The one-step kernel, as a kernel from histories `s₀…sₙ` to the next state: it only looks
at the last state `sₙ` (time-homogeneous Markov chain). -/
noncomputable def histKernel (n : ℕ) : Kernel ((i : Finset.Iic n) → S) S :=
  M.stepKernel.comap (fun x => x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (n : ℕ) : IsMarkovKernel (M.histKernel n) := by
  unfold histKernel; infer_instance

/-- The probability measure `ℙ^M_s` on runs `ℕ → S` of `M` starting in `s`
(Ionescu-Tulcea construction). -/
noncomputable def runMeasure (s : S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s) M.histKernel

instance (s : S) : IsProbabilityMeasure (M.runMeasure s) := by
  unfold runMeasure; infer_instance

/-- The expected mean-payoff ratio `𝔼^M_s[MPR]` from state `s`: the expectation, over runs from
`s`, of the per-run liminf `MPR`. With unit durations this is the expected mean payoff.

**Proof obligation.** This is a Bochner integral, which is `0` when `MPR` is not
integrable. `MPR` is measurable (`measurable_MPR`); its integrability for every finite chain
(it is a.s. bounded) is the first obligation, and no fact about `expectedMPR`
or `FMS.Game.payoff` should be relied on before it is proved. -/
noncomputable def expectedMPR (s : S) : ℝ := ∫ ω, M.MPR ω ∂(M.runMeasure s)

end MarkovChain

end FMS

end
