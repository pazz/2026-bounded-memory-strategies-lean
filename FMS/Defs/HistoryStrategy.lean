module

public import FMS.Defs.Strategy

/-!
# Behavioural strategies for bounded-horizon games

The strategy domain from Section 2 is a chronological list of completed
(signal, own action) pairs followed by the current signal. Lists keep the strategy independent
of a particular game and horizon. A profile is indexed by `Fin k`, with player 1 at index 0.

Finite implementations use the existing `FMStrategy` and real-valued `Distr`. The translation
keeps unnormalised memory weights, including the likelihood of each observed own action before
the memory update. Normalising only when choosing an action gives the conditional behavioural
strategy. At histories with zero likelihood it uses the action distribution at the initial mode.
Bounded-memory classes use these canonical representatives, which fix otherwise arbitrary
choices at zero-likelihood histories. Memoryless strategies depend only on the current signal,
and discreteness means each behavioural choice is Dirac.
-/

@[expose] public section

namespace FMS

/-- Completed (signal, own action) pairs in chronological order. The current signal is separate. -/
abbrev PersonalPast (A Sig : Type*) := List (Sig × A)

/-- A behavioural strategy on every personal history. -/
abbrev HistoryStrategy (A Sig : Type*) [Fintype A] :=
  PersonalPast A Sig → Sig → Distr A

/-- A profile of behavioural strategies. -/
abbrev HistoryProfile (k : ℕ) (A Sig : Type*) [Fintype A] := Fin k → HistoryStrategy A Sig

namespace FMStrategy

variable {A Sig : Type*} [Fintype A]

/-- Joint weights of the final memory mode and the specified own actions, given the sequence
of input signals and the starting memory weights. -/
noncomputable def memoryWeightsFrom (τ : FMStrategy A Sig) :
    PersonalPast A Sig → (τ.Mem → ℝ) → (τ.Mem → ℝ)
  | [], w => w
  | (s, a) :: h, w =>
    τ.memoryWeightsFrom h (fun m' => ∑ m, w m * τ.act m s a * τ.up m s a m')

theorem memoryWeightsFrom_nonneg (τ : FMStrategy A Sig) (h : PersonalPast A Sig)
    (w : τ.Mem → ℝ) (hw : ∀ m, 0 ≤ w m) (m : τ.Mem) :
    0 ≤ τ.memoryWeightsFrom h w m := by
  induction h generalizing w with
  | nil => exact hw m
  | cons sa h ih =>
    exact ih _ (fun _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw i) ((τ.act i sa.1).nonneg _)) ((τ.up i sa.1 sa.2).nonneg _))

/-- Weights after starting at the initial mode and processing the completed history. -/
noncomputable def memoryWeights (τ : FMStrategy A Sig) (h : PersonalPast A Sig) :
    τ.Mem → ℝ :=
  τ.memoryWeightsFrom h (Distr.dirac τ.m₀)

/-- An implementation's behavioural representative. Updating on both the signal and the
observed action is essential when the implementation randomises its actions. -/
noncomputable def toHistoryStrategy (τ : FMStrategy A Sig) : HistoryStrategy A Sig :=
  fun h s => by
    classical
    let w := τ.memoryWeights h
    let mass := ∑ m, w m
    have hw : ∀ m, 0 ≤ w m :=
      fun m => τ.memoryWeightsFrom_nonneg h _ (Distr.dirac τ.m₀).nonneg m
    exact if hm : mass = 0 then τ.act τ.m₀ s else
      { prob := fun a => (∑ m, w m * τ.act m s a) / mass
        nonneg := fun a => div_nonneg
          (Finset.sum_nonneg fun m _ => mul_nonneg (hw m) ((τ.act m s).nonneg a))
          (Finset.sum_nonneg fun m _ => hw m)
        sum_eq_one := by
          rw [← Finset.sum_div, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
          exact div_self hm }

/-- Appending one observed action multiplies the total weight by its conditional probability.
This includes impossible histories, where both joint weights are zero. -/
theorem memoryWeights_sum_append (τ : FMStrategy A Sig) (h : PersonalPast A Sig)
    (s : Sig) (a : A) :
    (∑ m, τ.memoryWeights (h ++ [(s, a)]) m) =
      (∑ m, τ.memoryWeights h m) * τ.toHistoryStrategy h s a := by
  classical
  have step (w : τ.Mem → ℝ) :
      τ.memoryWeightsFrom (h ++ [(s, a)]) w =
        fun m' => ∑ m, τ.memoryWeightsFrom h w m * τ.act m s a * τ.up m s a m' := by
    induction h generalizing w with
    | nil => rfl
    | cons sa h ih => exact ih _
  have nonneg (m : τ.Mem) : 0 ≤ τ.memoryWeights h m :=
    τ.memoryWeightsFrom_nonneg h _ (Distr.dirac τ.m₀).nonneg m
  have weights :
      (∑ m, τ.memoryWeights (h ++ [(s, a)]) m) =
        ∑ m, τ.memoryWeights h m * τ.act m s a := by
    simp only [memoryWeights, step]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
  rw [weights]
  unfold toHistoryStrategy
  dsimp only
  split_ifs with hm
  · have hw : ∀ m, τ.memoryWeights h m = 0 := by
      intro m
      have hle := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => nonneg i)
        (Finset.mem_univ m)
      exact le_antisymm (hm ▸ hle) (nonneg m)
    simp [hw]
  · change _ = (∑ m, τ.memoryWeights h m) *
      ((∑ m, τ.memoryWeights h m * τ.act m s a) / (∑ m, τ.memoryWeights h m))
    exact (mul_div_cancel₀ _ hm).symm

/-- A one-mode implementation always chooses from the action distribution of its only mode. -/
theorem toHistoryStrategy_eq_of_memoryless (τ : FMStrategy A Sig) (hτ : τ.IsMemoryless) :
    τ.toHistoryStrategy = fun _ s => τ.act τ.m₀ s := by
  classical
  have hu := univ_eq_singleton_of_card_one τ.m₀ hτ
  funext h s
  apply Distr.ext
  intro a
  unfold toHistoryStrategy
  dsimp only
  split_ifs with hm
  · rfl
  · change (∑ m, τ.memoryWeights h m * τ.act m s a) / (∑ m, τ.memoryWeights h m) = _
    rw [hu] at hm ⊢
    simp only [Finset.sum_singleton] at hm ⊢
    exact mul_div_cancel_left₀ _ hm

end FMStrategy

namespace HistoryStrategy

variable {A Sig : Type*} [Fintype A]

/-- Use the same action distribution whenever the current signal is the same. -/
def ofSignal (act : Sig → Distr A) : HistoryStrategy A Sig := fun _ s => act s

/-- A deterministic memoryless strategy specified by an action for each signal. -/
noncomputable def ofAction [DecidableEq A] (act : Sig → A) : HistoryStrategy A Sig :=
  ofSignal fun s => Distr.dirac (act s)

/-- The canonical behavioural representatives of implementations using at most `b` modes. -/
noncomputable def bounded (b : ℕ) : Set (HistoryStrategy A Sig) :=
  FMStrategy.toHistoryStrategy '' boundedStrategies b

/-- The canonical behavioural representatives of finite-memory implementations. -/
noncomputable def finiteMemory : Set (HistoryStrategy A Sig) :=
  Set.range FMStrategy.toHistoryStrategy

/-- All randomised memoryless strategies, the behavioural form of the paper's one-mode class. -/
def memoryless : Set (HistoryStrategy A Sig) := Set.range ofSignal

/-- All discrete (pure) behavioural strategies. -/
def discrete : Set (HistoryStrategy A Sig) := {τ | ∀ h s, (τ h s).IsDirac}

/-- The memoryless deterministic (MD) class. -/
def md : Set (HistoryStrategy A Sig) := memoryless ∩ discrete

theorem ofAction_mem_md [DecidableEq A] (act : Sig → A) : ofAction act ∈ md := by
  refine ⟨⟨_, rfl⟩, fun h s => ⟨act s, ?_⟩⟩
  simp [ofAction, ofSignal, Distr.dirac]

theorem md_nonempty [Nonempty A] : (md : Set (HistoryStrategy A Sig)).Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨ofAction (fun _ => a), ofAction_mem_md _⟩

theorem memoryless_nonempty [Nonempty A] :
    (memoryless : Set (HistoryStrategy A Sig)).Nonempty := by
  obtain ⟨σ, hσ⟩ := md_nonempty (A := A) (Sig := Sig)
  exact ⟨σ, hσ.1⟩

theorem univ_nonempty [Nonempty A] : (Set.univ : Set (HistoryStrategy A Sig)).Nonempty := by
  obtain ⟨σ, _⟩ := memoryless_nonempty (A := A) (Sig := Sig)
  exact ⟨σ, Set.mem_univ σ⟩

theorem bounded_one_eq_memoryless : bounded (A := A) (Sig := Sig) 1 = memoryless := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    change Fintype.card τ.Mem ≤ 1 at hτ
    have : Nonempty τ.Mem := ⟨τ.m₀⟩
    have hcard : τ.IsMemoryless := le_antisymm hτ Fintype.card_pos
    exact ⟨τ.act τ.m₀, τ.toHistoryStrategy_eq_of_memoryless hcard |>.symm⟩
  · rintro ⟨act, rfl⟩
    let τ : FMStrategy A Sig :=
      { Mem := Unit
        m₀ := ()
        act := fun _ => act
        up := fun _ _ _ => Distr.dirac () }
    have hτ : τ.IsMemoryless := by simp [τ, FMStrategy.IsMemoryless]
    exact ⟨τ, hτ.le, τ.toHistoryStrategy_eq_of_memoryless hτ⟩

end HistoryStrategy

/-- Form a set of admissible behavioural profiles from individual strategy classes. -/
def historyProfiles {k : ℕ} {A Sig : Type*} [Fintype A]
    (classes : Fin k → Set (HistoryStrategy A Sig)) : Set (HistoryProfile k A Sig) :=
  {σ | ∀ i, σ i ∈ classes i}

end FMS

end
