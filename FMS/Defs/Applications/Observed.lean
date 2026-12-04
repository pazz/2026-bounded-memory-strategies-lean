module

public import FMS.Defs.MeanPayoff
public import FMS.Defs.HistoryStrategy

/-!
# Fully observed stochastic games for §8

The state includes public signals needed by a stationary policy. The transition emits a
label, observed along with the joint action and successor. Player-specific finite action
types let a public update choose only the owner's next mode. This construction does not
identify private-memory implementations with behavioural strategies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace FMS

namespace Distr

/-- Push forward a finite distribution, collecting coincident outcomes. -/
noncomputable def image {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Distr X) (f : X → Y) : Distr Y := by
  classical
  exact ⟨fun y => ∑ x, if f x = y then p x else 0,
    fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> simp [p.nonneg],
    by rw [Finset.sum_comm]; simpa using p.sum_eq_one⟩

/-- Sample from a finite distribution, then from a row selected by that sample. -/
noncomputable def mix {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Distr X) (q : X → Distr Y) : Distr Y :=
  ⟨fun y => ∑ x, p x * q x y,
    fun y => Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg _) ((q x).nonneg _),
    by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
      exact p.sum_eq_one⟩

/-- Independent choices by the players. -/
noncomputable def independent {k : ℕ} {A : Fin k → Type*} [∀ i, Fintype (A i)]
    (p : (i : Fin k) → Distr (A i)) : Distr ((i : Fin k) → A i) := by
  classical
  exact ⟨fun a => ∏ i, p i (a i), fun a => Finset.prod_nonneg fun i _ => (p i).nonneg _,
    by
      rw [← Fintype.prod_sum (fun i (a : A i) => p i a)]
      exact Finset.prod_eq_one fun i _ => (p i).sum_eq_one⟩

end Distr

/-- A finite concurrent transition system with a publicly observed transition label. -/
structure ObservedGame (k : ℕ) (X : Type*) (A : Fin k → Type*) (L : Type*)
    [Fintype X] [∀ i, Fintype (A i)] [Fintype L] where
  trans : X → ((i : Fin k) → A i) → Distr (L × X)
  start : X

namespace ObservedGame

variable {k : ℕ} {X L : Type*} {A : Fin k → Type*}
variable [Fintype X] [∀ i, Fintype (A i)] [Fintype L]
variable (G : ObservedGame k X A L)

/-- A chronological list of completed stages. -/
abbrev Past (X : Type*) (A : Fin k → Type*) (L : Type*) :=
  List (X × ((i : Fin k) → A i) × L)

/-- Behavioural strategies on the full public history and the current state. -/
abbrev Policy (X : Type*) (A : Fin k → Type*) (L : Type*) (i : Fin k) [∀ i, Fintype (A i)] :=
  Past X A L → X → Distr (A i)

abbrev Profile (X : Type*) (A : Fin k → Type*) (L : Type*) [∀ i, Fintype (A i)] :=
  (i : Fin k) → Policy X A L i

abbrev Stationary (X : Type*) (A : Fin k → Type*) [∀ i, Fintype (A i)] :=
  (i : Fin k) → X → Distr (A i)

/-- Interpret stationary rows as behavioural strategies. -/
def stationaryProfile (p : Stationary X A) : Profile X A L := fun i _ => p i

/-- A trace node carries the current state and the preceding stage's actions and label.
At time zero there is no preceding stage. -/
abbrev Node (X : Type*) (A : Fin k → Type*) (L : Type*) :=
  X × Option (((i : Fin k) → A i) × L)

abbrev Trace (X : Type*) (A : Fin k → Type*) (L : Type*) := ℕ → Node X A L

noncomputable def next (p : Profile X A L) (h : Past X A L) (x : X) :
    Distr (Node X A L) := by
  classical
  exact (Distr.independent (fun i => p i h x)).mix fun a =>
    (G.trans x a).image fun (l, y) => (y, some (a, l))

/-- The reward at stage t is carried by the node at time t+1. -/
def rewardAt (r : L → ℝ) (ω : Trace X A L) (t : ℕ) : ℝ :=
  ((ω (t + 1)).2.map fun al => r al.2).getD 0

section Measure

scoped instance instMeasurableNode : MeasurableSpace (Node X A L) := ⊤
scoped instance instMeasurableSingletonNode : MeasurableSingletonClass (Node X A L) := ⟨fun _ => trivial⟩

/-- Conditional next-node law on prefixes, using Mathlib's trajectory construction. -/
noncomputable def historyKernel (p : Profile X A L) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → Node X A L) (Node X A L) := by
  classical
  exact Kernel.ofFunOfCountable fun hist =>
    let node (t : ℕ) := if ht : t ≤ n then hist ⟨t, Finset.mem_Iic.2 ht⟩ else (G.start, none)
    let past := (List.range n).filterMap fun t =>
      (node (t + 1)).2.map fun al => ((node t).1, al.1, al.2)
    (G.next p past (node n).1).toPMF.toMeasure

instance (p : Profile X A L) (n : ℕ) : IsMarkovKernel (G.historyKernel p n) :=
  ⟨fun _ => by simp only [historyKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩

/-- The law of infinite plays from a specified initial state. -/
noncomputable def playLaw (p : Profile X A L) (x : X) : Measure (Trace X A L) :=
  Kernel.trajMeasure (X := fun _ => Node X A L) (Measure.dirac (x, none)) (G.historyKernel p)

instance (p : Profile X A L) (x : X) : IsProbabilityMeasure (G.playLaw p x) := by
  unfold playLaw
  infer_instance

/-- Expectation for a bounded measurable objective. Boundedness and measurability
are obligations of the uses of this definition. -/
noncomputable def expected (p : Profile X A L) (x : X) (obj : Trace X A L → ℝ) : ℝ :=
  ∫ ω, obj ω ∂G.playLaw p x

end Measure

noncomputable def meanObjective (r : L → ℝ) (ω : Trace X A L) : ℝ :=
  liminf (fun n => (∑ t ∈ Finset.range n, rewardAt r ω t) / (n : ℝ)) atTop

noncomputable def liminfObjective (r : L → ℝ) (ω : Trace X A L) : ℝ :=
  liminf (rewardAt r ω) atTop

noncomputable def limsupObjective (r : L → ℝ) (ω : Trace X A L) : ℝ :=
  limsup (rewardAt r ω) atTop

/-- Long-run average of state rewards. -/
noncomputable def meanStateObjective (r : X → ℝ) (ω : Trace X A L) : ℝ :=
  liminf (fun n => (∑ t ∈ Finset.range n, r (ω t).1) / (n : ℝ)) atTop

/-- Limsup of state rewards, as in the nonleavable-game theorem. -/
noncomputable def limsupStateObjective (r : X → ℝ) (ω : Trace X A L) : ℝ :=
  limsup (fun t => r (ω t).1) atTop

/-- Puterman's average criterion takes the liminf after expectation. -/
noncomputable def expectedAverage (p : Profile X A L) (x : X) (r : L → ℝ) : ℝ :=
  liminf (fun n => G.expected p x (fun ω =>
    (∑ t ∈ Finset.range n, rewardAt r ω t) / (n : ℝ))) atTop

/-- The discount parameter is the weight of the current stage. -/
noncomputable def discountedObjective (discount : ℝ) (r : L → ℝ) (ω : Trace X A L) : ℝ :=
  ∑' t, discount * (1 - discount) ^ t * rewardAt r ω t

/-- Safety includes the initial state. -/
noncomputable def safetyObjective (safe : Set X) (ω : Trace X A L) : ℝ := by
  classical
  exact if ∀ t, (ω t).1 ∈ safe then 1 else 0

/-- Ordinary regret for arbitrary unilateral behavioural deviations. -/
def IsEpsNash (obj : Fin k → Trace X A L → ℝ) (ε : ℝ) (p : Profile X A L) : Prop :=
  ∀ i (q : Policy X A L i),
    G.expected (Function.update p i q) G.start (obj i) ≤ G.expected p G.start (obj i) + ε

section ZeroSum

variable {U : Type*} [Fintype U] (H : ObservedGame 2 X (fun _ => U) L)

noncomputable def lowerValue (obj : Trace X (fun _ : Fin 2 => U) L → ℝ) (x : X) : ℝ :=
  ⨆ (p : Policy X (fun _ : Fin 2 => U) L 0),
    ⨅ (q : Policy X (fun _ : Fin 2 => U) L 1), H.expected ![p, q] x obj

noncomputable def upperValue (obj : Trace X (fun _ : Fin 2 => U) L → ℝ) (x : X) : ℝ :=
  ⨅ (q : Policy X (fun _ : Fin 2 => U) L 1),
    ⨆ (p : Policy X (fun _ : Fin 2 => U) L 0), H.expected ![p, q] x obj

/-- Two-sided strategy guarantee around a proposed value. -/
def IsSaddle (obj : Trace X (fun _ : Fin 2 => U) L → ℝ) (x : X) (v ε : ℝ)
    (p : Profile X (fun _ : Fin 2 => U) L) : Prop :=
  (∀ q, v - ε ≤ H.expected ![p 0, q] x obj) ∧
  (∀ q, H.expected ![q, p 1] x obj ≤ v + ε)

/-- A one-sided stationary guarantee around a proposed ordinary value. -/
def IsStationaryOptimal (obj : Trace X (fun _ : Fin 2 => U) L → ℝ) (x : X) (v ε : ℝ)
    (i : Fin 2) (p : X → Distr U) : Prop :=
  if i = 0 then
    ∀ q, v - ε ≤ H.expected ![(fun _ => p), q] x obj
  else
    ∀ q, H.expected ![q, (fun _ => p)] x obj ≤ v + ε

end ZeroSum

end ObservedGame
end FMS

end
