module

public import FMS.Defs.Applications.Observed
public import FMS.Defs.ANR

/-!
# Public modes, safety and fixed opponents

In the public model the current state contains the entire public observation. Each
player chooses an action and its own next mode, jointly. Every joint distribution of
this pair factors as an action distribution and a conditional update distribution.
New modes become visible with the next state. Bounds are fixed before play.
-/

@[expose] public section

namespace FMS

namespace ObservedGame

variable {k : ℕ} {X L : Type*} {A : Fin k → Type*}
variable [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
variable (G : ObservedGame k X A L)

abbrev Modes (b : Fin k → ℕ) := (i : Fin k) → Fin (b i)

/-- The mode registers augment the public state. Taking an action cannot write
another player's register. -/
noncomputable def withPublicModes (b : Fin k → ℕ) (initial : Modes b) :
    ObservedGame k (X × Modes b) (fun i => A i × Fin (b i)) L where
  start := (G.start, initial)
  trans x u :=
    (G.trans x.1 (fun i => (u i).1)).image fun (l, y) => (l, (y, fun i => (u i).2))

/-- Separate action rows and own-action-dependent update rows, as indexed by
the §8 formula and rounding algorithm. Both use the old public mode vector. -/
structure PublicRows (X : Type*) (A : Fin k → Type*) [∀ i, Fintype (A i)]
    (b : Fin k → ℕ) where
  act : (i : Fin k) → X → Modes b → Distr (A i)
  up : (i : Fin k) → X → Modes b → A i → Distr (Fin (b i))

/-- The dependent sampling order is action first, then that action's update. -/
noncomputable def PublicRows.paired {b : Fin k → ℕ} (p : PublicRows X A b) :
    Stationary (X × Modes b) (fun i => A i × Fin (b i)) :=
  fun i (x, m) => (p.act i x m).mix fun a => (p.up i x m a).image (a, ·)

/-- The represented rows of the public strategy use the existing ANR convention. -/
def PublicRows.IsRepresented {b : Fin k → ℕ} (p : PublicRows X A b) (u : ℕ) : Prop :=
  (∀ i x m, ANR.HasBoundedRepresentation u u (p.act i x m)) ∧
    (∀ i x m a, ANR.HasBoundedRepresentation u u (p.up i x m a))

/-- Bounded regret in the public-state model compares only stationary rows.
Use on the public mode expansion with the same initial registers. -/
def IsStationaryEpsNash (obj : Fin k → Trace X A L → ℝ) (ε : ℝ) (p : Stationary X A) : Prop :=
  ∀ i (q : X → Distr (A i)),
    G.expected (stationaryProfile (Function.update p i q)) G.start (obj i) ≤
      G.expected (stationaryProfile p) G.start (obj i) + ε

/-- Public-memory regret allows every initial mode: a deviation is a strategy and
chooses its own initial mode. Opponents' initial registers and rows are fixed. -/
def IsPublicEpsNash (b : Fin k → ℕ) (initial : Modes b)
    (deviations : (i : Fin k) → Set
      (Policy (X × Modes b) (fun j => A j × Fin (b j)) L i))
    (obj : Fin k → Trace (X × Modes b) (fun j => A j × Fin (b j)) L → ℝ)
    (ε : ℝ) (p : Stationary (X × Modes b) (fun j => A j × Fin (b j))) : Prop :=
  let H := G.withPublicModes b initial
  let profile := stationaryProfile (L := L) p
  ∀ i m, m ∈ (Set.univ : Set (Fin (b i))) → ∀ q ∈ deviations i,
    H.expected (Function.update profile i q) (G.start, Function.update initial i m) (obj i) ≤
      H.expected profile H.start (obj i) + ε

/-- A survival bit stays false once the corresponding set is left. -/
noncomputable def survivalUpdate (safe : Fin k → Set X) (flags : Fin k → Bool) (x : X) : Fin k → Bool := by
  classical
  exact fun i => flags i && decide (x ∈ safe i)

/-- Survival is evaluated on the augmented chain. Any constraint on what the
strategies can read is imposed separately on the rows. -/
noncomputable def withSurvival (safe : Fin k → Set X) :
    ObservedGame k (X × (Fin k → Bool)) A L where
  start := (G.start, survivalUpdate safe (fun _ => true) G.start)
  trans x a := (G.trans x.1 a).image fun (l, y) => (l, (y, survivalUpdate safe x.2 y))

/-- Once a player has lost safety it cannot re-enter its safe set. -/
def HasPersistentExits (safe : Fin k → Set X) : Prop :=
  ∀ i x a l y, x ∉ safe i → 0 < G.trans x a (l, y) → y ∉ safe i

/-- Survival payoff as an average state reward in the expanded evaluation. -/
noncomputable def survivalMean (i : Fin k)
    (ω : Trace (X × (Fin k → Bool)) A L) : ℝ :=
  meanStateObjective (fun x => if x.2 i then 1 else 0) ω

/-- Stop an MDP on leaving its safe set. The label can be arbitrary in stopped
states, where the safety reward remains zero. -/
noncomputable def stopOutside (safe : Set X) (defaultLabel : L) :
    ObservedGame k X A L where
  start := G.start
  trans x a := by
    classical
    exact if x ∈ safe then G.trans x a else Distr.dirac (defaultLabel, x)

/-- Extend stationary rows to a larger state by projection. Used for the bound-preserving
case, where survival bits are for the chain only. -/
def pullStationary {Y : Type*} (f : Y → X) (p : Stationary X A) : Stationary Y A :=
  fun i y => p i (f y)

/-- Fix every other player's stationary policy. Retain all original joint actions and
labels as observations, since a deviator may remember past resolved actions. -/
noncomputable def response (p : Stationary X A) (i : Fin k) :
    ObservedGame 1 X (fun _ => A i) (((j : Fin k) → A j) × L) where
  start := G.start
  trans x u := by
    classical
    exact (Distr.independent (Function.update (fun j => p j x) i (Distr.dirac (u 0)))).mix
      fun a => (G.trans x a).image fun (l, y) => ((a, l), y)

end ObservedGame

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig)

/-- Each player can reconstruct the state and full public signal vector from its
own current signal, including at the initial stage. Common signals carrying the
state are a special case. -/
def SignalRevealsPublicObservation : Prop :=
  ∃ dec : Fin k → Sig → S × (Fin k → Sig),
    (∀ i, dec i (G.sig₀ i) = (G.s₀, G.sig₀)) ∧
    ∀ s a c t y, 0 < G.trans s a (c, t, y) → ∀ i, dec i (t i) = (y, t)

/-- Public interpretation of a game. It reveals the entire signal vector and state,
so information preservation must be established when comparing with the private model.
The reward vector is kept as a label for the path objective. -/
noncomputable def asObserved :
    ObservedGame k (S × (Fin k → Sig)) (fun _ => A) (Fin k → G.rewards) where
  start := (G.s₀, G.sig₀)
  trans x a := (G.trans x.1 a).image fun (r, s, y) => (r, (y, s))

end Game

end FMS

end
