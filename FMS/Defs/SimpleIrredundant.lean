module

public import FMS.Statements.Sec4.Irredundant
public import FMS.Defs.SimpleReachability

@[expose] public section

namespace FMS.SimpleIrredundant

open Statements.IrredundantLB

/-- States of the pre-sampled reduction. The initial state and the two sinks carry no
sample. The query and selection states carry the hidden sample `r` to the state `g r`. -/
inductive State (n m k : ℕ)
  | start
  | initQ (r : Fin (2 * m)) (β : Fin m) (γ : Bool) (j : Fin m)
  | evalQ (r : Fin (2 * m)) (β : Fin m) (γ : Bool) (i : Fin n) (j : Fin m)
      (v V VS : Bool) (b : Fin (k + 1))
  | select (r : Fin (2 * m)) (β : Fin m) (γ : Bool) (i : Fin n)
      (v V VS : Bool) (b : Fin (k + 1))
  | g (r : Fin (2 * m))
  | top
  | bot
  deriving DecidableEq

set_option synthInstance.maxSize 1024 in
deriving instance Fintype for State

variable {n m k : ℕ}

/-- Attach the sample to a state of the original reduction, identifying all losing sinks. -/
def attach (r : Fin (2 * m)) : IRState n m k → State n m k
  | .start => .start
  | .initQ β γ j => .initQ r β γ j
  | .evalQ β γ i j v V VS b => .evalQ r β γ i j v V VS b
  | .select β γ i v V VS b => .select r β γ i v V VS b
  | .g => .g r
  | .top => .top
  | .bot _ => .bot

/-- Erase the hidden sample, using the original reduction's distinguished losing sink. -/
def State.erase [NeZero m] : State n m k → IRState n m k
  | .start => .start
  | .initQ _ β γ j => .initQ β γ j
  | .evalQ _ β γ i j v V VS b => .evalQ β γ i j v V VS b
  | .select _ β γ i v V VS b => .select β γ i v V VS b
  | .g _ => .g
  | .top => .top
  | .bot => botOne

/-- The hidden sample retained in a state. The default at the initial state and at either
sink has no effect on play. -/
def State.sample [NeZero m] : State n m k → Fin (2 * m)
  | .initQ r .. | .evalQ r .. | .select r .. | .g r => r
  | _ => 0

/-- Signals depend only on the original state, so neither player observes the sample. -/
def State.emit [NeZero m] (s : State n m k) : (Fin 2 → IRSig n m) × State n m k :=
  (s.erase.sig, s)

/-- The deterministic move after the draw. At `g r`, the paper's sample 1 corresponds
to Lean's index 0. The initial-state clause is superseded by the draw in `game`. -/
def step [NeZero m] (φ : DNF n m) (s : State n m k) (a : Fin 2 → Bool) : State n m k :=
  match s with
  | .g r => if r = 0 then .top else .bot
  | s => attach s.sample (irStep φ s.erase a)

/-- The state selected by a pair in the initial uniform draw. -/
def initial [NeZero m] (q : Fin (m * (2 * m))) : State n m k :=
  let (β, r) := finProdFinEquiv.symm q
  .initQ r β false 0

/-- The revised reduction. The initial transition samples the pair uniformly.
Every later transition is deterministic. -/
noncomputable def game [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityGame 2 (State n m k) Bool (IRSig n m) where
  trans s a := if s = .start then uniformImage fun q => (initial q : State n m k).emit
    else Distr.dirac (step φ s a).emit
  s₀ := .start
  sig₀ _ := .neutral

/-- Target of the maximising player. -/
def target (n m k : ℕ) : Finset (State n m k) := {.top}

/-- The auxiliary states jointly denoted by `g` in the paper. -/
def auxiliary (n m k : ℕ) : Finset (State n m k) := Finset.univ.image State.g

end FMS.SimpleIrredundant

end
