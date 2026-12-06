module

public import FMS.Defs.IrredundantInput
public import FMS.Defs.SimpleIrredundant

@[expose] public section

namespace FMS.SimpleIrredundant

open Statements.IrredundantLB FOR.ExFOR IrredundantInput

variable {n m k : ℕ}

def rowLength : State n m k → ℕ
  | .start => m * (2 * m)
  | _ => 1

def rowOutcome [NeZero m] (φ : DNF n m) :
    (s : State n m k) → (Fin 2 → Bool) → Fin (rowLength s) →
      (Fin 2 → IRSig n m) × State n m k
  | .start, _, q => (initial q).emit
  | .initQ r β γ j, a, _ => (step φ (.initQ r β γ j) a).emit
  | .evalQ r β γ i j v V VS b, a, _ => (step φ (.evalQ r β γ i j v V VS b) a).emit
  | .select r β γ i v V VS b, a, _ => (step φ (.select r β γ i v V VS b) a).emit
  | .g r, a, _ => (step φ (.g r) a).emit
  | .top, a, _ => (step φ .top a).emit
  | .bot, a, _ => (step φ .bot a).emit

def rowCoeff : State n m k → ANRCoeff
  | .start => uniformCoeff (m * (2 * m))
  | _ => oneCoeff 2

/-- The explicit ANR rows, with one entry per sampled pair at the start and one entry per
row everywhere else. -/
abbrev table [NeZero m] (φ : DNF n m) (k : ℕ) : RowTable 2 (State n m k) Bool (IRSig n m) where
  len s _ := rowLength s
  out := rowOutcome φ
  coeff s _ _ := rowCoeff s

noncomputable def stateEquiv (n m k : ℕ) : State n m k ≃ Fin (Fintype.card (State n m k)) :=
  Fintype.equivFin _

/-- The pre-sampled game and its target on the input alphabet of numbered states. -/
noncomputable def gameFin [NeZero m] (φ : DNF n m) (k : ℕ) :=
  (game φ k).relabel (stateEquiv n m k) finTwoEquiv.symm (irSigEquiv n m)

noncomputable def targetFin (n m k : ℕ) :=
  (target n m k).map (stateEquiv n m k).toEmbedding

/-- The encoded reachability input at precision two. -/
noncomputable def input [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityInput 2 (Fintype.card (State n m k)) 2 (Fintype.card (IRSig n m))
      (Fintype.card (table φ k).Index) :=
  ReachabilityInput.ofTable (stateEquiv n m k) finTwoEquiv.symm (irSigEquiv n m) 2 .start
    (fun _ => .neutral) (table φ k)

end FMS.SimpleIrredundant

end
