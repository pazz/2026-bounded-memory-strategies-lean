module

public import FMS.Defs.Applications.Observed

/-! # Quitting games and the finite-stage data used by Solan–Vieille -/

@[expose] public section

open Filter

namespace FMS

/-- Payoffs indexed by the nonempty set of players who stop. -/
abbrev QuitRewards (k : ℕ) := {s : Finset (Fin k) // s.Nonempty} → Fin k → ℝ

namespace QuitRewards

variable {k : ℕ} (r : QuitRewards k)

def IsNormalized : Prop :=
  (∀ i, r ⟨{i}, Finset.singleton_nonempty _⟩ i = 1) ∧
    ∀ s i, i ∈ s.val → r s i ≤ 1

abbrev Rows (k : ℕ) := Fin k → Distr Bool

/-- True means Stop. The empty set is the continuing state. -/
def stoppers (a : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter fun i => a i = true

noncomputable def game : ObservedGame k (Finset (Fin k)) (fun _ => Bool) Unit where
  start := ∅
  trans s a := Distr.dirac ((), if s = ∅ then stoppers a else s)

/-- The actual payoff sampled at the first nonempty stop set, and zero on nontermination. -/
noncomputable def objective (r : QuitRewards k) (i : Fin k)
    (ω : ObservedGame.Trace (k := k) (Finset (Fin k)) (fun _ => Bool) Unit) : ℝ := by
  classical
  exact if h : ∃ t, (ω t).1.Nonempty then r ⟨(ω (Nat.find h)).1, Nat.find_spec h⟩ i else 0

/-- On the only live history of each length, policies can be specified by stage alone. -/
def profile (seq : ℕ → Rows k) :
    ObservedGame.Profile (k := k) (Finset (Fin k)) (fun _ => Bool) Unit :=
  fun i h _ => seq h.length i

def IsSubgameEpsNash (ε : ℝ) (seq : ℕ → Rows k) : Prop :=
  ∀ n, (game (k := k)).IsEpsNash (r.objective) ε (profile fun t => seq (n + t))

def IsPeriodic (period : ℕ) (seq : ℕ → Rows k) : Prop :=
  0 < period ∧ ∀ n, seq (n + period) = seq n

/-- The box of continuation vectors with at least one coordinate at most one. -/
def continuationSet (k : ℕ) (ρ : ℝ) : Set (Fin k → ℝ) :=
  {w | (∀ i, |w i| ≤ ρ) ∧ ∃ i, w i ≤ 1}

/-- One-shot continuation-game expectation. -/
noncomputable def continuationPayoff (w : Fin k → ℝ) (x : Rows k) (i : Fin k) : ℝ :=
  ∑ a : Fin k → Bool, (Distr.independent x) a *
    (if h : (stoppers a).Nonempty then r ⟨stoppers a, h⟩ i else w i)

noncomputable def quitProbability (x : Rows k) : ℝ := 1 - ∏ i, x i false

/-- Every action in support is a near best reply in the one-shot continuation game. -/
def IsPerfectStageEq (w : Fin k → ℝ) (ε : ℝ) (x : Rows k) : Prop :=
  ∀ i a, 0 < x i a → ∀ b,
    r.continuationPayoff w (Function.update x i (Distr.dirac b)) i ≤
      r.continuationPayoff w (Function.update x i (Distr.dirac a)) i + ε

/-- Continuation value of the cyclic profile from stage n. -/
noncomputable def continuationValue (seq : ℕ → Rows k) (n : ℕ) (i : Fin k) : ℝ :=
  (game (k := k)).expected (profile fun t => seq (n + t)) ∅ (r.objective i)

/-- Size of a unary numerator, unary positive denominator, and a sign. -/
def unaryRatSize (q : ℚ) : ℕ := q.num.natAbs + q.den + 1

/-- Reward and error contribution to the unary input length. -/
def unaryInputSize (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ) : ℕ := by
  classical
  exact unaryRatSize ε + ∑ s, ∑ i, unaryRatSize (r s i)

/-- Maximum payoff magnitude, with one included for the quantitative choice of ρ. -/
noncomputable def maxRewardMagnitude : ℝ :=
  sSup ({1} ∪ Set.range (fun p : {s : Finset (Fin k) // s.Nonempty} × Fin k =>
    |r p.1 p.2|))

/-- The dyadic stage tolerance at grid parameter L. -/
noncomputable def stageError (L : ℕ) : ℝ := (2 : ℝ) ^ (-(40 * (L : ℤ)))

/-- Choose the least admissible L in the search bound. Existence for positive ε
and finite rewards is a proof obligation of the bound calculation. -/
def IsGridPrecision (ε : ℝ) (L : ℕ) : Prop :=
  let ρ := 2 * r.maxRewardMagnitude
  let A := 100 * ρ * (k + 1)
  let admissible := fun n => 1 ≤ n ∧ stageError n ≤ min (A ^ (-120 : ℤ)) ((min ε 1 / 6) ^ 6)
  admissible L ∧ ∀ n, admissible n → L ≤ n

/-- Cardinality bound for the finite continuation grid. -/
noncomputable def gridModeBound (L : ℕ) : ℕ :=
  let ρ := 2 * r.maxRewardMagnitude
  let η := stageError L / (ρ + 2)
  (1 + ⌈4 * ρ * k / η ^ 2⌉₊) ^ k

end QuitRewards
end FMS

end
