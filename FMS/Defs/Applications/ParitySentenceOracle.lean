module

public import FMS.Defs.Applications.ParitySentence

/-!
# A rational oracle for the tail payoff block

A semantic regression for `GameInput.tailPayoffConstraints`, kept as executable checks so that
proofs can reuse it as an oracle.

* `Oracle.evalM` evaluates a quantifier-free matrix at a *rational* valuation. Comparisons on
  `ℚ` are decidable, and the evaluation agrees with `QFMatrix.realize` under the cast `ℚ → ℝ`.
  That agreement is not proved here; the checks are regressions, not lemmas.
* `Oracle.intended` builds the intended witness of the block from a profile valuation:
  * the labelled masses, computed from the normalised table probabilities;
  * the reachability rounds by the squaring recurrence;
  * the bottom, `out` and `occ` flags from their definitions;
  * the expected component values, supplied per state by hand.
* `Oracle.accepts kind values y` evaluates `payoffMatrixWith (tailBlock kind)` at the constants,
  the profile, the payoff `y` and the intended witness with the given values.

The fixture `threeState` has one action, one signal and one mode (`b = 1`), so the induced chain
is the game graph. It has three states and reward literals `0, 1, 2`:

* `0 → 1` and `0 → 2`, each with probability `1/2` and reward `1` (transient state `0`);
* `1 → 1` with reward `2`: a BSCC whose largest priority `2` is even (good), liminf = limsup = 2;
* `2 → 2` with reward `0` (`3/5`) or `1` (`2/5`): a BSCC whose largest priority `1` is odd (bad),
  liminf `0`, limsup `1`.

Expected payoffs from state `0`: parity `1/2`, liminf `1`, limsup `3/2`. The checks below are
`decide +kernel` proofs that the block accepts these values. They also check that it rejects a
wrong payoff, a wrong component value and a wrong first-step value.
-/

@[expose] public section

namespace FMS.FOR.ExFOR.Oracle

/-- Rational evaluation of a sparse polynomial. -/
def evalPoly {n : ℕ} (p : SparsePoly n) (v : Fin n → ℚ) : ℚ :=
  (p.terms.map fun (c, xs) => c * (xs.map v).prod).sum

/-- Rational evaluation of a quantifier-free matrix. -/
def evalM {n : ℕ} (v : Fin n → ℚ) : QFMatrix n → Bool
  | .truth => true
  | .falsity => false
  | .atom .eq p q => evalPoly p v == evalPoly q v
  | .atom .lt p q => decide (evalPoly p v < evalPoly q v)
  | .atom .le p q => decide (evalPoly p v ≤ evalPoly q v)
  | .neg p => !(evalM v p)
  | .conj p q => evalM v p && evalM v q
  | .disj p q => evalM v p || evalM v q
  | .imp p q => !(evalM v p) || evalM v q

/-- Values of the named witness coordinates. -/
structure NamedValues (N R : ℕ) where
  lab : Fin N → Fin N → Fin R → ℚ
  reach : Fin (closureRounds N + 1) → Fin N → Fin N → ℚ
  bottom : Fin N → ℚ
  out : Fin N → Fin R → ℚ
  occ : Fin N → Fin R → ℚ
  value : Fin N → ℚ

/-- Lay out named values in the witness order of `tailWitnessAt`. -/
def layout {N R : ℕ} (nv : NamedValues N R) (i : Fin (tailWitnessWidth N R)) : ℚ :=
  let tw := tailWitnessAt (n := tailWitnessWidth N R) id
  let all (m : ℕ) : List (Fin m) := List.ofFn id
  let hits : List ℚ :=
    ((all N).flatMap fun x => (all N).flatMap fun y => (all R).filterMap fun ρ =>
        if tw.lab x y ρ = i then some (nv.lab x y ρ) else none) ++
    ((all _).flatMap fun s => (all N).flatMap fun x => (all N).filterMap fun y =>
        if tw.reach s x y = i then some (nv.reach s x y) else none) ++
    ((all N).filterMap fun x => if tw.bottom x = i then some (nv.bottom x) else none) ++
    ((all N).flatMap fun x => (all R).filterMap fun ρ =>
        if tw.out x ρ = i then some (nv.out x ρ) else none) ++
    ((all N).flatMap fun x => (all R).filterMap fun ρ =>
        if tw.occ x ρ = i then some (nv.occ x ρ) else none) ++
    ((all N).filterMap fun x => if tw.value x = i then some (nv.value x) else none)
  match hits with
  | [q] => q
  | _ => -1000  -- a coordinate hit zero or several times: the layout is not a bijection

/-- Reachability after `s` squaring rounds, by the recurrence (the intended `reach` flags). -/
def reachRounds {N : ℕ} (edge : Fin N → Fin N → Bool) : ℕ → Fin N → Fin N → Bool
  | 0 => fun x y => decide (x = y) || edge x y
  | s + 1 => fun x z =>
    (List.ofFn fun y => reachRounds edge s x y && reachRounds edge s y z).any id

def flag (b : Bool) : ℚ := if b then 1 else 0

/-- The intended witness, from the labelled masses and the hand-supplied values. -/
def intended {N R : ℕ} (lab : Fin N → Fin N → Fin R → ℚ) (value : Fin N → ℚ) :
    NamedValues N R :=
  let edge x y := (List.ofFn fun ρ => decide (0 < lab x y ρ)).any id
  let reach (s : ℕ) := reachRounds edge s
  let top := reach (closureRounds N)
  let out y ρ := (List.ofFn fun z => decide (0 < lab y z ρ)).any id
  { lab := lab
    reach := fun s x y => flag (reach s x y)
    bottom := fun x => flag ((List.ofFn fun y => !top x y || top y x).all id)
    out := fun y ρ => flag (out y ρ)
    occ := fun x ρ => flag ((List.ofFn fun y => top x y && out y ρ).any id)
    value := value }

/-- The fixture. -/
def threeState : GameInput 1 3 1 1 3 5 where
  precision := 2
  initial := 0
  initialSignal := fun _ => 0
  reward := fun r => .binary (r.val : ℚ)
  entry := ![⟨0, fun _ => 0, fun _ => 1, fun _ => 0, 1, .positive 2 0⟩,
    ⟨0, fun _ => 0, fun _ => 1, fun _ => 0, 2, .positive 2 0⟩,
    ⟨1, fun _ => 0, fun _ => 2, fun _ => 0, 1, .positive 2 0⟩,
    ⟨2, fun _ => 0, fun _ => 0, fun _ => 0, 2, .positive 3 0⟩,
    ⟨2, fun _ => 0, fun _ => 1, fun _ => 0, 2, .positive 2 0⟩]

abbrev bOne : Fin 1 → ℕ := fun _ => 1

theorem bOne_pos : ∀ i, 0 < bOne i := fun _ => Nat.one_pos

abbrev N₃ : ℕ := GameInput.stateCount (states := 3) (signals := 1) bOne

/-- State `i` of the fixture as an induced-chain index. -/
def st (i : Fin 3) : Fin N₃ := Fin.cast rfl i

/-- Values `(a, b, c)` at the states `0, 1, 2`. -/
def vals (a b c : ℚ) (i : Fin N₃) : ℚ := ![a, b, c] (Fin.cast rfl i)

def noNumbers : Fin 0 → InputNumber := ![]

/-- Constants: normalised probabilities and reward values, as in the solution of `𝒞_G`. Other
coordinates are not read by the block. -/
def constants (i : Fin (threeState.constantWidth noNumbers)) : ℚ :=
  let probs := (List.ofFn fun t => (threeState.probIndex noNumbers t, threeState.probability t))
  let rews := (List.ofFn fun r => (threeState.rewardIndex noNumbers r, (threeState.reward r).value))
  match (probs ++ rews).find? (·.1 = i) with
  | some (_, q) => q
  | none => 0

/-- With one action and one mode every strategy coordinate is `1`. -/
def profile (_ : Fin (profileWidth 1 1 bOne)) : ℚ := 1

/-- Labelled masses of the fixture, by the products of `labelConstraints`. -/
def labels (src dst : Fin N₃) (ρ : Fin 3) : ℚ :=
  let number := threeState.stateIndex bOne bOne_pos (threeState.stateCount_pos bOne bOne_pos)
  let (v, _, _) := number.symm src
  let (v', _, s') := number.symm dst
  ((threeState.labelOutcomes 0 v v' s' ρ).map threeState.probability).sum

/-- Evaluate the block at the intended witness with the given values and payoff. -/
def accepts (kind : TailKind) (value : Fin N₃ → ℚ) (y : ℚ) : Bool :=
  let P := threeState.tailBlock kind bOne
  evalM (Fin.append profile (Fin.append (fun _ : Fin 1 => y)
      (Fin.append (layout (intended labels value)) constants)))
    (threeState.payoffMatrixWith noNumbers bOne P bOne_pos 0)

/-! ### Checks -/

/-- The witness layout is a bijection (no coordinate hit twice or never). -/
example : (List.ofFn (layout (intended labels (fun _ => 0)))).all (· != -1000) = true := by
  decide +kernel

/-- The induced states are numbered by game state (one mode, one signal). -/
example : labels (st 0) (st 1) 1 = 1 / 2 ∧ labels (st 0) (st 2) 1 = 1 / 2 ∧
    labels (st 1) (st 1) 2 = 1 ∧ labels (st 2) (st 2) 0 = 3 / 5 ∧
    labels (st 2) (st 2) 1 = 2 / 5 ∧ labels (st 1) (st 2) 1 = 0 := by
  decide +kernel

-- Parity: good BSCC {1}, bad BSCC {2}, payoff 1/2.
example : accepts .parity (vals (1 / 2) (1) (0)) (1 / 2) = true := by decide +kernel
example : accepts .parity (vals (1 / 2) (1) (0)) 1 = false := by decide +kernel
example : accepts .parity (vals (1 / 2) (1) (1)) (1 / 2) = false := by decide +kernel
example : accepts .parity (vals (1) (1) (0)) 1 = false := by decide +kernel

-- Liminf: component values 2 and 0, payoff 1.
example : accepts .liminf (vals (1) (2) (0)) 1 = true := by decide +kernel
example : accepts .liminf (vals (1) (2) (1)) (3 / 2) = false := by decide +kernel

-- Limsup: component values 2 and 1, payoff 3/2.
example : accepts .limsup (vals (3 / 2) (2) (1)) (3 / 2) = true := by decide +kernel
example : accepts .limsup (vals (1) (2) (0)) 1 = false := by decide +kernel

end FMS.FOR.ExFOR.Oracle

end
