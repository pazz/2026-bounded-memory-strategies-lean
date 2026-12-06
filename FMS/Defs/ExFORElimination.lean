module

public import FMS.Defs.ExFORConstants
public import FMS.Defs.Procedure

/-!
# §6 symbolic elimination

The fixed decreasing schedule retains each snapshot's state and edge indicators alongside its
labels. State elimination item (4) in §6 copies the probability,
duration and reward of each off-diagonal edge incident to $z$ from the previous snapshot if
$e_{z,j}=1$ and sets them to zero otherwise. “Once $z$ is eliminated, these labels no longer
affect the remaining chain or its payoff.” Item (2) handles the self-loop at $z$. The initial
duration is one even off the support, as in §6. Comparison with `procedureWithOrder` therefore
concerns supported labels and surviving states.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

variable {n : ℕ}

/-- The four coordinates of a snapshot edge. -/
structure EdgeLabels (n : ℕ) where
  present : Fin n
  prob : Fin n
  reward : Fin n
  duration : Fin n

namespace EdgeLabels

def copy (after before : EdgeLabels n) : QFMatrix n :=
  allOf [eq (var after.present) (var before.present), eq (var after.prob) (var before.prob),
    eq (var after.reward) (var before.reward), eq (var after.duration) (var before.duration)]

def zero (e : EdgeLabels n) : QFMatrix n :=
  allOf [eq (var e.present) (constant 0), eq (var e.prob) (constant 0),
    eq (var e.reward) (constant 0), eq (var e.duration) (constant 0)]

end EdgeLabels

def isOne (i : Fin n) : QFMatrix n := eq (var i) (constant 1)
def isZero (i : Fin n) : QFMatrix n := eq (var i) (constant 0)

/-- A single snapshot in the ambient variable context. -/
structure Snapshot (N n : ℕ) where
  state : Fin N → Fin n
  edge : Fin N → Fin N → EdgeLabels n

def snapshotWidth (N : ℕ) : ℕ := N + N * N * 4
def witnessWidth (N : ℕ) : ℕ := (2 * N) * snapshotWidth N + N

def snapshotAt {N : ℕ} (w : Fin (witnessWidth N) → Fin n)
    (j : Fin (2 * N)) : Snapshot N n :=
  let index (i : Fin (snapshotWidth N)) := w (Fin.castAdd N (finProdFinEquiv (j, i)))
  let edgeIndex (x y : Fin N) (field : Fin 4) :=
    index (Fin.natAdd N (finProdFinEquiv (finProdFinEquiv (x, y), field)))
  { state := fun x => index (Fin.castAdd _ x)
    edge := fun x y => ⟨edgeIndex x y 0, edgeIndex x y 1, edgeIndex x y 2, edgeIndex x y 3⟩ }

def otherSum {N : ℕ} (z : Fin N) (f : Fin N → SparsePoly n) : SparsePoly n :=
  sum (((List.ofFn id).filter (· ≠ z)).map f)

/-- TeX even snapshots, in zero-based coordinates. Equation denominators are cleared. -/
def loopConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) : QFMatrix n :=
  let oldLoop := before.edge z z
  let newLoop := after.edge z z
  let hasExit := lt (constant 0) (otherSum z fun x => var (before.edge z x).present)
  let removed : QFMatrix n := .conj (isOne oldLoop.present) (isZero newLoop.present)
  let clearDenom (x : Fin n) := sum [var x, monomial (-1) [x, oldLoop.prob]]
  let updateLabel (new old loop : Fin n) :=
    eq (clearDenom new) (sum [clearDenom old, monomial 1 [oldLoop.prob, loop]])
  allOf [
    allOf (List.ofFn fun x => eq (var (after.state x)) (var (before.state x))),
    casesOn hasExit newLoop.zero
      (allOf [isOne newLoop.present, eq (var newLoop.prob) (var oldLoop.prob),
        eq (var newLoop.reward) (var oldLoop.reward),
        eq (var newLoop.duration) (var oldLoop.duration)]),
    allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      let old := before.edge x y
      let new := after.edge x y
      if x ≠ z then new.copy old
      else if y = z then .truth
      else .conj (eq (var new.present) (var old.present))
        (casesOn removed
          (allOf [eq (clearDenom new.prob) (var old.prob),
            updateLabel new.reward old.reward oldLoop.reward,
            updateLabel new.duration old.duration oldLoop.duration])
          (allOf [eq (var new.prob) (var old.prob), eq (var new.reward) (var old.reward),
            eq (var new.duration) (var old.duration)]))))]

/-- TeX odd snapshots after the first. Deleting `z` zeros all its incident edge coordinates. -/
def stateConstraints {N : ℕ} (before after : Snapshot N n) (z : Fin N) : QFMatrix n :=
  let kept := isOne (after.state z)
  let deleted := isZero (after.state z)
  let keepGuard := allOf [isOne (before.state z),
    lt (constant 0) (otherSum z fun x => var (before.edge x z).present),
    eq (otherSum z fun x => var (before.edge z x).present) (constant 0)]
  .conj (allOf (List.ofFn fun x : Fin N =>
    if x = z then casesOn keepGuard kept deleted
    else eq (var (after.state x)) (var (before.state x))))
    (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      let old := before.edge x y
      let new := after.edge x y
      if x = z ∧ y = z then casesOn kept (new.copy old) new.zero
      else if x = z ∨ y = z then casesOn kept (new.copy old) new.zero
      else
        let first := before.edge x z
        let second := before.edge z y
        let path : QFMatrix n := .conj (isOne first.present) (isOne second.present)
        let direct := isOne old.present
        let usePath : QFMatrix n := .conj deleted path
        let pathProb := monomial 1 [first.prob, second.prob]
        let merge (out dir a b : Fin n) :=
          eq (monomial 1 [out, new.prob])
            (sum [monomial 1 [old.prob, dir], monomial 1 [first.prob, second.prob, a],
              monomial 1 [first.prob, second.prob, b]])
        .conj (casesOn (.conj deleted (.disj direct path)) (isOne new.present)
          (eq (var new.present) (var old.present)))
          (casesOn usePath
            (casesOn direct
              (allOf [eq (var new.prob) (sum [var old.prob, pathProb]),
                merge new.reward old.reward first.reward second.reward,
                merge new.duration old.duration first.duration second.duration])
              (allOf [eq (var new.prob) pathProb,
                eq (var new.reward) (sum [var first.reward, var second.reward]),
                eq (var new.duration) (sum [var first.duration, var second.duration])]))
            (allOf [eq (var new.prob) (var old.prob), eq (var new.reward) (var old.reward),
              eq (var new.duration) (var old.duration)])))))

/-- Process states from the last index down to zero. Each index gets a loop step and
each nonzero index also gets a state step. -/
def scheduleConstraints {N : ℕ} (w : Fin (witnessWidth N) → Fin n) : QFMatrix n :=
  allOf (List.ofFn fun t : Fin N =>
    let z : Fin N := t.rev
    let before := snapshotAt w ⟨2 * t.val, by have := t.isLt; omega⟩
    let afterLoop := snapshotAt w ⟨2 * t.val + 1, by have := t.isLt; omega⟩
    .conj (loopConstraints before afterLoop z)
      (if h : t.val + 1 < N then
        stateConstraints afterLoop (snapshotAt w ⟨2 * t.val + 2, by omega⟩) z
      else .truth))

/-- The payoff equations for the last snapshot and the designated initial state (index zero). -/
def finalConstraints {N : ℕ} (hN : 0 < N) (w : Fin (witnessWidth N) → Fin n)
    (out : Fin n) : QFMatrix n :=
  let start : Fin N := ⟨0, hN⟩
  let last := snapshotAt w ⟨2 * N - 1, by omega⟩
  let value (x : Fin N) := w (Fin.natAdd _ x)
  let diagonal (x : Fin N) :=
    eq (monomial 1 [value x, (last.edge x x).duration]) (var (last.edge x x).reward)
  let edge := last.edge start start
  allOf [
    eq (var out) (var (value start)),
    .disj (.conj (isOne edge.present) (diagonal start))
      (.conj (isZero edge.present)
        (eq (var (value start)) (otherSum start fun x =>
          let e := last.edge start x
          monomial 1 [e.present, e.prob, value x]))),
    allOf (List.ofFn fun x : Fin N =>
      if x = start then .truth
      else .disj (.conj (isOne (last.state x)) (diagonal x)) (isZero (last.state x)))]

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

abbrev ChainState (k states signals : ℕ) (b : Fin k → ℕ) :=
  Fin states × ((i : Fin k) → Fin (b i)) × (Fin k → Fin signals)

def stateCount (b : Fin k → ℕ) : ℕ :=
  states * ((∏ i, b i) * ∏ _ : Fin k, signals)

def baseStateIndex (b : Fin k → ℕ) :
    ChainState k states signals b ≃ Fin (stateCount (states := states) (signals := signals) b) :=
  ((Equiv.refl _).prodCongr ((finPiFinEquiv.prodCongr finPiFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

/-- Number the designated initial triple first, by swapping it with index zero. -/
def stateIndex (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (hN : 0 < stateCount (states := states) (signals := signals) b) :
    ChainState k states signals b ≃ Fin (stateCount (states := states) (signals := signals) b) :=
  let e := baseStateIndex b
  let initial := e (G.initial, fun i => ⟨0, hb i⟩, G.initialSignal)
  e.trans (Equiv.swap initial ⟨0, hN⟩)

theorem stateCount_pos (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) :
    0 < stateCount (states := states) (signals := signals) b :=
  Nat.zero_lt_of_lt ((baseStateIndex b) (G.initial, fun i => ⟨0, hb i⟩, G.initialSignal)).isLt

/-- First snapshot. Each term comes from an explicit outcome with the given source
and target state and the target signal vector. -/
def initialConstraints {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (snap : Snapshot (stateCount (states := states) (signals := signals) b) n)
    (player : Fin k) : QFMatrix n :=
  let number := G.stateIndex b hb (G.stateCount_pos b hb)
  allOf (List.ofFn fun src =>
    let (v, m, s) := number.symm src
    .conj (isOne (snap.state src)) (allOf (List.ofFn fun dst =>
      let (v', m', s') := number.symm dst
      let edge := snap.edge src dst
      let outcomes := (List.ofFn id).filter fun t =>
        let o := G.entry t
        o.source = v ∧ o.target = v' ∧ o.signal = s'
      let factors (t : Fin entries) :=
        let o := G.entry t
        c (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
          [x i (actionIndex (s i) (m i) (o.action i)),
            x i (updateIndex (s i) (m i) (o.action i) (m' i))]).flatten
      allOf [
        eq (var edge.prob) ⟨outcomes.map fun t => (1, factors t)⟩,
        .disj (.conj (lt (constant 0) (var edge.prob)) (isOne edge.present))
          (.conj (isZero edge.prob) (isZero edge.present)),
        isOne edge.duration,
        eq (monomial 1 [edge.reward, edge.prob])
          ⟨outcomes.map fun t =>
            (1, c (G.rewardIndex numbers ((G.entry t).reward player)) :: factors t)⟩,
        .imp (isZero edge.prob) (isZero edge.reward)])))

/-- Generate `Φᵢ` in any context with coordinates for strategies, output, witnesses and constants. -/
def payoffConstraints {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (witnessWidth (stateCount (states := states) (signals := signals) b)) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) : QFMatrix n :=
  let hN := G.stateCount_pos b hb
  allOf [G.initialConstraints numbers b hb x c (snapshotAt w ⟨0, by omega⟩) player,
    scheduleConstraints w, finalConstraints hN w y]

def payoffWidth {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) : ℕ :=
  profileWidth signals actions b +
    (1 + (witnessWidth (stateCount (states := states) (signals := signals) b) +
      G.constantWidth numbers))

/-- Standalone `Φᵢ`, with coordinate blocks `(x, y, w, c)`. -/
def payoffMatrix {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (player : Fin k) : QFMatrix (G.payoffWidth numbers b) :=
  let x i j := Fin.castAdd _ (profileIndex b ⟨i, j⟩)
  let rest := Fin.natAdd (profileWidth signals actions b)
  let y := rest (Fin.castAdd _ (0 : Fin 1))
  let w j := rest (Fin.natAdd 1 (Fin.castAdd _ j))
  let c j := rest (Fin.natAdd 1 (Fin.natAdd _ j))
  G.payoffConstraints numbers b hb player x y w c

/-- An assignment to `Φᵢ` in its standalone block order. -/
def payoffAssignment {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (x : Fin (profileWidth signals actions b) → ℝ) (y : ℝ)
    (w : Fin (witnessWidth (stateCount (states := states) (signals := signals) b)) → ℝ)
    (c : Fin (G.constantWidth numbers) → ℝ) : Fin (G.payoffWidth numbers b) → ℝ :=
  Fin.append x (Fin.append (fun _ : Fin 1 => y) (Fin.append w c))

end GameInput

end FMS.FOR.ExFOR

end
