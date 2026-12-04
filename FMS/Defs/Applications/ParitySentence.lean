module

public import FMS.Defs.Applications.PayoffSentence
public import FMS.Defs.Applications.Tail

/-!
# Exact parity, liminf and limsup sentences

Paper, Section 8.1 (parity objectives):

> To extend Theorem 3.2 to parity objectives, we need a polynomial-size formula relating
> strategy profiles to their expected parity payoffs. Here we keep transitions with different
> priorities distinct, even when they have the same endpoints. Tests `p_e > 0` on their induced
> probabilities determine which transitions are present. Using auxiliary variables and
> polynomial constraints, we identify the good and bad BSCCs and express the probability of
> reaching a good BSCC through the usual reachability equations.
>
> Using this formula in the equilibrium and value encodings of §6 proves Theorem 3.2 for parity
> objectives.

Paper, proof of Corollary 8.8:

> For a fixed finite-memory profile, the payoff in a reached BSCC is almost surely the smallest
> or largest reward, respectively, among its positive-probability labelled transitions. These
> component values replace the good and bad BSCC payoffs in the exact encoding.

`GameInput.tailPayoffConstraints kind` is that formula, in the interface of
`payoffConstraints` (`Defs/ExFORElimination.lean`): free coordinates for the profile `x`, the
payoff `y`, a witness `w` and the input constants `c` of `𝒞_G`. `GameInput.tailBlock kind b` packs
it as a `PayoffBlock`, and the sentences are the generic §6 sentences of
`Defs/Applications/PayoffSentence.lean` with this block: `parityNashSentence`,
`parityThresholdSentence` (and `liminf…`, `limsup…`, all instances of `tailNashSentence` and
`tailThresholdSentence`). The strategy variables, `𝒞_G` and the prenex layout are those of §6.

## The witness (`TailWitness`, `tailWitnessAt`)

Let `N = stateCount b` be the number of induced-chain states `(v, 𝐦, 𝐬)`, numbered by
`stateIndex` (the initial state is index `0`), and `R = rewards` the size of the reward alphabet.
The player `j` whose payoff is defined is fixed; a *label* is a reward index `ρ : Fin R` of
player `j`. All auxiliary variables are reals; those called Boolean are forced to `0` or `1`.

1. `lab x y ρ` (`N·N·R` variables): the probability of moving from `x` to `y` with player `j`'s
   reward literal `ρ`. It equals the sum, over the table entries with source, target, target
   signals as in `(x, y)` and reward index `ρ` for player `j`, of the normalised coefficient
   times the action and update probabilities of every player, i.e. the same products as the
   first snapshot of §6 (`initialConstraints`), split by player `j`'s label instead of summed.
   The labelled transition `(x, y, ρ)` is *present* iff `lab x y ρ > 0` (the paper's test
   `p_e > 0`).
2. `reach s x y` (`(L+1)·N·N` Booleans, `L = closureRounds N = N.size`): reachability by
   repeated squaring. `reach 0 x y = 1` iff `x = y` or some `(x, y, ρ)` is present;
   `reach (s+1) x z = 1` iff `reach s x y = reach s y z = 1` for some `y`. Since
   `2 ^ L > N`, `reach L` is the reflexive-transitive closure of the support graph.
3. `bottom x` (`N` Booleans): `bottom x = 1` iff every `y` with `reach L x y = 1` has
   `reach L y x = 1`, i.e. `x` lies in a bottom strongly connected component (BSCC).
4. `out y ρ` (`N·R` Booleans): `out y ρ = 1` iff some `(y, z, ρ)` is present.
   `occ x ρ` (`N·R` Booleans): `occ x ρ = 1` iff `out y ρ = 1` for some `y` with
   `reach L x y = 1`. For a bottom state `x`, the states reachable from `x` are its BSCC, which
   is closed, so `occ x ρ = 1` iff label `ρ` is carried by a positive-probability internal
   transition of the BSCC of `x` (`Game.componentLabels`).
5. `value x` (`N` reals): on a bottom state, the component value (`componentValue`):
   * parity: `value x = 0` if some occurring label has odd priority and no occurring label
     has a larger priority (the BSCC is bad), and `value x = 1` otherwise (good). The priority
     of a literal is `⌊value⌋.toNat`, as in `Game.parityPayoff`, computed when the formula is
     built, so parity is decided at construction time;
   * liminf (limsup): `value x` is the least (largest) reward constant `c_ρ` of `𝒞_G` over the
     occurring labels, encoded as "equal to one occurring `c_ρ` and `≤` (`≥`) every occurring
     `c_ρ`", and `0` if no label occurs (as `sInf ∅ = sSup ∅ = 0` in `Game.liminfPayoff` and
     `Game.limsupPayoff`).

   On a state with `bottom x = 0`, the first-step equation
   `value x = ∑_z ∑_ρ lab x z ρ · value z`. The payoff is `y = value 0`.

## Why there is no separate zero boundary

A natural variant adds the boundary `r_x = 0` when no good BSCC is
reachable from `x`, to rule out spurious harmonic solutions. It is not needed here, because the
value is fixed on *every* bottom state, bad BSCCs included (to `0` for parity). The unknowns
are then exactly the transient states `T`; from each of them a BSCC is reached almost surely,
so the substochastic matrix `P_TT` has spectral radius `< 1`, `I - P_TT` is invertible and the
first-step system has the unique solution
`value x = ∑_{BSCC B} Pr_x(reach B) · componentValue(B)`. With `0/1` values this is the paper's
"probability of reaching a good BSCC through the usual reachability equations". Leaving out the
redundant boundary keeps the formula smaller and leaves nothing extra to verify.

## Deviations from the paper (documented, not silent)

* Labels are the reward indices of the payoff player only (`N·N·R` variables), not whole table
  entries (`N·N·entries`). Only player `j`'s reward matters for player `j`'s payoff, and a
  label is present iff some entry with that label has positive mass (all summands are
  nonnegative), so this is the paper's "keep transitions with different priorities distinct".
* Disjunctions (`anyOf`) and `0/1` flags (`boolFlag`) are Boolean connectives of the
  quantifier-free matrix, which the FO(ℝ) syntax of `Defs/FOR.lean` allows, instead of extra
  Boolean variables with polynomial equations. The polynomial decision procedure accepts
  Boolean combinations of sign conditions, so nothing changes for Lemma 6.5 or the PSPACE
  argument.
* No zero boundary (above).

## Size and shape

The block has exactly `tailWitnessWidth N R = N²R + (L+1)N² + 2NR + 2N` witness coordinates,
which is at most `6 (N+1)³ (R+1)` (`tailWitnessWidth_le`, a loose bound). Its constraints are: `N²R` label equations whose
monomials together are those of the first-snapshot probabilities (each of degree `2k+1`); `N²`
base and `L·N²` squaring flags, each a disjunction over `R` resp. `N` terms, so `O(N³ log N)`
atoms; `N` bottom tests with `N` implications each; `2NR` flags with `N` disjuncts each; the
parity values with `O(R²)` atoms per state (liminf/limsup `O(R)`); and `N` first-step equations
with `N·R` monomials of degree `2`. Degree: `tailPayoffConstraints_degree_le : ≤ max 2 (2k+1)`.
Everything is polynomial in `inputSize + N`. For the sentences the bound is to be stated in
`inputSize` alone: for fixed `k`, `N = states · ∏ b · signals^k ≤ C · (inputSize + 1)^(k+1)`
(unary memory bounds), as in `FMS/Sec6/SentenceSize.lean`. That arithmetic is left to the
proofs. The two sentences keep the two blocks of §6
(`nashSentenceWith_altDepth_le`, `nashSentenceWith_prefix_positive`, etc.).
-/

@[expose] public section

namespace FMS.FOR.ExFOR

variable {n : ℕ}

/-! ### Boolean helpers -/

/-- Disjunction of a list of matrices, `falsity` for the empty list. -/
def anyOf (ps : List (QFMatrix n)) : QFMatrix n := ps.foldr .disj .falsity

theorem realize_anyOf (v : Fin n → ℝ) (ps : List (QFMatrix n)) :
    (anyOf ps).realize v ↔ ∃ p ∈ ps, p.realize v := by
  induction ps <;> simp_all [anyOf, QFMatrix.realize]

/-- `flag` is the `0/1` truth value of `guard`. -/
def boolFlag (guard : QFMatrix n) (flag : Fin n) : QFMatrix n :=
  casesOn guard (isOne flag) (isZero flag)

theorem realize_boolFlag (v : Fin n → ℝ) (guard : QFMatrix n) (flag : Fin n) :
    (boolFlag guard flag).realize v ↔
      (guard.realize v ∧ v flag = 1) ∨ (¬ guard.realize v ∧ v flag = 0) := by
  simp [boolFlag, casesOn, isOne, isZero, eq, QFMatrix.realize, Comparison.realize,
    realize_var, realize_constant]

/-! ### Witness layout -/

/-- Which tail objective the component value encodes. -/
inductive TailKind
  | parity
  | liminf
  | limsup
  deriving DecidableEq

/-- The semantic payoff that the formula for `kind` encodes: `Game.parityPayoff`,
`Game.liminfPayoff` or `Game.limsupPayoff` (`Defs/Applications/Tail.lean`). -/
noncomputable def TailKind.payoff (kind : TailKind) {k : ℕ} {S A Sig : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig] (game : Game k S A Sig)
    (σ : FMProfile k A Sig) (j : Fin k) : ℝ :=
  match kind with
  | .parity => game.parityPayoff σ j
  | .liminf => game.liminfPayoff σ j
  | .limsup => game.limsupPayoff σ j

/-- Number of squaring rounds. `2 ^ closureRounds N > N` (`Nat.lt_size_self`), so after these
rounds the reachability matrix covers all paths of length `< N`. -/
def closureRounds (N : ℕ) : ℕ := N.size

theorem lt_two_pow_closureRounds (N : ℕ) : N < 2 ^ closureRounds N :=
  Nat.lt_size_self N

/-- Witness width: labelled masses, reachability rounds, bottom flags, `out` and `occ` flags,
values. -/
def tailWitnessWidth (N R : ℕ) : ℕ :=
  N * N * R + ((closureRounds N + 1) * (N * N) + (N + (N * R + (N * R + N))))

/-- The named coordinates of a tail witness in an ambient context of width `n`. -/
structure TailWitness (N R n : ℕ) where
  /-- Probability of the labelled transition `(x, y, ρ)`. -/
  lab : Fin N → Fin N → Fin R → Fin n
  /-- Reachability after `s` squaring rounds (Boolean). -/
  reach : Fin (closureRounds N + 1) → Fin N → Fin N → Fin n
  /-- `x` lies in a BSCC (Boolean). -/
  bottom : Fin N → Fin n
  /-- Some transition out of `y` carries label `ρ` (Boolean). -/
  out : Fin N → Fin R → Fin n
  /-- Some state reachable from `x` has an outgoing transition with label `ρ` (Boolean). -/
  occ : Fin N → Fin R → Fin n
  /-- Expected component value from `x`. -/
  value : Fin N → Fin n

/-- Split a witness block into its named coordinates, in the order of `tailWitnessWidth`. -/
def tailWitnessAt {N R : ℕ} (w : Fin (tailWitnessWidth N R) → Fin n) : TailWitness N R n :=
  let L := closureRounds N + 1
  let w₁ (i : Fin (L * (N * N) + (N + (N * R + (N * R + N))))) := w (Fin.natAdd (N * N * R) i)
  let w₂ (i : Fin (N + (N * R + (N * R + N)))) := w₁ (Fin.natAdd (L * (N * N)) i)
  let w₃ (i : Fin (N * R + (N * R + N))) := w₂ (Fin.natAdd N i)
  let w₄ (i : Fin (N * R + N)) := w₃ (Fin.natAdd (N * R) i)
  { lab := fun x y ρ => w (Fin.castAdd _ (finProdFinEquiv (finProdFinEquiv (x, y), ρ)))
    reach := fun s x y => w₁ (Fin.castAdd _ (finProdFinEquiv (s, finProdFinEquiv (x, y))))
    bottom := fun x => w₂ (Fin.castAdd _ x)
    out := fun y ρ => w₃ (Fin.castAdd _ (finProdFinEquiv (y, ρ)))
    occ := fun x ρ => w₄ (Fin.castAdd _ (finProdFinEquiv (x, ρ)))
    value := fun x => w₄ (Fin.natAdd (N * R) x) }

/-- The reflexive-transitive closure after the last round. -/
def TailWitness.reachable {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) : Fin n :=
  tw.reach (Fin.last _) x y

/-- `(x, y, ρ)` has positive probability. -/
def TailWitness.present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R) :
    QFMatrix n :=
  lt (constant 0) (var (tw.lab x y ρ))

/-! ### Graph constraints (independent of the game) -/

/-- Base matrix `I ∨ E` and the squaring rounds. The diagonal of `reach 0` is forced to `1`
(`isOne`, not a flag): reachability is reflexive, which the bottom test of
`componentConstraints` and the `occ` flags (`y = x`) rely on. -/
def closureConstraints {N R : ℕ} (tw : TailWitness N R n) : QFMatrix n :=
  .conj
    (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      if x = y then isOne (tw.reach 0 x y)
      else boolFlag (anyOf (List.ofFn fun ρ => tw.present x y ρ)) (tw.reach 0 x y))))
    (allOf (List.ofFn fun s : Fin (closureRounds N) =>
      allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun z : Fin N =>
        boolFlag (anyOf (List.ofFn fun y : Fin N =>
            .conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))))
          (tw.reach s.succ x z)))))

/-- Bottom-state test and the `out`/`occ` label flags. -/
def componentConstraints {N R : ℕ} (tw : TailWitness N R n) : QFMatrix n :=
  allOf [
    allOf (List.ofFn fun x : Fin N =>
      boolFlag (allOf (List.ofFn fun y : Fin N =>
          .imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))))
        (tw.bottom x)),
    allOf (List.ofFn fun y : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun z => tw.present y z ρ)) (tw.out y ρ))),
    allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun y : Fin N =>
          .conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))))
        (tw.occ x ρ)))]

/-- Liminf/limsup component value: `value x` equals the constant of one occurring label and is
bounded by (`bound`) every occurring label's constant, or is `0` if no label occurs. -/
def extremumValue {N R : ℕ} (tw : TailWitness N R n) (x : Fin N) (const : Fin R → Fin n)
    (bound : Fin n → Fin n → QFMatrix n) : QFMatrix n :=
  .disj
    (.conj (allOf (List.ofFn fun ρ => isZero (tw.occ x ρ))) (isZero (tw.value x)))
    (.conj
      (anyOf (List.ofFn fun ρ => .conj (isOne (tw.occ x ρ)) (eq (var (tw.value x)) (var (const ρ)))))
      (allOf (List.ofFn fun ρ => .imp (isOne (tw.occ x ρ)) (bound (tw.value x) (const ρ)))))

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- Priority of a reward literal, as in `Game.parityPayoff`: `⌊value⌋.toNat`. -/
def priority (ρ : Fin rewards) : ℕ := ((G.reward ρ).value.floor).toNat

/-- Table entries contributing to the labelled transition from chain state `(v, m, s)` to
`(v', m', s')` with reward index `ρ` for `player`. -/
def labelOutcomes (player : Fin k) (v v' : Fin states) (s' : Fin k → Fin signals)
    (ρ : Fin rewards) : List (Fin entries) :=
  (List.ofFn id).filter fun t =>
    let o := G.entry t
    o.source = v ∧ o.target = v' ∧ o.signal = s' ∧ o.reward player = ρ

/-- Labelled masses. The factors of an entry are those of `initialConstraints`: the
normalised coefficient, and for each player the action and update probabilities.

Semantically, `lab x y ρ` is `∑_r Game.labelledMass σ x y r` over the reward vectors `r` with
`r player = (G.reward ρ).value` (`Defs/Applications/Tail.lean`). Passing from reward vectors of
the represented game to reward indices of the table uses `G.Valid` (reward literals have
distinct values) and `G.Represents`. -/
def labelConstraints {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (stateCount (states := states) (signals := signals) b) rewards n) :
    QFMatrix n :=
  let number := G.stateIndex b hb (G.stateCount_pos b hb)
  allOf (List.ofFn fun src =>
    let (v, m, s) := number.symm src
    allOf (List.ofFn fun dst =>
      let (v', m', s') := number.symm dst
      let factors (t : Fin entries) :=
        let o := G.entry t
        c (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
          [x i (actionIndex (s i) (m i) (o.action i)),
            x i (updateIndex (s i) (m i) (o.action i) (m' i))]).flatten
      allOf (List.ofFn fun ρ : Fin rewards =>
        eq (var (tw.lab src dst ρ))
          ⟨(G.labelOutcomes player v v' s' ρ).map fun t => (1, factors t)⟩)))

/-- Component value at a bottom state `x`. -/
def componentValue {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (tw : TailWitness N rewards n)
    (x : Fin N) : QFMatrix n :=
  let const (ρ : Fin rewards) := c (G.rewardIndex numbers ρ)
  match kind with
  | .parity =>
    let labels := List.ofFn (id : Fin rewards → Fin rewards)
    let bad := anyOf ((labels.filter fun ρ => ¬ Even (G.priority ρ)).map fun ρ =>
      .conj (isOne (tw.occ x ρ))
        (allOf ((labels.filter fun ρ' => G.priority ρ < G.priority ρ').map fun ρ' =>
          isZero (tw.occ x ρ'))))
    ExFOR.casesOn bad (isZero (tw.value x)) (isOne (tw.value x))
  | .liminf => extremumValue tw x const fun val r => le (var val) (var r)
  | .limsup => extremumValue tw x const fun val r => le (var r) (var val)

/-- Component values on bottom states, first-step equations elsewhere, and the payoff at the
initial state (index `0`). -/
def valueConstraints {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (hN : 0 < N)
    (tw : TailWitness N rewards n) (y : Fin n) : QFMatrix n :=
  .conj (eq (var y) (var (tw.value ⟨0, hN⟩)))
    (allOf (List.ofFn fun x : Fin N =>
      ExFOR.casesOn (isOne (tw.bottom x)) (G.componentValue kind numbers c tw x)
        (eq (var (tw.value x)) (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
          monomial 1 [tw.lab x z ρ, tw.value z]))))))

/-- The tail payoff formula `Ψᵢ(x, y, w; c)` for objective `kind`, in the interface of
`payoffConstraints`. -/
def tailPayoffConstraints {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (stateCount (states := states) (signals := signals) b) rewards) →
      Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) : QFMatrix n :=
  let tw := tailWitnessAt w
  allOf [G.labelConstraints numbers b hb player x c tw, closureConstraints tw,
    componentConstraints tw, G.valueConstraints kind numbers c (G.stateCount_pos b hb) tw y]

/-- The tail payoff formula as an exchangeable payoff block. -/
def tailBlock (kind : TailKind) (b : Fin k → ℕ) : G.PayoffBlock b where
  width := tailWitnessWidth (stateCount (states := states) (signals := signals) b) rewards
  constraints numbers hb player x y w c := G.tailPayoffConstraints kind numbers b hb player x y w c

/-! ### Sentences -/

/-- `Valᵢ` for a tail objective: `∃ c w, 𝒞_G(c) ∧ Ψᵢ(x, y, w; c)`. -/
def tailValueFormula {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k) :
    Formula (profileWidth signals actions b + 1) :=
  G.valueFormulaWith numbers b (G.tailBlock kind b) hb player

/-- The §6 Nash sentence with the tail payoff formula. -/
def tailNashSentence (kind : TailKind) (b : Fin k → ℕ) (θ ε : InputNumber) : Sentence :=
  G.nashSentenceWith b (G.tailBlock kind b) θ ε

/-- The §6 threshold sentence with the tail payoff formula (first player's payoff). -/
def tailThresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (kind : TailKind) (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  G.thresholdSentenceWith b (G.tailBlock kind b) θ ε

/-- Theorem 3.2 (1) sentence for parity objectives. -/
abbrev parityNashSentence (b : Fin k → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailNashSentence .parity b θ ε

/-- Theorem 3.2 (2) sentence for parity objectives. -/
abbrev parityThresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailThresholdSentence .parity b θ ε

abbrev liminfNashSentence (b : Fin k → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailNashSentence .liminf b θ ε

abbrev liminfThresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailThresholdSentence .liminf b θ ε

abbrev limsupNashSentence (b : Fin k → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailNashSentence .limsup b θ ε

abbrev limsupThresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  G.tailThresholdSentence .limsup b θ ε

end GameInput

/-! ### Width and degree -/

theorem tailWitnessWidth_le (N R : ℕ) : tailWitnessWidth N R ≤ 6 * (N + 1) ^ 3 * (R + 1) := by
  have hL : closureRounds N + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.size_le.2 N.lt_two_pow_self)
  have hN : N ≤ N + 1 := Nat.le_succ N
  have hR : 1 ≤ R + 1 := Nat.succ_pos R
  have hsq : N * N ≤ (N + 1) * (N + 1) := Nat.mul_le_mul hN hN
  have hcube : (N + 1) * (N + 1) ≤ (N + 1) * ((N + 1) * (N + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hlin : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have e : (N + 1) ^ 3 * (R + 1) = (N + 1) * ((N + 1) * (N + 1)) * (R + 1) := by ring
  have e6 : 6 * (N + 1) ^ 3 * (R + 1) = 6 * ((N + 1) * ((N + 1) * (N + 1)) * (R + 1)) := by ring
  set M := (N + 1) * ((N + 1) * (N + 1)) * (R + 1)
  have h1 : N * N * R ≤ M := Nat.mul_le_mul (hsq.trans hcube) (Nat.le_succ R)
  have h2 : (closureRounds N + 1) * (N * N) ≤ M :=
    (Nat.mul_le_mul hL hsq).trans (Nat.le_mul_of_pos_right _ hR)
  have h3 : N * R ≤ M := Nat.mul_le_mul ((hN.trans hlin).trans hcube) (Nat.le_succ R)
  have h4 : N ≤ M := by
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ M := Nat.mul_le_mul ((hN.trans hlin).trans hcube) hR
  unfold tailWitnessWidth
  rw [e6]
  omega

namespace TailDegree

variable {d : ℕ}

private theorem allOf_le {ps : List (QFMatrix n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (allOf ps).degree ≤ d := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    exact max_le (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem anyOf_le {ps : List (QFMatrix n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (anyOf ps).degree ≤ d := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    exact max_le (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem allOf_ofFn_le {m : ℕ} {f : Fin m → QFMatrix n} (h : ∀ i, (f i).degree ≤ d) :
    (allOf (List.ofFn f)).degree ≤ d :=
  allOf_le fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i

private theorem anyOf_ofFn_le {m : ℕ} {f : Fin m → QFMatrix n} (h : ∀ i, (f i).degree ≤ d) :
    (anyOf (List.ofFn f)).degree ≤ d :=
  anyOf_le fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i

private theorem poly_le_iff (p : SparsePoly n) :
    p.degree ≤ d ↔ ∀ t ∈ p.terms, t.2.length ≤ d := by
  obtain ⟨l⟩ := p
  simp only [SparsePoly.degree]
  induction l with
  | nil => simp
  | cons t l ih => simp [List.foldr_cons, max_le_iff, ih]

private theorem monomial_le {c : ℚ} {xs : List (Fin n)} (h : xs.length ≤ d) :
    (monomial c xs).degree ≤ d := by
  simp [poly_le_iff, monomial, h]

private theorem sum_le {ps : List (SparsePoly n)} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (sum ps).degree ≤ d := by
  simp only [poly_le_iff, sum, List.mem_flatMap] at h ⊢
  rintro t ⟨p, hp, ht⟩
  exact h p hp t ht

private theorem atom_le {op : Comparison} {p q : SparsePoly n} (hp : p.degree ≤ d)
    (hq : q.degree ≤ d) : (QFMatrix.atom op p q).degree ≤ d := max_le hp hq

private theorem flag_le {g : QFMatrix n} {f : Fin n} (hg : g.degree ≤ d) (h1 : 1 ≤ d) :
    (boolFlag g f).degree ≤ d := by
  have hv : (var f).degree ≤ d := monomial_le (by simpa using h1)
  have hc (q : ℚ) : (constant q : SparsePoly n).degree ≤ d := monomial_le (by simp)
  exact max_le (max_le hg (atom_le hv (hc 1))) (max_le hg (atom_le hv (hc 0)))

private theorem isOne_le {f : Fin n} (h1 : 1 ≤ d) : (isOne f).degree ≤ d :=
  atom_le (monomial_le (by simpa using h1)) (monomial_le (by simp))

private theorem isZero_le {f : Fin n} (h1 : 1 ≤ d) : (isZero f).degree ≤ d :=
  atom_le (monomial_le (by simpa using h1)) (monomial_le (by simp))

private theorem present_le {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R)
    (h1 : 1 ≤ d) : (tw.present x y ρ).degree ≤ d :=
  atom_le (monomial_le (by simp)) (monomial_le (by simpa using h1))

theorem closureConstraints_degree_le {N R : ℕ} (tw : TailWitness N R n) :
    (closureConstraints tw).degree ≤ 1 := by
  refine max_le (allOf_ofFn_le fun x => allOf_ofFn_le fun y => ?_)
    (allOf_ofFn_le fun s => allOf_ofFn_le fun x => allOf_ofFn_le fun z => ?_)
  · split_ifs
    · exact isOne_le le_rfl
    · exact flag_le (anyOf_ofFn_le fun ρ => present_le tw x y ρ le_rfl) le_rfl
  · exact flag_le (anyOf_ofFn_le fun y => max_le (isOne_le le_rfl) (isOne_le le_rfl)) le_rfl

theorem componentConstraints_degree_le {N R : ℕ} (tw : TailWitness N R n) :
    (componentConstraints tw).degree ≤ 1 := by
  refine allOf_le ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl)
  · exact allOf_ofFn_le fun x => flag_le (allOf_ofFn_le fun y =>
      max_le (isOne_le le_rfl) (isOne_le le_rfl)) le_rfl
  · exact allOf_ofFn_le fun y => allOf_ofFn_le fun ρ =>
      flag_le (anyOf_ofFn_le fun z => present_le tw y z ρ le_rfl) le_rfl
  · exact allOf_ofFn_le fun x => allOf_ofFn_le fun ρ =>
      flag_le (anyOf_ofFn_le fun y => max_le (isOne_le le_rfl) (isOne_le le_rfl)) le_rfl

private theorem length_flatten_pairs {m : ℕ} {α : Type*} (f g : Fin m → α) :
    ((List.ofFn fun i => [f i, g i]).flatten).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]
    simp; ring

end TailDegree

open TailDegree in
theorem GameInput.labelConstraints_degree_le {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n) :
    (G.labelConstraints numbers b hb player x c tw).degree ≤ 2 * k + 1 := by
  unfold GameInput.labelConstraints
  refine allOf_ofFn_le fun src => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm src = q
  obtain ⟨v, m, s⟩ := q
  refine allOf_ofFn_le fun dst => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm dst = q'
  obtain ⟨v', m', s'⟩ := q'
  refine allOf_ofFn_le fun ρ => atom_le (monomial_le (by simp)) ?_
  rw [poly_le_iff]
  intro t ht
  simp only [List.mem_map] at ht
  obtain ⟨u, _, rfl⟩ := ht
  simp only [List.length_cons, length_flatten_pairs]
  omega

open TailDegree in
theorem GameInput.componentValue_degree_le {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (kind : TailKind)
    (numbers : Fin extra → InputNumber) (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ}
    (tw : TailWitness N rewards n) (x : Fin N) :
    (G.componentValue kind numbers c tw x).degree ≤ 1 := by
  have hv (i : Fin n) : (var i).degree ≤ 1 := monomial_le (by simp)
  cases kind
  · refine max_le (max_le ?_ (isZero_le le_rfl)) (max_le ?_ (isOne_le le_rfl)) <;>
    · refine anyOf_le fun p hp => ?_
      simp only [List.mem_map] at hp
      obtain ⟨ρ, _, rfl⟩ := hp
      refine max_le (isOne_le le_rfl) (allOf_le fun q hq => ?_)
      simp only [List.mem_map] at hq
      obtain ⟨ρ', _, rfl⟩ := hq
      exact isZero_le le_rfl
  all_goals
    refine max_le (max_le (allOf_ofFn_le fun ρ => isZero_le le_rfl) (isZero_le le_rfl))
      (max_le (anyOf_ofFn_le fun ρ => max_le (isOne_le le_rfl) (atom_le (hv _) (hv _)))
        (allOf_ofFn_le fun ρ => max_le (isOne_le le_rfl) (atom_le (hv _) (hv _))))

open TailDegree in
theorem GameInput.valueConstraints_degree_le {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (kind : TailKind)
    (numbers : Fin extra → InputNumber) (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ}
    (hN : 0 < N) (tw : TailWitness N rewards n) (y : Fin n) :
    (G.valueConstraints kind numbers c hN tw y).degree ≤ 2 := by
  have hv (i : Fin n) : (var i).degree ≤ 2 := monomial_le (by simp)
  refine max_le (atom_le (hv _) (hv _)) (allOf_ofFn_le fun x => ?_)
  refine max_le (max_le (isOne_le (by omega)) ((G.componentValue_degree_le kind numbers c tw x).trans
    (by omega))) (max_le (isOne_le (by omega)) (atom_le (hv _) ?_))
  exact sum_le fun p hp => by
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hp
    exact sum_le fun q hq => by
      obtain ⟨ρ, rfl⟩ := List.mem_ofFn.mp hq
      exact monomial_le (by simp)

open TailDegree in
/-- The tail payoff formula has degree at most `max 2 (2k+1)`: `2k+1` for the labelled
masses, `2` for the first-step equations, `1` for everything else. -/
theorem GameInput.tailPayoffConstraints_degree_le
    {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (kind : TailKind)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    (G.tailPayoffConstraints kind numbers b hb player x y w c).degree ≤ max 2 (2 * k + 1) := by
  unfold GameInput.tailPayoffConstraints
  refine allOf_le ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl)
  · exact (G.labelConstraints_degree_le numbers b hb player x c _).trans (le_max_right _ _)
  · exact (closureConstraints_degree_le _).trans (by omega)
  · exact (componentConstraints_degree_le _).trans (by omega)
  · exact (G.valueConstraints_degree_le kind numbers c _ _ y).trans (le_max_left _ _)

theorem GameInput.tailBlock_width {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (kind : TailKind) (b : Fin k → ℕ) :
    (G.tailBlock kind b).width =
      tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b) rewards :=
  rfl

end FMS.FOR.ExFOR

end
