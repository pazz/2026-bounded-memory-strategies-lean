module

public import FMS.Defs.ReachabilityMeanPayoff
public import FMS.Defs.ApproxInduced

/-!
# Encoded reachability games and the encoded mean-payoff translation

Sources: the input convention of §3 (
"The inputs `ε`, `θ` and rewards are given in binary … The probability distributions dictated
by the transition function are assumed to be given in `u`-bit approximately normalised
floating-point notation"), Theorem 3.5 ("Given `0 ≤ l < u ≤ 1`
in binary encoding and a two-player zero-sum partial-information reachability game `G` …"),
and the proof of
Corollary 3.6 ("Making the target states absorbing,
with reward `1` on their self-loops and `0` elsewhere, turns the reachability objective into a
mean-payoff objective").

## The encoding `ReachabilityInput`

`ReachabilityInput k states actions signals entries` is the reward-free analogue of the §6
input `FOR.ExFOR.GameInput` (`FMS/Defs/ExFORConstants.lean`): numbered alphabets, a shared
unary precision, an initial state and initial signal vector, and an explicit table of
`entries` outcome entries, each with a source state, an action vector, a signal vector, a
target state and an ANR coefficient (`FOR.ExFOR.ANRCoeff`). Missing entries are zero.
`Valid`, `HasANR`, `Represents` and `gameSize` follow the `GameInput` definitions of the same
names, without the reward component:

* `Valid`: every positive coefficient has a positive mantissa of exactly `precision` bits,
  every row `(v, a)` has positive mass, and no two entries share
  `(source, action, signal, target)`;
* `HasANR`: every row sum is `(precision, |Sig|^k·|S|)`-close to one, the index being the full
  row cardinality (the outcome alphabet `Sig^k × S`), as in `GameInput.HasANR` and `ANR`;
* `Represents G`: the initial data agree and `G.trans v a (s, w)` is the normalised mass of the
  matching entries.

Row sums are written as `Finset` sums over the entries (the `GameInput` versions use list
filters over `List.ofFn id`; `GameInput.sum_row_filter` below shows that the two agree).

`inputSize T l u` is the length of an input of Theorem 3.5: the game table (`gameSize`, with
the same per-field charges as `GameInput.gameSize`), the target set `T` as a list of state
indices, and the thresholds `l, u` as binary rationals, charged by `InputNumber.bitSize` as
`GameInput.inputSize` charges its decision numbers.

## The encoded translation `toZeroSumMeanPayoffInput`

`R.toZeroSumMeanPayoffInput T : GameInput 2 states actions signals 3 (R.meanPayoffEntries T)`
encodes `G.toZeroSumMeanPayoff T` (`FMS/Defs/ReachabilityMeanPayoff.lean`) whenever `R`
encodes `G`:

* the reward alphabet is `-1, 0, 1` as binary literals (`reachRewardLiteral`, indices
  `0, 1, 2`);
* the entries of `R` whose source is not in `T` are kept, in increasing index order, with the
  reward vector `(1, -1)` if the target is in `T` and `(0, 0)` otherwise (`rewardIndex`);
* the entries whose source is in `T` are dropped, and each target row `(v, a)`, `v ∈ T`,
  gets one Dirac entry with coefficient `1 = 2^(p-1)·2^(-(p-1))` (`oneCoeff`, exact at the
  shared precision `p`), emitting the initial signal vector, staying at `v`, with reward
  `(1, -1)`. This is `absorbTarget` followed by `toMeanPayoff ![.reach T, .negReach T]`.

So `meanPayoffEntries T = |{t | source t ∉ T}| + |T|·actions² ≤ entries + |T|·actions²`
(`meanPayoffEntries_le`). The definitional lemmas `toZeroSumMeanPayoffInput_valid`,
`_hasANR`, `_represents` and `_reward_binary` give the input convention of Theorem 3.3 for the
translated input, so it can be fed to the frozen `corollary_3_6_stmt`.

## Explicit row tables over arbitrary finite types

`RowTable k S A Sig` lists, for every state and action vector of a game on arbitrary finite
types, finitely many outcomes with ANR coefficients. `ReachabilityInput.ofTable` numbers the
alphabets through given equivalences and the entries through `Fintype.equivFin`.
`ReachabilityGame.relabel` transports a game along equivalences of its alphabets, and
`ofTable_represents` shows that the table encodes the relabelled game when each row
normalises to the transition row (`RowTable.Normalises`). This is how the reduction game
`G_φ` (on `IRState`, `Bool`, `IRSig`) becomes an input (`FMS/Defs/IrredundantInput.lean`).
-/

@[expose] public section

namespace FMS

open FOR.ExFOR

/-! ## Monotonicity of closeness in the index -/

/-- `Γ_u(t)` is monotone in `t` at `u ≥ 2`. -/
theorem gamma_mono {u t t' : ℕ} (hu : 2 ≤ u) (h : t ≤ t') : gamma u t ≤ gamma u t' := by
  unfold gamma
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (u : ℤ)) := zpow_pos (by norm_num) _
  have hlt : (2 : ℝ) ^ (1 - (u : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hb : (1 : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ))) := by
    rw [one_le_div (by linarith)]
    linarith
  linarith [pow_le_pow_right₀ hb h]

/-- `(u, t)`-closeness implies `(u, t')`-closeness for `t ≤ t'`. -/
theorem UClose.mono {u t t' : ℕ} {x y : ℝ} (h : UClose u t x y) (ht : t ≤ t') :
    UClose u t' x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (ENNReal.ofReal_le_ofReal (gamma_mono h.1 ht))⟩

/-- A number is `(u, t)`-close to itself at `u ≥ 2`. -/
theorem UClose.refl {u : ℕ} (t : ℕ) {x : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ x) : UClose u t x x := by
  refine ⟨hu, hx, hx, ?_⟩
  unfold rdist
  by_cases h : x = 0
  · simp [h]
  · simp [h]

/-! ## Coefficients -/

namespace FOR.ExFOR

/-- The exact coefficient `1 = 2^(p-1) · 2^(-(p-1))`, whose mantissa has `p` bits for
`p ≥ 1`. -/
def oneCoeff (p : ℕ) : ANRCoeff := .positive (2 ^ (p - 1)) ((p - 1 : ℕ) : ℤ)

@[simp] theorem oneCoeff_value (p : ℕ) : (oneCoeff p).number.value = 1 := by
  simp [oneCoeff, ANRCoeff.number, InputNumber.value]

theorem oneCoeff_fits {p : ℕ} (hp : 1 ≤ p) :
    0 < 2 ^ (p - 1) ∧ (2 ^ (p - 1)).size = p := by
  refine ⟨by positivity, ?_⟩
  rw [Nat.size_pow]
  omega

theorem ANRCoeff.value_nonneg (c : ANRCoeff) : 0 ≤ c.number.value := by
  cases c with
  | zero => simp [ANRCoeff.number, InputNumber.value]
  | positive f e =>
    simp only [ANRCoeff.number, InputNumber.value]
    positivity

/-- A coefficient with positive value is a positive float. -/
theorem ANRCoeff.exists_of_value_pos {c : ANRCoeff} (h : 0 < c.number.value) :
    ∃ f e, c = .positive f e := by
  cases c with
  | zero => simp [ANRCoeff.number, InputNumber.value] at h
  | positive f e => exact ⟨f, e, rfl⟩

/-- A list-filter sum over `List.ofFn id` is the corresponding `Finset` sum. -/
theorem sum_filter_ofFn_id {n : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin n → Bool)
    (f : Fin n → M) :
    (((List.ofFn (id : Fin n → Fin n)).filter p).map f).sum = ∑ t with p t, f t := by
  rw [Finset.sum_filter, Fin.sum_univ_def, List.ofFn_id]
  induction (List.finRange n) with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- A filtered row sum of a `GameInput` as a `Finset` sum. -/
theorem sum_row_filter {M : Type*} [AddCommMonoid M] (v : Fin states) (a : Fin k → Fin actions)
    (q : Fin entries → Bool) (f : Fin entries → M) :
    (((G.row v a).filter q).map f).sum =
      ∑ t with ((G.entry t).source = v ∧ (G.entry t).action = a) ∧ q t, f t := by
  rw [row, List.filter_filter, sum_filter_ofFn_id]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp [and_comm]

theorem rowMass_eq_sum (v : Fin states) (a : Fin k → Fin actions) :
    G.rowMass v a =
      ∑ t with (G.entry t).source = v ∧ (G.entry t).action = a,
        (G.entry t).coeff.number.value := by
  rw [rowMass, row, sum_filter_ofFn_id]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp

end GameInput

end FOR.ExFOR

/-! ## Encoded reachability games -/

/-- An explicitly supplied row/outcome coefficient of a reachability game: source state,
action vector, emitted signal vector, target state and ANR coefficient. -/
structure ReachEntry (k states actions signals : ℕ) where
  source : Fin states
  action : Fin k → Fin actions
  signal : Fin k → Fin signals
  target : Fin states
  coeff : ANRCoeff

/-- Encoded `k`-player partial-information reachability arena: numbered alphabets, a shared
unary precision, initial state and signals, and an explicit outcome table. The target set and
the thresholds are separate inputs (`ReachabilityInput.inputSize`). -/
structure ReachabilityInput (k states actions signals entries : ℕ) where
  precision : ℕ
  initial : Fin states
  initialSignal : Fin k → Fin signals
  entry : Fin entries → ReachEntry k states actions signals

namespace ReachabilityInput

variable {k states actions signals entries : ℕ}
variable (R : ReachabilityInput k states actions signals entries)

/-- Semantic row sum of the ANR coefficients of row `(v, a)`. -/
def rowMass (v : Fin states) (a : Fin k → Fin actions) : ℚ :=
  ∑ t with (R.entry t).source = v ∧ (R.entry t).action = a, (R.entry t).coeff.number.value

/-- Normalised probability of an entry within its row. -/
def probability (t : Fin entries) : ℚ :=
  (R.entry t).coeff.number.value / R.rowMass (R.entry t).source (R.entry t).action

/-- Well-formed table (the analogue of `GameInput.Valid`): positive coefficients have
positive `precision`-bit mantissas, every row has positive mass, and no two entries share
their row and outcome. -/
def Valid : Prop :=
  (∀ t, match (R.entry t).coeff with
    | .zero => True
    | .positive f _ => 0 < f ∧ f.size = R.precision) ∧
  (∀ v a, 0 < R.rowMass v a) ∧
  (Function.Injective fun t =>
    let o := R.entry t
    (o.source, o.action, o.signal, o.target))

/-- The ANR condition of the input convention: every row sum is `(precision, |Sig|^k·|S|)`-close
to one, at the index of the full outcome alphabet `Sig^k × S` (as `GameInput.HasANR`). -/
def HasANR : Prop :=
  ∀ v a, UClose R.precision (signals ^ k * states) (R.rowMass v a : ℝ) 1

/-- The represented reachability arena: the initial data agree and each outcome probability is
the normalised mass of the matching entries. -/
def Represents (G : ReachabilityGame k (Fin states) (Fin actions) (Fin signals)) : Prop :=
  G.s₀ = R.initial ∧ G.sig₀ = R.initialSignal ∧
  ∀ v a s w, G.trans v a (s, w) =
    ((∑ t with (R.entry t).source = v ∧ (R.entry t).action = a ∧ (R.entry t).signal = s ∧
      (R.entry t).target = w, R.probability t : ℚ) : ℝ)

/-- Size of the game table, with the charges of `GameInput.gameSize` minus the reward fields:
alphabets listed explicitly, indices in binary, the shared precision in unary. -/
def gameSize : ℕ :=
  1 + k + states + actions + signals + entries + R.precision +
    (1 + states.size) + k * (1 + signals.size) +
    (List.ofFn fun t =>
      1 + 2 * (1 + states.size) + k * (2 + actions.size + signals.size) +
        (R.entry t).coeff.bitSize).sum

/-- Size of a target set given as a list of state indices. -/
def targetSize (T : Finset (Fin states)) : ℕ := 1 + T.card * (1 + states.size)

/-- Length of an input `(G, T, l, u)` of Theorem 3.5: the table, the target list and the
binary thresholds (charged as `GameInput.inputSize` charges its decision numbers). -/
def inputSize (T : Finset (Fin states)) (l u : ℚ) : ℕ :=
  R.gameSize + targetSize T + (InputNumber.binary l).bitSize + (InputNumber.binary u).bitSize

theorem probability_nonneg (t : Fin entries) : 0 ≤ R.probability t := by
  unfold probability
  apply div_nonneg (ANRCoeff.value_nonneg _)
  exact Finset.sum_nonneg fun _ _ => ANRCoeff.value_nonneg _

/-- Positive row mass forces a positive precision. -/
theorem one_le_precision (hR : R.Valid) (v : Fin states) (a : Fin k → Fin actions) :
    1 ≤ R.precision := by
  obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter fun t =>
    (R.entry t).source = v ∧ (R.entry t).action = a) (f := fun _ => (0 : ℚ))
    (g := fun t => (R.entry t).coeff.number.value) (by simpa [rowMass] using hR.2.1 v a)
  obtain ⟨f, e, hfe⟩ := ANRCoeff.exists_of_value_pos ht
  have hc := hR.1 t
  rw [hfe] at hc
  obtain ⟨hf, hsize⟩ := hc
  rw [← hsize]
  exact Nat.size_pos.mpr hf

/-! ## The encoded mean-payoff translation -/

/-- The reward literals `-1, 0, 1` (indices `0, 1, 2`), in binary. -/
def reachRewardLiteral : Fin 3 → InputNumber :=
  ![.binary (-1), .binary 0, .binary 1]

/-- Reward indices on entering `w`: `(1, -1)` if `w ∈ T`, `(0, 0)` otherwise. -/
def rewardIndex (T : Finset (Fin states)) (w : Fin states) : Fin 2 → Fin 3 :=
  ![if w ∈ T then 2 else 1, if w ∈ T then 0 else 1]

theorem rewardIndex_spec {Rw : Finset ℚ} (T : Finset (Fin states)) (w : Fin states)
    (c : Fin 2 → Rw) :
    (∀ i, (reachRewardLiteral (rewardIndex T w i)).value = (c i : ℚ)) ↔
      ∀ i, (c i : ℚ) = ((![ReachabilityObjective.reach T, .negReach T] i).stateReward w : ℚ) := by
  constructor
  · intro h i
    rw [← h i]
    fin_cases i <;> by_cases hw : w ∈ T <;>
      simp [rewardIndex, reachRewardLiteral, ReachabilityObjective.stateReward, hw,
        InputNumber.value]
  · intro h i
    rw [h i]
    fin_cases i <;> by_cases hw : w ∈ T <;>
      simp [rewardIndex, reachRewardLiteral, ReachabilityObjective.stateReward, hw,
        InputNumber.value]

/-- The entries of `R` outside the target rows. -/
def keptEntries (T : Finset (Fin states)) : Finset (Fin entries) :=
  Finset.univ.filter fun t => (R.entry t).source ∉ T

/-- Number of entries of the translated input. -/
def meanPayoffEntries (T : Finset (Fin states)) : ℕ :=
  (R.keptEntries T).card + T.card * actions ^ 2

theorem meanPayoffEntries_le (T : Finset (Fin states)) :
    R.meanPayoffEntries T ≤ entries + T.card * actions ^ 2 := by
  have := Finset.card_le_univ (R.keptEntries T)
  simp only [Fintype.card_fin] at this
  unfold meanPayoffEntries
  omega

variable {R}

/-- A reachability entry with the reward vector of its target. -/
def liftEntry (T : Finset (Fin states)) (o : ReachEntry 2 states actions signals) :
    OutcomeEntry 2 states actions signals 3 :=
  ⟨o.source, o.action, rewardIndex T o.target, o.signal, o.target, o.coeff⟩

variable (R)

/-- The `i`-th kept entry, in increasing index order. -/
def keptIndex (T : Finset (Fin states)) (i : Fin (R.keptEntries T).card) : Fin entries :=
  (R.keptEntries T).orderEmbOfFin rfl i

/-- The target row of the `j`-th Dirac entry. -/
def absorbIndex (T : Finset (Fin states)) (j : Fin (T.card * actions ^ 2)) :
    Fin states × (Fin 2 → Fin actions) :=
  let p := finProdFinEquiv.symm j
  (T.orderEmbOfFin rfl p.1, finFunctionFinEquiv.symm p.2)

/-- The Dirac entry of target row `(v, a)`. -/
def absorbEntry (R : ReachabilityInput 2 states actions signals entries) (T : Finset (Fin states))
    (v : Fin states) (a : Fin 2 → Fin actions) : OutcomeEntry 2 states actions signals 3 :=
  ⟨v, a, rewardIndex T v, R.initialSignal, v, oneCoeff R.precision⟩

/-- The encoded zero-sum mean-payoff translation of a two-player reachability input with
target `T`: `absorbTarget` (drop the target rows, add Dirac rows emitting the initial signals)
followed by the signed target indicators `toMeanPayoff ![.reach T, .negReach T]`, with reward
literals `-1, 0, 1` in binary. -/
def toZeroSumMeanPayoffInput (R : ReachabilityInput 2 states actions signals entries)
    (T : Finset (Fin states)) : GameInput 2 states actions signals 3 (R.meanPayoffEntries T) where
  precision := R.precision
  initial := R.initial
  initialSignal := R.initialSignal
  reward := reachRewardLiteral
  entry := Fin.addCases (fun i => liftEntry T (R.entry (R.keptIndex T i)))
    (fun j => R.absorbEntry T (absorbIndex T j).1 (absorbIndex T j).2)

section Translation

variable (R : ReachabilityInput 2 states actions signals entries) (T : Finset (Fin states))

/-- Sums over the translated entries split into the kept entries and the target rows. -/
theorem sum_toZeroSumMeanPayoffInput {M : Type*} [AddCommMonoid M]
    (F : OutcomeEntry 2 states actions signals 3 → M) :
    ∑ t, F ((R.toZeroSumMeanPayoffInput T).entry t) =
      ∑ t ∈ R.keptEntries T, F (liftEntry T (R.entry t)) +
        ∑ v ∈ T, ∑ a, F (R.absorbEntry T v a) := by
  refine (Fin.sum_univ_add (a := (R.keptEntries T).card) (b := T.card * actions ^ 2)
    (fun t => F ((R.toZeroSumMeanPayoffInput T).entry t))).trans ?_
  congr 1
  · simp only [toZeroSumMeanPayoffInput, Fin.addCases_left, keptIndex]
    have h := Finset.sum_map Finset.univ ((R.keptEntries T).orderEmbOfFin rfl).toEmbedding
      (fun t => F (liftEntry T (R.entry t)))
    rw [Finset.map_orderEmbOfFin_univ] at h
    exact h.symm
  · simp only [toZeroSumMeanPayoffInput, Fin.addCases_right, absorbIndex]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have h := Finset.sum_map Finset.univ (T.orderEmbOfFin rfl).toEmbedding
      (fun v => ∑ a, F (R.absorbEntry T v a))
    rw [Finset.map_orderEmbOfFin_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp finFunctionFinEquiv.symm (fun a => F (R.absorbEntry T _ a))

theorem toZeroSumMeanPayoffInput_rowMass_of_not_mem {v : Fin states} (hv : v ∉ T)
    (a : Fin 2 → Fin actions) :
    (R.toZeroSumMeanPayoffInput T).rowMass v a = R.rowMass v a := by
  rw [GameInput.rowMass_eq_sum, Finset.sum_filter,
    R.sum_toZeroSumMeanPayoffInput T (fun o => if o.source = v ∧ o.action = a then
      o.coeff.number.value else 0)]
  have h2 : ∑ v' ∈ T, ∑ a', (if (R.absorbEntry T v' a').source = v ∧
      (R.absorbEntry T v' a').action = a then (R.absorbEntry T v' a').coeff.number.value
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun v' hv' => Finset.sum_eq_zero fun a' _ => ?_
    have : v' ≠ v := fun h => hv (h ▸ hv')
    simp [absorbEntry, this]
  rw [h2, add_zero, rowMass, Finset.sum_filter, keptEntries, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (R.entry t).source = v ∧ (R.entry t).action = a
  · simp [liftEntry, h, hv]
  · by_cases hs : (R.entry t).source ∈ T <;> simp [liftEntry, h, hs]

theorem toZeroSumMeanPayoffInput_rowMass_of_mem {v : Fin states} (hv : v ∈ T)
    (a : Fin 2 → Fin actions) :
    (R.toZeroSumMeanPayoffInput T).rowMass v a = 1 := by
  rw [GameInput.rowMass_eq_sum, Finset.sum_filter,
    R.sum_toZeroSumMeanPayoffInput T (fun o => if o.source = v ∧ o.action = a then
      o.coeff.number.value else 0)]
  have h1 : ∑ t ∈ R.keptEntries T, (if (liftEntry T (R.entry t)).source = v ∧
      (liftEntry T (R.entry t)).action = a then (liftEntry T (R.entry t)).coeff.number.value
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hs : (R.entry t).source ≠ v := fun h => by
      simp only [keptEntries, Finset.mem_filter] at ht
      exact ht.2 (h ▸ hv)
    simp [liftEntry, hs]
  rw [h1, zero_add, Finset.sum_eq_single_of_mem v hv, Finset.sum_eq_single a]
  · simp [absorbEntry]
  · intro a' _ ha'
    simp [absorbEntry, ha']
  · simp
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun a' _ => ?_
    simp [absorbEntry, hv']

/-- The translation keeps the input precision. -/
@[simp] theorem toZeroSumMeanPayoffInput_precision :
    (R.toZeroSumMeanPayoffInput T).precision = R.precision := rfl

/-- The reward literals of the translation are binary. -/
theorem toZeroSumMeanPayoffInput_reward_binary :
    ∀ r, ∃ q, (R.toZeroSumMeanPayoffInput T).reward r = InputNumber.binary q := by
  intro r
  fin_cases r <;> exact ⟨_, rfl⟩

/-- The translation preserves well-formedness. -/
theorem toZeroSumMeanPayoffInput_valid (hR : R.Valid) :
    (R.toZeroSumMeanPayoffInput T).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp only [toZeroSumMeanPayoffInput, Fin.addCases_left, liftEntry]
      exact hR.1 _
    · simp only [toZeroSumMeanPayoffInput, Fin.addCases_right, absorbEntry, oneCoeff]
      exact oneCoeff_fits (R.one_le_precision hR (absorbIndex T j).1 (absorbIndex T j).2)
  · intro v a
    by_cases hv : v ∈ T
    · rw [R.toZeroSumMeanPayoffInput_rowMass_of_mem T hv]
      exact one_pos
    · rw [R.toZeroSumMeanPayoffInput_rowMass_of_not_mem T hv]
      exact hR.2.1 v a
  · intro t₁ t₂ h
    have kept_src (i : Fin (R.keptEntries T).card) : (R.entry (R.keptIndex T i)).source ∉ T := by
      have := (R.keptEntries T).orderEmbOfFin_mem rfl i
      simp only [keptEntries, Finset.mem_filter] at this
      exact this.2
    have abs_src (j : Fin (T.card * actions ^ 2)) : (absorbIndex T j).1 ∈ T :=
      T.orderEmbOfFin_mem rfl _
    induction t₁ using Fin.addCases with
    | left i₁ =>
      induction t₂ using Fin.addCases with
      | left i₂ =>
        simp only [toZeroSumMeanPayoffInput, Fin.addCases_left, liftEntry, Prod.mk.injEq] at h
        have := hR.2.2 (Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2)))
        exact congrArg _ (((R.keptEntries T).orderEmbOfFin rfl).injective this)
      | right j₂ =>
        simp only [toZeroSumMeanPayoffInput, Fin.addCases_left, Fin.addCases_right, liftEntry,
          absorbEntry, Prod.mk.injEq] at h
        exact absurd (h.1 ▸ abs_src j₂) (kept_src i₁)
    | right j₁ =>
      induction t₂ using Fin.addCases with
      | left i₂ =>
        simp only [toZeroSumMeanPayoffInput, Fin.addCases_left, Fin.addCases_right, liftEntry,
          absorbEntry, Prod.mk.injEq] at h
        exact absurd (h.1 ▸ abs_src j₁) (kept_src i₂)
      | right j₂ =>
        simp only [toZeroSumMeanPayoffInput, Fin.addCases_right, absorbEntry, absorbIndex,
          Prod.mk.injEq] at h
        congr 1
        apply finProdFinEquiv.symm.injective
        exact Prod.ext ((T.orderEmbOfFin rfl).injective h.1)
          (finFunctionFinEquiv.symm.injective h.2.1)
  · intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl |
      (exfalso; norm_num [toZeroSumMeanPayoffInput, reachRewardLiteral, InputNumber.value] at h)

/-- The translation preserves the ANR condition (the closeness index grows from
`|Sig|²·|S|` to `3²·|Sig|²·|S|`; target rows are exact). -/
theorem toZeroSumMeanPayoffInput_hasANR (hR : R.HasANR) :
    (R.toZeroSumMeanPayoffInput T).HasANR := by
  intro v a
  by_cases hv : v ∈ T
  · rw [R.toZeroSumMeanPayoffInput_rowMass_of_mem T hv]
    rw [Rat.cast_one]
    exact UClose.refl _ (hR v a).1 zero_le_one
  · rw [R.toZeroSumMeanPayoffInput_rowMass_of_not_mem T hv]
    refine (hR v a).mono ?_
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by norm_num)

/-- The translated input represents the translated game. -/
theorem toZeroSumMeanPayoffInput_represents
    {G : ReachabilityGame 2 (Fin states) (Fin actions) (Fin signals)} (hG : R.Represents G) :
    (R.toZeroSumMeanPayoffInput T).Represents (G.toZeroSumMeanPayoff T) := by
  classical
  obtain ⟨h0, hsig, htrans⟩ := hG
  refine ⟨h0, hsig, ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      change q ∈ reachabilityRewards at hq
      simp only [reachabilityRewards, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨r, rfl⟩
      change _ ∈ reachabilityRewards
      fin_cases r <;> simp [toZeroSumMeanPayoffInput, reachRewardLiteral, InputNumber.value,
        reachabilityRewards]
  intro v a c s w
  obtain ⟨F, hF⟩ : ∃ F : OutcomeEntry 2 states actions signals 3 → ℚ, F = fun o =>
      if (o.source = v ∧ o.action = a) ∧ o.signal = s ∧ o.target = w ∧
        (∀ i, (reachRewardLiteral (o.reward i)).value = (c i : ℚ))
      then o.coeff.number.value / (R.toZeroSumMeanPayoffInput T).rowMass o.source o.action
      else 0 := ⟨_, rfl⟩
  rw [GameInput.sum_row_filter, Finset.sum_filter,
    Finset.sum_congr rfl (g := fun t => F ((R.toZeroSumMeanPayoffInput T).entry t))
      (fun t _ => by subst hF; simp only [decide_eq_true_eq]; rfl),
    R.sum_toZeroSumMeanPayoffInput T F]
  subst hF
  beta_reduce
  have key (x : Fin states) :
      (∀ i, (reachRewardLiteral (rewardIndex T x i)).value = (c i : ℚ)) ↔
        c = fun j => (![ReachabilityObjective.reach T, .negReach T] j).stateReward x :=
    (rewardIndex_spec T x c).trans
      ⟨fun h => funext fun i => Subtype.ext (h i), fun h i => congrArg Subtype.val (congrFun h i)⟩
  simp only [ReachabilityGame.toZeroSumMeanPayoff, ReachabilityGame.toMeanPayoff]
  change (if c = (fun j => (![ReachabilityObjective.reach T, .negReach T] j).stateReward w) then
    (G.absorbTarget T).trans v a (s, w) else 0) = _
  by_cases hv : v ∈ T
  · -- target row: only the Dirac entry of `(v, a)` matches
    rw [Finset.sum_eq_zero (s := R.keptEntries T), zero_add, Finset.sum_eq_single_of_mem v hv,
      Fintype.sum_eq_single a]
    · simp only [absorbEntry, oneCoeff_value, R.toZeroSumMeanPayoffInput_rowMass_of_mem T hv,
        div_one, true_and]
      have hdirac : (G.absorbTarget T).trans v a (s, w) =
          if (s, w) = (R.initialSignal, v) then 1 else 0 := by
        simp [ReachabilityGame.absorbTarget, hv, Distr.dirac, hsig]
      rw [hdirac]
      split_ifs with h1 h2 h3 h3
      · simp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact absurd ⟨rfl, rfl, (key _).mpr h1⟩ h3
      · obtain ⟨rfl, rfl, -⟩ := h3
        exact absurd rfl h2
      · simp
      · rename_i h4
        obtain ⟨-, rfl, h5⟩ := h4
        exact absurd ((key _).mp h5) h1
      · simp
    · intro a' ha'
      simp [absorbEntry, ha']
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun a' _ => ?_
      simp [absorbEntry, hv']
    · intro t ht
      have hs : (R.entry t).source ≠ v := fun h => by
        simp only [keptEntries, Finset.mem_filter] at ht
        exact ht.2 (h ▸ hv)
      simp [liftEntry, hs]
  · -- non-target row: the kept entries of row `(v, a)` with the matching reward vector
    rw [Finset.sum_eq_zero (s := T) (fun v' hv' => Finset.sum_eq_zero fun a' _ => ?_), add_zero]
    swap
    · have : v' ≠ v := fun h => hv (h ▸ hv')
      simp [absorbEntry, this]
    have hkeep : (G.absorbTarget T).trans v a (s, w) = G.trans v a (s, w) := by
      simp [ReachabilityGame.absorbTarget, hv]
    rw [hkeep]
    by_cases hc : c = fun j => (![ReachabilityObjective.reach T, .negReach T] j).stateReward w
    · rw [ite_eq_left hc, htrans, keptEntries, Finset.sum_filter, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : (R.entry t).source = v ∧ (R.entry t).action = a ∧ (R.entry t).signal = s ∧
          (R.entry t).target = w
      · obtain ⟨h1, h2, h3, h4⟩ := ht
        have hrw := (key (R.entry t).target).mpr (h4 ▸ hc)
        have hP : ((liftEntry T (R.entry t)).source = v ∧ (liftEntry T (R.entry t)).action = a) ∧
            (liftEntry T (R.entry t)).signal = s ∧ (liftEntry T (R.entry t)).target = w ∧
            ∀ i, (reachRewardLiteral ((liftEntry T (R.entry t)).reward i)).value = (c i : ℚ) :=
          ⟨⟨h1, h2⟩, h3, h4, hrw⟩
        rw [ite_eq_left ⟨h1, h2, h3, h4⟩, ite_eq_left (h1 ▸ hv), ite_eq_left hP]
        simp only [liftEntry, probability, h1, h2,
          R.toZeroSumMeanPayoffInput_rowMass_of_not_mem T hv]
      · rw [ite_eq_right ht]
        split_ifs with h1 h2 <;> try rfl
        exact absurd ⟨h2.1.1, h2.1.2, h2.2.1, h2.2.2.1⟩ ht
    · rw [ite_eq_right hc, Finset.sum_eq_zero]
      · simp
      intro t _
      rw [ite_eq_right]
      rintro ⟨-, -, h4, h5⟩
      exact hc (by rw [← h4]; exact (key _).mp h5)

end Translation

end ReachabilityInput

/-! ## Relabelling and explicit row tables -/

namespace ReachabilityGame

variable {k : ℕ} {S A Sig S' A' Sig' : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  [Fintype S'] [Fintype A'] [Fintype Sig']

/-- The same arena with states, actions and signals renamed along equivalences. -/
noncomputable def relabel (G : ReachabilityGame k S A Sig) (eS : S ≃ S') (eA : A ≃ A')
    (eSig : Sig ≃ Sig') : ReachabilityGame k S' A' Sig' where
  trans s a :=
    { prob := fun o => G.trans (eS.symm s) (eA.symm ∘ a) (eSig.symm ∘ o.1, eS.symm o.2)
      nonneg := fun o => (G.trans _ _).nonneg _
      sum_eq_one := by
        rw [← (G.trans (eS.symm s) (eA.symm ∘ a)).sum_eq_one]
        exact Equiv.sum_comp ((Equiv.arrowCongr (Equiv.refl _) eSig.symm).prodCongr eS.symm)
          (G.trans (eS.symm s) (eA.symm ∘ a)) }
  s₀ := eS G.s₀
  sig₀ := eSig ∘ G.sig₀

end ReachabilityGame

/-- An explicit row table of a `k`-player reachability arena on arbitrary finite types: row
`(s, a)` lists `len s a` outcomes with ANR coefficients. -/
structure RowTable (k : ℕ) (S A Sig : Type*) where
  len : S → (Fin k → A) → ℕ
  out : (s : S) → (a : Fin k → A) → Fin (len s a) → (Fin k → Sig) × S
  coeff : (s : S) → (a : Fin k → A) → Fin (len s a) → ANRCoeff

namespace RowTable

variable {k : ℕ} {S A Sig : Type*} (tab : RowTable k S A Sig)

/-- The entries of the table: a row and a position in it. -/
abbrev Index := Σ p : S × (Fin k → A), Fin (tab.len p.1 p.2)

/-- The exact mass of row `(s, a)`. -/
def rowMass (s : S) (a : Fin k → A) : ℚ := ∑ j, (tab.coeff s a j).number.value

/-- Each row, normalised, is the transition row of `G`. -/
def Normalises [Fintype S] [Fintype A] [Fintype Sig] [DecidableEq S] [DecidableEq Sig]
    (G : ReachabilityGame k S A Sig) : Prop :=
  ∀ s a o, G.trans s a o =
    (((∑ j with tab.out s a j = o, (tab.coeff s a j).number.value) / tab.rowMass s a : ℚ) : ℝ)

end RowTable

namespace ReachabilityInput

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] {states actions signals : ℕ}

/-- The input listing the entries of a row table, with alphabets numbered by `eS`, `eA`,
`eSig` and entries numbered by `Fintype.equivFin`. -/
noncomputable def ofTable (eS : S ≃ Fin states) (eA : A ≃ Fin actions)
    (eSig : Sig ≃ Fin signals) (precision : ℕ) (s₀ : S) (sig₀ : Fin k → Sig)
    (tab : RowTable k S A Sig) :
    ReachabilityInput k states actions signals (Fintype.card tab.Index) where
  precision := precision
  initial := eS s₀
  initialSignal := eSig ∘ sig₀
  entry i :=
    let x := (Fintype.equivFin tab.Index).symm i
    ⟨eS x.1.1, eA ∘ x.1.2, eSig ∘ (tab.out x.1.1 x.1.2 x.2).1, eS (tab.out x.1.1 x.1.2 x.2).2,
      tab.coeff x.1.1 x.1.2 x.2⟩

variable (eS : S ≃ Fin states) (eA : A ≃ Fin actions) (eSig : Sig ≃ Fin signals)
  (precision : ℕ) (s₀ : S) (sig₀ : Fin k → Sig) (tab : RowTable k S A Sig)

/-- Sums over the entries of `ofTable` run over rows and positions. -/
theorem sum_ofTable {M : Type*} [AddCommMonoid M] (F : ReachEntry k states actions signals → M) :
    ∑ t, F ((ofTable eS eA eSig precision s₀ sig₀ tab).entry t) =
      ∑ s, ∑ a, ∑ j : Fin (tab.len s a),
        F ⟨eS s, eA ∘ a, eSig ∘ (tab.out s a j).1, eS (tab.out s a j).2, tab.coeff s a j⟩ := by
  have h := Equiv.sum_comp (Fintype.equivFin tab.Index).symm (fun x : tab.Index =>
    F ⟨eS x.1.1, eA ∘ x.1.2, eSig ∘ (tab.out x.1.1 x.1.2 x.2).1, eS (tab.out x.1.1 x.1.2 x.2).2,
      tab.coeff x.1.1 x.1.2 x.2⟩)
  refine h.trans ?_
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]

omit [Fintype A] in
theorem comp_eA_injective : Function.Injective fun a : Fin k → A => eA ∘ a :=
  fun _ _ h => funext fun i => eA.injective (congrFun h i)

theorem ofTable_rowMass (s : S) (a : Fin k → A) :
    (ofTable eS eA eSig precision s₀ sig₀ tab).rowMass (eS s) (eA ∘ a) = tab.rowMass s a := by
  rw [rowMass, Finset.sum_filter, sum_ofTable eS eA eSig precision s₀ sig₀ tab
    (fun o => if o.source = eS s ∧ o.action = eA ∘ a then o.coeff.number.value else 0),
    Finset.sum_eq_single s, Finset.sum_eq_single a]
  · simp [RowTable.rowMass]
  · intro a' _ ha'
    have : eA ∘ a' ≠ eA ∘ a := fun h => ha' (comp_eA_injective eA h)
    simp [this]
  · simp
  · intro s' _ hs'
    simp [eS.injective.ne hs']
  · simp

theorem ofTable_rowMass' (v : Fin states) (a : Fin k → Fin actions) :
    (ofTable eS eA eSig precision s₀ sig₀ tab).rowMass v a =
      tab.rowMass (eS.symm v) (eA.symm ∘ a) := by
  have := ofTable_rowMass eS eA eSig precision s₀ sig₀ tab (eS.symm v) (eA.symm ∘ a)
  simp only [Equiv.apply_symm_apply] at this
  have ha : eA ∘ (eA.symm ∘ a) = a := funext fun i => by simp
  rwa [ha] at this

/-- `ofTable` is well formed when the coefficients fit the precision, the rows have positive
mass and each row lists distinct outcomes. -/
theorem ofTable_valid
    (hcoeff : ∀ s a j, match tab.coeff s a j with
      | .zero => True
      | .positive f _ => 0 < f ∧ f.size = precision)
    (hpos : ∀ s a, 0 < tab.rowMass s a) (hinj : ∀ s a, Function.Injective (tab.out s a)) :
    (ofTable eS eA eSig precision s₀ sig₀ tab).Valid := by
  refine ⟨fun t => hcoeff _ _ _, fun v a => ?_, ?_⟩
  · rw [ofTable_rowMass']
    exact hpos _ _
  · intro t₁ t₂ h
    simp only [ofTable, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    apply (Fintype.equivFin tab.Index).symm.injective
    set x₁ := (Fintype.equivFin tab.Index).symm t₁
    set x₂ := (Fintype.equivFin tab.Index).symm t₂
    obtain ⟨⟨s₁, a₁⟩, j₁⟩ := x₁
    obtain ⟨⟨s₂, a₂⟩, j₂⟩ := x₂
    simp only at h1 h2 h3 h4
    obtain rfl := eS.injective h1
    obtain rfl := comp_eA_injective eA h2
    have hs : (tab.out s₁ a₁ j₁).1 = (tab.out s₁ a₁ j₂).1 :=
      comp_eA_injective eSig h3
    have := hinj s₁ a₁ (Prod.ext hs (eS.injective h4))
    subst this
    rfl

/-- `ofTable` has ANR rows when every row sum is close to one at the full row cardinality. -/
theorem ofTable_hasANR
    (h : ∀ s a, UClose precision (signals ^ k * states) (tab.rowMass s a : ℝ) 1) :
    (ofTable eS eA eSig precision s₀ sig₀ tab).HasANR := by
  intro v a
  rw [ofTable_rowMass']
  exact h _ _

/-- `ofTable` represents the relabelled arena when every row normalises to its transition
row. -/
theorem ofTable_represents [Fintype Sig] [DecidableEq S] [DecidableEq Sig]
    {G : ReachabilityGame k S A Sig} (hs₀ : G.s₀ = s₀)
    (hsig₀ : G.sig₀ = sig₀) (hG : tab.Normalises G) :
    (ofTable eS eA eSig precision s₀ sig₀ tab).Represents (G.relabel eS eA eSig) := by
  refine ⟨by simp [ReachabilityGame.relabel, ofTable, hs₀],
    by simp [ReachabilityGame.relabel, ofTable, hsig₀], fun v a s w => ?_⟩
  have ha : eA ∘ (eA.symm ∘ a) = a := funext fun i => by simp
  change G.trans (eS.symm v) (eA.symm ∘ a) (eSig.symm ∘ s, eS.symm w) = _
  rw [hG, Finset.sum_filter, Finset.sum_filter]
  simp only [probability]
  rw [sum_ofTable eS eA eSig precision s₀ sig₀ tab (fun o =>
    if o.source = v ∧ o.action = a ∧ o.signal = s ∧ o.target = w then
      o.coeff.number.value / (ofTable eS eA eSig precision s₀ sig₀ tab).rowMass o.source o.action
    else 0), Finset.sum_eq_single (eS.symm v), Finset.sum_eq_single (eA.symm ∘ a)]
  · simp only [Equiv.apply_symm_apply, ha, true_and]
    rw [ofTable_rowMass']
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (eSig ∘ (tab.out (eS.symm v) (eA.symm ∘ a) j).1 = s ∧
        eS (tab.out (eS.symm v) (eA.symm ∘ a) j).2 = w) ↔
        tab.out (eS.symm v) (eA.symm ∘ a) j = (eSig.symm ∘ s, eS.symm w) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext (funext fun i => ?_) ?_
        · simp [← h1]
        · simp [← h2]
      · intro h
        rw [h]
        exact ⟨funext fun i => by simp, by simp⟩
    by_cases hj : tab.out (eS.symm v) (eA.symm ∘ a) j = (eSig.symm ∘ s, eS.symm w)
    · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj, zero_div]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun j _ => ?_
    have : eA ∘ a' ≠ a := fun h => ha' (by rw [← h]; funext i; simp)
    simp [this]
  · simp
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun j _ => ?_
    have : eS s' ≠ v := fun h => hs' (by rw [← h]; simp)
    simp [this]
  · simp

end ReachabilityInput

end FMS

end
