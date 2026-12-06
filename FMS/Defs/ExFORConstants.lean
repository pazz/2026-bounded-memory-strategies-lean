module

public import FMS.Defs.ExFORStrategy
public import Mathlib.Data.Rat.BigOperators

/-!
# §6 explicit game input and constant equations

Each table entry names its row and outcome. A missing entry contributes zero. Transition
coefficients retain the mantissa and signed exponent of the approximately normalised
representation. Rewards and extra constants can be ordinary binary rationals or scaled
rationals. Only their semantic interpretation evaluates an entire dyadic power.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

/-- A binary rational literal or a rational mantissa times `2 ^ (-exponent)`. -/
inductive InputNumber
  | binary (value : ℚ)
  | scaled (mantissa : ℚ) (exponent : ℤ)

namespace InputNumber

def value : InputNumber → ℚ
  | .binary q => q
  | .scaled f e => f * (2 : ℚ) ^ (-e)

def bitSize : InputNumber → ℕ
  | .binary q => 2 + q.num.natAbs.size + q.den.size
  | .scaled f e => 3 + f.num.natAbs.size + f.den.size + e.natAbs.size

/-- Zero mantissas and zero exponents need only a literal equation. -/
def bits : InputNumber → ℕ
  | .binary _ => 0
  | .scaled f e => if f = 0 then 0 else e.natAbs.size

def mantissa : InputNumber → ℚ
  | .binary q | .scaled q _ => q

def exponent : InputNumber → ℤ
  | .binary _ => 0
  | .scaled _ e => e

end InputNumber

/-- An unsigned mantissa and a signed exponent in the notation of §2. -/
inductive ANRCoeff
  | zero
  | positive (mantissa : ℕ) (exponent : ℤ)

def ANRCoeff.number : ANRCoeff → InputNumber
  | .zero => .binary 0
  | .positive f e => .scaled f e

def ANRCoeff.bitSize : ANRCoeff → ℕ
  | .zero => 1
  | .positive f e => 2 + f.size + e.natAbs.size

/-- An explicitly supplied row/outcome coefficient. Reward entries are alphabet indices. -/
structure OutcomeEntry (k states actions signals rewards : ℕ) where
  source : Fin states
  action : Fin k → Fin actions
  reward : Fin k → Fin rewards
  signal : Fin k → Fin signals
  target : Fin states
  coeff : ANRCoeff

/-- Encoded rational input to §6, with numbered finite alphabets and an explicit outcome table. -/
structure GameInput (k states actions signals rewards entries : ℕ) where
  precision : ℕ
  initial : Fin states
  initialSignal : Fin k → Fin signals
  reward : Fin rewards → InputNumber
  entry : Fin entries → OutcomeEntry k states actions signals rewards

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

def row (v : Fin states) (a : Fin k → Fin actions) : List (Fin entries) :=
  (List.ofFn id).filter fun t => (G.entry t).source = v ∧ (G.entry t).action = a

/-- Semantic row sum of ANR coefficients. This may be evaluated symbolically in the formula. -/
def rowMass (v : Fin states) (a : Fin k → Fin actions) : ℚ :=
  ((G.row v a).map fun t => (G.entry t).coeff.number.value).sum

def probability (t : Fin entries) : ℚ :=
  let o := G.entry t
  o.coeff.number.value / G.rowMass o.source o.action

/-- The positive-row-sum class used by §6. It is strictly larger than the class of
§2 ANR tables because it imposes no quantitative closeness-to-one condition on the
row sums. A theorem for this wider class applies to §2 ANR input tables. -/
def Valid : Prop :=
  (∀ t, match (G.entry t).coeff with
    | .zero => True
    | .positive f _ => 0 < f ∧ f.size = G.precision) ∧
  (∀ v a, 0 < G.rowMass v a) ∧
  (Function.Injective fun t =>
    let o := G.entry t
    (o.source, o.action, o.reward, o.signal, o.target)) ∧
  (Function.Injective fun r : Fin rewards => (G.reward r).value)

/-- The represented semantic game. Each outcome probability sums the matching entries. -/
def Represents (game : Game k (Fin states) (Fin actions) (Fin signals)) : Prop :=
  game.s₀ = G.initial ∧ game.sig₀ = G.initialSignal ∧
  (∀ q : ℚ, q ∈ game.rewards ↔ ∃ r : Fin rewards, (G.reward r).value = q) ∧
  ∀ v a c s w, game.trans v a (c, s, w) =
    (((((G.row v a).filter fun t =>
      let o := G.entry t
      o.signal = s ∧ o.target = w ∧ ∀ i, (G.reward (o.reward i)).value = (c i : ℚ)).map
      G.probability).sum : ℚ) : ℝ)

/-- Each valid explicit table represents a semantic game. The outcome distribution
groups the normalized entries of a row by their decoded outcome. -/
theorem exists_represents (h : G.Valid) :
    ∃ game : Game k (Fin states) (Fin actions) (Fin signals), G.Represents game := by
  classical
  let R := Finset.univ.image fun r : Fin rewards => (G.reward r).value
  let label (r : Fin rewards) : R := ⟨(G.reward r).value, Finset.mem_image.mpr ⟨r, by simp, rfl⟩⟩
  let Outcome := (Fin k → R) × (Fin k → Fin signals) × Fin states
  let outcome (t : Fin entries) : Outcome :=
    let o := G.entry t
    (fun i => label (o.reward i), o.signal, o.target)
  let fiber (l : List (Fin entries)) (o : Outcome) : ℚ :=
    ((l.filter fun t => outcome t = o).map G.probability).sum
  have grouped (l : List (Fin entries)) : ∑ o, fiber l o = (l.map G.probability).sum := by
    induction l with
    | nil => simp [fiber]
    | cons t l ih =>
      have step (o : Outcome) :
          fiber (t :: l) o = (if outcome t = o then G.probability t else 0) + fiber l o := by
        by_cases he : outcome t = o <;> simp [fiber, he]
      simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ih,
        List.map_cons, List.sum_cons]
  have coeffNonneg (t : Fin entries) : 0 ≤ (G.entry t).coeff.number.value := by
    cases (G.entry t).coeff with
    | zero => simp [ANRCoeff.number, InputNumber.value]
    | positive f e =>
      simp only [ANRCoeff.number, InputNumber.value]
      positivity
  have entryNonneg (t : Fin entries) : 0 ≤ G.probability t :=
    div_nonneg (coeffNonneg t) (h.2.1 _ _).le
  have normalized (v : Fin states) (a : Fin k → Fin actions) :
      ((G.row v a).map G.probability).sum = 1 := by
    have entryEq (t : Fin entries) (ht : t ∈ G.row v a) :
        G.probability t = (G.entry t).coeff.number.value * (G.rowMass v a)⁻¹ := by
      have hr : (G.entry t).source = v ∧ (G.entry t).action = a :=
        of_decide_eq_true (List.mem_filter.mp ht).2
      simp [probability, hr.1, hr.2, div_eq_mul_inv]
    rw [List.map_congr_left entryEq, List.sum_map_mul_right]
    exact mul_inv_cancel₀ (h.2.1 v a).ne'
  let game : Game k (Fin states) (Fin actions) (Fin signals) :=
    { rewards := R
      trans := fun v a =>
        { prob := fun o => (fiber (G.row v a) o : ℝ)
          nonneg := fun o => Rat.cast_nonneg.mpr <| List.sum_nonneg (by
            intro q hq
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
            exact entryNonneg t)
          sum_eq_one := by
            rw [← Rat.cast_sum, grouped, normalized, Rat.cast_one] }
      s₀ := G.initial
      sig₀ := G.initialSignal }
  refine ⟨game, rfl, rfl, ?_, ?_⟩
  · intro q
    simp [game, R]
  · intro v a c s w
    change (fiber (G.row v a) (c, s, w) : ℝ) = _
    have matcher (t : Fin entries) :
        outcome t = (c, s, w) ↔
          (G.entry t).signal = s ∧ (G.entry t).target = w ∧
            ∀ i, (G.reward ((G.entry t).reward i)).value = (c i : ℚ) := by
      change ((fun i => label ((G.entry t).reward i)), (G.entry t).signal, (G.entry t).target) =
        ((c : Fin k → R), s, w) ↔ _
      rw [Prod.mk.injEq, Prod.mk.injEq]
      have hreward : (fun i => label ((G.entry t).reward i)) = c ↔
          ∀ i, (G.reward ((G.entry t).reward i)).value = (c i : ℚ) := by
        constructor
        · intro hEq i
          exact congrArg Subtype.val (congrFun hEq i)
        · intro hEq
          exact funext fun i => Subtype.ext (hEq i)
      rw [hreward]
      tauto
    simp [fiber, matcher]

/-- Size of the game payload. Alphabets are explicitly listed. Indices have binary widths,
rational payloads use binary numerator/denominator, and the shared precision is unary. -/
def gameSize : ℕ :=
  1 + k + states + actions + signals + rewards + entries + G.precision +
    (1 + states.size) + k * (1 + signals.size) +
    (List.ofFn fun r => (G.reward r).bitSize).sum +
    (List.ofFn fun t =>
      1 + 2 * (1 + states.size) +
        k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize).sum

/-- Total encoded input size. Extra numerical inputs are supplied in formula order. -/
def inputSize {extra : ℕ} (b : Fin k → ℕ) (numbers : Fin extra → InputNumber) : ℕ :=
  G.gameSize + (List.ofFn fun i => 1 + b i).sum +
    (List.ofFn fun i => (numbers i).bitSize).sum

def rawNumber {extra : ℕ} (numbers : Fin extra → InputNumber) :
    Fin (entries + (rewards + extra)) → InputNumber :=
  Sum.elim (fun t => (G.entry t).coeff.number)
    (fun j => (finSumFinEquiv.symm j).elim G.reward numbers) ∘ finSumFinEquiv.symm

def rawWidth {extra : ℕ} (numbers : Fin extra → InputNumber) : ℕ :=
  ∑ j, (G.rawNumber numbers j).bits * 2

/-- Normalized probabilities, raw numeric outputs, then the auxiliary coordinates. -/
def constantWidth {extra : ℕ} (numbers : Fin extra → InputNumber) : ℕ :=
  entries + ((entries + (rewards + extra)) + G.rawWidth numbers)

def probIndex {extra : ℕ} (numbers : Fin extra → InputNumber) (t : Fin entries) :
    Fin (G.constantWidth numbers) :=
  Fin.castAdd _ t

def rawIndex {extra : ℕ} (numbers : Fin extra → InputNumber)
    (j : Fin (entries + (rewards + extra))) : Fin (G.constantWidth numbers) :=
  Fin.natAdd entries (Fin.castAdd _ j)

def coeffIndex {extra : ℕ} (numbers : Fin extra → InputNumber) (t : Fin entries) :
    Fin (G.constantWidth numbers) :=
  G.rawIndex numbers (Fin.castAdd _ t)

def rewardIndex {extra : ℕ} (numbers : Fin extra → InputNumber) (r : Fin rewards) :
    Fin (G.constantWidth numbers) :=
  G.rawIndex numbers (Fin.natAdd entries (Fin.castAdd extra r))

def extraIndex {extra : ℕ} (numbers : Fin extra → InputNumber) (i : Fin extra) :
    Fin (G.constantWidth numbers) :=
  G.rawIndex numbers (Fin.natAdd entries (Fin.natAdd rewards i))

def auxIndex {extra : ℕ} (numbers : Fin extra → InputNumber)
    (j : Fin (entries + (rewards + extra))) (l : Fin (G.rawNumber numbers j).bits) (kind : Fin 2) :
    Fin (G.constantWidth numbers) :=
  Fin.natAdd entries (Fin.natAdd _ (finSigmaFinEquiv ⟨j, finProdFinEquiv (l, kind)⟩))

/-- Equations for one literal or one exponent circuit. At each exponent bit the product
is copied or multiplied by the current squared power. -/
def numberMatrix {n : ℕ} (q : InputNumber) (out : Fin n)
    (aux : Fin q.bits → Fin 2 → Fin n) : QFMatrix n :=
  if h : 0 < q.bits then
    let power (l : Fin q.bits) := aux l 0
    let prod (l : Fin q.bits) := aux l 1
    let seed : ℚ := if q.exponent < 0 then 2 else 1 / 2
    let last : Fin q.bits := ⟨q.bits - 1, by omega⟩
    .conj (eq (var out) (monomial q.mantissa [prod last]))
      (allOf (List.ofFn fun l : Fin q.bits =>
        let factors := if q.exponent.natAbs.testBit l.val then [power l] else []
        if hl : 0 < l.val then
          let prev : Fin q.bits := ⟨l.val - 1, by have := l.isLt; omega⟩
          .conj (eq (var (power l)) (monomial 1 [power prev, power prev]))
            (eq (var (prod l)) (monomial 1 (prod prev :: factors)))
        else
          .conj (eq (var (power l)) (constant seed))
            (eq (var (prod l)) (monomial 1 factors))))
  else eq (var out) (constant q.mantissa)

/-- The shared input-constant system `𝒞_G`, with optional extra numeric outputs. -/
def constantMatrix {extra : ℕ} (numbers : Fin extra → InputNumber) :
    QFMatrix (G.constantWidth numbers) :=
  .conj
    (allOf (List.ofFn fun j =>
      numberMatrix (G.rawNumber numbers j) (G.rawIndex numbers j) (G.auxIndex numbers j)))
    (allOf (List.ofFn fun t =>
      let o := G.entry t
      eq (sum ((G.row o.source o.action).map fun u =>
        monomial 1 [G.probIndex numbers t, G.coeffIndex numbers u]))
        (var (G.coeffIndex numbers t))))

end GameInput

end FMS.FOR.ExFOR

end
