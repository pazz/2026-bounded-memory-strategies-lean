module

public import FMS.Defs.ANR
public import FMS.Defs.QChain
public import Mathlib.Data.Set.Functor

/-!
# Rounded chain elimination (§7.3)

The same program has a relational interpretation using the extremal rounding
predicates and a rational reference evaluator for small examples. The latter
expands dyadic powers and is not a binary-exponent complexity implementation.
A working table decodes through its ANR and positive-label invariant.
All summations follow the supplied state enumeration and associate to the right.
-/

@[expose] public section

namespace FMS

namespace UFloat

/-- Test support directly on the stored encoding. -/
def isZero {u : ℕ} : UFloat u → Bool
  | .zero => true
  | .positive .. => false

/-- Encoded coefficient size with its precision supplied separately. -/
def payloadBits {u : ℕ} : UFloat u → ℕ
  | .zero => 1
  | .positive _ e _ _ => 2 + u + e.natAbs.size

/-- Exact rational decoding for the reference evaluator. -/
def toRat {u : ℕ} : UFloat u → ℚ
  | .zero => 0
  | .positive m e _ _ => m * (2 : ℚ) ^ (-e)

/-- Scale to the mantissa interval and take the floor or ceiling. A ceiling
at the upper endpoint carries into the exponent. -/
def roundRat (u : ℕ) (up : Bool) (x : ℚ) : Option (UFloat u) := do
  if x = 0 then return .zero
  if x < 0 ∨ u = 0 then none else
    let candidate : ℤ := (x.num.natAbs.log2 : ℤ) - (x.den.log2 : ℤ)
    let log := if x < (2 : ℚ) ^ candidate then candidate - 1 else candidate
    let e : ℤ := (u - 1 : ℕ) - log
    let scaled := x * (2 : ℚ) ^ e
    let rounded := (if up then ⌈scaled⌉ else ⌊scaled⌋).toNat
    let (mantissa, exponent) :=
      if rounded = 2 ^ u then (rounded / 2, e - 1) else (rounded, e)
    if lower : 2 ^ (u - 1) ≤ mantissa then
      if upper : mantissa < 2 ^ u then
        return .positive mantissa exponent lower upper
      else none
    else none

end UFloat

/-- Arithmetic gates shared by the relational specification and reference evaluator. -/
structure FloatArithmetic (u : ℕ) (m : Type → Type) where
  literal : ℚ → m (UFloat u)
  widen : {v : ℕ} → UFloat v → m (UFloat u)
  add : UFloat u → UFloat u → m (UFloat u)
  addUp : UFloat u → UFloat u → m (UFloat u)
  mul : UFloat u → UFloat u → m (UFloat u)
  div : UFloat u → UFloat u → m (UFloat u)

namespace FloatArithmetic

/-- The semantics of each gate. Widening requires an exact embedding. -/
noncomputable def relational (u : ℕ) : FloatArithmetic u SetM where
  literal q := {a | UFloat.RoundsDown (q : ℝ) a}
  widen a := {b | b.toReal = a.toReal}
  add a b := {c | UFloat.RoundedAdd a b c}
  addUp a b := {c | UFloat.RoundsUp (a.toReal + b.toReal) c}
  mul a b := {c | UFloat.RoundedMul a b c}
  div a b := {c | UFloat.RoundedDiv a b c}

/-- Rational reference interpretation of the rounding gates. -/
def rational (u : ℕ) : FloatArithmetic u Option where
  literal := UFloat.roundRat u false
  widen a := do
    let b ← UFloat.roundRat u false a.toRat
    if b.toRat = a.toRat then some b else none
  add a b := UFloat.roundRat u false (a.toRat + b.toRat)
  addUp a b := UFloat.roundRat u true (a.toRat + b.toRat)
  mul a b := UFloat.roundRat u false (a.toRat * b.toRat)
  div a b := if b.isZero then none else UFloat.roundRat u false (a.toRat / b.toRat)

variable {u : ℕ} {m : Type → Type} [Monad m] (op : FloatArithmetic u m)

/-- Right-associated rounded sum with zero as the base. -/
def sum (add : UFloat u → UFloat u → m (UFloat u)) :
    List (UFloat u) → m (UFloat u)
  | [] => pure .zero
  | a :: rest => do add a (← sum add rest)

/-- Evaluate each listed entry once and retain its result for lookup. -/
def tabulate {X α : Type} [DecidableEq X] (order : List X) (fallback : α)
    (build : X → m α) : m (X → α) := do
  let entries ← order.mapM fun i => do return (i, ← build i)
  return fun i => (entries.find? fun entry => decide (entry.1 = i)).map Prod.snd |>.getD fallback

/-- Lemma 7.12. Return the coefficients before exact ANR decoding. -/
def liftRow {v : ℕ} {X : Type} [DecidableEq X] (order : List X) (row : X → UFloat v) :
    m (X → UFloat u) := do
  let widened ← tabulate order UFloat.zero fun j => op.widen (row j)
  let upper ← sum op.addUp (order.map widened)
  tabulate order UFloat.zero fun j => op.div (widened j) upper

end FloatArithmetic

/-- The working lift uses the same arithmetic as the chain preparation. -/
def ANR.LiftedTo {v u : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (a : ANR v X) (order : List X) (b : ANR u X) : Prop :=
  b.coeff ∈ ((FloatArithmetic.relational u).liftRow order a.coeff).run

/-- Stored transition coefficients, rewards and durations at a common precision. -/
structure ApproxChain (u : ℕ) (S : Type) where
  coeff : S → S → UFloat u
  r : S → S → UFloat u
  d : S → S → UFloat u

namespace ApproxChain

open FloatArithmetic (tabulate)

variable {u : ℕ} {S : Type} (M : ApproxChain u S)

/-- The working-chain invariant. Labels off the support are immaterial. -/
structure Valid [Fintype S] : Prop where
  sum_pos : ∀ i, 0 < UFloat.coeffSum (M.coeff i)
  sum_close : ∀ i, UClose u (Fintype.card S) (UFloat.coeffSum (M.coeff i)) 1
  labels_pos : ∀ i j, (M.coeff i j).isZero = false →
    0 < (M.r i j).toReal ∧ 0 < (M.d i j).toReal

/-- Interpret each coefficient row as an ANR. -/
def row [Fintype S] (h : M.Valid) (i : S) : ANR u S :=
  ⟨M.coeff i, h.sum_pos i, h.sum_close i⟩

/-- Decode the probabilities by exact normalization once per row. -/
noncomputable def toReal [Fintype S] [DecidableEq S] (h : M.Valid) : MarkovChain S where
  P i := (M.row h i).toDistr
  r i j := (M.r i j).toReal
  d i j := (M.d i j).toReal
  P_nonneg i := (M.row h i).toDistr.nonneg
  P_row_sum i := (M.row h i).toDistr.sum_eq_one
  d_pos i j hp := (h.labels_pos i j (by
    cases hc : M.coeff i j with
    | zero =>
      change 0 < (M.coeff i j).toReal / _ at hp
      rw [hc] at hp
      simp [UFloat.toReal] at hp
    | positive => simp [UFloat.isZero])).2

variable [DecidableEq S]

/-- An absorbing state has no positive off-diagonal coefficient. On a valid row
this is equivalent to the exact diagonal probability being one. -/
def isAbsorbing (s : S) (order : List S) : Bool :=
  order.all fun j => decide (j = s) || (M.coeff s j).isZero

variable {m : Type → Type} [Monad m] (op : FloatArithmetic u m)

/-- Round the two weighted routes, then divide by their provisional weight. -/
def stateLabel (label : S → S → UFloat u) (z i j : S) (x q : UFloat u) :
    m (UFloat u) := do
  if q.isZero then return .zero
  let direct ← op.mul (M.coeff i j) (label i j)
  let detour ← op.add (label i z) (label z j)
  let indirect ← op.mul x detour
  op.div (← op.add direct indirect) q

/-- Lemma 7.10. The caller supplies an exhaustive, duplicate-free enumeration
and chooses a state with zero diagonal. Label divisors are the provisional
weights, before row normalization. -/
def eliminateState (z : S) (order : List S) : m (ApproxChain u {i : S // i ≠ z}) := do
  let survivors := MarkovChain.survivingOrder order z
  let zeroEdge : UFloat u × UFloat u × UFloat u := (.zero, .zero, .zero)
  let rows ← tabulate survivors (fun (_ : {i : S // i ≠ z}) => zeroEdge) fun i => do
    let provisional ← tabulate survivors (UFloat.zero, UFloat.zero) fun j => do
      let x ← op.mul (M.coeff i z) (M.coeff z j)
      return (x, ← op.add (M.coeff i j) x)
    let total ← FloatArithmetic.sum op.add (survivors.map fun j => (provisional j).2)
    tabulate survivors zeroEdge fun j => do
      let (x, q) := provisional j
      return (← op.div q total,
        ← M.stateLabel op M.r z i j x q, ← M.stateLabel op M.d z i j x q)
  return ⟨fun i j => (rows i j).1, fun i j => (rows i j).2.1, fun i j => (rows i j).2.2⟩

/-- Lemma 7.11. Only the selected row is replaced. The rounded exit sum is
shared by the probability divisions and the reward and duration corrections. -/
def eliminateLoop (z : S) (order : List S) : m (ApproxChain u S) := do
  let exits := order.filter fun j => j ≠ z
  let total ← FloatArithmetic.sum op.add (exits.map (M.coeff z))
  let reward ← op.div (← op.mul (M.coeff z z) (M.r z z)) total
  let duration ← op.div (← op.mul (M.coeff z z) (M.d z z)) total
  let updated ← tabulate exits (UFloat.zero, UFloat.zero, UFloat.zero) fun j => do
    if (M.coeff z j).isZero then return (.zero, .zero, .zero)
    return (← op.div (M.coeff z j) total, ← op.add (M.r z j) reward,
      ← op.add (M.d z j) duration)
  return ⟨fun i j => if i = z then (updated j).1 else M.coeff i j,
    fun i j => if i = z then (updated j).2.1 else M.r i j,
    fun i j => if i = z then (updated j).2.2 else M.d i j⟩

/-- Rounded terminal formula of Lemma 7.13. In the nonabsorbing case the
start row is divided by its rounded sum before weighting the absorbing rates. -/
def terminalValue (s : S) (order : List S) : m (UFloat u) := do
  if M.isAbsorbing s order then
    op.div (M.r s s) (M.d s s)
  else
    let absorbing := order.filter fun j => (j != s) && M.isAbsorbing j order
    let total ← FloatArithmetic.sum op.add (absorbing.map (M.coeff s))
    let terms ← absorbing.mapM fun j => do
      let p ← op.div (M.coeff s j) total
      let rate ← op.div (M.r j j) (M.d j j)
      op.mul p rate
    FloatArithmetic.sum op.add terms

/-- Take the first eligible state and restrict the order as in the exact procedure.
Support tests use the stored coefficients. The enumeration must be duplicate-free. -/
def procedureWithOrder {T : Type} [Fintype T] [DecidableEq T]
    (M : ApproxChain u T) (s : T) (order : List T)
    (complete : ∀ i, i ∈ order) (nodup : order.Nodup) : m (UFloat u) := do
  match hfind : order.find? (fun i => decide (i ≠ s) && !(M.isAbsorbing i order)) with
  | none =>
    let out ← if (M.coeff s s).isZero || M.isAbsorbing s order then pure M
      else M.eliminateLoop op s order
    out.terminalValue op s order
  | some z =>
    have hz : z ≠ s := by
      have h := List.find?_some hfind
      simp at h
      exact h.1
    let noLoop ← if (M.coeff z z).isZero then pure M else M.eliminateLoop op z order
    let out ← noLoop.eliminateState op z order
    procedureWithOrder out ⟨s, Ne.symm hz⟩ (MarkovChain.survivingOrder order z)
      (MarkovChain.mem_survivingOrder order complete z) (by
        unfold MarkovChain.survivingOrder
        apply List.Nodup.filterMap _ nodup
        intro a b j ha hb
        split at ha <;> split at hb <;> simp_all
        exact congrArg Subtype.val (ha.trans hb.symm))
termination_by Fintype.card T
decreasing_by exact Fintype.card_subtype_lt (x := z) (by simp)

/-- The decreasing numbering used in §7.3, with paper state one indexed by zero. -/
def numberedValue {n : ℕ} (M : ApproxChain u (Fin n)) (s : Fin n) : m (UFloat u) :=
  procedureWithOrder op M s (List.finRange n).reverse (by simp) (by simp [List.nodup_finRange])

end ApproxChain

end FMS

end
