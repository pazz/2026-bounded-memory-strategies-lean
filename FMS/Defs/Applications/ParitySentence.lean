module

public import FMS.Defs.Applications.PayoffSentence

/-!
# Support and reward occurrence constraints

The payoff encoding of Section 8.1 distinguishes transitions by their reward labels.
It uses Boolean variables for reachability in the support graph, membership in a
bottom strongly connected component and occurrence of each reward there. The
weighted payoff block reuses these constraints.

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

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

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

end FMS.FOR.ExFOR

end
