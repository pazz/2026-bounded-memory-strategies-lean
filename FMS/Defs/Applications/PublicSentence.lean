module

public import FMS.Defs.ExFOR
public import FMS.Defs.Applications.PublicInput

/-!
# The public-memory Nash sentence of Corollary 8.2(1)

Paper, proof of Corollary 8.2: "For the first claim, the fixed-block sentence of Theorem 3.2
decides existence in PSPACE; quantifier elimination applied to it, followed by sampling, finds
a witness in exponential time".

`GameInput.publicNashSentence G b ε` is the §6 Nash sentence (`GameInput.nashSentence`) of the
public expansion `G.publicInput b m` (`FMS/Defs/Applications/PublicInput.lean`) with memory
bound one, changed in two ways forced by the public model:

1. **Initial modes are chosen by the profile.** The existential block contains one selector
   coordinate `z_m` per initial mode vector `m : Modes b` (numbered by `finPiFinEquiv`), with
   `z_m² = z_m` and `∑ z_m = 1`. The matrix conjoins `z_m = 1 → Φ_m`, where `Φ_m` is the
   Nash condition for the expansion started at `(s₀, 𝐬₀, m)`. The profile coordinates, payoff
   coordinates and witnesses are shared by all `m`; only the selected `Φ_m` constrains them.
2. **A deviator chooses its own initial mode.** In `Φ_m`, the deviation test of player `i` is
   conjoined over all `m' : Fin (b i)`, and its payoff equations are those of the expansion
   started at `(s₀, 𝐬₀, Function.update m i m')`. The universal coordinates of player `i`'s
   deviation slot are shared by these conjuncts, as `∀` distributes over `∧`.

Everything else is as in `nashSentence`: the shared constant block `𝒞` of the expansion with
the numbers `(0, ε)` (threshold slot zero, as in `FMS.Statements.main1NashSentence`), the
strategy constraints `Stratᵢ` with memory bound one, the payoff equations `Φᵢ` of Lemma 6.3,
and the comparison `y' ≤ yᵢ + ε`. The constant table, and hence the block `𝒞`, does not depend
on the initial modes, so the widths are those of any expansion.

If some `b i = 0` there is no mode vector and the sentence is `falsity`, matching the empty
class `PBSB(b)`.

**Decoding.** For a satisfying assignment, the selected `m` is the unique index with `z_m = 1`;
the profile coordinates decode by `decodeProfileAssignment` to a one-mode profile of the
expansion, and `GameInput.publicStationary` turns it into joint public rows. These are the free
coordinates of the companion formula used for algebraic sampling.

**Size.** For fixed `k` and unary `b`, the sentence is a conjunction of `∏ b · (1 + ∑ b)` copies of
Lemma 6.3's payoff matrix of the expansion plus linear overhead; it has two quantifier blocks.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

open FMS.ObservedGame (Modes)

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- Numbering of initial mode vectors for the selector coordinates. -/
def modeIndex (b : Fin k → ℕ) : Modes b ≃ Fin (∏ i, b i) := finPiFinEquiv

/-- The expansion whose constant table supplies the block `𝒞` (all expansions share it). -/
def publicBase (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) :
    GameInput k (publicStates k states signals b) (publicActions actions b)
      (publicStates k states signals b) rewards (publicEntries k signals entries b) :=
  G.publicInput b fun i => ⟨0, hb i⟩

/-- The number coordinates `(0, ε)` of the block `𝒞`, as in `main1NashSentence`. -/
abbrev publicNumbers (ε : InputNumber) : Fin 2 → InputNumber := decisionNumbers (.binary 0) ε

/-- Width of the witness block of Lemma 6.3 for the expansion with memory bound one. -/
abbrev publicWitnessWidth (k states signals : ℕ) (b : Fin k → ℕ) : ℕ :=
  witnessWidth (stateCount (states := publicStates k states signals b)
    (signals := publicStates k states signals b) fun _ : Fin k => 1)

/-- Width of the profile block (memory bound one). -/
abbrev publicProfileWidth (k states actions signals : ℕ) (b : Fin k → ℕ) : ℕ :=
  profileWidth (publicStates k states signals b) (publicActions actions b) fun _ : Fin k => 1

/-- Width of the existential block: constants, profile, payoff slots, selectors. -/
def publicNashExWidth (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) : ℕ :=
  (G.publicBase b hb).constantWidth (publicNumbers ε) +
    (publicProfileWidth k states actions signals b +
      (k * (1 + publicWitnessWidth k states signals b) + ∏ i, b i))

/-- Width of one player's deviation slot. -/
abbrev publicDevWidth (k states actions signals : ℕ) (b : Fin k → ℕ) : ℕ :=
  stratWidth (publicStates k states signals b) 1 (publicActions actions b) +
    (1 + publicWitnessWidth k states signals b)

/-- Width of the universal block. -/
abbrev publicNashUnivWidth (k states actions signals : ℕ) (b : Fin k → ℕ) : ℕ :=
  ∑ _ : Fin k, publicDevWidth k states actions signals b

/-- Profile coordinate `j` of player `i` in the existential block. -/
def publicProfileCoord (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) (i : Fin k)
    (j : Fin (stratWidth (publicStates k states signals b) 1 (publicActions actions b))) :
    Fin (G.publicNashExWidth b hb ε) :=
  Fin.natAdd _ (Fin.castAdd _ (profileIndex (fun _ : Fin k => 1) ⟨i, j⟩))

/-- Selector coordinate of the initial mode vector `m` in the existential block. -/
def publicSelectorCoord (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) (m : Modes b) :
    Fin (G.publicNashExWidth b hb ε) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (modeIndex b m)))

/-- The matrix of the public Nash sentence (module docstring). -/
def publicNashMatrix (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) :
    QFMatrix (G.publicNashExWidth b hb ε + publicNashUnivWidth k states actions signals b) :=
  let one : Fin k → ℕ := fun _ => 1
  let hone : ∀ i, 0 < one i := fun _ => Nat.one_pos
  let H₀ := G.publicBase b hb
  let numbers := publicNumbers ε
  let sH := publicStates k states signals b
  let aH := publicActions actions b
  let C := H₀.constantWidth numbers
  let X := publicProfileWidth k states actions signals b
  let W := publicWitnessWidth k states signals b
  let P := ∏ i, b i
  let E := G.publicNashExWidth b hb ε
  let U := publicNashUnivWidth k states actions signals b
  let ex : Fin E → Fin (E + U) := Fin.castAdd U
  let univ : Fin U → Fin (E + U) := Fin.natAdd E
  let c j : Fin (E + U) := ex (Fin.castAdd _ j)
  let x i j := ex (G.publicProfileCoord b hb ε i j)
  let payoffSlot i (j : Fin (1 + W)) : Fin (E + U) :=
    ex (Fin.natAdd C (Fin.natAdd X (Fin.castAdd P (finProdFinEquiv (i, j)))))
  let y i := payoffSlot i (Fin.castAdd W (0 : Fin 1))
  let w i j := payoffSlot i (Fin.natAdd 1 j)
  let z (m : Modes b) := ex (G.publicSelectorCoord b hb ε m)
  let err := c (H₀.extraIndex numbers 1)
  let devSlot (i : Fin k) (j : Fin (publicDevWidth k states actions signals b)) : Fin (E + U) :=
    univ (finSigmaFinEquiv ⟨i, j⟩)
  allOf [
    (H₀.constantMatrix numbers).relabel c,
    allOf (List.ofFn fun i : Fin k => (strat sH 1 aH).relabel (x i)),
    allOf (List.ofFn fun j : Fin P =>
      eq (monomial 1 [z ((modeIndex b).symm j), z ((modeIndex b).symm j)])
        (var (z ((modeIndex b).symm j)))),
    eq (rowSum fun j : Fin P => z ((modeIndex b).symm j)) (constant 1),
    allOf (List.ofFn fun j : Fin P =>
      let m := (modeIndex b).symm j
      let Hm := G.publicInput b m
      .imp (isOne (z m)) <| allOf (List.ofFn fun i : Fin k =>
        let u j := devSlot i (Fin.castAdd _ j)
        let uy := devSlot i (Fin.natAdd _ (Fin.castAdd W (0 : Fin 1)))
        let uw j := devSlot i (Fin.natAdd _ (Fin.natAdd 1 j))
        .conj (Hm.payoffConstraints numbers one hone i x (y i) (w i) c) <|
          allOf (List.ofFn fun m' : Fin (b i) =>
            let Hd := G.publicInput b (Function.update m i m')
            .imp (.conj ((strat sH 1 aH).relabel u)
                (Hd.payoffConstraints numbers one hone i (Function.update x i u) uy uw c))
              (le (var uy) (sum [var (y i), var err])))))]

/-- The public-memory Nash sentence (module docstring). Apply `Sentence.clearDenominators`
for integer coefficients, as in Theorem 3.2. -/
def publicNashSentence (b : Fin k → ℕ) (ε : InputNumber) : Sentence :=
  if hb : ∀ i, 0 < b i then existsForall (G.publicNashMatrix b hb ε)
  else existsForall (e := 0) (u := 0) .falsity

/-- The companion formula for algebraic sampling: the sentence without its existential block.
Its free variables are the existential coordinates; a satisfying valuation contains the selected
initial modes (`publicSelectorCoord`) and the joint rows of the expanded one-mode profile
(`publicProfileCoord` at `actionIndex s 0 c` for signal `s` and expanded action `c`). -/
def publicNashCompanion (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) :
    Formula (0 + G.publicNashExWidth b hb ε) :=
  .block .all (publicNashUnivWidth k states actions signals b)
    (.matrix ((G.publicNashMatrix b hb ε).relabel (Fin.cast (by omega))))

theorem publicNashSentence_eq (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) :
    G.publicNashSentence b ε = .block .ex _ (G.publicNashCompanion b hb ε) := by
  rw [publicNashSentence, dite_eq_left hb]
  rfl

/-- A companion coordinate as a variable of `publicNashCompanion`. -/
def publicCompanionCoord (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber)
    (j : Fin (G.publicNashExWidth b hb ε)) : Fin (0 + G.publicNashExWidth b hb ε) :=
  Fin.cast (by omega) j

/-- The public Nash prefix has two nonempty blocks for positive bounds and players. -/
theorem publicNashSentence_prefix_positive (b : Fin k → ℕ) (ε : InputNumber)
    (hk : 0 < k) (hb : ∀ i, 0 < b i) :
    ∃ eWidth uWidth, (G.publicNashSentence b ε).prefixBlocks = [(.ex, eWidth), (.all, uWidth)] ∧
      1 ≤ eWidth ∧ 1 ≤ uWidth := by
  rw [publicNashSentence, dite_eq_left hb]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change 1 ≤ _ + ((_ + (rewards + 2)) + _) + _
    omega
  · apply Nat.succ_le_of_lt
    exact Finset.sum_pos (fun _ _ => by simp only [publicDevWidth]; omega)
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩

end GameInput

end FMS.FOR.ExFOR

end
