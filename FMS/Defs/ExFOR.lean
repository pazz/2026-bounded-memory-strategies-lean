module

public import FMS.Defs.ExFORElimination
public import FMS.Defs.ExFORWitness
public import FMS.Defs.Solution

/-!
# §6 prenex existence sentences

The Nash sentence groups one universal slot per deviating player in a single block.
Each slot carries a strategy, payoff and payoff witness. The threshold sentence has one
universal slot for the opposing player and no existential payoff witness.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

/-- Concatenate the existential and universal contexts under the two prenex binders. -/
def existsForall {e u : ℕ} (matrix : QFMatrix (e + u)) : Sentence :=
  .block .ex e (.block .all u (.matrix (matrix.relabel (Fin.cast (by omega)))))

/-- The two extra coordinates in the order used in the Step 3 display. -/
def decisionNumbers (θ ε : InputNumber) : Fin 2 → InputNumber := ![θ, ε]

namespace GameInput

variable {k states actions signals rewards entries : ℕ}

variable (G : GameInput k states actions signals rewards entries)

/-- The existential `Valᵢ` of Lemma 6.3. Its free variables are the profile and payoff. -/
def valueFormula {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (player : Fin k) :
    Formula (profileWidth signals actions b + 1) :=
  let X := profileWidth signals actions b
  let W := witnessWidth (stateCount (states := states) (signals := signals) b)
  let C := G.constantWidth numbers
  let free : Fin (X + 1) → Fin ((X + 1) + (C + W)) := Fin.castAdd _
  let bound : Fin (C + W) → Fin ((X + 1) + (C + W)) := Fin.natAdd (X + 1)
  let x i j := free (Fin.castAdd 1 (profileIndex b ⟨i, j⟩))
  let y := free (Fin.natAdd X (0 : Fin 1))
  let c j := bound (Fin.castAdd W j)
  let w j := bound (Fin.natAdd C j)
  .block .ex (C + W) (.matrix
    (.conj ((G.constantMatrix numbers).relabel c) (G.payoffConstraints numbers b hb player x y w c)))

/-- The Nash sentence of §6. The shared constant block also stores the supplied threshold
as in the TeX display, where the Nash comparisons only use the error coordinate. -/
def nashSentence (b : Fin k → ℕ) (θ ε : InputNumber) : Sentence :=
  if hb : ∀ i, 0 < b i then
    let numbers := decisionNumbers θ ε
    let C := G.constantWidth numbers
    let X := profileWidth signals actions b
    let W := witnessWidth (stateCount (states := states) (signals := signals) b)
    let E := C + (X + k * (1 + W))
    let devWidth (i : Fin k) := stratWidth signals (b i) actions + (1 + W)
    let U := ∑ i, devWidth i
    let ex : Fin E → Fin (E + U) := Fin.castAdd U
    let univ : Fin U → Fin (E + U) := Fin.natAdd E
    let c j := ex (Fin.castAdd _ j)
    let x i j := ex (Fin.natAdd C (Fin.castAdd _ (profileIndex b ⟨i, j⟩)))
    let payoffSlot i (j : Fin (1 + W)) := ex (Fin.natAdd C (Fin.natAdd X (finProdFinEquiv (i, j))))
    let y i := payoffSlot i (Fin.castAdd W (0 : Fin 1))
    let w i j := payoffSlot i (Fin.natAdd 1 j)
    let err := c (G.extraIndex numbers 1)
    let devSlot i (j : Fin (devWidth i)) := univ (finSigmaFinEquiv ⟨i, j⟩)
    existsForall <| .conj ((G.constantMatrix numbers).relabel c) <|
      allOf (List.ofFn fun i : Fin k =>
        let u j := devSlot i (Fin.castAdd _ j)
        let uy := devSlot i (Fin.natAdd _ (Fin.castAdd W (0 : Fin 1)))
        let uw j := devSlot i (Fin.natAdd _ (Fin.natAdd 1 j))
        allOf [
          (strat signals (b i) actions).relabel (x i),
          G.payoffConstraints numbers b hb i x (y i) (w i) c,
          .imp (.conj ((strat signals (b i) actions).relabel u)
              (G.payoffConstraints numbers b hb i (Function.update x i u) uy uw c))
            (le (var uy) (sum [var (y i), var err]))])
  else existsForall (e := 0) (u := 0) .falsity

/-- The threshold sentence of §6, for the first player's payoff in a two-player game. -/
def thresholdSentence (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) : Sentence :=
  if hb : ∀ i, 0 < b i then
    let numbers := decisionNumbers θ ε
    let C := G.constantWidth numbers
    let X₀ := stratWidth signals (b 0) actions
    let X₁ := stratWidth signals (b 1) actions
    let W := witnessWidth (stateCount (states := states) (signals := signals) b)
    let E := C + X₀
    let U := X₁ + (1 + W)
    let ex : Fin E → Fin (E + U) := Fin.castAdd U
    let univ : Fin U → Fin (E + U) := Fin.natAdd E
    let c j := ex (Fin.castAdd X₀ j)
    let x₀ j := ex (Fin.natAdd C j)
    let x₁ j := univ (Fin.castAdd _ j)
    let y := univ (Fin.natAdd X₁ (Fin.castAdd W (0 : Fin 1)))
    let w j := univ (Fin.natAdd X₁ (Fin.natAdd 1 j))
    let x : (i : Fin 2) → Fin (stratWidth signals (b i) actions) → Fin (E + U) :=
      Fin.cases x₀ (fun i => Fin.cases x₁ (fun j => Fin.elim0 j) i)
    existsForall <| allOf [
      (G.constantMatrix numbers).relabel c,
      (strat signals (b 0) actions).relabel x₀,
      .imp (.conj ((strat signals (b 1) actions).relabel x₁)
          (G.payoffConstraints numbers b hb 0 x y w c))
        (le (sum [var (c (G.extraIndex numbers 0)), monomial (-1) [c (G.extraIndex numbers 1)]])
          (var y))]
  else existsForall (e := 0) (u := 0) .falsity

/-- The Nash prefix has two nonempty blocks for positive memory bounds and a nonempty
player set. -/
theorem nashSentence_prefix_positive (b : Fin k → ℕ) (θ ε : InputNumber)
    (hk : 0 < k) (hb : ∀ i, 0 < b i) :
    ∃ eWidth uWidth, (G.nashSentence b θ ε).prefixBlocks = [(.ex, eWidth), (.all, uWidth)] ∧
      1 ≤ eWidth ∧ 1 ≤ uWidth := by
  rw [nashSentence, dite_eq_left hb]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε)) + _
    omega
  · apply Nat.succ_le_of_lt
    apply Finset.sum_pos (fun _ _ => by omega)
    exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- The threshold prefix has two nonempty blocks for positive memory bounds. -/
theorem thresholdSentence_prefix_positive (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) (hb : ∀ i, 0 < b i) :
    ∃ eWidth uWidth, (G.thresholdSentence b θ ε).prefixBlocks = [(.ex, eWidth), (.all, uWidth)] ∧
      1 ≤ eWidth ∧ 1 ≤ uWidth := by
  rw [thresholdSentence, dite_eq_left hb]
  refine ⟨_, _, rfl, ?_, by omega⟩
  change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε)) + _
  omega

end GameInput

end FMS.FOR.ExFOR

end
