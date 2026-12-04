module

public import FMS.Defs.ExFOR

/-!
# §6 sentences with an exchangeable payoff block

The paper's treatment of parity objectives (Section 8.1) and the proof of Corollary 8.8 reuse the
equilibrium and value
encodings of §6 with a different payoff formula:

> Using this formula in the equilibrium and value encodings of §6 proves Theorem 3.2 for parity
> objectives.

A `PayoffBlock` is a payoff formula with the interface of `GameInput.payoffConstraints`: free
coordinates for the strategy profile `x`, the payoff `y`, a payoff witness `w` of fixed width,
and the shared input constants `c`. `nashSentenceWith`, `thresholdSentenceWith` and
`valueFormulaWith` are `nashSentence`, `thresholdSentence` and `valueFormula` (`Defs/ExFOR.lean`)
with `payoffConstraints` and `witnessWidth` replaced by the block's constraints and width. The
strategy variables, the constant system `𝒞_G` (`constantMatrix`), the variable layout and the
prenex form are unchanged. With the mean-payoff block the generic sentences *are* the §6
sentences (`nashSentenceWith_meanPayoff`, `thresholdSentenceWith_meanPayoff`,
`valueFormulaWith_meanPayoff`, all `rfl`). `payoffMatrixWith` and `payoffAssignmentWith` are the
standalone `payoffMatrix` and `payoffAssignment` (Lemma 6.3 layout `(x, y, w, c)`), also `rfl`
for the mean-payoff block.

Shape lemmas proved here, for every block: both sentences are `existsForall` of a matrix
(`nashSentenceWith_eq`, `thresholdSentenceWith_eq`), so they have at most two quantifier runs
(`altDepth_existsForall_le`), and with positive memory bounds both written blocks are nonempty
(`nashSentenceWith_prefix_positive`, `thresholdSentenceWith_prefix_positive`, generalising the
frozen-file lemmas `nashSentence_prefix_positive` and `thresholdSentence_prefix_positive`).

The semantic side has the same exchange: `IsEpsNashWrtPayoff` and `EpsAchievesWrtPayoff` are
`Game.IsEpsNashWrt` and `Game.EpsAchievesWrt` (`Defs/Solution.lean`) for an arbitrary payoff
function of finite-memory profiles, such as `Game.parityPayoff`; with `Game.payoff` they are the
§6 notions (`isEpsNashWrtPayoff_payoff`, `epsAchievesWrtPayoff_payoff`, both `Iff.rfl`).
-/

@[expose] public section

namespace FMS

variable {k : ℕ} {A Sig : Type*} [Fintype A]

/-- `Game.IsEpsNashWrt` for an arbitrary payoff function `pay σ j` of finite-memory profiles:
`σ ∈ Adm`, and every `σ' ∈ Adm` that agrees with `σ` except for player `j` gives player `j` at
most `ε` more. -/
def IsEpsNashWrtPayoff (pay : FMProfile k A Sig → Fin k → ℝ) (Adm : Set (FMProfile k A Sig))
    (ε : ℝ) (σ : FMProfile k A Sig) : Prop :=
  σ ∈ Adm ∧ ∀ σ' ∈ Adm, ∀ j : Fin k, (∀ i, i ≠ j → σ' i = σ i) → pay σ' j ≤ pay σ j + ε

/-- `Game.EpsAchievesWrt` for an arbitrary payoff function of two-player finite-memory
profiles. Player 1 is `0 : Fin 2`. -/
def EpsAchievesWrtPayoff (pay : FMProfile 2 A Sig → Fin 2 → ℝ) (Adm : Set (FMProfile 2 A Sig))
    (ε θ : ℝ) (σ : FMStrategy A Sig) : Prop :=
  (∃ π, ![σ, π] ∈ Adm) ∧ ∀ π, ![σ, π] ∈ Adm → θ - ε ≤ pay ![σ, π] 0

section MeanPayoff

variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype Sig] [DecidableEq Sig]

theorem isEpsNashWrtPayoff_payoff (G : Game k S A Sig) (Adm : Set (FMProfile k A Sig)) (ε : ℝ)
    (σ : FMProfile k A Sig) :
    IsEpsNashWrtPayoff (fun σ j => G.payoff σ j) Adm ε σ ↔ G.IsEpsNashWrt Adm ε σ :=
  Iff.rfl

theorem epsAchievesWrtPayoff_payoff (G : Game 2 S A Sig) (Adm : Set (FMProfile 2 A Sig))
    (ε θ : ℝ) (σ : FMStrategy A Sig) :
    EpsAchievesWrtPayoff (fun σ j => G.payoff σ j) Adm ε θ σ ↔ G.EpsAchievesWrt Adm ε θ σ :=
  Iff.rfl

end MeanPayoff

namespace FOR

/-- Two prenex blocks give at most two quantifier runs. -/
theorem altDepth_existsForall_le {e u : ℕ} (M : QFMatrix (e + u)) :
    (ExFOR.existsForall M).altDepth ≤ 2 := by
  unfold ExFOR.existsForall Formula.altDepth
  simp only [Formula.altDepthFrom]
  split_ifs <;> simp

namespace ExFOR

namespace GameInput

variable {states actions signals rewards entries : ℕ}

variable (G : GameInput k states actions signals rewards entries)

/-- A payoff formula in the interface of `payoffConstraints`: given coordinates for the profile
`x`, the payoff `y`, a witness `w` of width `width` and the constants `c`, a quantifier-free
matrix. Correctness (that `∃ w` of it defines the payoff of the decoded profile) is a property of
each block, stated separately, not part of this structure. -/
structure PayoffBlock (b : Fin k → ℕ) where
  /-- Number of witness coordinates. -/
  width : ℕ
  /-- The constraints, in the argument order of `payoffConstraints`. -/
  constraints : {n extra : ℕ} → (numbers : Fin extra → InputNumber) → (∀ i, 0 < b i) → Fin k →
    ((i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) → Fin n → (Fin width → Fin n) →
    (Fin (G.constantWidth numbers) → Fin n) → QFMatrix n

/-- The mean-payoff block of §6: `Φᵢ = payoffConstraints` with the snapshot witness. -/
def meanPayoffBlock (b : Fin k → ℕ) : G.PayoffBlock b where
  width := witnessWidth (stateCount (states := states) (signals := signals) b)
  constraints numbers hb player x y w c := G.payoffConstraints numbers b hb player x y w c

/-- `valueFormula` with an exchangeable payoff block: `∃ c w, 𝒞_G(c) ∧ P(x, y, w; c)`. -/
def valueFormulaWith {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (hb : ∀ i, 0 < b i) (player : Fin k) :
    Formula (profileWidth signals actions b + 1) :=
  let X := profileWidth signals actions b
  let W := P.width
  let C := G.constantWidth numbers
  let free : Fin (X + 1) → Fin ((X + 1) + (C + W)) := Fin.castAdd _
  let bound : Fin (C + W) → Fin ((X + 1) + (C + W)) := Fin.natAdd (X + 1)
  let x i j := free (Fin.castAdd 1 (profileIndex b ⟨i, j⟩))
  let y := free (Fin.natAdd X (0 : Fin 1))
  let c j := bound (Fin.castAdd W j)
  let w j := bound (Fin.natAdd C j)
  .block .ex (C + W) (.matrix
    (.conj ((G.constantMatrix numbers).relabel c) (P.constraints numbers hb player x y w c)))

/-- `nashSentence` with an exchangeable payoff block. Same layout: the constants, the profile
and one payoff slot `(y, w)` per player in the existential block, and one deviation slot
`(u, uy, uw)` per player in the universal block. -/
def nashSentenceWith (b : Fin k → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) : Sentence :=
  if hb : ∀ i, 0 < b i then
    let numbers := decisionNumbers θ ε
    let C := G.constantWidth numbers
    let X := profileWidth signals actions b
    let W := P.width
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
          P.constraints numbers hb i x (y i) (w i) c,
          .imp (.conj ((strat signals (b i) actions).relabel u)
              (P.constraints numbers hb i (Function.update x i u) uy uw c))
            (le (var uy) (sum [var (y i), var err]))])
  else existsForall (e := 0) (u := 0) .falsity

/-- `thresholdSentence` with an exchangeable payoff block, for the first player's payoff in a
two-player game. -/
def thresholdSentenceWith (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) : Sentence :=
  if hb : ∀ i, 0 < b i then
    let numbers := decisionNumbers θ ε
    let C := G.constantWidth numbers
    let X₀ := stratWidth signals (b 0) actions
    let X₁ := stratWidth signals (b 1) actions
    let W := P.width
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
          (P.constraints numbers hb 0 x y w c))
        (le (sum [var (c (G.extraIndex numbers 0)), monomial (-1) [c (G.extraIndex numbers 1)]])
          (var y))]
  else existsForall (e := 0) (u := 0) .falsity

/-- `payoffWidth` for an exchangeable payoff block: coordinates `(x, y, w, c)`. -/
def payoffWidthWith {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) : ℕ :=
  profileWidth signals actions b + (1 + (P.width + G.constantWidth numbers))

/-- `payoffMatrix` for an exchangeable payoff block: the standalone block, with coordinate
blocks `(x, y, w, c)`. -/
def payoffMatrixWith {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (hb : ∀ i, 0 < b i) (player : Fin k) :
    QFMatrix (G.payoffWidthWith numbers b P) :=
  let x i j := Fin.castAdd _ (profileIndex b ⟨i, j⟩)
  let rest := Fin.natAdd (profileWidth signals actions b)
  let y := rest (Fin.castAdd _ (0 : Fin 1))
  let w j := rest (Fin.natAdd 1 (Fin.castAdd _ j))
  let c j := rest (Fin.natAdd 1 (Fin.natAdd _ j))
  P.constraints numbers hb player x y w c

/-- An assignment to `payoffMatrixWith` in its standalone block order. -/
def payoffAssignmentWith {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (x : Fin (profileWidth signals actions b) → ℝ) (y : ℝ)
    (w : Fin P.width → ℝ) (c : Fin (G.constantWidth numbers) → ℝ) :
    Fin (G.payoffWidthWith numbers b P) → ℝ :=
  Fin.append x (Fin.append (fun _ : Fin 1 => y) (Fin.append w c))

/-! ### Agreement with §6 -/

theorem payoffWidthWith_meanPayoff {extra : ℕ} (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) :
    G.payoffWidthWith numbers b (G.meanPayoffBlock b) = G.payoffWidth numbers b :=
  rfl

theorem payoffMatrixWith_meanPayoff {extra : ℕ} (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k) :
    G.payoffMatrixWith numbers b (G.meanPayoffBlock b) hb player =
      G.payoffMatrix numbers b hb player :=
  rfl

theorem payoffAssignmentWith_meanPayoff {extra : ℕ} (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (x : Fin (profileWidth signals actions b) → ℝ) (y : ℝ)
    (w : Fin (witnessWidth (stateCount (states := states) (signals := signals) b)) → ℝ)
    (c : Fin (G.constantWidth numbers) → ℝ) :
    G.payoffAssignmentWith numbers b (G.meanPayoffBlock b) x y w c =
      G.payoffAssignment numbers b x y w c :=
  rfl

theorem valueFormulaWith_meanPayoff {extra : ℕ} (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k) :
    G.valueFormulaWith numbers b (G.meanPayoffBlock b) hb player =
      G.valueFormula numbers b hb player :=
  rfl

theorem nashSentenceWith_meanPayoff (b : Fin k → ℕ) (θ ε : InputNumber) :
    G.nashSentenceWith b (G.meanPayoffBlock b) θ ε = G.nashSentence b θ ε :=
  rfl

theorem thresholdSentenceWith_meanPayoff (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) :
    G.thresholdSentenceWith b (G.meanPayoffBlock b) θ ε = G.thresholdSentence b θ ε :=
  rfl

/-! ### Shape -/

/-- The Nash sentence is one existential block, one universal block and a matrix. -/
theorem nashSentenceWith_eq (b : Fin k → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) :
    ∃ (eW uW : ℕ) (M : QFMatrix (eW + uW)), G.nashSentenceWith b P θ ε = existsForall M := by
  unfold nashSentenceWith
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-- The threshold sentence is one existential block, one universal block and a matrix. -/
theorem thresholdSentenceWith_eq (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) :
    ∃ (eW uW : ℕ) (M : QFMatrix (eW + uW)), G.thresholdSentenceWith b P θ ε = existsForall M := by
  unfold thresholdSentenceWith
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem nashSentenceWith_altDepth_le (b : Fin k → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) :
    (G.nashSentenceWith b P θ ε).altDepth ≤ 2 := by
  obtain ⟨_, _, M, h⟩ := G.nashSentenceWith_eq b P θ ε
  rw [h]
  exact altDepth_existsForall_le M

theorem thresholdSentenceWith_altDepth_le (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (P : G.PayoffBlock b) (θ ε : InputNumber) :
    (G.thresholdSentenceWith b P θ ε).altDepth ≤ 2 := by
  obtain ⟨_, _, M, h⟩ := G.thresholdSentenceWith_eq b P θ ε
  rw [h]
  exact altDepth_existsForall_le M

/-- The Nash prefix has two nonempty blocks for positive memory bounds and a nonempty player
set, for every payoff block. -/
theorem nashSentenceWith_prefix_positive (b : Fin k → ℕ) (P : G.PayoffBlock b)
    (θ ε : InputNumber) (hk : 0 < k) (hb : ∀ i, 0 < b i) :
    ∃ eWidth uWidth, (G.nashSentenceWith b P θ ε).prefixBlocks = [(.ex, eWidth), (.all, uWidth)] ∧
      1 ≤ eWidth ∧ 1 ≤ uWidth := by
  rw [nashSentenceWith, dite_eq_left hb]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε)) + _
    omega
  · apply Nat.succ_le_of_lt
    apply Finset.sum_pos (fun _ _ => by omega)
    exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- The threshold prefix has two nonempty blocks for positive memory bounds, for every payoff
block. -/
theorem thresholdSentenceWith_prefix_positive
    (G : GameInput 2 states actions signals rewards entries) (b : Fin 2 → ℕ) (P : G.PayoffBlock b)
    (θ ε : InputNumber) (hb : ∀ i, 0 < b i) :
    ∃ eWidth uWidth,
      (G.thresholdSentenceWith b P θ ε).prefixBlocks = [(.ex, eWidth), (.all, uWidth)] ∧
      1 ≤ eWidth ∧ 1 ≤ uWidth := by
  rw [thresholdSentenceWith, dite_eq_left hb]
  refine ⟨_, _, rfl, ?_, by omega⟩
  change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε)) + _
  omega

end GameInput

end ExFOR

end FOR

end FMS

end
