module

public import FMS.Sec6.NashSentence

/-!
# Lemma 6.4: the threshold sentence

For two players: the sentence holds iff some finite-memory strategy of player 1 `ε`-achieves
`θ` wrt `𝓑(𝐛)`. As for the Nash sentence, padding (Lemma 6.1) and Lemma 6.3 translate between
witnesses and strategies; an admissible opponent exists as soon as the candidate strategy does
(a memoryless copy of its initial rows).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

/-- A memoryless strategy playing the initial rows of `τ`. -/
noncomputable def initialRows {A Sig : Type*} [Fintype A] (τ : FMStrategy A Sig) :
    FMStrategy A Sig where
  Mem := Fin 1
  m₀ := 0
  act _ s := τ.act τ.m₀ s
  up _ _ _ := Distr.dirac 0

theorem initialRows_bounded {A Sig : Type*} [Fintype A] (τ : FMStrategy A Sig) {b : ℕ}
    (hb : 0 < b) : initialRows τ ∈ boundedStrategies b := by
  change Fintype.card (Fin 1) ≤ b
  simp; omega

namespace ThrLayout

variable {states actions signals rewards entries : ℕ}
  (G : GameInput 2 states actions signals rewards entries) (b : Fin 2 → ℕ) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev X₀ := stratWidth signals (b 0) actions
abbrev X₁ := stratWidth signals (b 1) actions
abbrev Ww := witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
abbrev Ew := Cw G θ ε + X₀ (signals := signals) (actions := actions) b
abbrev Uw := X₁ (signals := signals) (actions := actions) b + (1 + Ww (states := states) (signals := signals) b)

variable {G b θ ε}

def cI (j : Fin (Cw G θ ε)) : Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def x₀ (j : Fin (X₀ (signals := signals) (actions := actions) b)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) j)
def x₁ (j : Fin (X₁ (signals := signals) (actions := actions) b)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.natAdd _ (Fin.castAdd _ j)
def yI : Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def wI (j : Fin (Ww (states := states) (signals := signals) b)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 j))
def xI : (i : Fin 2) → Fin (stratWidth signals (b i) actions) →
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.cases x₀ (fun i => Fin.cases x₁ (fun j => Fin.elim0 j) i)

variable (G b θ ε)

def matrix (hb : ∀ i, 0 < b i) :
    QFMatrix (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  allOf [
    (G.constantMatrix (decisionNumbers θ ε)).relabel cI,
    (strat signals (b 0) actions).relabel x₀,
    .imp (.conj ((strat signals (b 1) actions).relabel x₁)
        (G.payoffConstraints (decisionNumbers θ ε) b hb 0 xI yI wI cI))
      (le (sum [var (cI (G.extraIndex (decisionNumbers θ ε) 0)),
          monomial (-1) [cI (G.extraIndex (decisionNumbers θ ε) 1)]]) (var yI))]

theorem thresholdSentence_eq (hb : ∀ i, 0 < b i) :
    G.thresholdSentence b θ ε = existsForall (matrix G b θ ε hb) := by
  rw [GameInput.thresholdSentence, dif_pos hb]; rfl

variable {G b θ ε}

section Eval

variable (exv : Fin (Ew G b θ ε) → ℝ)
  (unv : Fin (Uw (states := states) (signals := signals) (actions := actions) b) → ℝ)

@[simp] theorem V_cI (j) : Fin.append exv unv (cI j) = exv (Fin.castAdd _ j) := by simp [cI]
@[simp] theorem V_x₀ (j) : Fin.append exv unv (x₀ j) = exv (Fin.natAdd _ j) := by simp [x₀]
@[simp] theorem V_x₁ (j) : Fin.append exv unv (x₁ j) = unv (Fin.castAdd _ j) := by simp [x₁]
@[simp] theorem V_yI : Fin.append exv unv yI = unv (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1))) := by
  simp [yI]
@[simp] theorem V_wI (j) : Fin.append exv unv (wI j) = unv (Fin.natAdd _ (Fin.natAdd 1 j)) := by
  simp [wI]

end Eval

theorem realize_matrix (hb : ∀ i, 0 < b i) (V : Fin _ → ℝ) :
    (matrix G b θ ε hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      (strat signals (b 0) actions).realize (V ∘ x₀) ∧
      ((strat signals (b 1) actions).realize (V ∘ x₁) ∧
          (G.payoffConstraints (decisionNumbers θ ε) b hb 0 xI yI wI cI).realize V →
        V (cI (G.extraIndex (decisionNumbers θ ε) 0)) -
          V (cI (G.extraIndex (decisionNumbers θ ε) 1)) ≤ V yI) := by
  simp only [matrix, realize_allOf', QFMatrix.realize_relabel, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_imp, realize_conj, realize_le, realize_var',
    elim_realize_sum, elim_realize_monomial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one, IsEmpty.forall_iff,
    and_true]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun h => ?_⟩ <;> have := h3 h <;> linarith

/-- The two blocks of a two-player profile vector. -/
def blocks2 {s a : ℕ} {b : Fin 2 → ℕ} (u₀ : Fin (stratWidth s (b 0) a) → ℝ)
    (u₁ : Fin (stratWidth s (b 1) a) → ℝ) : (i : Fin 2) → Fin (stratWidth s (b i) a) → ℝ :=
  Fin.cases u₀ (fun i => Fin.cases u₁ (fun j => Fin.elim0 j) i)

theorem realize_blocks2 {s a : ℕ} {b : Fin 2 → ℕ} {u₀ : Fin (stratWidth s (b 0) a) → ℝ}
    {u₁ : Fin (stratWidth s (b 1) a) → ℝ} (h₀ : (strat s (b 0) a).realize u₀)
    (h₁ : (strat s (b 1) a).realize u₁) :
    (stratProfile s a b).realize (ofBlocks (blocks2 u₀ u₁)) :=
  realize_ofBlocks _ fun i => Fin.cases h₀ (fun i => Fin.cases h₁ (fun j => Fin.elim0 j) i) i

theorem decode_blocks2_zero {s a : ℕ} {b : Fin 2 → ℕ} {u₀ : Fin (stratWidth s (b 0) a) → ℝ}
    {u₁ : Fin (stratWidth s (b 1) a) → ℝ} (h₀ : (strat s (b 0) a).realize u₀)
    (hx : (stratProfile s a b).realize (ofBlocks (blocks2 u₀ u₁))) :
    decodeProfileAssignment _ hx 0 = decodeStrategy u₀ h₀ :=
  decodeProfileAssignment_apply _ hx 0 (funext fun j => ofBlocks_apply _ 0 j) h₀

theorem decode_blocks2_one {s a : ℕ} {b : Fin 2 → ℕ} {u₀ : Fin (stratWidth s (b 0) a) → ℝ}
    {u₁ : Fin (stratWidth s (b 1) a) → ℝ} (h₁ : (strat s (b 1) a).realize u₁)
    (hx : (stratProfile s a b).realize (ofBlocks (blocks2 u₀ u₁))) :
    decodeProfileAssignment _ hx 1 = decodeStrategy u₁ h₁ :=
  decodeProfileAssignment_apply _ hx 1 (funext fun j => ofBlocks_apply _ 1 j) h₁

theorem V_xI (V : Fin (Ew G b θ ε + Uw (states := states) (signals := signals)
    (actions := actions) b) → ℝ) (i : Fin 2) (j) :
    V (xI i j) = ofBlocks (blocks2 (V ∘ x₀) (V ∘ x₁)) (profileIndex b ⟨i, j⟩) := by
  rw [ofBlocks_apply]
  revert j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => Fin.elim0 l) i) i <;> intro j <;> rfl

theorem pair_bounded {A Sig : Type*} [Fintype A] {τ π : FMStrategy A Sig}
    (h₀ : τ ∈ boundedStrategies (b 0)) (h₁ : π ∈ boundedStrategies (b 1)) :
    ![τ, π] ∈ boundedProfiles b := by
  intro i
  refine Fin.cases h₀ (fun i => Fin.cases h₁ (fun j => Fin.elim0 j) i) i

/-- **Threshold sentence, soundness.** -/
theorem thr_sound {game : Game 2 (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (h : Sentence.realize (G.thresholdSentence b θ ε)) :
    ∃ τ : FMStrategy (Fin actions) (Fin signals),
      game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ := by
  classical
  rw [thresholdSentence_eq G b θ ε hb, realize_existsForall] at h
  obtain ⟨exv, H⟩ := h
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, h0, -⟩ := (realize_matrix hb _).mp (H 0)
  let cc : Fin (Cw G θ ε) → ℝ := fun j => exv (Fin.castAdd _ j)
  have hcc : (Fin.append exv 0 ∘ cI : Fin (Cw G θ ε) → ℝ) = cc := by funext j; simp [cc]
  rw [hcc] at hconst
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hconst
  let u₀ : Fin (X₀ (signals := signals) (actions := actions) b) → ℝ := fun j => exv (Fin.natAdd _ j)
  have hu₀ : (strat signals (b 0) actions).realize u₀ := by
    convert h0 using 1; funext j; simp [u₀]
  let τ := decodeStrategy u₀ hu₀
  have hτ : τ ∈ boundedStrategies (b 0) := by change Fintype.card (Fin (b 0)) ≤ b 0; simp
  refine ⟨τ, ⟨initialRows τ, pair_bounded hτ (initialRows_bounded τ (hb 1))⟩, fun π hπ => ?_⟩
  have hπ1 : π ∈ boundedStrategies (b 1) := hπ 1
  let label := initialLabelOfBound π hπ1
  let enc := encodePadded π label
  have henc : (strat signals (b 1) actions).realize enc := realize_encodePadded _ _
  have hxd := realize_blocks2 hu₀ henc
  let σd := decodeProfileAssignment _ hxd
  have hsim (l : Fin 2) : Nonempty (Simulation (![τ, π] l) (σd l)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
    · exact ⟨Simulation.ofEq (decode_blocks2_zero hu₀ hxd).symm⟩
    · exact ⟨(simulationPadded π label henc).congrRight (decode_blocks2_one henc hxd).symm⟩
  have hpay : game.payoff σd 0 = game.payoff ![τ, π] 0 :=
    payoff_eq_of_simulation game (fun l => (hsim l).some) 0
  obtain ⟨wv, hwv⟩ := payoffConstraints_complete (decisionNumbers θ ε) hb hxd 0 xI yI wI cI hRep
  let unv : Fin (Uw (states := states) (signals := signals) (actions := actions) b) → ℝ :=
    Fin.append enc (Fin.append (fun _ : Fin 1 => game.payoff σd 0) wv)
  obtain ⟨-, -, himp⟩ := (realize_matrix hb _).mp (H unv)
  have hV1 : (Fin.append exv unv ∘ x₁) = enc := by funext j; simp [unv]
  have hV0 : (Fin.append exv unv ∘ x₀) = u₀ := by funext j; simp [u₀]
  have hle := himp ⟨hV1 ▸ henc, hwv _ (fun j => by simp [unv]) (fun i j => by
      rw [V_xI (Fin.append exv unv), hV0, hV1]) (fun t => by simp only [V_cI]; exact hp t)
      (fun r => by simp only [V_cI]; exact hr r) (by simp [unv]; rfl)⟩
  have hy : Fin.append exv unv yI = game.payoff σd 0 := by simp [unv]
  have hθ : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 0)) = (θ.value : ℝ) := by
    simp only [V_cI]; exact hext 0
  have hε : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
    simp only [V_cI]; exact hext 1
  rw [hy, hθ, hε, hpay] at hle
  exact hle

/-- **Threshold sentence, completeness.** -/
theorem thr_complete {game : Game 2 (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hRep : G.Represents game) (hb : ∀ i, 0 < b i) {τ : FMStrategy (Fin actions) (Fin signals)}
    (hach : game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ) :
    Sentence.realize (G.thresholdSentence b θ ε) := by
  classical
  obtain ⟨⟨π₀, hπ₀⟩, hall⟩ := hach
  have hτ : τ ∈ boundedStrategies (b 0) := hπ₀ 0
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hcc
  let label := initialLabelOfBound τ hτ
  let enc := encodePadded τ label
  have henc : (strat signals (b 0) actions).realize enc := realize_encodePadded _ _
  let exv : Fin (Ew G b θ ε) → ℝ := Fin.append cc enc
  rw [thresholdSentence_eq G b θ ε hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix hb _).mpr ⟨?_, ?_, ?_⟩⟩
  · convert hcc using 1; funext j; simp [exv]
  · convert henc using 1; funext j; simp [exv]
  · rintro ⟨hu, hpay'⟩
    let V := Fin.append exv unv
    have hV0 : (V ∘ x₀) = enc := by funext j; simp [V, exv]
    have hu₀ : (strat signals (b 0) actions).realize (V ∘ x₀) := hV0 ▸ henc
    have hxd := realize_blocks2 hu₀ hu
    have hy := payoffConstraints_sound (decisionNumbers θ ε) hb hxd 0 xI yI wI cI hRep V
      (fun i j => V_xI V i j) (fun t => by simp [V, exv]; exact hp t)
      (fun r => by simp [V, exv]; exact hr r) hpay'
    let π := decodeStrategy (V ∘ x₁) hu
    have hπ : π ∈ boundedStrategies (b 1) := by change Fintype.card (Fin (b 1)) ≤ b 1; simp
    have hle := hall π (pair_bounded hτ hπ)
    have hsim (l : Fin 2) : Nonempty (Simulation (![τ, π] l)
        (decodeProfileAssignment _ hxd l)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
      · refine ⟨(simulationPadded τ label henc).congrRight ?_⟩
        rw [decode_blocks2_zero hu₀ hxd]
        exact decodeStrategy_congr hV0.symm _ _
      · exact ⟨Simulation.ofEq (decode_blocks2_one hu hxd).symm⟩
    have hpay := payoff_eq_of_simulation game (fun l => (hsim l).some) 0
    have hθ : V (cI (G.extraIndex (decisionNumbers θ ε) 0)) = (θ.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 0
    have hε : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (cI _) - V (cI _) ≤ V yI
    rw [hθ, hε, hy, hpay]
    exact hle

end ThrLayout

/-- **Lemma 6.4**, correctness of the threshold sentence. -/
theorem lemma_6_4_achieve : Statements.lemma_6_4_achieve_stmt := by
  intro states actions signals rewards entries G game b θ ε hv hRep _ _
  by_cases hb : ∀ i, 0 < b i
  · exact ⟨ThrLayout.thr_sound hv hRep hb, fun ⟨_, h⟩ => ThrLayout.thr_complete hv hRep hb h⟩
  · rw [GameInput.thresholdSentence, dif_neg hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨τ, ⟨π, h⟩, _⟩ => absurd h (not_bounded_of_zero hb _)⟩

end FMS.Sec6

end
