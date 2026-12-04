module

public import FMS.Sec7.SmallProbs
public import FMS.Defs.Applications.PayoffSentence

/-!
# §6 sentences with an exchangeable payoff block: soundness at a valuation

The arguments of Lemma 6.4 (`FMS/Sec6/NashSentence.lean`, `ThresholdSentence.lean`) and of their
per-valuation versions used by Lemma 7.2 (`nash_sound_small`, `thr_sound_small` in
`FMS/Sec7/SmallProbs.lean`) use only two properties of the mean-payoff block: Lemma 6.3
(`payoffConstraints_sound`, `payoffConstraints_complete`) and invariance of the payoff under
simulations (`payoff_eq_of_simulation`). `BlockCorrect` packages the first for an arbitrary
payoff block `P` and payoff function `pay`; with the second as a premise, the arguments go
through verbatim for `nashSentenceWith` and `thresholdSentenceWith`
(`nash_sound_small_with`, `thr_sound_small_with`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

/-- Per-valuation correctness of a payoff block for the payoff function `pay`: Lemma 6.3 for the
block, in the form of `payoffConstraints_sound` and `payoffConstraints_complete`. -/
structure BlockCorrect (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ) : Prop where
  sound : ∀ {n extra : ℕ} (numbers : Fin extra → InputNumber) (hb : ∀ i, 0 < b i) (i : Fin k)
    (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n) (yI : Fin n)
    (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)
    (xv : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize xv),
    (∀ l j, V (xI l j) = xv (profileIndex b ⟨l, j⟩)) →
    (G.constantMatrix numbers).realize (V ∘ cI) →
    (P.constraints numbers hb i xI yI wI cI).realize V →
    V yI = pay (decodeProfileAssignment xv hx) i
  complete : ∀ {n extra : ℕ} (numbers : Fin extra → InputNumber) (hb : ∀ i, 0 < b i)
    (i : Fin k) (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n)
    (yI : Fin n) (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n)
    (xv : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize xv),
    ∃ wv : Fin P.width → ℝ, ∀ V : Fin n → ℝ, (∀ j, V (wI j) = wv j) →
      (∀ l j, V (xI l j) = xv (profileIndex b ⟨l, j⟩)) →
      (G.constantMatrix numbers).realize (V ∘ cI) →
      V yI = pay (decodeProfileAssignment xv hx) i →
      (P.constraints numbers hb i xI yI wI cI).realize V

/-- Invariance of a payoff function under simulations (`payoff_eq_of_simulation`). -/
def SimInvariant {A Sig : Type} [Fintype A] (pay : FMProfile k A Sig → Fin k → ℝ) : Prop :=
  ∀ (σ σ' : FMProfile k A Sig), (∀ j, Simulation (σ j) (σ' j)) → ∀ i, pay σ' i = pay σ i

/-! ### The Nash sentence -/

namespace GNash

variable (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
  (P : G.PayoffBlock b) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev Xw := profileWidth signals actions b
abbrev Ew := Cw G θ ε + (Xw (signals := signals) (actions := actions) b + k * (1 + P.width))
abbrev devW (i : Fin k) := stratWidth signals (b i) actions + (1 + P.width)
abbrev Uw := ∑ i, devW (signals := signals) (actions := actions) G b P i

variable {G b P θ ε}

def cI (j : Fin (Cw G θ ε)) : Fin (Ew G b P θ ε + Uw G b P) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def xI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) : Fin (Ew G b P θ ε + Uw G b P) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.castAdd _ (profileIndex b ⟨i, j⟩)))
def slot (i : Fin k) (j : Fin (1 + P.width)) : Fin (Ew G b P θ ε + Uw G b P) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.natAdd (Xw (signals := signals)
    (actions := actions) b) (finProdFinEquiv (i, j))))
def yI (i : Fin k) : Fin (Ew G b P θ ε + Uw G b P) := slot (θ := θ) (ε := ε) i (Fin.castAdd _ (0 : Fin 1))
def wI (i : Fin k) (j : Fin P.width) : Fin (Ew G b P θ ε + Uw G b P) :=
  slot (θ := θ) (ε := ε) i (Fin.natAdd 1 j)
def dev (i : Fin k) (j : Fin (devW G b P i)) : Fin (Ew G b P θ ε + Uw G b P) :=
  Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩)
def uI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) : Fin (Ew G b P θ ε + Uw G b P) :=
  dev (θ := θ) (ε := ε) i (Fin.castAdd _ j)
def uyI (i : Fin k) : Fin (Ew G b P θ ε + Uw G b P) :=
  dev (θ := θ) (ε := ε) i (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def uwI (i : Fin k) (j : Fin P.width) : Fin (Ew G b P θ ε + Uw G b P) :=
  dev (θ := θ) (ε := ε) i (Fin.natAdd _ (Fin.natAdd 1 j))

variable (G b P θ ε)

/-- The matrix of `nashSentenceWith`. -/
def matrix (hb : ∀ i, 0 < b i) : QFMatrix (Ew G b P θ ε + Uw G b P) :=
  .conj ((G.constantMatrix (decisionNumbers θ ε)).relabel cI) <|
    allOf (List.ofFn fun i : Fin k =>
      allOf [
        (strat signals (b i) actions).relabel (xI i),
        P.constraints (decisionNumbers θ ε) hb i xI (yI i) (wI i) cI,
        .imp (.conj ((strat signals (b i) actions).relabel (uI i))
            (P.constraints (decisionNumbers θ ε) hb i (Function.update xI i (uI i))
              (uyI i) (uwI i) cI))
          (le (var (uyI i)) (sum [var (yI i), var (cI (G.extraIndex (decisionNumbers θ ε) 1))]))])

theorem nashSentenceWith_eq (hb : ∀ i, 0 < b i) :
    G.nashSentenceWith b P θ ε = existsForall (matrix G b P θ ε hb) := by
  rw [GameInput.nashSentenceWith, dif_pos hb]; rfl

variable {G b P θ ε}

section Eval

variable (exv : Fin (Ew G b P θ ε) → ℝ) (unv : Fin (Uw G b P) → ℝ)

@[simp] theorem V_cI (j) : Fin.append exv unv (cI j) = exv (Fin.castAdd _ j) := by
  simp [cI]
@[simp] theorem V_xI (i j) : Fin.append exv unv (xI i j) =
    exv (Fin.natAdd _ (Fin.castAdd _ (profileIndex b ⟨i, j⟩))) := by
  simp [xI]
@[simp] theorem V_slot (i j) : Fin.append exv unv (slot i j) =
    exv (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (i, j)))) := by
  simp [slot]
@[simp] theorem V_dev (i j) : Fin.append exv unv (dev i j) = unv (finSigmaFinEquiv ⟨i, j⟩) := by
  simp [dev]

end Eval

theorem realize_matrix (hb : ∀ i, 0 < b i) (V : Fin _ → ℝ) :
    (matrix G b P θ ε hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      ∀ i, (strat signals (b i) actions).realize (V ∘ xI i) ∧
        (P.constraints (decisionNumbers θ ε) hb i xI (yI i) (wI i) cI).realize V ∧
        ((strat signals (b i) actions).realize (V ∘ uI i) ∧
          (P.constraints (decisionNumbers θ ε) hb i (Function.update xI i (uI i))
            (uyI i) (uwI i) cI).realize V →
          V (uyI i) ≤ V (yI i) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))) := by
  simp only [matrix, realize_conj, QFMatrix.realize_relabel, realize_allOf', List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_imp, realize_le, realize_var', elim_realize_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

end GNash

open GNash in
/-- `nash_sound_small` for an exchangeable payoff block. -/
theorem nash_sound_small_with {G : GameInput k states actions signals rewards entries}
    {b : Fin k → ℕ} {P : G.PayoffBlock b} {θ ε : InputNumber}
    {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}
    (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay)
    (hb : ∀ i, 0 < b i) (exv : Fin (Ew G b P θ ε) → ℝ)
    (H : ∀ unv, (matrix G b P θ ε hb).realize (Fin.append exv unv)) :
    ∃ σ : FMProfile k (Fin actions) (Fin signals),
      IsEpsNashWrtPayoff pay (boundedProfiles b) (ε.value : ℝ) σ ∧
        ∀ j, ValuesIn (σ j) (Set.range exv) := by
  classical
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, hcand⟩ := (realize_matrix hb _).mp (H 0)
  have hconst0 := hconst
  let cc : Fin (Cw G θ ε) → ℝ := fun j => exv (Fin.castAdd _ j)
  have hcc : (Fin.append exv 0 ∘ cI : Fin (Cw G θ ε) → ℝ) = cc := by funext j; simp [cc]
  rw [hcc] at hconst
  obtain ⟨-, -, -, hext⟩ := hC.2.1 cc hconst
  let xv : Fin (Xw (signals := signals) (actions := actions) b) → ℝ :=
    fun p => exv (Fin.natAdd _ (Fin.castAdd _ p))
  have hstrat (a : Fin k) : (strat signals (b a) actions).realize
      (fun j => xv (profileIndex b ⟨a, j⟩)) := by
    have := (hcand a).1
    convert this using 1
    funext j; simp [xv]
  have hx : (stratProfile signals actions b).realize xv :=
    ((lemma_6_1_profile k signals actions b).1 xv).mpr hstrat
  let σ := decodeProfileAssignment xv hx
  refine ⟨σ, ⟨(lemma_6_1_profile k signals actions b).2.1 xv hx, ?_⟩, fun j => ?_⟩
  swap
  · have hval : ValuesIn (σ j) (Set.range (fun r => xv (profileIndex b ⟨j, r⟩))) :=
      valuesIn_decodeStrategy (fun r => xv (profileIndex b ⟨j, r⟩)) (hstrat j)
    refine hval.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
  intro σ' hσ' j hσ'eq
  have hyj : Fin.append exv 0 (yI j) = pay σ j :=
    hB.sound (decisionNumbers θ ε) hb j xI (yI j) (wI j) cI _ xv hx
      (fun i l => by simp [xv]) hconst0 (hcand j).2.1
  let label := initialLabelOfBound (σ' j) (hσ' j)
  let enc := encodePadded (σ' j) label
  have henc : (strat signals (b j) actions).realize enc := realize_encodePadded _ _
  let blk : (l : Fin k) → Fin (stratWidth signals (b l) actions) → ℝ :=
    Function.update (fun l r => xv (profileIndex b ⟨l, r⟩)) j enc
  have hblk (l : Fin k) : (strat signals (b l) actions).realize (blk l) := by
    by_cases hl : l = j
    · subst hl; simpa [blk] using henc
    · simpa [blk, hl] using hstrat l
  have hxd : (stratProfile signals actions b).realize (ofBlocks blk) := realize_ofBlocks blk hblk
  let σd := decodeProfileAssignment (ofBlocks blk) hxd
  have hsim' (l : Fin k) : Nonempty (Simulation (σ' l) (σd l)) := by
    by_cases hl : l = j
    · subst hl
      have hd : σd l = decodeStrategy enc henc :=
        decodeProfileAssignment_apply _ hxd l (funext fun r => by simp [ofBlocks_apply, blk]) henc
      exact ⟨(simulationPadded (σ' l) label henc).congrRight hd.symm⟩
    · have hd : σd l = σ l :=
        (decodeProfileAssignment_apply _ hxd l (funext fun r => by
          simp [ofBlocks_apply, blk, hl]) (hstrat l)).trans
        (decodeProfileAssignment_apply xv hx l rfl (hstrat l)).symm
      exact ⟨Simulation.ofEq ((hσ'eq l hl).trans hd.symm)⟩
  have hpay : pay σd j = pay σ' j := hsim σ' σd (fun l => (hsim' l).some) j
  obtain ⟨wv, hwv⟩ := hB.complete (decisionNumbers θ ε) hb j
    (Function.update xI j (uI j)) (uyI j) (uwI j) cI (ofBlocks blk) hxd
  let vals : (i : Fin k) → Fin (devW G b P i) → ℝ :=
    Function.update (fun _ _ => 0) j
      (Fin.append enc (Fin.append (fun _ : Fin 1 => pay σd j) wv))
  let unv : Fin (Uw G b P) → ℝ :=
    fun q => vals (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
  have hunv (i : Fin k) (r) : unv (finSigmaFinEquiv ⟨i, r⟩) = vals i r := by
    change (fun q : (Σ i : Fin k, Fin (devW G b P i)) => vals q.1 q.2)
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hconst', hcand'⟩ := (realize_matrix hb _).mp (H unv)
  have hle := (hcand' j).2.2
  have hu : (Fin.append exv unv ∘ uI j) = enc := by
    funext r; simp [uI, hunv, vals]
  have hdev := hle ⟨hu ▸ henc, hwv _ (fun r => by simp [uwI, hunv, vals]) (fun l r => by
      by_cases hl : l = j
      · subst hl
        simp only [Function.update_self]
        rw [ofBlocks_apply]
        simp [blk, uI, hunv, vals]
      · rw [Function.update_of_ne hl, ofBlocks_apply]
        simp [blk, hl, xv]) hconst'
      (by simp [uyI, hunv, vals]; rfl)⟩
  have h1 : Fin.append exv unv (uyI j) = pay σd j := by simp [uyI, hunv, vals]
  have h2 : Fin.append exv unv (yI j) = Fin.append exv 0 (yI j) := by simp [yI]
  have h3 : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) =
      (ε.value : ℝ) := by
    simp only [V_cI]
    exact hext 1
  rw [h1, h2, hyj, h3, hpay] at hdev
  exact hdev

/-! ### The threshold sentence -/

namespace GThr

variable (G : GameInput 2 states actions signals rewards entries) (b : Fin 2 → ℕ)
  (P : G.PayoffBlock b) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev X₀ := stratWidth signals (b 0) actions
abbrev X₁ := stratWidth signals (b 1) actions
abbrev Ew := Cw G θ ε + X₀ (signals := signals) (actions := actions) b
abbrev Uw := X₁ (signals := signals) (actions := actions) b + (1 + P.width)

variable {G b P θ ε}

def cI (j : Fin (Cw G θ ε)) : Fin (Ew G b θ ε + Uw G b P) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def x₀ (j : Fin (X₀ (signals := signals) (actions := actions) b)) : Fin (Ew G b θ ε + Uw G b P) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) j)
def x₁ (j : Fin (X₁ (signals := signals) (actions := actions) b)) : Fin (Ew G b θ ε + Uw G b P) :=
  Fin.natAdd _ (Fin.castAdd _ j)
def yI : Fin (Ew G b θ ε + Uw G b P) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def wI (j : Fin P.width) : Fin (Ew G b θ ε + Uw G b P) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 j))
def xI : (i : Fin 2) → Fin (stratWidth signals (b i) actions) → Fin (Ew G b θ ε + Uw G b P) :=
  Fin.cases x₀ (fun i => Fin.cases x₁ (fun j => Fin.elim0 j) i)

variable (G b P θ ε)

/-- The matrix of `thresholdSentenceWith`. -/
def matrix (hb : ∀ i, 0 < b i) : QFMatrix (Ew G b θ ε + Uw G b P) :=
  allOf [
    (G.constantMatrix (decisionNumbers θ ε)).relabel cI,
    (strat signals (b 0) actions).relabel x₀,
    .imp (.conj ((strat signals (b 1) actions).relabel x₁)
        (P.constraints (decisionNumbers θ ε) hb 0 xI yI wI cI))
      (le (sum [var (cI (G.extraIndex (decisionNumbers θ ε) 0)),
          monomial (-1) [cI (G.extraIndex (decisionNumbers θ ε) 1)]]) (var yI))]

theorem thresholdSentenceWith_eq (hb : ∀ i, 0 < b i) :
    G.thresholdSentenceWith b P θ ε = existsForall (matrix G b P θ ε hb) := by
  rw [GameInput.thresholdSentenceWith, dif_pos hb]; rfl

variable {G b P θ ε}

section Eval

variable (exv : Fin (Ew G b θ ε) → ℝ) (unv : Fin (Uw G b P) → ℝ)

@[simp] theorem V_cI (j) : Fin.append exv unv (cI j) = exv (Fin.castAdd _ j) := by simp [cI]
@[simp] theorem V_x₀ (j) : Fin.append exv unv (x₀ j) = exv (Fin.natAdd _ j) := by simp [x₀]
@[simp] theorem V_x₁ (j) : Fin.append exv unv (x₁ j) = unv (Fin.castAdd _ j) := by simp [x₁]
@[simp] theorem V_yI : Fin.append exv unv yI = unv (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1))) := by
  simp [yI]
@[simp] theorem V_wI (j) : Fin.append exv unv (wI j) = unv (Fin.natAdd _ (Fin.natAdd 1 j)) := by
  simp [wI]

end Eval

theorem realize_matrix (hb : ∀ i, 0 < b i) (V : Fin _ → ℝ) :
    (matrix G b P θ ε hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      (strat signals (b 0) actions).realize (V ∘ x₀) ∧
      ((strat signals (b 1) actions).realize (V ∘ x₁) ∧
          (P.constraints (decisionNumbers θ ε) hb 0 xI yI wI cI).realize V →
        V (cI (G.extraIndex (decisionNumbers θ ε) 0)) -
          V (cI (G.extraIndex (decisionNumbers θ ε) 1)) ≤ V yI) := by
  simp only [matrix, realize_allOf', QFMatrix.realize_relabel, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_imp, realize_conj, realize_le, realize_var',
    elim_realize_sum, elim_realize_monomial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one, IsEmpty.forall_iff,
    and_true]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun h => ?_⟩ <;> have := h3 h <;> linarith

theorem V_xI (V : Fin (Ew G b θ ε + Uw G b P) → ℝ) (i : Fin 2) (j) :
    V (xI i j) = ofBlocks (ThrLayout.blocks2 (V ∘ x₀) (V ∘ x₁)) (profileIndex b ⟨i, j⟩) := by
  rw [ofBlocks_apply]
  revert j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => Fin.elim0 l) i) i <;> intro j <;> rfl

end GThr

open GThr in
/-- `thr_sound_small` for an exchangeable payoff block. -/
theorem thr_sound_small_with {G : GameInput 2 states actions signals rewards entries}
    {b : Fin 2 → ℕ} {P : G.PayoffBlock b} {θ ε : InputNumber}
    {pay : FMProfile 2 (Fin actions) (Fin signals) → Fin 2 → ℝ}
    (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay)
    (hb : ∀ i, 0 < b i) (exv : Fin (Ew G b θ ε) → ℝ)
    (H : ∀ unv, (matrix G b P θ ε hb).realize (Fin.append exv unv)) :
    ∃ τ : FMStrategy (Fin actions) (Fin signals),
      EpsAchievesWrtPayoff pay (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ ∧
        ValuesIn τ (Set.range exv) := by
  classical
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, h0, -⟩ := (realize_matrix hb _).mp (H 0)
  let cc : Fin (Cw G θ ε) → ℝ := fun j => exv (Fin.castAdd _ j)
  have hcc : (Fin.append exv (0 : Fin (Uw G b P) → ℝ) ∘ cI : Fin (Cw G θ ε) → ℝ) = cc := by funext j; simp [cc]
  rw [hcc] at hconst
  obtain ⟨-, -, -, hext⟩ := hC.2.1 cc hconst
  let u₀ : Fin (X₀ (signals := signals) (actions := actions) b) → ℝ :=
    fun j => exv (Fin.natAdd _ j)
  have hu₀ : (strat signals (b 0) actions).realize u₀ := by
    convert h0 using 1; funext j; simp [u₀]
  let τ := decodeStrategy u₀ hu₀
  have hτ : τ ∈ boundedStrategies (b 0) := by change Fintype.card (Fin (b 0)) ≤ b 0; simp
  refine ⟨τ, ⟨⟨initialRows τ, ThrLayout.pair_bounded hτ (initialRows_bounded τ (hb 1))⟩,
    fun π hπ => ?_⟩, ?_⟩
  swap
  · refine (valuesIn_decodeStrategy u₀ hu₀).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
  have hπ1 : π ∈ boundedStrategies (b 1) := hπ 1
  let label := initialLabelOfBound π hπ1
  let enc := encodePadded π label
  have henc : (strat signals (b 1) actions).realize enc := realize_encodePadded _ _
  have hxd := ThrLayout.realize_blocks2 hu₀ henc
  let σd := decodeProfileAssignment _ hxd
  have hsim' (l : Fin 2) : Nonempty (Simulation (![τ, π] l) (σd l)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
    · exact ⟨Simulation.ofEq (ThrLayout.decode_blocks2_zero hu₀ hxd).symm⟩
    · exact ⟨(simulationPadded π label henc).congrRight
        (ThrLayout.decode_blocks2_one henc hxd).symm⟩
  have hpay : pay σd 0 = pay ![τ, π] 0 := hsim _ _ (fun l => (hsim' l).some) 0
  obtain ⟨wv, hwv⟩ := hB.complete (decisionNumbers θ ε) hb 0 xI yI wI cI _ hxd
  let unv : Fin (Uw G b P) → ℝ :=
    Fin.append enc (Fin.append (fun _ : Fin 1 => pay σd 0) wv)
  obtain ⟨hconst', -, himp⟩ := (realize_matrix hb _).mp (H unv)
  have hV1 : (Fin.append exv unv ∘ x₁) = enc := by funext j; simp [unv]
  have hV0 : (Fin.append exv unv ∘ x₀) = u₀ := by funext j; simp [u₀]
  have hle := himp ⟨hV1 ▸ henc, hwv _ (fun j => by simp [unv]) (fun i j => by
      rw [V_xI (Fin.append exv unv), hV0, hV1]) hconst' (by simp [unv]; rfl)⟩
  have hy : Fin.append exv unv yI = pay σd 0 := by simp [unv]
  have hθ : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 0)) =
      (θ.value : ℝ) := by
    simp only [V_cI]; exact hext 0
  have hε : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) =
      (ε.value : ℝ) := by
    simp only [V_cI]; exact hext 1
  rw [hy, hθ, hε, hpay] at hle
  exact hle

end FMS.Sec8

end
