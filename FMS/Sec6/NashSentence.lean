module

public import FMS.Sec6.Sentences

/-!
# Lemma 6.4: the ε-Nash sentence

The sentence holds iff some finite-memory profile is an `ε`-NE wrt `𝓑(𝐛)`:

* a witness gives a candidate profile (Lemma 6.1) whose payoffs are the witnessed `y_i`
  (Lemma 6.3); every admissible deviation is encoded by padding (Lemma 6.1), has a payoff
  witness (Lemma 6.3), and has the payoff of the original deviation (padding preserves payoffs,
  `payoff_eq_of_simulation`);
* conversely the padded encoding of an `ε`-NE with its payoffs and witnesses satisfies the
  sentence: a universal deviation decodes to an admissible deviation of the padded profile,
  whose payoff is that of the corresponding deviation of the original profile.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

/-- A simulation along an equality. -/
def Simulation.ofEq {A Sig : Type*} [Fintype A] {τ τ' : FMStrategy A Sig} (h : τ = τ') :
    Simulation τ τ' := h ▸ Simulation.refl τ

/-- A simulation followed by an equality. -/
def Simulation.congrRight {A Sig : Type*} [Fintype A] {τ τ' τ'' : FMStrategy A Sig}
    (e : Simulation τ τ') (h : τ' = τ'') : Simulation τ τ'' := h ▸ e

/-- A simulation preceded by an equality. -/
def Simulation.congrLeft {A Sig : Type*} [Fintype A] {τ τ' τ'' : FMStrategy A Sig}
    (h : τ = τ') (e : Simulation τ' τ'') : Simulation τ τ'' := h ▸ e

theorem decodeProfileAssignment_apply {k s a : ℕ} {b : Fin k → ℕ}
    (x : Fin (profileWidth s a b) → ℝ) (hx : (stratProfile s a b).realize x) (i : Fin k)
    {y : Fin (stratWidth s (b i) a) → ℝ} (hy : (fun j => x (profileIndex b ⟨i, j⟩)) = y)
    (h : (strat s (b i) a).realize y) :
    decodeProfileAssignment x hx i = decodeStrategy y h :=
  decodeStrategy_congr hy (hy ▸ h) _

/-- The profile vector whose blocks are given by a family of blocks. -/
def ofBlocks {k s a : ℕ} {b : Fin k → ℕ} (blk : (i : Fin k) → Fin (stratWidth s (b i) a) → ℝ) :
    Fin (profileWidth s a b) → ℝ :=
  fun p => blk ((profileIndex b).symm p).1 ((profileIndex b).symm p).2

theorem ofBlocks_apply {k s a : ℕ} {b : Fin k → ℕ}
    (blk : (i : Fin k) → Fin (stratWidth s (b i) a) → ℝ) (i : Fin k) (j) :
    ofBlocks blk (profileIndex b ⟨i, j⟩) = blk i j := by
  change (fun q : (Σ i : Fin k, Fin (stratWidth s (b i) a)) => blk q.1 q.2)
    ((profileIndex b).symm (profileIndex b ⟨i, j⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem realize_ofBlocks {k s a : ℕ} {b : Fin k → ℕ}
    (blk : (i : Fin k) → Fin (stratWidth s (b i) a) → ℝ) (h : ∀ i, (strat s (b i) a).realize (blk i)) :
    (stratProfile s a b).realize (ofBlocks blk) :=
  ((lemma_6_1_profile k s a b).1 _).mpr fun i => by
    simpa only [ofBlocks_apply] using h i

/-! ### The layout of the Nash sentence -/

namespace NashLayout

variable {k states actions signals rewards entries : ℕ}
  (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev Xw := profileWidth signals actions b
abbrev Ww := witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
abbrev Ew := Cw G θ ε + (Xw (signals := signals) (actions := actions) b +
  k * (1 + Ww (states := states) (signals := signals) b))
abbrev devW (i : Fin k) := stratWidth signals (b i) actions +
  (1 + Ww (states := states) (signals := signals) b)
abbrev Uw := ∑ i, devW (states := states) (signals := signals) (actions := actions) b i

variable {G b θ ε}

def cI (j : Fin (Cw G θ ε)) : Fin (Ew G b θ ε + Uw (states := states) (signals := signals)
    (actions := actions) b) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def xI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.castAdd _ (profileIndex b ⟨i, j⟩)))
def slot (i : Fin k) (j : Fin (1 + Ww (states := states) (signals := signals) b)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.natAdd (Xw (signals := signals)
    (actions := actions) b) (finProdFinEquiv (i, j))))
def yI (i : Fin k) := slot (G := G) (b := b) (θ := θ) (ε := ε) (actions := actions) i (Fin.castAdd _ (0 : Fin 1))
def wI (i : Fin k) (j : Fin (Ww (states := states) (signals := signals) b)) :=
  slot (G := G) (θ := θ) (ε := ε) (actions := actions) i (Fin.natAdd 1 j)
def dev (i : Fin k) (j : Fin (devW (states := states) (signals := signals) (actions := actions) b i)) :
    Fin (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩)
def uI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) :=
  dev (G := G) (θ := θ) (ε := ε) (states := states) i (Fin.castAdd _ j)
def uyI (i : Fin k) :=
  dev (G := G) (b := b) (θ := θ) (ε := ε) (states := states) (actions := actions) i
    (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def uwI (i : Fin k) (j : Fin (Ww (states := states) (signals := signals) b)) :=
  dev (G := G) (θ := θ) (ε := ε) (actions := actions) i (Fin.natAdd _ (Fin.natAdd 1 j))

variable (G b θ ε)

/-- The matrix of the Nash sentence. -/
def matrix (hb : ∀ i, 0 < b i) :
    QFMatrix (Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions) b) :=
  .conj ((G.constantMatrix (decisionNumbers θ ε)).relabel cI) <|
    allOf (List.ofFn fun i : Fin k =>
      allOf [
        (strat signals (b i) actions).relabel (xI i),
        G.payoffConstraints (decisionNumbers θ ε) b hb i xI (yI i) (wI i) cI,
        .imp (.conj ((strat signals (b i) actions).relabel (uI i))
            (G.payoffConstraints (decisionNumbers θ ε) b hb i (Function.update xI i (uI i))
              (uyI i) (uwI i) cI))
          (le (var (uyI i)) (sum [var (yI i), var (cI (G.extraIndex (decisionNumbers θ ε) 1))]))])

theorem nashSentence_eq (hb : ∀ i, 0 < b i) :
    G.nashSentence b θ ε = existsForall (matrix G b θ ε hb) := by
  rw [GameInput.nashSentence, dif_pos hb]; rfl

variable {G b θ ε}

section Eval

variable (exv : Fin (Ew G b θ ε) → ℝ)
  (unv : Fin (Uw (states := states) (signals := signals) (actions := actions) b) → ℝ)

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
    (matrix G b θ ε hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      ∀ i, (strat signals (b i) actions).realize (V ∘ xI i) ∧
        (G.payoffConstraints (decisionNumbers θ ε) b hb i xI (yI i) (wI i) cI).realize V ∧
        ((strat signals (b i) actions).realize (V ∘ uI i) ∧
          (G.payoffConstraints (decisionNumbers θ ε) b hb i (Function.update xI i (uI i))
            (uyI i) (uwI i) cI).realize V →
          V (uyI i) ≤ V (yI i) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))) := by
  simp only [matrix, realize_conj, QFMatrix.realize_relabel, realize_allOf', List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_imp, realize_le, realize_var', elim_realize_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **Nash sentence, soundness.** -/
theorem nash_sound {game : Game k (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (h : Sentence.realize (G.nashSentence b θ ε)) :
    ∃ σ : FMProfile k (Fin actions) (Fin signals), game.IsEpsNashBounded b (ε.value : ℝ) σ := by
  classical
  rw [nashSentence_eq G b θ ε hb, realize_existsForall] at h
  obtain ⟨exv, H⟩ := h
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, hcand⟩ := (realize_matrix hb _).mp (H 0)
  let cc : Fin (Cw G θ ε) → ℝ := fun j => exv (Fin.castAdd _ j)
  have hcc : (Fin.append exv 0 ∘ cI : Fin (Cw G θ ε) → ℝ) = cc := by funext j; simp [cc]
  rw [hcc] at hconst
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hconst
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
  refine ⟨σ, (lemma_6_1_profile k signals actions b).2.1 xv hx, ?_⟩
  intro σ' hσ' j hσ'eq
  -- the candidate payoff of player `j`
  have hyj : Fin.append exv 0 (yI j) = game.payoff σ j := by
    refine payoffConstraints_sound (decisionNumbers θ ε) hb hx j xI (yI j) (wI j) cI hRep _
      (fun i l => by simp [xv]) (fun t => by simp only [V_cI]; exact hp t) (fun r => by simp only [V_cI]; exact hr r) (hcand j).2.1
  -- the deviation, padded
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
  have hsim (l : Fin k) : Nonempty (Simulation (σ' l) (σd l)) := by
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
  have hpay : game.payoff σd j = game.payoff σ' j :=
    payoff_eq_of_simulation game (fun l => (hsim l).some) j
  -- a payoff witness for the deviation
  obtain ⟨wv, hwv⟩ := payoffConstraints_complete (decisionNumbers θ ε) hb hxd j
    (Function.update xI j (uI j)) (uyI j) (uwI j) cI hRep
  let vals : (i : Fin k) → Fin (devW (states := states) (signals := signals)
      (actions := actions) b i) → ℝ :=
    Function.update (fun _ _ => 0) j
      (Fin.append enc (Fin.append (fun _ : Fin 1 => game.payoff σd j) wv))
  let unv : Fin (Uw (states := states) (signals := signals) (actions := actions) b) → ℝ :=
    fun q => vals (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
  have hunv (i : Fin k) (r) : unv (finSigmaFinEquiv ⟨i, r⟩) = vals i r := by
    change (fun q : (Σ i : Fin k, Fin (devW (states := states) (signals := signals)
      (actions := actions) b i)) => vals q.1 q.2) (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨-, hcand'⟩ := (realize_matrix hb _).mp (H unv)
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
        simp [blk, hl, xv]) (fun t => by simp only [V_cI]; exact hp t) (fun r => by simp only [V_cI]; exact hr r)
      (by simp [uyI, hunv, vals]; rfl)⟩
  have h1 : Fin.append exv unv (uyI j) = game.payoff σd j := by simp [uyI, hunv, vals]
  have h2 : Fin.append exv unv (yI j) = Fin.append exv 0 (yI j) := by simp [yI]
  have h3 : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
    simp only [V_cI]
    exact hext 1
  rw [h1, h2, hyj, h3, hpay] at hdev
  exact hdev

theorem block_encodeBoundedProfile {s a : ℕ} {σ : FMProfile k (Fin a) (Fin s)}
    (hσ : σ ∈ boundedProfiles b) (i : Fin k) :
    (fun j => encodeBoundedProfile σ hσ (profileIndex b ⟨i, j⟩)) =
      encodePadded (σ i) (initialLabelOfBound (σ i) (hσ i)) := by
  funext j
  simp only [encodeBoundedProfile, encodeProfile]
  rw [Equiv.symm_apply_apply]

/-- **Nash sentence, completeness.** -/
theorem nash_complete {game : Game k (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    {σ : FMProfile k (Fin actions) (Fin signals)} (hNE : game.IsEpsNashBounded b (ε.value : ℝ) σ) :
    Sentence.realize (G.nashSentence b θ ε) := by
  classical
  obtain ⟨hσ, hdevs⟩ := hNE
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hcc
  let xv := encodeBoundedProfile σ hσ
  obtain ⟨hx, -⟩ := (lemma_6_1_profile k signals actions b).2.2 σ hσ
  have hstrat (i : Fin k) : (strat signals (b i) actions).realize
      (fun j => xv (profileIndex b ⟨i, j⟩)) :=
    (block_encodeBoundedProfile hσ i) ▸ realize_encodePadded _ _
  let σd := decodeProfileAssignment xv hx
  have hsimd (i : Fin k) : Simulation (σ i) (σd i) :=
    (simulationPadded (σ i) _ (realize_encodePadded _ _)).congrRight
      (decodeProfileAssignment_apply xv hx i (block_encodeBoundedProfile hσ i) _).symm
  have hpayd (i : Fin k) : game.payoff σd i = game.payoff σ i :=
    payoff_eq_of_simulation game hsimd i
  have hcomp := fun i => payoffConstraints_complete (decisionNumbers θ ε) hb hx i xI (yI i)
    (wI i) cI hRep
  choose wv hwv using hcomp
  let exv : Fin (Ew G b θ ε) → ℝ := Fin.append cc (Fin.append xv (fun q =>
    (Fin.append (fun _ : Fin 1 => game.payoff σd (finProdFinEquiv.symm q).1)
      (wv (finProdFinEquiv.symm q).1)) (finProdFinEquiv.symm q).2))
  have hslot (i : Fin k) (r) : exv (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (i, r)))) =
      Fin.append (fun _ : Fin 1 => game.payoff σd i) (wv i) r := by
    simp only [exv, Fin.append_right, Equiv.symm_apply_apply]
  rw [nashSentence_eq G b θ ε hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix hb _).mpr ⟨?_, fun a => ⟨?_, ?_, ?_⟩⟩⟩
  · convert hcc using 1; funext j; simp [exv]
  · convert hstrat a using 1; funext j; simp [exv, xv]
  · refine hwv a _ (fun r => by simp only [wI, V_slot, hslot, Fin.append_right])
      (fun i l => by simp [exv, xv])
      (fun t => by simp [exv]; exact hp t) (fun r => by simp [exv]; exact hr r)
      (by simp only [yI, V_slot, hslot, Fin.append_left]; rfl)
  · rintro ⟨hu, hpay'⟩
    let V := Fin.append exv unv
    let blk : (l : Fin k) → Fin (stratWidth signals (b l) actions) → ℝ :=
      Function.update (fun l r => xv (profileIndex b ⟨l, r⟩)) a (V ∘ uI a)
    have hblk (l : Fin k) : (strat signals (b l) actions).realize (blk l) := by
      by_cases hl : l = a
      · subst hl; simpa [blk] using hu
      · simpa [blk, hl] using hstrat l
    have hxd : (stratProfile signals actions b).realize (ofBlocks blk) := realize_ofBlocks blk hblk
    have hy := payoffConstraints_sound (decisionNumbers θ ε) hb hxd a
      (Function.update xI a (uI a)) (uyI a) (uwI a) cI hRep V
      (fun l r => by
        by_cases hl : l = a
        · subst hl
          rw [Function.update_self, ofBlocks_apply]
          simp [blk, V]
        · rw [Function.update_of_ne hl, ofBlocks_apply]
          simp [blk, hl, V, exv, xv])
      (fun t => by simp [V, exv]; exact hp t) (fun r => by simp [V, exv]; exact hr r) hpay'
    let τ := decodeStrategy (V ∘ uI a) hu
    let σ' := Function.update σ a τ
    have hσ' : σ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = a
      · subst hl
        change Fintype.card (Function.update σ l τ l).Mem ≤ b l
        rw [Function.update_self]
        change Fintype.card (Fin (b l)) ≤ b l
        simp
      · simpa [σ', Function.update_of_ne hl] using hσ l
    have hNEa := hdevs σ' hσ' a (fun l hl => Function.update_of_ne hl _ _)
    have hsim (l : Fin k) : Nonempty (Simulation (σ' l)
        (decodeProfileAssignment (ofBlocks blk) hxd l)) := by
      by_cases hl : l = a
      · subst hl
        refine ⟨Simulation.ofEq ?_⟩
        show Function.update σ l τ l = _
        rw [Function.update_self]
        exact (decodeProfileAssignment_apply _ hxd l
          (funext fun r => by simp [ofBlocks_apply, blk]; rfl) hu).symm
      · refine ⟨Simulation.congrLeft (Function.update_of_ne hl _ _)
          ((hsimd l).congrRight ?_)⟩
        exact (decodeProfileAssignment_apply xv hx l rfl (hstrat l)).trans
          (decodeProfileAssignment_apply _ hxd l
            (funext fun r => by simp [ofBlocks_apply, blk, hl]) (hstrat l)).symm
    have hpay : game.payoff (decodeProfileAssignment (ofBlocks blk) hxd) a = game.payoff σ' a :=
      payoff_eq_of_simulation game (fun l => (hsim l).some) a
    have h2 : V (yI a) = game.payoff σ a := by
      rw [← hpayd a]; simp only [V, yI, V_slot, hslot, Fin.append_left]
    have h3 : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (uyI a) ≤ V (yI a) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))
    rw [hy, hpay, h2, h3]
    exact hNEa

end NashLayout

theorem not_bounded_of_zero {k a s : ℕ} {b : Fin k → ℕ} (hb : ¬ ∀ i, 0 < b i)
    (σ : FMProfile k (Fin a) (Fin s)) : σ ∉ boundedProfiles b := by
  intro hσ
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  have h1 := hσ i
  have h2 : 0 < Fintype.card (σ i).Mem := Fintype.card_pos_iff.mpr ⟨(σ i).m₀⟩
  change Fintype.card (σ i).Mem ≤ b i at h1
  omega

theorem realize_existsForall_falsity :
    ¬ Sentence.realize (existsForall (e := 0) (u := 0) .falsity) := by
  rw [realize_existsForall]
  rintro ⟨_, h⟩
  exact h Fin.elim0

/-- **Lemma 6.4**, correctness of the `ε`-Nash sentence. -/
theorem lemma_6_4_nash : Statements.lemma_6_4_nash_stmt := by
  intro k states actions signals rewards entries G game b θ ε hv hRep _
  by_cases hb : ∀ i, 0 < b i
  · exact ⟨NashLayout.nash_sound hv hRep hb, fun ⟨_, h⟩ => NashLayout.nash_complete hv hRep hb h⟩
  · rw [GameInput.nashSentence, dif_neg hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨σ, h⟩ => absurd h.1 (not_bounded_of_zero hb σ)⟩

end FMS.Sec6

end
