module

public import FMS.Sec6.ElimSchedule
public import FMS.Sec6.ElimInit
public import FMS.Sec6.Constants

/-!
# Lemma 6.3: the elimination system determines the payoff

Assembly of the snapshot semantics (`FMS/Sec6/Elim*.lean`): a witness of `Φᵢ` gives a
sequence of snapshots that satisfies the first-snapshot, schedule and final specifications,
so `y` is the value of the induced chain (`payoffConstraints_sound`); conversely the snapshots
computed by the elimination procedure give a witness (`payoffConstraints_complete`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR FMS.FOR.ExFOR

/-! ### Writing and reading snapshots -/

theorem SnapVal.ext' {N : ℕ} {A B : SnapVal N} (he : A.e = B.e) (hpe : A.pe = B.pe)
    (hp : A.p = B.p) (hr : A.r = B.r) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp_all

/-- The coordinates of one snapshot, in the layout of `snapshotAt`. -/
def snapVec {N : ℕ} (A : SnapVal N) : Fin (snapshotWidth N) → ℝ :=
  Fin.append A.e fun q =>
    let p := finProdFinEquiv.symm q
    let xy := finProdFinEquiv.symm p.1
    ![A.pe, A.p, A.r, A.d] p.2 xy.1 xy.2

/-- The witness coordinates of a sequence of snapshots and final values. -/
def wOf {N : ℕ} (seq : ℕ → SnapVal N) (val : Fin N → ℝ) : Fin (witnessWidth N) → ℝ :=
  Fin.append (fun q => let p := finProdFinEquiv.symm q; snapVec (seq p.1.val) p.2) val

theorem readSnap_wOf {N n : ℕ} (seq : ℕ → SnapVal N) (val : Fin N → ℝ)
    (wI : Fin (witnessWidth N) → Fin n) (V : Fin n → ℝ) (hV : ∀ k, V (wI k) = wOf seq val k)
    (j : Fin (2 * N)) : readSnap (snapshotAt wI j) V = seq j.val := by
  apply SnapVal.ext' <;> funext <;> simp only [readSnap, snapshotAt] <;>
    refine (hV _).trans ?_ <;> simp only [wOf] <;> erw [Fin.append_left] <;>
    simp only [Equiv.symm_apply_apply, snapVec]
  · erw [Fin.append_left]
  all_goals erw [Fin.append_right]; simp

theorem val_wOf {N n : ℕ} (seq : ℕ → SnapVal N) (val : Fin N → ℝ)
    (wI : Fin (witnessWidth N) → Fin n) (V : Fin n → ℝ) (hV : ∀ k, V (wI k) = wOf seq val k)
    (x : Fin N) : V (wI (Fin.natAdd _ x)) = val x := by
  refine (hV _).trans ?_; simp only [wOf]; erw [Fin.append_right]

/-- The snapshots of a valuation, as a sequence (junk past the last snapshot). -/
def readSeq {N n : ℕ} (wI : Fin (witnessWidth N) → Fin n) (V : Fin n → ℝ) (j : ℕ) : SnapVal N :=
  if h : j < 2 * N then readSnap (snapshotAt wI ⟨j, h⟩) V
  else ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

theorem readSeq_of_lt {N n : ℕ} (wI : Fin (witnessWidth N) → Fin n) (V : Fin n → ℝ) {j : ℕ}
    (h : j < 2 * N) : readSeq wI V j = readSnap (snapshotAt wI ⟨j, h⟩) V := dif_pos h

theorem rev_eq_schedIdx {N t : ℕ} (ht : t < N) : (⟨t, ht⟩ : Fin N).rev = schedIdx N t ht :=
  Fin.ext (by simp [schedIdx, Fin.rev]; omega)

theorem realize_scheduleConstraints {N n : ℕ} (wI : Fin (witnessWidth N) → Fin n)
    (V : Fin n → ℝ) : (scheduleConstraints wI).realize V ↔ SchedSpec N (readSeq wI V) := by
  simp only [scheduleConstraints, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_conj, realize_loopConstraints]
  constructor
  · intro h t ht
    obtain ⟨hl, hs⟩ := h ⟨t, ht⟩
    rw [rev_eq_schedIdx ht] at hl hs
    refine ⟨by rwa [readSeq_of_lt wI V (by omega), readSeq_of_lt wI V (by omega)], fun ht1 => ?_⟩
    rw [dif_pos ht1, realize_stateConstraints] at hs
    rwa [readSeq_of_lt wI V (by omega), readSeq_of_lt wI V (by omega)]
  · intro h t
    obtain ⟨hl, hs⟩ := h t.val t.isLt
    have ht : (⟨t.val, t.isLt⟩ : Fin N) = t := rfl
    rw [← ht, rev_eq_schedIdx t.isLt]
    refine ⟨by rwa [readSeq_of_lt wI V (by omega), readSeq_of_lt wI V (by omega)] at hl, ?_⟩
    split_ifs with ht1
    · rw [realize_stateConstraints]
      have := hs ht1
      rwa [readSeq_of_lt wI V (by omega), readSeq_of_lt wI V (by omega)] at this
    · trivial

theorem SchedSpec.congr {N : ℕ} {s s' : ℕ → SnapVal N} (h : ∀ j, j < 2 * N → s j = s' j) :
    SchedSpec N s ↔ SchedSpec N s' := by
  constructor <;> intro hs t ht <;> obtain ⟨hl, hst⟩ := hs t ht
  · refine ⟨by rwa [h _ (by omega), h _ (by omega)] at hl, fun h1 => ?_⟩
    have := hst h1; rwa [h _ (by omega), h _ (by omega)] at this
  · refine ⟨by rwa [← h _ (by omega), ← h _ (by omega)] at hl, fun h1 => ?_⟩
    have := hst h1; rwa [← h _ (by omega), ← h _ (by omega)] at this

/-! ### The payoff constraints of one player -/

section Core

variable {k states actions signals rewards entries extra n : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  (numbers : Fin extra → InputNumber) {b : Fin k → ℕ} (hb : ∀ i, 0 < b i)
  {xv : Fin (profileWidth signals actions b) → ℝ}
  (hx : (stratProfile signals actions b).realize xv) (player : Fin k)
  (xI : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (yI : Fin n)
  (wI : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) →
    Fin n)
  (cI : Fin (G.constantWidth numbers) → Fin n)

theorem realize_payoffConstraints (V : Fin n → ℝ) :
    (G.payoffConstraints numbers b hb player xI yI wI cI).realize V ↔
      GameInput.InitSpec b (readSnap (snapshotAt wI ⟨0, by
          have := G.stateCount_pos b hb; omega⟩) V)
        (initP numbers hb xI cI V (G := G)) (initR numbers hb xI cI V player (G := G)) ∧
      SchedSpec _ (readSeq wI V) ∧
      FinalSpec (readSnap (snapshotAt wI ⟨2 * GameInput.stateCount (states := states)
          (signals := signals) b - 1, by have := G.stateCount_pos b hb; omega⟩) V)
        ⟨0, G.stateCount_pos b hb⟩ (fun x => V (wI (Fin.natAdd _ x))) (V yI) := by
  simp only [GameInput.payoffConstraints, realize_allOf', List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  rw [GameInput.realize_initialConstraints, realize_scheduleConstraints,
    realize_finalConstraints]
  rfl

theorem stateIndex_symm_zero (G : GameInput k states actions signals rewards entries) :
    (G.stateIndex b hb (G.stateCount_pos b hb)).symm ⟨0, G.stateCount_pos b hb⟩ =
      (G.initial, fun i => ⟨0, hb i⟩, G.initialSignal) := by
  unfold GameInput.stateIndex
  simp only
  rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]

theorem initIndex_zero (hRep : G.Represents game) :
    initIndex hb hx (G := G) (game := game) ⟨0, G.stateCount_pos b hb⟩ =
      game.initState (decodeProfileAssignment xv hx) := by
  refine (stateIndex_symm_zero hb G).trans ?_
  show _ = ((game.s₀, fun j => (decodeProfileAssignment xv hx j).m₀, game.sig₀) :
    Fin states × ((j : Fin k) → Fin (b j)) × (Fin k → Fin signals))
  rw [hRep.1, hRep.2.1]
  rfl

/-- **Lemma 6.3, soundness**: every witness of `Φᵢ` gives `y = 𝔼^σ[𝒪ᵢ]`. -/
theorem payoffConstraints_sound (hRep : G.Represents game) (V : Fin n → ℝ)
    (hxV : ∀ i j, V (xI i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value)
    (h : (G.payoffConstraints numbers b hb player xI yI wI cI).realize V) :
    V yI = game.payoff (decodeProfileAssignment xv hx) player := by
  have hN := G.stateCount_pos b hb
  obtain ⟨hi, hsch, hf⟩ := (realize_payoffConstraints numbers hb player xI yI wI cI V).mp h
  have hinv := init_inv numbers hb xI cI V hx hRep hxV hcV hrV player hi
  rw [← readSeq_of_lt wI V (by omega)] at hinv
  obtain ⟨M, hM, hv, hd⟩ := schedule_sound hsch hinv
  rw [readSeq_of_lt wI V (by omega)] at hM hd
  rw [final_sound hM hd hf, hv, initIndex_zero hb hx hRep]
  rfl

/-- The first snapshot computed from the induced chain. -/
noncomputable def initSnap :
    SnapVal (GameInput.stateCount (states := states) (signals := signals) b) :=
  let I := initIndex hb hx (G := G) (game := game)
  let σ := decodeProfileAssignment xv hx
  { e := fun _ => 1
    pe := fun u v => if 0 < game.inducedProb σ (I u) (I v) then 1 else 0
    p := fun u v => game.inducedProb σ (I u) (I v)
    r := fun u v => game.inducedRewardMass σ player (I u) (I v) / game.inducedProb σ (I u) (I v)
    d := fun _ _ => 1 }

theorem inv_initSnap :
    Inv (initIndex hb hx (G := G) (game := game)) (initSnap hb hx player (G := G) (game := game))
      (game.inducedChain (decodeProfileAssignment xv hx) player)
      (GameInput.stateCount (states := states) (signals := signals) b)
      (G.stateCount_pos b hb) where
  e01 _ := Or.inr rfl
  pe_deleted u v huv := by rcases huv with h' | h' <;> simp [initSnap] at h'
  pe_iff u v _ _ := by
    rcases (game.inducedProb_nonneg _ (initIndex hb hx u) (initIndex hb hx v)).lt_or_eq with h' | h'
    · exact Or.inl ⟨by simp [initSnap, h'], h'⟩
    · exact Or.inr ⟨by simp [initSnap, ← h'], h'.symm⟩
  row u v _ := by simp [initSnap]; rfl
  label u v _ _ hp := by
    refine ⟨rfl, ?_⟩
    change (if 0 < game.inducedProb _ _ _ then (1 : ℝ) else 0) = 1
    exact if_pos hp
  start := rfl
  below _ _ := rfl
  absorbing u _ hu _ := absurd u.isLt (not_lt.mpr hu)

theorem initSnap_spec (hRep : G.Represents game) (V : Fin n → ℝ)
    (hxV : ∀ i j, V (xI i j) = xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) :
    GameInput.InitSpec b (initSnap hb hx player (G := G) (game := game))
      (initP numbers hb xI cI V (G := G)) (initR numbers hb xI cI V player (G := G)) := by
  set I := initIndex hb hx (G := G) (game := game)
  have hP (u v) : initP numbers hb xI cI V u v (G := G) =
      game.inducedProb (decodeProfileAssignment xv hx) (I u) (I v) := by
    have := initProb_eq numbers hb hx xI cI V hRep hxV hcV (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this
  have hR (u v) : initR numbers hb xI cI V player u v (G := G) =
      game.inducedRewardMass (decodeProfileAssignment xv hx) player (I u) (I v) := by
    have := initReward_eq numbers hb hx xI cI V hRep hxV hcV hrV player (I u) (I v)
    rw [stateIndex_initIndex, stateIndex_initIndex] at this
    exact this
  intro u
  refine ⟨rfl, fun v => ⟨(hP u v).symm, ?_, rfl, ?_, ?_⟩⟩
  · rcases (game.inducedProb_nonneg _ (I u) (I v)).lt_or_eq with h' | h'
    · exact Or.inl ⟨h', by simp [initSnap, I, h']⟩
    · exact Or.inr ⟨h'.symm, by simp [initSnap, I, ← h']⟩
  · rw [hR]
    change game.inducedRewardMass _ player (I u) (I v) / game.inducedProb _ (I u) (I v) *
      game.inducedProb _ (I u) (I v) = _
    by_cases h' : game.inducedProb (decodeProfileAssignment xv hx) (I u) (I v) = 0
    · rw [h', mul_zero]
      exact (game.inducedRewardMass_eq_zero _ player _ _ h').symm
    · exact div_mul_cancel₀ _ h'
  · intro h'
    change game.inducedProb _ (I u) (I v) = 0 at h'
    change game.inducedRewardMass _ player (I u) (I v) / game.inducedProb _ (I u) (I v) = 0
    rw [h', div_zero]

/-- **Lemma 6.3, completeness**: the snapshots of the elimination procedure are a witness. -/
theorem payoffConstraints_complete (hRep : G.Represents game) :
    ∃ wv : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) → ℝ,
      ∀ V : Fin n → ℝ, (∀ j, V (wI j) = wv j) →
        (∀ i j, V (xI i j) = xv (profileIndex b ⟨i, j⟩)) →
        (∀ t, V (cI (G.probIndex numbers t)) = G.probability t) →
        (∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) →
        V yI = game.payoff (decodeProfileAssignment xv hx) player →
        (G.payoffConstraints numbers b hb player xI yI wI cI).realize V := by
  have hN := G.stateCount_pos b hb
  have hinv := inv_initSnap hb hx player (G := G) (game := game)
  set seq := schedSeq (GameInput.stateCount (states := states) (signals := signals) b) (initSnap hb hx player (G := G) (game := game))
  have hsch := schedule_complete hinv
  obtain ⟨M, hM, hv, hd⟩ := schedule_sound hsch (by simpa [seq, schedSeq] using hinv)
  have hfin := final_complete hM hd
  set valF : Fin (GameInput.stateCount (states := states) (signals := signals) b) → ℝ := fun x =>
    if x = ⟨0, hN⟩ then M.expectedMPR (initIndex hb hx (G := G) (game := game) ⟨0, hN⟩)
    else (seq (2 * (GameInput.stateCount (states := states) (signals := signals) b) - 1)).r x x / (seq (2 * (GameInput.stateCount (states := states) (signals := signals) b) - 1)).d x x
  refine ⟨wOf seq valF, fun V hV hxV hcV hrV hy => ?_⟩
  have hread (j : ℕ) (hj : j < 2 * (GameInput.stateCount (states := states) (signals := signals) b)) : readSeq wI V j = seq j := by
    rw [readSeq_of_lt wI V hj]; exact readSnap_wOf seq valF wI V hV ⟨j, hj⟩
  refine (realize_payoffConstraints numbers hb player xI yI wI cI V).mpr ⟨?_, ?_, ?_⟩
  · rw [readSnap_wOf seq valF wI V hV]
    exact initSnap_spec numbers hb hx player xI cI hRep V hxV hcV hrV
  · exact (SchedSpec.congr hread).mpr hsch
  · rw [readSnap_wOf seq valF wI V hV]
    have hval : (fun x => V (wI (Fin.natAdd _ x))) = valF :=
      funext fun x => val_wOf seq valF wI V hV x
    rw [hval, hy, Game.payoff, ← initIndex_zero hb hx hRep, ← hv]
    exact hfin

end Core

/-! ### Lemma 6.3 -/

/-- Lemma 6.3 for the standalone layout `Φᵢ(x⃗, y, w⃗; c⃗)`. -/
theorem payoffMatrix_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (numbers : Fin extra → InputNumber) (hv : G.Valid) (hRep : G.Represents game)
    (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ)
    (c : Fin (G.constantWidth numbers) → ℝ) (hc : (G.constantMatrix numbers).realize c) :
    (∃ w, (G.payoffMatrix numbers b hb i).realize (G.payoffAssignment numbers b x y w c)) ↔
      y = game.payoff (decodeProfileAssignment x hx) i := by
  obtain ⟨hp, -, hr, -⟩ := ((exFO_constants k states actions signals rewards entries extra G
    numbers hv).2.1 c hc)
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin (G.payoffWidth numbers b) :=
    Fin.castAdd _ (profileIndex b ⟨j, l⟩)
  let yI : Fin (G.payoffWidth numbers b) := Fin.natAdd (profileWidth signals actions b) (Fin.castAdd _ (0 : Fin 1))
  let wI (j : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b))) : Fin (G.payoffWidth numbers b) :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.castAdd _ j))
  let cI (j : Fin (G.constantWidth numbers)) : Fin (G.payoffWidth numbers b) :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.natAdd _ j))
  have hV (w : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) → ℝ) :
      let V := G.payoffAssignment numbers b x y w c
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧ (∀ j, V (wI j) = w j) ∧
        (∀ j, V (cI j) = c j) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [GameInput.payoffAssignment, xI, yI, wI, cI, Fin.append_left, Fin.append_right]
  change (∃ w, (G.payoffConstraints numbers b hb i xI yI wI cI).realize
    (G.payoffAssignment numbers b x y w c)) ↔ _
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hx', hy, -, hc'⟩ := hV w
    rw [← hy]
    exact payoffConstraints_sound numbers hb hx i xI yI wI cI hRep _ hx'
      (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr]) hw
  · intro hy
    obtain ⟨wv, hwv⟩ := payoffConstraints_complete numbers hb hx i xI yI wI cI hRep
    obtain ⟨hx', hy', hw', hc'⟩ := hV wv
    exact ⟨wv, hwv _ hw' hx' (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr])
      (hy'.trans hy)⟩

/-- Lemma 6.3 for `Valᵢ(x⃗, y) = ∃ c⃗ w⃗, 𝒞_G(c⃗) ∧ Φᵢ(x⃗, y, w⃗; c⃗)`. -/
theorem valueFormula_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (numbers : Fin extra → InputNumber) (hv : G.Valid) (hRep : G.Represents game)
    (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ) :
    (G.valueFormula numbers b hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
      y = game.payoff (decodeProfileAssignment x hx) i := by
  have hC := exFO_constants k states actions signals rewards entries extra G numbers hv
  let XC := profileWidth signals actions b
  let WC := witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
  let CC := G.constantWidth numbers
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin ((XC + 1) + (CC + WC)) :=
    Fin.castAdd _ (Fin.castAdd 1 (profileIndex b ⟨j, l⟩))
  let yI : Fin ((XC + 1) + (CC + WC)) := Fin.castAdd _ (Fin.natAdd XC (0 : Fin 1))
  let cI (j : Fin CC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.castAdd WC j)
  let wI (j : Fin WC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.natAdd CC j)
  have hV (cw : Fin (CC + WC) → ℝ) :
      let V := Fin.append (Fin.append x (fun _ : Fin 1 => y)) cw
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧
        (∀ j, V (wI j) = cw (Fin.natAdd CC j)) ∧ (∀ j, V (cI j) = cw (Fin.castAdd WC j)) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [xI, yI, wI, cI, Fin.append_left, Fin.append_right] <;> erw [Fin.append_right]
  change (∃ cw : Fin (CC + WC) → ℝ,
    ((G.constantMatrix numbers).relabel cI).realize (Fin.append (Fin.append x (fun _ => y)) cw) ∧
    (G.payoffConstraints numbers b hb i xI yI wI cI).realize
      (Fin.append (Fin.append x (fun _ => y)) cw)) ↔ _
  constructor
  · rintro ⟨cw, hcm, hw⟩
    obtain ⟨hx', hy, -, hc'⟩ := hV cw
    rw [QFMatrix.realize_relabel] at hcm
    have hcm' : (G.constantMatrix numbers).realize (fun j => cw (Fin.castAdd WC j)) := by
      convert hcm using 1; funext j; exact (hc' j).symm
    obtain ⟨hp, -, hr, -⟩ := hC.2.1 _ hcm'
    rw [← hy]
    exact payoffConstraints_sound numbers hb hx i xI yI wI cI hRep _ hx'
      (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr]) hw
  · intro hy
    obtain ⟨cc, hcc, -⟩ := hC.1
    obtain ⟨hp, -, hr, -⟩ := hC.2.1 cc hcc
    obtain ⟨wv, hwv⟩ := payoffConstraints_complete numbers hb hx i xI yI wI cI hRep
    refine ⟨Fin.append cc wv, ?_, ?_⟩
    · rw [QFMatrix.realize_relabel]
      convert hcc using 1; funext j; simp only [Function.comp_apply, cI]
      erw [Fin.append_right, Fin.append_left]
    · obtain ⟨hx', hy', hw', hc'⟩ := hV (Fin.append cc wv)
      refine hwv _ (fun j => by rw [hw', Fin.append_right]) hx'
        (fun t => by rw [hc', Fin.append_left, hp]) (fun r => by rw [hc', Fin.append_left, hr])
        (hy'.trans hy)

/-- **Lemma 6.3**, correctness part. -/
theorem lemma_6_3 : Statements.lemma_6_3_stmt := by
  intro k states actions signals rewards entries extra G game numbers hv hRep
  refine ⟨(exFO_constants k states actions signals rewards entries extra G numbers hv).1,
    fun b hb i x hx y => ⟨fun c hc => payoffMatrix_iff numbers hv hRep b hb i x hx y c hc,
      valueFormula_iff numbers hv hRep b hb i x hx y⟩⟩

end FMS.Sec6

end
