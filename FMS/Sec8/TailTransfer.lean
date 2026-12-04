module

public import FMS.Sec8.TailFormula
public import FMS.Sec6.ThresholdSentence

/-!
# Lemma 6.4 with the tail payoff formula

The §6 Nash and threshold sentences with the tail block `G.tailBlock kind b` hold iff an
`ε`-Nash equilibrium (resp. an `ε`-achieving strategy) exists for the tail payoff
`kind.payoff game`. The proof is that of `FMS/Sec6/NashSentence.lean` and
`FMS/Sec6/ThresholdSentence.lean`, with Lemma 6.3 (`payoffConstraints_sound`,
`payoffConstraints_complete`) replaced by `TailFormula.tail_sound` and
`TailFormula.tail_complete`, and `payoff_eq_of_simulation` replaced by a simulation-invariance
hypothesis on the payoff.

Simulation invariance of the tail payoffs (`tailPayoff_eq_of_simulation`): a simulation
`τ → τ'` (an injective memory map preserving the initial mode, the action rows and the update
rows) gives the same behavioural strategy (`toHistoryStrategy_eq_of_simulation`: the memory
weights of `τ'` are the pushforward of those of `τ`), and the tail payoffs are expectations of
play objectives under the behavioural profile (`liminf_payoff_eq_play`,
`limsup_payoff_eq_play`, and `parity_payoff_eq_play` under `HasNaturalPriorities`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FMS.Sec8.TailTransfer

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec8.TailFormula

/-! ### Simulations preserve behavioural strategies -/

section Simulation

variable {A Sig : Type*} [Fintype A] {τ τ' : FMStrategy A Sig} (e : Simulation τ τ')

/-- Pushforward of memory weights along a simulation. -/
noncomputable def push (w : τ.Mem → ℝ) : τ'.Mem → ℝ :=
  fun m' => ∑ m, if e.f m = m' then w m else 0

include e in
theorem up_eq_sum (m : τ.Mem) (s : Sig) (a : A) (m'' : τ'.Mem) :
    τ'.up (e.f m) s a m'' = ∑ m2, if e.f m2 = m'' then τ.up m s a m2 else 0 := by
  classical
  by_cases hm : ∃ m2, e.f m2 = m''
  · obtain ⟨m2, rfl⟩ := hm
    rw [Finset.sum_eq_single m2, ite_eq_left rfl, e.up]
    · intro m3 _ hm3; exact ite_eq_right fun h => hm3 (e.inj h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    rw [Finset.sum_eq_zero fun m2 _ => ite_eq_right (hm m2)]
    -- the row of `f m` is carried by the image of `f`
    have hsum : ∑ m2, τ'.up (e.f m) s a (e.f m2) = 1 := by
      simp only [e.up]; exact (τ.up m s a).sum_eq_one
    have himg : ∑ y ∈ Finset.univ.image e.f, τ'.up (e.f m) s a y = 1 := by
      rw [Finset.sum_image fun x _ y _ h => e.inj h]; exact hsum
    have hall := (τ'.up (e.f m) s a).sum_eq_one
    rw [← Finset.sum_add_sum_compl (Finset.univ.image e.f), himg] at hall
    have hzero : ∑ y ∈ (Finset.univ.image e.f)ᶜ, τ'.up (e.f m) s a y = 0 := by linarith
    have hmem : m'' ∈ (Finset.univ.image e.f)ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hm
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (τ'.up _ _ _).nonneg y)).mp hzero m'' hmem

theorem memoryWeightsFrom_push (h : PersonalPast A Sig) (w : τ.Mem → ℝ) :
    τ'.memoryWeightsFrom h (push e w) = push e (τ.memoryWeightsFrom h w) := by
  induction h generalizing w with
  | nil => rfl
  | cons sa h ih =>
    obtain ⟨s, a⟩ := sa
    change τ'.memoryWeightsFrom h (fun m'' => ∑ m', push e w m' * τ'.act m' s a * τ'.up m' s a m'') =
      push e (τ.memoryWeightsFrom h (fun m'' => ∑ m, w m * τ.act m s a * τ.up m s a m''))
    rw [← ih]
    congr 1
    funext m''
    change _ = ∑ m2, if e.f m2 = m'' then (∑ m, w m * τ.act m s a * τ.up m s a m2) else 0
    calc ∑ m', push e w m' * τ'.act m' s a * τ'.up m' s a m''
        = ∑ m, w m * τ.act m s a * τ'.up (e.f m) s a m'' := by
          simp only [push, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single (e.f m)]
          · rw [ite_eq_left rfl, e.act]
          · intro m' _ hm'; rw [ite_eq_right (Ne.symm hm'), zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ m, ∑ m2, if e.f m2 = m'' then w m * τ.act m s a * τ.up m s a m2 else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [up_eq_sum e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m2 _ => ?_
          split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m2 _ => ?_
          split_ifs <;> simp

include e in
theorem toHistoryStrategy_eq_of_simulation : τ'.toHistoryStrategy = τ.toHistoryStrategy := by
  classical
  funext h s
  have hdirac : push e (Distr.dirac τ.m₀) = Distr.dirac τ'.m₀ := by
    funext m'
    simp only [push]
    rw [Finset.sum_eq_single τ.m₀]
    · simp only [Distr.dirac, ite_true]
      rw [e.init]
      by_cases hm : m' = τ'.m₀
      · simp [hm]
      · simp [hm, Ne.symm hm]
    · intro m _ hm
      split_ifs
      · change (if m = τ.m₀ then (1 : ℝ) else 0) = 0
        simp [hm]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw : τ'.memoryWeights h = push e (τ.memoryWeights h) := by
    unfold FMStrategy.memoryWeights
    rw [← hdirac, memoryWeightsFrom_push]
  have hmass : ∑ m', τ'.memoryWeights h m' = ∑ m, τ.memoryWeights h m := by
    rw [hw]; simp only [push]; rw [Finset.sum_comm]; simp
  have hact (a : A) : ∑ m', τ'.memoryWeights h m' * τ'.act m' s a =
      ∑ m, τ.memoryWeights h m * τ.act m s a := by
    rw [hw]; simp only [push, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single (e.f m)]
    · simp [e.act]
    · intro m' _ hm'; simp [Ne.symm hm']
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold FMStrategy.toHistoryStrategy
  dsimp only
  by_cases hm : ∑ m, τ.memoryWeights h m = 0
  · rw [dite_eq_left (hmass.trans hm), dite_eq_left hm, ← e.init]
    ext a; exact e.act _ _ _
  · rw [dite_eq_right (by rwa [hmass]), dite_eq_right hm]
    ext a
    change (∑ m', τ'.memoryWeights h m' * τ'.act m' s a) / (∑ m', τ'.memoryWeights h m') =
      (∑ m, τ.memoryWeights h m * τ.act m s a) / (∑ m, τ.memoryWeights h m)
    rw [hact, hmass]

end Simulation

theorem toHistoryProfile_eq_of_simulation {k : ℕ} {A Sig : Type*} [Fintype A]
    {σ σ' : FMProfile k A Sig} (e : ∀ j, Simulation (σ j) (σ' j)) :
    σ'.toHistoryProfile = σ.toHistoryProfile :=
  funext fun j => toHistoryStrategy_eq_of_simulation (e j)

/-- The tail payoffs are invariant under simulations (parity under natural priorities). -/
theorem tailPayoff_eq_of_simulation {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype Sig] [DecidableEq Sig] (game : Game k S A Sig) (kind : TailKind)
    (hnat : kind = .parity → game.HasNaturalPriorities) {σ σ' : FMProfile k A Sig}
    (e : ∀ j, Simulation (σ j) (σ' j)) (i : Fin k) :
    kind.payoff game σ' i = kind.payoff game σ i := by
  have hH := toHistoryProfile_eq_of_simulation e
  cases kind
  · have hn := hnat rfl
    change game.parityPayoff σ' i = game.parityPayoff σ i
    rw [← parity_payoff_eq_play game σ' i hn, ← parity_payoff_eq_play game σ i hn, hH]
  · change game.liminfPayoff σ' i = game.liminfPayoff σ i
    rw [← liminf_payoff_eq_play game σ' i, ← liminf_payoff_eq_play game σ i, hH]
  · change game.limsupPayoff σ' i = game.limsupPayoff σ i
    rw [← limsup_payoff_eq_play game σ' i, ← limsup_payoff_eq_play game σ i, hH]

/-! ### The Nash sentence -/

namespace TailNash

variable {k states actions signals rewards entries : ℕ}
  (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev Xw := profileWidth signals actions b
abbrev Ww := tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
  rewards
abbrev Ew := Cw G θ ε + (Xw (signals := signals) (actions := actions) b +
  k * (1 + Ww (states := states) (signals := signals) (rewards := rewards) b))
abbrev devW (i : Fin k) := stratWidth signals (b i) actions +
  (1 + Ww (states := states) (signals := signals) (rewards := rewards) b)
abbrev Uw := ∑ i, devW (states := states) (signals := signals) (actions := actions)
  (rewards := rewards) b i

variable {G b θ ε}

abbrev Tw := Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions)
  (rewards := rewards) b

def cI (j : Fin (Cw G θ ε)) : Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def xI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) :
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.castAdd _ (profileIndex b ⟨i, j⟩)))
def slot (i : Fin k) (j : Fin (1 + Ww (states := states) (signals := signals) (rewards := rewards) b)) :
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) (Fin.natAdd (Xw (signals := signals)
    (actions := actions) b) (finProdFinEquiv (i, j))))
def yI (i : Fin k) := slot (G := G) (b := b) (θ := θ) (ε := ε) (actions := actions) i
  (Fin.castAdd _ (0 : Fin 1))
def wI (i : Fin k) (j : Fin (Ww (states := states) (signals := signals) (rewards := rewards) b)) :=
  slot (G := G) (θ := θ) (ε := ε) (actions := actions) i (Fin.natAdd 1 j)
def dev (i : Fin k) (j : Fin (devW (states := states) (signals := signals) (actions := actions)
    (rewards := rewards) b i)) : Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩)
def uI (i : Fin k) (j : Fin (stratWidth signals (b i) actions)) :=
  dev (G := G) (θ := θ) (ε := ε) (states := states) (rewards := rewards) i (Fin.castAdd _ j)
def uyI (i : Fin k) :=
  dev (G := G) (b := b) (θ := θ) (ε := ε) (states := states) (actions := actions) i
    (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def uwI (i : Fin k) (j : Fin (Ww (states := states) (signals := signals) (rewards := rewards) b)) :=
  dev (G := G) (θ := θ) (ε := ε) (actions := actions) i (Fin.natAdd _ (Fin.natAdd 1 j))

variable (G b θ ε)

/-- The matrix of the Nash sentence with the tail block. -/
def matrix (kind : TailKind) (hb : ∀ i, 0 < b i) : QFMatrix (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  .conj ((G.constantMatrix (decisionNumbers θ ε)).relabel cI) <|
    allOf (List.ofFn fun i : Fin k =>
      allOf [
        (strat signals (b i) actions).relabel (xI i),
        G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i xI (yI i) (wI i) cI,
        .imp (.conj ((strat signals (b i) actions).relabel (uI i))
            (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i
              (Function.update xI i (uI i)) (uyI i) (uwI i) cI))
          (le (var (uyI i)) (sum [var (yI i), var (cI (G.extraIndex (decisionNumbers θ ε) 1))]))])

theorem nashSentence_eq (kind : TailKind) (hb : ∀ i, 0 < b i) :
    G.tailNashSentence kind b θ ε = existsForall (matrix G b θ ε kind hb) := by
  rw [GameInput.tailNashSentence, GameInput.nashSentenceWith, dite_eq_left hb]; rfl

variable {G b θ ε}

section Eval

variable (exv : Fin (Ew G b θ ε) → ℝ)
  (unv : Fin (Uw (states := states) (signals := signals) (actions := actions) (rewards := rewards) b) → ℝ)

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

theorem realize_matrix (kind : TailKind) (hb : ∀ i, 0 < b i) (V : Fin _ → ℝ) :
    (matrix G b θ ε kind hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      ∀ i, (strat signals (b i) actions).realize (V ∘ xI i) ∧
        (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i xI (yI i) (wI i) cI).realize V ∧
        ((strat signals (b i) actions).realize (V ∘ uI i) ∧
          (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i (Function.update xI i (uI i))
            (uyI i) (uwI i) cI).realize V →
          V (uyI i) ≤ V (yI i) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))) := by
  simp only [matrix, realize_conj, QFMatrix.realize_relabel, realize_allOf', List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_imp, realize_le, realize_var', elim_realize_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The tail payoff is simulation invariant. -/
def SimInv (game : Game k (Fin states) (Fin actions) (Fin signals)) (kind : TailKind) : Prop :=
  ∀ {σ σ' : FMProfile k (Fin actions) (Fin signals)}, (∀ j, Simulation (σ j) (σ' j)) →
    ∀ i, kind.payoff game σ' i = kind.payoff game σ i

/-- **Nash sentence, soundness.** -/
theorem nash_sound {game : Game k (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) (hb : ∀ i, 0 < b i)
    (h : Sentence.realize (G.tailNashSentence kind b θ ε)) :
    ∃ σ : FMProfile k (Fin actions) (Fin signals),
      IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b) (ε.value : ℝ) σ := by
  classical
  rw [nashSentence_eq G b θ ε kind hb, realize_existsForall] at h
  obtain ⟨exv, H⟩ := h
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, hcand⟩ := (realize_matrix kind hb _).mp (H 0)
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
  have hyj : Fin.append exv 0 (yI j) = kind.payoff game σ j :=
    tail_sound (decisionNumbers θ ε) ⟨hb, xv, hx, j⟩ xI (yI j) (wI j) cI hv hRep kind _
      (fun i l => by simp [xv]) (fun t => by simp only [V_cI]; exact hp t)
      (fun r => by simp only [V_cI]; exact hr r) (hcand j).2.1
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
  have hpay : kind.payoff game σd j = kind.payoff game σ' j :=
    hsim (fun l => (hsim' l).some) j
  obtain ⟨wv, hwv⟩ := tail_complete (decisionNumbers θ ε) ⟨hb, ofBlocks blk, hxd, j⟩
    (Function.update xI j (uI j)) (uyI j) (uwI j) cI hv hRep kind
  let vals : (i : Fin k) → Fin (devW (states := states) (signals := signals)
      (actions := actions) (rewards := rewards) b i) → ℝ :=
    Function.update (fun _ _ => 0) j
      (Fin.append enc (Fin.append (fun _ : Fin 1 => kind.payoff game σd j) wv))
  let unv : Fin (Uw (states := states) (signals := signals) (actions := actions)
      (rewards := rewards) b) → ℝ :=
    fun q => vals (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
  have hunv (i : Fin k) (r) : unv (finSigmaFinEquiv ⟨i, r⟩) = vals i r := by
    change (fun q : (Σ i : Fin k, Fin (devW (states := states) (signals := signals)
      (actions := actions) (rewards := rewards) b i)) => vals q.1 q.2)
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨-, hcand'⟩ := (realize_matrix kind hb _).mp (H unv)
  have hle := (hcand' j).2.2
  have hu : (Fin.append exv unv ∘ uI j) = enc := by
    funext r; simp [uI, hunv, vals]
  have hdev := hle ⟨hu ▸ henc, hwv _ (fun r => by simp [uwI, hunv, vals]) (fun l r => by
      by_cases hl : l = j
      · subst hl
        simp only [Function.update_self]
        rw [ofBlocks_apply]
        simp [blk, uI, hunv, vals]
      · rw [Function.update_of_ne hl]
        change _ = ofBlocks blk _
        rw [ofBlocks_apply]
        simp [blk, hl, xv]) (fun t => by simp only [V_cI]; exact hp t)
        (fun r => by simp only [V_cI]; exact hr r)
      (by simp [uyI, hunv, vals]; rfl)⟩
  have h1 : Fin.append exv unv (uyI j) = kind.payoff game σd j := by simp [uyI, hunv, vals]
  have h2 : Fin.append exv unv (yI j) = Fin.append exv 0 (yI j) := by simp [yI]
  have h3 : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
    simp only [V_cI]
    exact hext 1
  rw [h1, h2, hyj, h3, hpay] at hdev
  exact hdev

/-- **Nash sentence, completeness.** -/
theorem nash_complete {game : Game k (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) (hb : ∀ i, 0 < b i)
    {σ : FMProfile k (Fin actions) (Fin signals)}
    (hNE : IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
      (ε.value : ℝ) σ) :
    Sentence.realize (G.tailNashSentence kind b θ ε) := by
  classical
  obtain ⟨hσ, hdevs⟩ := hNE
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hcc
  let xv := encodeBoundedProfile σ hσ
  obtain ⟨hx, -⟩ := (lemma_6_1_profile k signals actions b).2.2 σ hσ
  have hstrat (i : Fin k) : (strat signals (b i) actions).realize
      (fun j => xv (profileIndex b ⟨i, j⟩)) :=
    (NashLayout.block_encodeBoundedProfile hσ i) ▸ realize_encodePadded _ _
  let σd := decodeProfileAssignment xv hx
  have hsimd (i : Fin k) : Simulation (σ i) (σd i) :=
    (simulationPadded (σ i) _ (realize_encodePadded _ _)).congrRight
      (decodeProfileAssignment_apply xv hx i (NashLayout.block_encodeBoundedProfile hσ i) _).symm
  have hpayd (i : Fin k) : kind.payoff game σd i = kind.payoff game σ i := hsim hsimd i
  have hcomp := fun i => tail_complete (decisionNumbers θ ε) ⟨hb, xv, hx, i⟩ xI (yI i)
    (wI i) cI hv hRep kind
  choose wv hwv using hcomp
  let exv : Fin (Ew G b θ ε) → ℝ := Fin.append cc (Fin.append xv (fun q =>
    (Fin.append (fun _ : Fin 1 => kind.payoff game σd (finProdFinEquiv.symm q).1)
      (wv (finProdFinEquiv.symm q).1)) (finProdFinEquiv.symm q).2))
  have hslot (i : Fin k) (r) : exv (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (i, r)))) =
      Fin.append (fun _ : Fin 1 => kind.payoff game σd i) (wv i) r := by
    simp only [exv, Fin.append_right, Equiv.symm_apply_apply]
  rw [nashSentence_eq G b θ ε kind hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix kind hb _).mpr ⟨?_, fun a => ⟨?_, ?_, ?_⟩⟩⟩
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
    have hy := tail_sound (decisionNumbers θ ε) ⟨hb, ofBlocks blk, hxd, a⟩
      (Function.update xI a (uI a)) (uyI a) (uwI a) cI hv hRep kind V
      (fun l r => by
        by_cases hl : l = a
        · subst hl
          rw [Function.update_self]
          change _ = ofBlocks blk _
          rw [ofBlocks_apply]
          simp [blk, V]
        · rw [Function.update_of_ne hl]
          change _ = ofBlocks blk _
          rw [ofBlocks_apply]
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
    have hsim' (l : Fin k) : Nonempty (Simulation (σ' l)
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
    have hpay : kind.payoff game (decodeProfileAssignment (ofBlocks blk) hxd) a =
        kind.payoff game σ' a := hsim (fun l => (hsim' l).some) a
    have h2 : V (yI a) = kind.payoff game σ a := by
      rw [← hpayd a]; simp only [V, yI, V_slot, hslot, Fin.append_left]
    have h3 : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (uyI a) ≤ V (yI a) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))
    rw [hy, hpay, h2, h3]
    exact hNEa

/-- **Lemma 6.4 with the tail block**, correctness of the `ε`-Nash sentence. -/
theorem tailNash_iff {game : Game k (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) :
    Sentence.realize (G.tailNashSentence kind b θ ε) ↔
      ∃ σ : FMProfile k (Fin actions) (Fin signals),
        IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
          (ε.value : ℝ) σ := by
  by_cases hb : ∀ i, 0 < b i
  · exact ⟨nash_sound kind hv hRep hsim hb, fun ⟨_, h⟩ => nash_complete kind hv hRep hsim hb h⟩
  · rw [GameInput.tailNashSentence, GameInput.nashSentenceWith, dite_eq_right hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨σ, h⟩ => absurd h.1 (not_bounded_of_zero hb σ)⟩

end TailNash

/-! ### The threshold sentence -/

namespace TailThr

open ThrLayout (blocks2 realize_blocks2 decode_blocks2_zero decode_blocks2_one pair_bounded)

variable {states actions signals rewards entries : ℕ}
  (G : GameInput 2 states actions signals rewards entries) (b : Fin 2 → ℕ) (θ ε : InputNumber)

abbrev Cw := G.constantWidth (decisionNumbers θ ε)
abbrev X₀ := stratWidth signals (b 0) actions
abbrev X₁ := stratWidth signals (b 1) actions
abbrev Ww := tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
  rewards
abbrev Ew := Cw G θ ε + X₀ (signals := signals) (actions := actions) b
abbrev Uw := X₁ (signals := signals) (actions := actions) b +
  (1 + Ww (states := states) (signals := signals) (rewards := rewards) b)

variable {G b θ ε}

abbrev Tw := Ew G b θ ε + Uw (states := states) (signals := signals) (actions := actions)
  (rewards := rewards) b

def cI (j : Fin (Cw G θ ε)) : Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def x₀ (j : Fin (X₀ (signals := signals) (actions := actions) b)) :
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.castAdd _ (Fin.natAdd (Cw G θ ε) j)
def x₁ (j : Fin (X₁ (signals := signals) (actions := actions) b)) :
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.natAdd _ (Fin.castAdd _ j)
def yI : Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def wI (j : Fin (Ww (states := states) (signals := signals) (rewards := rewards) b)) :
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 j))
def xI : (i : Fin 2) → Fin (stratWidth signals (b i) actions) →
    Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  Fin.cases x₀ (fun i => Fin.cases x₁ (fun j => Fin.elim0 j) i)

variable (G b θ ε)

def matrix (kind : TailKind) (hb : ∀ i, 0 < b i) : QFMatrix (Tw (G := G) (b := b) (θ := θ) (ε := ε)) :=
  allOf [
    (G.constantMatrix (decisionNumbers θ ε)).relabel cI,
    (strat signals (b 0) actions).relabel x₀,
    .imp (.conj ((strat signals (b 1) actions).relabel x₁)
        (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb 0 xI yI wI cI))
      (le (sum [var (cI (G.extraIndex (decisionNumbers θ ε) 0)),
          monomial (-1) [cI (G.extraIndex (decisionNumbers θ ε) 1)]]) (var yI))]

theorem thresholdSentence_eq (kind : TailKind) (hb : ∀ i, 0 < b i) :
    G.tailThresholdSentence kind b θ ε = existsForall (matrix G b θ ε kind hb) := by
  rw [GameInput.tailThresholdSentence, GameInput.thresholdSentenceWith, dite_eq_left hb]; rfl

variable {G b θ ε}

section Eval

variable (exv : Fin (Ew G b θ ε) → ℝ)
  (unv : Fin (Uw (states := states) (signals := signals) (actions := actions)
    (rewards := rewards) b) → ℝ)

@[simp] theorem V_cI (j) : Fin.append exv unv (cI j) = exv (Fin.castAdd _ j) := by simp [cI]
@[simp] theorem V_x₀ (j) : Fin.append exv unv (x₀ j) = exv (Fin.natAdd _ j) := by simp [x₀]
@[simp] theorem V_x₁ (j) : Fin.append exv unv (x₁ j) = unv (Fin.castAdd _ j) := by simp [x₁]
@[simp] theorem V_yI : Fin.append exv unv yI = unv (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1))) := by
  simp [yI]
@[simp] theorem V_wI (j) : Fin.append exv unv (wI j) = unv (Fin.natAdd _ (Fin.natAdd 1 j)) := by
  simp [wI]

end Eval

theorem realize_matrix (kind : TailKind) (hb : ∀ i, 0 < b i) (V : Fin _ → ℝ) :
    (matrix G b θ ε kind hb).realize V ↔
      (G.constantMatrix (decisionNumbers θ ε)).realize (V ∘ cI) ∧
      (strat signals (b 0) actions).realize (V ∘ x₀) ∧
      ((strat signals (b 1) actions).realize (V ∘ x₁) ∧
          (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb 0 xI yI wI cI).realize V →
        V (cI (G.extraIndex (decisionNumbers θ ε) 0)) -
          V (cI (G.extraIndex (decisionNumbers θ ε) 1)) ≤ V yI) := by
  simp only [matrix, realize_allOf', QFMatrix.realize_relabel, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_imp, realize_conj, realize_le, realize_var',
    elim_realize_sum, elim_realize_monomial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one, IsEmpty.forall_iff,
    and_true]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun h => ?_⟩ <;> have := h3 h <;> linarith

theorem V_xI (V : Fin (Tw (G := G) (b := b) (θ := θ) (ε := ε)) → ℝ) (i : Fin 2) (j) :
    V (xI i j) = ofBlocks (blocks2 (V ∘ x₀) (V ∘ x₁)) (profileIndex b ⟨i, j⟩) := by
  rw [ofBlocks_apply]
  revert j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => Fin.elim0 l) i) i <;> intro j <;> rfl

/-- The tail payoff is simulation invariant. -/
def SimInv (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (kind : TailKind) : Prop :=
  ∀ {σ σ' : FMProfile 2 (Fin actions) (Fin signals)}, (∀ j, Simulation (σ j) (σ' j)) →
    ∀ i, kind.payoff game σ' i = kind.payoff game σ i

/-- **Threshold sentence, soundness.** -/
theorem thr_sound {game : Game 2 (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) (hb : ∀ i, 0 < b i)
    (h : Sentence.realize (G.tailThresholdSentence kind b θ ε)) :
    ∃ τ : FMStrategy (Fin actions) (Fin signals),
      EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
        (ε.value : ℝ) (θ.value : ℝ) τ := by
  classical
  rw [thresholdSentence_eq G b θ ε kind hb, realize_existsForall] at h
  obtain ⟨exv, H⟩ := h
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, h0, -⟩ := (realize_matrix kind hb _).mp (H 0)
  let cc : Fin (Cw G θ ε) → ℝ := fun j => exv (Fin.castAdd _ j)
  have hcc : (Fin.append exv 0 ∘ cI : Fin (Cw G θ ε) → ℝ) = cc := by funext j; simp [cc]
  rw [hcc] at hconst
  obtain ⟨hp, -, hr, hext⟩ := hC.2.1 cc hconst
  let u₀ : Fin (X₀ (signals := signals) (actions := actions) b) → ℝ :=
    fun j => exv (Fin.natAdd _ j)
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
  have hsim' (l : Fin 2) : Nonempty (Simulation (![τ, π] l) (σd l)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
    · exact ⟨Simulation.ofEq (decode_blocks2_zero hu₀ hxd).symm⟩
    · exact ⟨(simulationPadded π label henc).congrRight (decode_blocks2_one henc hxd).symm⟩
  have hpay : kind.payoff game σd 0 = kind.payoff game ![τ, π] 0 :=
    hsim (fun l => (hsim' l).some) 0
  obtain ⟨wv, hwv⟩ := tail_complete (decisionNumbers θ ε) ⟨hb, _, hxd, 0⟩ xI yI wI cI hv hRep kind
  let unv : Fin (Uw (states := states) (signals := signals) (actions := actions)
      (rewards := rewards) b) → ℝ :=
    Fin.append enc (Fin.append (fun _ : Fin 1 => kind.payoff game σd 0) wv)
  obtain ⟨-, -, himp⟩ := (realize_matrix kind hb _).mp (H unv)
  have hV1 : (Fin.append exv unv ∘ x₁) = enc := by funext j; simp [unv]
  have hV0 : (Fin.append exv unv ∘ x₀) = u₀ := by funext j; simp [u₀]
  have hle := himp ⟨hV1 ▸ henc, hwv _ (fun j => by simp [unv]) (fun i j => by
      rw [V_xI (Fin.append exv unv), hV0, hV1]) (fun t => by simp only [V_cI]; exact hp t)
      (fun r => by simp only [V_cI]; exact hr r) (by simp [unv]; rfl)⟩
  have hy : Fin.append exv unv yI = kind.payoff game σd 0 := by simp [unv]
  have hθ : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 0)) = (θ.value : ℝ) := by
    simp only [V_cI]; exact hext 0
  have hε : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
    simp only [V_cI]; exact hext 1
  rw [hy, hθ, hε, hpay] at hle
  exact hle

/-- **Threshold sentence, completeness.** -/
theorem thr_complete {game : Game 2 (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) (hb : ∀ i, 0 < b i)
    {τ : FMStrategy (Fin actions) (Fin signals)}
    (hach : EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
      (ε.value : ℝ) (θ.value : ℝ) τ) :
    Sentence.realize (G.tailThresholdSentence kind b θ ε) := by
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
  rw [thresholdSentence_eq G b θ ε kind hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix kind hb _).mpr ⟨?_, ?_, ?_⟩⟩
  · convert hcc using 1; funext j; simp [exv]
  · convert henc using 1; funext j; simp [exv]
  · rintro ⟨hu, hpay'⟩
    let V := Fin.append exv unv
    have hV0 : (V ∘ x₀) = enc := by funext j; simp [V, exv]
    have hu₀ : (strat signals (b 0) actions).realize (V ∘ x₀) := hV0 ▸ henc
    have hxd := realize_blocks2 hu₀ hu
    have hy := tail_sound (decisionNumbers θ ε) ⟨hb, _, hxd, 0⟩ xI yI wI cI hv hRep kind V
      (fun i j => V_xI V i j) (fun t => by simp [V, exv]; exact hp t)
      (fun r => by simp [V, exv]; exact hr r) hpay'
    let π := decodeStrategy (V ∘ x₁) hu
    have hπ : π ∈ boundedStrategies (b 1) := by change Fintype.card (Fin (b 1)) ≤ b 1; simp
    have hle := hall π (pair_bounded hτ hπ)
    have hsim' (l : Fin 2) : Nonempty (Simulation (![τ, π] l)
        (decodeProfileAssignment _ hxd l)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
      · refine ⟨(simulationPadded τ label henc).congrRight ?_⟩
        rw [decode_blocks2_zero hu₀ hxd]
        exact decodeStrategy_congr hV0.symm _ _
      · exact ⟨Simulation.ofEq (decode_blocks2_one hu hxd).symm⟩
    have hpay := hsim (fun l => (hsim' l).some) 0
    have hθ : V (cI (G.extraIndex (decisionNumbers θ ε) 0)) = (θ.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 0
    have hε : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (cI _) - V (cI _) ≤ V yI
    rw [hθ, hε, hy, hpay]
    exact hle

/-- **Lemma 6.4 with the tail block**, correctness of the threshold sentence. -/
theorem tailThr_iff {game : Game 2 (Fin states) (Fin actions) (Fin signals)} (kind : TailKind)
    (hv : G.Valid) (hRep : G.Represents game) (hsim : SimInv game kind) :
    Sentence.realize (G.tailThresholdSentence kind b θ ε) ↔
      ∃ τ : FMStrategy (Fin actions) (Fin signals),
        EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
          (ε.value : ℝ) (θ.value : ℝ) τ := by
  by_cases hb : ∀ i, 0 < b i
  · exact ⟨thr_sound kind hv hRep hsim hb, fun ⟨_, h⟩ => thr_complete kind hv hRep hsim hb h⟩
  · rw [GameInput.tailThresholdSentence, GameInput.thresholdSentenceWith, dite_eq_right hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨τ, ⟨π, h⟩, _⟩ => absurd h (not_bounded_of_zero hb _)⟩

end TailThr

end FMS.Sec8.TailTransfer

end
