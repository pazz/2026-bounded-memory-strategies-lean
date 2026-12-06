module

public import FMS.Sec7.SmallCandidates
public import FMS.Defs.Applications.PublicSentence

/-!
# Nash sentences for a shared transition table and varying initial conditions
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.StartFamily

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6

variable {k states actions signals rewards entries : ℕ}

/-- Change the initial observation without changing the table or reward literals. -/
def restart (G : GameInput k states actions signals rewards entries)
    (x : Fin states) (s : Fin k → Fin signals) :
    GameInput k states actions signals rewards entries :=
  {G with initial := x, initialSignal := s}

abbrev publicNumbers (ε : InputNumber) : Fin 2 → InputNumber := decisionNumbers (.binary 0) ε

/-- Compare the candidate at its chosen start with every unilateral start and strategy. -/
def FamilyNash {b : Fin k → ℕ}
    (g : Modes b → Game k (Fin states) (Fin actions) (Fin signals))
    (m : Modes b) (σ : FMProfile k (Fin actions) (Fin signals)) (ε : ℝ) : Prop :=
  ∀ (i : Fin k) (m' : Fin (b i))
      (τ : FMStrategy (Fin actions) (Fin signals)), τ ∈ boundedStrategies 1 →
    (g (Function.update m i m')).payoff (Function.update σ i τ) i ≤ (g m).payoff σ i + ε

variable (G : GameInput k states actions signals rewards entries)
/-- Width of the witness block of Lemma 6.3 for the expansion with memory bound one. -/
abbrev familyWitnessWidth (k states signals : ℕ) : ℕ :=
  witnessWidth (stateCount (states := states)
    (signals := signals) fun _ : Fin k => 1)

/-- Width of the profile block (memory bound one). -/
abbrev familyProfileWidth (k actions signals : ℕ) : ℕ :=
  profileWidth (signals) (actions) fun _ : Fin k => 1

/-- Width of the existential block: constants, profile, payoff slots, selectors. -/
def familyExWidth (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) : ℕ :=
  G.constantWidth (publicNumbers ε) +
    (familyProfileWidth k actions signals +
      (k * (1 + familyWitnessWidth k states signals) + ∏ i, b i))

/-- Width of one player's deviation slot. -/
abbrev familyDevWidth (k states actions signals : ℕ) : ℕ :=
  stratWidth (signals) 1 (actions) +
    (1 + familyWitnessWidth k states signals)

/-- Width of the universal block. -/
abbrev familyUnivWidth (k states actions signals : ℕ) : ℕ :=
  ∑ _ : Fin k, familyDevWidth k states actions signals

/-- Profile coordinate `j` of player `i` in the existential block. -/
def familyProfileCoord (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) (i : Fin k)
    (j : Fin (stratWidth (signals) 1 (actions))) :
    Fin (familyExWidth G b hb ε) :=
  Fin.natAdd _ (Fin.castAdd _ (profileIndex (fun _ : Fin k => 1) ⟨i, j⟩))

/-- Selector coordinate of the initial mode vector `m` in the existential block. -/
def familySelectorCoord (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber) (m : Modes b) :
    Fin (familyExWidth G b hb ε) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (modeIndex b m)))

/-- The matrix of the public Nash sentence (module docstring). -/
def familyMatrix (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (ε : InputNumber)
    (xs : Modes b → Fin states) (ss : Modes b → Fin k → Fin signals) :
    QFMatrix (familyExWidth G b hb ε + familyUnivWidth k states actions signals) :=
  let one : Fin k → ℕ := fun _ => 1
  let hone : ∀ i, 0 < one i := fun _ => Nat.one_pos
  let H₀ := G
  let numbers := publicNumbers ε
  let sH := signals
  let aH := actions
  let C := H₀.constantWidth numbers
  let X := familyProfileWidth k actions signals
  let W := familyWitnessWidth k states signals
  let P := ∏ i, b i
  let E := familyExWidth G b hb ε
  let U := familyUnivWidth k states actions signals
  let ex : Fin E → Fin (E + U) := Fin.castAdd U
  let univ : Fin U → Fin (E + U) := Fin.natAdd E
  let c j : Fin (E + U) := ex (Fin.castAdd _ j)
  let x i j := ex (familyProfileCoord G b hb ε i j)
  let payoffSlot i (j : Fin (1 + W)) : Fin (E + U) :=
    ex (Fin.natAdd C (Fin.natAdd X (Fin.castAdd P (finProdFinEquiv (i, j)))))
  let y i := payoffSlot i (Fin.castAdd W (0 : Fin 1))
  let w i j := payoffSlot i (Fin.natAdd 1 j)
  let z (m : Modes b) := ex (familySelectorCoord G b hb ε m)
  let err := c (H₀.extraIndex numbers 1)
  let devSlot (i : Fin k) (j : Fin (familyDevWidth k states actions signals)) : Fin (E + U) :=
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
      let Hm := restart G (xs m) (ss m)
      .imp (isOne (z m)) <| allOf (List.ofFn fun i : Fin k =>
        let u j := devSlot i (Fin.castAdd _ j)
        let uy := devSlot i (Fin.natAdd _ (Fin.castAdd W (0 : Fin 1)))
        let uw j := devSlot i (Fin.natAdd _ (Fin.natAdd 1 j))
        .conj (Hm.payoffConstraints numbers one hone i x (y i) (w i) c) <|
          allOf (List.ofFn fun m' : Fin (b i) =>
            let Hd := restart G (xs (Function.update m i m')) (ss (Function.update m i m'))
            .imp (.conj ((strat sH 1 aH).relabel u)
                (Hd.payoffConstraints numbers one hone i (Function.update x i u) uy uw c))
              (le (var uy) (sum [var (y i), var err])))))]

variable {G} {b : Fin k → ℕ} {hb : ∀ i, 0 < b i} {ε : InputNumber}

/-! ### Layout -/

abbrev Cw (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (ε : InputNumber) := G.constantWidth (publicNumbers ε)
abbrev Xw (k actions signals : ℕ) :=
  familyProfileWidth k actions signals
abbrev Ww (k states signals : ℕ) := familyWitnessWidth k states signals
abbrev Pw (b : Fin k → ℕ) := ∏ i, b i
abbrev Ew (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (ε : InputNumber) := familyExWidth G b hb ε
abbrev Uw (k states actions signals : ℕ) :=
  familyUnivWidth k states actions signals

def cP (j : Fin (Cw G b hb ε)) : Fin (Ew G b hb ε + Uw k states actions signals) :=
  Fin.castAdd _ (Fin.castAdd _ j)
def xP (i : Fin k) (j : Fin (stratWidth (signals) 1 (actions))) :
    Fin (Ew G b hb ε + Uw k states actions signals) :=
  Fin.castAdd _ (familyProfileCoord G b hb ε i j)
def slotP (i : Fin k) (j : Fin (1 + Ww k states signals)) :
    Fin (Ew G b hb ε + Uw k states actions signals) :=
  Fin.castAdd _ (Fin.natAdd (Cw G b hb ε) (Fin.natAdd (Xw k actions signals)
    (Fin.castAdd (Pw b) (finProdFinEquiv (i, j)))))
def yP (i : Fin k) := slotP (G := G) (hb := hb) (ε := ε) (actions := actions) i
  (Fin.castAdd (Ww k states signals) (0 : Fin 1))
def wP (i : Fin k) (j : Fin (Ww k states signals)) :=
  slotP (G := G) (hb := hb) (ε := ε) (actions := actions) i (Fin.natAdd 1 j)
def zP (m : Modes b) : Fin (Ew G b hb ε + Uw k states actions signals) :=
  Fin.castAdd _ (familySelectorCoord G b hb ε m)
def devP (i : Fin k) (j : Fin (familyDevWidth k states actions signals)) :
    Fin (Ew G b hb ε + Uw k states actions signals) :=
  Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩)
def uP (i : Fin k) (j : Fin (stratWidth (signals) 1 (actions))) :=
  devP (G := G) (hb := hb) (ε := ε) i (Fin.castAdd _ j)
def uyP (i : Fin k) := devP (G := G) (hb := hb) (ε := ε) (b := b) (states := states)
  (actions := actions) (signals := signals) i (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def uwP (i : Fin k) (j : Fin (Ww k states signals)) :=
  devP (G := G) (hb := hb) (ε := ε) (actions := actions) i (Fin.natAdd _ (Fin.natAdd 1 j))
def errP : Fin (Ew G b hb ε + Uw k states actions signals) :=
  cP (G := G) (hb := hb) (G.extraIndex (publicNumbers ε) 1)

local notation "cIx" => cP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "xIx" => xP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "yIx" => yP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "wIx" => wP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "slotIx" => slotP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "zIx" => zP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "uIx" => uP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "uyIx" => uyP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "uwIx" => uwP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "devIx" => devP (G := G) (b := b) (hb := hb) (ε := ε)
local notation "errIx" => errP (G := G) (b := b) (hb := hb) (ε := ε)

variable {xs : Modes b → Fin states} {ss : Modes b → Fin k → Fin signals}

local notation "At" => (fun m => restart G (xs m) (ss m))

/-- Realization of the matrix in its chosen coordinate layout. -/
theorem realize_matrix (V : Fin (Ew G b hb ε + Uw k states actions signals) → ℝ) :
    (familyMatrix G b hb ε xs ss).realize V ↔
      (G.constantMatrix (publicNumbers ε)).realize (V ∘ cIx) ∧
      (∀ i, (strat (signals) 1 (actions)).realize (V ∘ xIx i)) ∧
      (∀ j : Fin (Pw b), V (zIx ((modeIndex b).symm j)) * V (zIx ((modeIndex b).symm j)) =
        V (zIx ((modeIndex b).symm j))) ∧
      (∑ j : Fin (Pw b), V (zIx ((modeIndex b).symm j))) = 1 ∧
      ∀ j : Fin (Pw b), V (zIx ((modeIndex b).symm j)) = 1 → ∀ i : Fin k,
        ((At ((modeIndex b).symm j)).payoffConstraints (publicNumbers ε)
          (fun _ => 1) (fun _ => Nat.one_pos) i xIx (yIx i) (wIx i) cIx).realize V ∧
        ∀ m' : Fin (b i),
          (strat (signals) 1 (actions)).realize (V ∘ uIx i) ∧
          ((At (Function.update ((modeIndex b).symm j) i m')).payoffConstraints
            (publicNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos) i (Function.update xIx i (uIx i))
            (uyIx i) (uwIx i) cIx).realize V →
          V (uyIx i) ≤ V (yIx i) + V errIx := by
  simp only [familyMatrix, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, QFMatrix.realize_relabel, realize_imp, realize_conj, realize_le, realize_var',
    elim_realize_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    realize_eq, elim_realize_monomial, realize_rowSum, isOne, realize_constant', List.prod_cons,
    List.prod_nil, mul_one, Rat.cast_one, one_mul]
  rfl

/-! ### Selectors -/

theorem exists_selected {P : ℕ} (f : Fin P → ℝ) (hsq : ∀ j, f j * f j = f j)
    (hsum : ∑ j, f j = 1) : ∃ j, f j = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ j, f j = 0 := fun j => by
    have := hsq j
    have h2 : f j * (f j - 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (by linarith) (h j)
  simp [h0] at hsum


section Decode

local notation "D" => stratWidth (signals) 1 (actions)
local notation "E" => Ew G b hb ε
local notation "U" => Uw k states actions signals


private def blocks (x : Fin E → ℝ) (i : Fin k) (j : Fin D) : ℝ :=
  x (familyProfileCoord G b hb ε i j)

private theorem update_blocks
    (blk : Fin k → Fin D → ℝ) (hs : ∀ i, (strat signals 1 actions).realize (blk i))
    (i : Fin k) (u : Fin D → ℝ) (hu : (strat signals 1 actions).realize u) :
    ∃ h' : ∀ j, (strat signals 1 actions).realize (Function.update blk i u j),
      decodeProfileAssignment (ofBlocks (Function.update blk i u))
        (realize_ofBlocks _ h') =
        Function.update (decodeProfileAssignment (ofBlocks blk) (realize_ofBlocks _ hs))
          i (decodeStrategy u hu) := by
  have h' (j : Fin k) : (strat signals 1 actions).realize (Function.update blk i u j) := by
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hu
    · simpa only [Function.update_of_ne h] using hs j
  refine ⟨h', funext fun j => ?_⟩
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact decodeProfileAssignment_apply _ _ i
      (funext fun r => by rw [ofBlocks_apply, Function.update_self]) hu
  · rw [Function.update_of_ne h]
    apply (decodeProfileAssignment_apply _ _ j _ (hs j)).trans
      (decodeProfileAssignment_apply _ _ j (funext fun r => ofBlocks_apply _ _ r) (hs j)).symm
    exact funext fun r => by rw [ofBlocks_apply, Function.update_of_ne h]

/-- actions satisfying existential valuation gives the selected initial modes and the
one-mode strategy table, together with the Nash inequalities for the expansion family. -/
theorem decode_matrix {g : Modes b → Game k (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hg : ∀ m, (At m).Represents (g m)) (x : Fin E → ℝ)
    (H : ∀ u : Fin U → ℝ, (familyMatrix G b hb ε xs ss).realize (Fin.append x u)) :
    ∃ (m : Modes b) (σ : FMProfile k (Fin actions) (Fin signals)),
      σ ∈ boundedProfiles (fun _ => 1) ∧ x (familySelectorCoord G b hb ε m) = 1 ∧
      (∀ i s a, (σ i).act (σ i).m₀ s a = x (familyProfileCoord G b hb ε i (actionIndex s 0 a))) ∧
      FamilyNash (states := states) (actions := actions) (signals := signals) (b := b) g m σ (ε.value : ℝ) := by
  classical
  let V₀ : Fin (E + U) → ℝ := Fin.append x 0
  obtain ⟨hc, hs₀, hz₀, hz₁, hp₀⟩ := (realize_matrix (G := G) (b := b) (hb := hb) (ε := ε) (xs := xs) (ss := ss) V₀).mp (H 0)
  let cc : Fin (Cw G b hb ε) → ℝ := x ∘ Fin.castAdd _
  have hcc : (G.constantMatrix (publicNumbers ε)).realize cc := by
    convert hc using 1
    funext j
    exact (Fin.append_left x (0 : Fin U → ℝ) (Fin.castAdd _ j)).symm
  obtain ⟨hp, -, hr, he⟩ := (exFO_constants _ _ _ _ _ _ _
    G (publicNumbers ε) (hv)).2.1 cc hcc
  let blk := blocks (G := G) (b := b) (hb := hb) (ε := ε) x
  have hs (i : Fin k) : (strat signals 1 actions).realize (blk i) := by
    convert hs₀ i using 1
    funext j
    exact (Fin.append_left x (0 : Fin U → ℝ) _).symm
  let xv := ofBlocks blk
  have hx := realize_ofBlocks blk hs
  let σ := decodeProfileAssignment xv hx
  have hσeq (i : Fin k) : σ i = decodeStrategy (blk i) (hs i) :=
    decodeProfileAssignment_apply _ _ i (funext fun r => ofBlocks_apply _ _ r) (hs i)
  have hσ : σ ∈ boundedProfiles (fun _ => 1) := (lemma_6_1_profile _ _ _ _).2.1 xv hx
  obtain ⟨j, hj⟩ := exists_selected (fun j => V₀ (zIx ((modeIndex b).symm j))) hz₀ hz₁
  let m := (modeIndex b).symm j
  have hsel : x (familySelectorCoord G b hb ε m) = 1 := by
    simpa only [V₀, zP, Fin.append_left, m] using hj
  refine ⟨m, σ, hσ, hsel, ?_, ?_⟩
  · intro i s a
    rw [hσeq]
    rfl
  · intro i m' τ hτ
    have hpV (u : Fin U → ℝ) (m₁ : Modes b) (t : Fin (entries)) :
        Fin.append x u (cIx ((At m₁).probIndex (publicNumbers ε) t)) =
          ((At m₁).probability t : ℝ) := by
      exact (Fin.append_left x u _).trans (hp t)
    have hrV (u : Fin U → ℝ) (m₁ : Modes b) (r : Fin rewards) :
        Fin.append x u (cIx ((At m₁).rewardIndex (publicNumbers ε) r)) =
          (((At m₁).reward r).value : ℝ) := by
      exact (Fin.append_left x u _).trans (hr r)
    have hxV (u : Fin U → ℝ) (l : Fin k) (r : Fin D) :
        Fin.append x u (xIx l r) = xv (profileIndex (fun _ => 1) ⟨l, r⟩) := by
      simp only [xP, Fin.append_left, xv, ofBlocks_apply, blk, blocks]
    have hy := payoffConstraints_sound (G := At m) (game := g m)
      (b := fun _ => 1) (xv := xv) (publicNumbers ε) (fun _ => Nat.one_pos) hx i
      xIx (yIx i) (wIx i) cIx (hg m) V₀ (hxV 0) (hpV 0 m) (hrV 0 m)
      ((hp₀ j hj i).1)
    let label := initialLabelOfBound τ hτ
    let row := encodePadded τ label
    have hrow := realize_encodePadded τ label
    obtain ⟨hs', heq⟩ := update_blocks blk hs i row hrow
    let xv' := ofBlocks (Function.update blk i row)
    have hx' := realize_ofBlocks _ hs'
    let σ' := decodeProfileAssignment xv' hx'
    have hpay : (g (Function.update m i m')).payoff σ' i =
        (g (Function.update m i m')).payoff (Function.update σ i τ) i := by
      apply payoff_eq_of_simulation
      intro l
      rw [show σ' = Function.update σ i (decodeStrategy row hrow) from heq]
      by_cases hl : l = i
      · subst l
        simp only [Function.update_self]
        exact simulationPadded τ label hrow
      · simp only [Function.update_of_ne hl]
        exact Simulation.refl _
    obtain ⟨wv, hwv⟩ := payoffConstraints_complete
      (G := At (Function.update m i m')) (game := g (Function.update m i m'))
      (b := fun _ => 1) (xv := xv') (publicNumbers ε) (fun _ => Nat.one_pos) hx' i (Function.update xIx i (uIx i)) (uyIx i) (uwIx i) cIx (hg (Function.update m i m'))
    let ds : Fin k → Fin (familyDevWidth k states actions signals) → ℝ :=
      Function.update (fun _ _ => 0) i
        (Fin.append row (Fin.append (fun _ : Fin 1 => (g (Function.update m i m')).payoff σ' i) wv))
    let u : Fin U → ℝ := fun q => ds (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
    let V := Fin.append x u
    have hd (l : Fin k) (r : Fin (familyDevWidth k states actions signals)) :
        V (devIx l r) = ds l r := by
      simp only [V, devP, Fin.append_right, u, Equiv.symm_apply_apply]
    have hu (r : Fin D) : V (uIx i r) = row r := by
      simp only [uP, hd, ds, Function.update_self, Fin.append_left]
    have huy : V (uyIx i) = (g (Function.update m i m')).payoff σ' i := by
      simp only [uyP, hd, ds, Function.update_self, Fin.append_right, Fin.append_left]
    have hw (r : Fin (Ww k states signals)) : V (uwIx i r) = wv r := by
      simp only [uwP, hd, ds, Function.update_self, Fin.append_right]
    have hx'V (l : Fin k) (r : Fin D) :
        V (Function.update xIx i (uIx i) l r) = xv' (profileIndex (fun _ => 1) ⟨l, r⟩) := by
      rw [show xv' (profileIndex (fun _ => 1) ⟨l, r⟩) =
        Function.update blk i row l r from ofBlocks_apply _ _ _]
      by_cases hl : l = i
      · subst l
        simpa only [Function.update_self] using hu r
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
        exact (hxV u l r).trans (ofBlocks_apply _ _ _)
    have htest := ((realize_matrix (G := G) (b := b) (hb := hb) (ε := ε) (xs := xs) (ss := ss) V).mp (H u)).2.2.2.2 j
      (by simpa only [V, zP, Fin.append_left, m] using hsel) i |>.2 m'
    have hle := htest ⟨(show V ∘ uIx i = row from funext hu).symm ▸ hrow,
      hwv V hw hx'V (hpV u _) (hrV u _) huy⟩
    have herr : V errIx = (ε.value : ℝ) := by
      exact (Fin.append_left x u _).trans (he 1)
    have hbase : V (yIx i) = V₀ (yIx i) :=
      (Fin.append_left x u _).trans (Fin.append_left x (0 : Fin U → ℝ) _).symm
    rw [huy, hpay, hbase, hy, herr] at hle
    exact hle


/-- Encode an equilibrium, using a single active selector and payoff witnesses
for its chosen initial modes. -/
theorem encode_matrix {g : Modes b → Game k (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hg : ∀ m, (At m).Represents (g m)) (m : Modes b)
    (σ : FMProfile k (Fin actions) (Fin signals)) (hσ : σ ∈ boundedProfiles (fun _ => 1))
    (hN : FamilyNash (states := states) (actions := actions) (signals := signals) (b := b) g m σ (ε.value : ℝ)) :
    ∃ x : Fin E → ℝ, ∀ u : Fin U → ℝ,
      (familyMatrix G b hb ε xs ss).realize (Fin.append x u) := by
  classical
  have hC := exFO_constants _ _ _ _ _ _ _ G (publicNumbers ε)
    (hv)
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨hp, -, hr, he⟩ := hC.2.1 cc hcc
  let blk (i : Fin k) := encodePadded (σ i) (initialLabelOfBound (σ i) (hσ i))
  have hs (i : Fin k) : (strat signals 1 actions).realize (blk i) := realize_encodePadded _ _
  let xv := ofBlocks blk
  have hx := realize_ofBlocks blk hs
  let σ₀ := decodeProfileAssignment xv hx
  have hsim (l : Fin k) : Simulation (σ l) (σ₀ l) :=
    (simulationPadded (σ l) _ (hs l)).congrRight
      (decodeProfileAssignment_apply _ _ l (funext fun r => ofBlocks_apply _ _ r) (hs l)).symm
  have hpay (i : Fin k) : (g m).payoff σ₀ i = (g m).payoff σ i :=
    payoff_eq_of_simulation (g m) hsim i
  choose w hw using fun i => payoffConstraints_complete (G := At m)
    (game := g m) (b := fun _ => 1) (xv := xv) (publicNumbers ε) (fun _ => Nat.one_pos) hx i xIx (yIx i) (wIx i) cIx (hg m)
  let pay (i : Fin k) : Fin (1 + Ww k states signals) → ℝ :=
    Fin.append (fun _ : Fin 1 => (g m).payoff σ₀ i) (w i)
  let sel (j : Fin (Pw b)) : ℝ := if j = modeIndex b m then 1 else 0
  let x : Fin E → ℝ :=
    Fin.append cc (Fin.append xv (Fin.append
      (fun j => pay (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) sel))
  refine ⟨x, fun u => ?_⟩
  let V := Fin.append x u
  have hc (j : Fin (Cw G b hb ε)) : V (cIx j) = cc j := by
    simp only [V, cP, x]
    erw [Fin.append_left, Fin.append_left]
  have hrow (i : Fin k) (j : Fin D) :
      V (xIx i j) = xv (profileIndex (fun _ => 1) ⟨i, j⟩) := by
    simp only [V, xP, familyProfileCoord, x]
    erw [Fin.append_left, Fin.append_right, Fin.append_left]
  have hslot (i : Fin k) (j : Fin (1 + Ww k states signals)) :
      V (slotIx i j) = pay i j := by
    simp only [V, slotP, x]
    erw [Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    rw [Equiv.symm_apply_apply]
  have hy (i : Fin k) : V (yIx i) = (g m).payoff σ₀ i := by
    simp only [yP, hslot, pay, Fin.append_left]
  have hz (j : Fin (Pw b)) : V (zIx ((modeIndex b).symm j)) = sel j := by
    simp only [V, zP, familySelectorCoord, x]
    erw [Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_right]
    rw [Equiv.apply_symm_apply]
  refine (realize_matrix (G := G) (b := b) (hb := hb) (ε := ε) (xs := xs) (ss := ss) V).mpr ⟨(show V ∘ cIx = cc from funext hc).symm ▸ hcc, ?_, ?_, ?_, ?_⟩
  · intro i
    have heq : V ∘ xIx i = blk i := funext fun r => (hrow i r).trans (ofBlocks_apply _ _ _)
    exact heq.symm ▸ hs i
  · intro j
    rw [hz]
    by_cases hj : j = modeIndex b m <;> simp [sel, hj]
  · simp [hz, sel]
  · intro j hj i
    rw [hz] at hj
    have hjm : j = modeIndex b m := by simpa [sel] using hj
    subst j
    erw [Equiv.symm_apply_apply]
    refine ⟨hw i V (fun r => by simp only [wP, hslot, pay, Fin.append_right]) hrow
      (fun t => (hc _).trans (hp t)) (fun r => (hc _).trans (hr r)) (hy i), ?_⟩
    intro m' h
    obtain ⟨hu, hdev⟩ := h
    let row := V ∘ uIx i
    obtain ⟨hs', heq⟩ := update_blocks blk hs i row hu
    have hx' := realize_ofBlocks _ hs'
    have hrow' (l : Fin k) (r : Fin D) :
        V (Function.update xIx i (uIx i) l r) =
          ofBlocks (Function.update blk i row) (profileIndex (fun _ => 1) ⟨l, r⟩) := by
      rw [ofBlocks_apply]
      by_cases hl : l = i
      · subst l
        rw [Function.update_self, Function.update_self]
        rfl
      · rw [Function.update_of_ne hl, Function.update_of_ne hl, hrow]
        exact ofBlocks_apply _ _ _
    have hy' := payoffConstraints_sound (G := At (Function.update m i m'))
      (game := g (Function.update m i m')) (b := fun _ => 1) (publicNumbers ε) (fun _ => Nat.one_pos) hx' i
      (Function.update xIx i (uIx i)) (uyIx i) (uwIx i) cIx (hg _) V hrow'
      (fun t => (hc _).trans (hp t)) (fun r => (hc _).trans (hr r)) hdev
    let τ := decodeStrategy row hu
    have hτ : τ ∈ boundedStrategies 1 := by change Fintype.card (Fin 1) ≤ 1; simp
    have hpay' : (g (Function.update m i m')).payoff (Function.update σ₀ i τ) i =
        (g (Function.update m i m')).payoff (Function.update σ i τ) i := by
      apply payoff_eq_of_simulation
      intro l
      by_cases hl : l = i
      · subst l
        simp only [Function.update_self]
        exact Simulation.refl _
      · simp only [Function.update_of_ne hl]
        exact hsim l
    have herr : V errIx = (ε.value : ℝ) := (hc _).trans (he 1)
    rw [hy', heq, hpay', hy, hpay, herr]
    exact hN i m' τ hτ


end Decode

section Matrix

variable (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
  (hb : ∀ i, 0 < b i) (ε : InputNumber)
  (xs : Modes b → Fin states) (ss : Modes b → Fin k → Fin signals)

private theorem selector_sum_shape {d n : ℕ} (z : Fin d → Fin n) :
    qshape (eq (rowSum z) (constant 1)) ≤ 8 + 6 * d := by
  rw [qshape_eq, pshape_constant]
  simp [rowSum, pshape, List.map_ofFn, List.sum_ofFn] <;> omega

theorem family_matrix_degree :
    (familyMatrix G b hb ε xs ss).degree ≤ max 3 (2 * k + 2) := by
  unfold familyMatrix
  refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega))) ?_
  refine deg_allOf_cons (deg_allOf_ofFn fun _ => deg_relabel ((degree_strat _ _ _).trans (by omega))) ?_
  refine deg_allOf_cons (deg_allOf_ofFn fun _ => deg_eq (pdeg_monomial (by simp))
    (pdeg_var (by omega))) ?_
  refine deg_allOf_cons ?_ ?_
  · apply deg_eq _ pdeg_constant
    unfold rowSum
    simp only [SparsePoly.degree_le_iff, List.mem_ofFn]
    rintro _ ⟨j, rfl⟩
    simp
  · refine deg_allOf_cons (deg_allOf_ofFn fun _ => deg_imp
      (deg_eq (pdeg_var (by omega)) pdeg_constant) ?_) deg_allOf_nil
    apply deg_allOf_ofFn
    intro i
    refine deg_conj (degree_payoffConstraints _ _ _ _ _ _ _ _ _) ?_
    apply deg_allOf_ofFn
    intro m'
    exact deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans (by omega)))
      (degree_payoffConstraints _ _ _ _ _ _ _ _ _))
        (deg_le (pdeg_var (by omega)) (pdeg_sum_cons (pdeg_var (by omega))
          (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)))

set_option maxHeartbeats 350000 in
private theorem family_matrix_shape {P : ℕ}
    (H : ∀ m, CoreBounds (restart G (xs m) (ss m)) (publicNumbers ε) (fun _ => 1) P)
    (hProd : (∏ i, b i) ≤ P) (hbP : ∀ i, b i ≤ P) :
    qshape (familyMatrix G b hb ε xs ss) ≤ 1000000 * P ^ 8 := by
  have hBase := H (fun i => ⟨0, hb i⟩)
  have hP := hBase.one_le
  have hk := hBase.k_le
  have mono {d e : ℕ} (h : d ≤ e) : P ^ d ≤ P ^ e := Nat.pow_le_pow_right hP h
  have p28 : P ^ 2 ≤ P ^ 8 := mono (by decide)
  have p18 : P ≤ P ^ 8 := by simpa using mono (show 1 ≤ 8 by decide)
  have p58 : P ^ 5 ≤ P ^ 8 := mono (by decide)
  have p08 : 1 ≤ P ^ 8 := Nat.one_le_pow _ _ hP
  unfold familyMatrix
  simp only [qshape_allOf_cons, qshape_allOf_nil]
  calc
    _ ≤ 1 + 15625 * P ^ 2 +
        (1 + (1 + k * (1 + 328125 * P ^ 5)) +
          (1 + (1 + (∏ i, b i) * (1 + 16)) +
            (1 + (8 + 6 * (∏ i, b i)) +
              (1 + (1 + (∏ i, b i) * (1 + (15 +
                (1 + k * (1 + (1 + 4000 * P +
                  (1 + P * (1 + (2 + 328125 * P ^ 5 + 4000 * P + 21))))))))) + 1)))) := by
      gcongr
      · rw [qshape_relabel]
        exact hBase.qconst
      · apply qshape_allOf_ofFn_le
        intro i
        rw [qshape_relabel]
        exact hBase.qstrat i
      · apply qshape_allOf_ofFn_le
        intro j
        simp only [qshape_eq, pshape_monomial, pshape_var, List.length_cons, List.length_nil]
        decide
      · exact selector_sum_shape _
      · apply qshape_allOf_ofFn_le
        intro j
        simp only [qshape_imp]
        refine Nat.add_le_add ?_ ?_
        · simp only [isOne, qshape_eq, pshape_var, pshape_constant]
          decide
        · apply qshape_allOf_ofFn_le
          intro i
          simp only [qshape_conj]
          refine Nat.add_le_add (Nat.add_le_add_left ((H _).qpay _ _ _ _ _ _ _) _) ?_
          refine (qshape_allOf_ofFn_le _ _ (fun m' => ?_)).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hbP i)) _)
          simp only [qshape_imp, qshape_conj, qshape_relabel]
          have hpay := (H (Function.update ((modeIndex b).symm j) i m')).qpay
          have hstrat := hBase.qstrat i
          have hc {n : ℕ} (x y z : Fin n) :
              qshape (le (var x) (sum [var y, var z])) = 21 := by
            simp only [qshape_le, pshape_var, pshape_sum', List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
            decide
          rw [hc]
          calc
            _ ≤ 1 + (1 + 328125 * P ^ 5 + 4000 * P) + 21 :=
              Nat.add_le_add_right (Nat.add_le_add_left
                (Nat.add_le_add (Nat.add_le_add_left hstrat 1) (hpay _ _ _ _ _ _ _)) 1) 21
            _ = _ := by omega
    _ ≤ 1 + 15625 * P ^ 2 +
        (1 + (1 + P * (1 + 328125 * P ^ 5)) +
          (1 + (1 + P * (1 + 16)) +
            (1 + (8 + 6 * P) +
              (1 + (1 + P * (1 + (15 +
                (1 + P * (1 + (1 + 4000 * P +
                  (1 + P * (1 + (2 + 328125 * P ^ 5 + 4000 * P + 21))))))))) + 1)))) := by
      gcongr
    _ ≤ _ := by
      have p48 : P ^ 4 ≤ P ^ 8 := mono (by decide)
      have p38 : P ^ 3 ≤ P ^ 8 := mono (by decide)
      have p68 : P ^ 6 ≤ P ^ 8 := mono (by decide)
      ring_nf
      omega

theorem family_sentence_size (hb : ∀ i, 0 < b i) {P : ℕ}
    (H : ∀ m, CoreBounds (restart G (xs m) (ss m)) (publicNumbers ε) (fun _ => 1) P)
    (hbP : ∀ i, b i ≤ P) (hProd : (∏ i, b i) ≤ P) :
    (existsForall (familyMatrix G b hb ε xs ss)).size ≤ 40000000 * P ^ 10 := by
  have hBase := H (fun i => ⟨0, hb i⟩)
  have hP := hBase.one_le
  have hk := hBase.k_le
  have h₁ := hBase.C_le
  have h₂ := hBase.X_le
  have h₃ := hBase.W_le
  have h₄ := hBase.sw_le
  have h12 : P ≤ P ^ 2 := Nat.le_self_pow (by decide) _
  have h010 : 1 ≤ P ^ 10 := Nat.one_le_pow _ _ hP
  have h210 : P ^ 2 ≤ P ^ 10 := Nat.pow_le_pow_right hP (by decide)
  have hE : familyExWidth G b hb ε ≤ 17 * P ^ 2 := by
    have hm : k * (1 + familyWitnessWidth k states signals) ≤ P * (12 * P) :=
      Nat.mul_le_mul hk (by exact (Nat.add_le_add_left h₃ 1).trans (by omega))
    rw [show P * (12 * P) = 12 * P ^ 2 by ring] at hm
    have hc : G.constantWidth (publicNumbers ε) ≤ 3 * P := h₁
    have hx : familyProfileWidth k actions signals ≤ P := h₂
    unfold familyExWidth
    omega
  have hU : familyUnivWidth k states actions signals ≤ 13 * P ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin k, (13 * P) := by
        apply Finset.sum_le_sum
        intro i _
        have hs : stratWidth (signals) 1 (actions) ≤ P := h₄ i
        have hw : familyWitnessWidth k states signals ≤ 11 * P := h₃
        unfold familyDevWidth
        omega
      _ = k * (13 * P) := by simp
      _ ≤ P * (13 * P) := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have hM := family_matrix_shape G b hb ε xs ss H hProd hbP
  refine (size_existsForall_le _).trans ?_
  have hSum : familyExWidth G b hb ε + familyUnivWidth k states actions signals + 1 ≤
      31 * P ^ 2 := by omega
  have hMul := Nat.mul_le_mul hSum hM
  rw [show (31 * P ^ 2) * (1000000 * P ^ 8) = 31000000 * P ^ 10 by ring] at hMul
  omega


end Matrix


open FMS.Sec7 FMS.Statements

theorem _root_.FMS.Sec6.CoreBounds.mono
    {G : GameInput k states actions signals rewards entries}
    {r : ℕ} {numbers : Fin r → InputNumber} {b : Fin k → ℕ} {P P' : ℕ}
    (h : CoreBounds G numbers b P) (hP : P ≤ P') :
    CoreBounds G numbers b P' := by
  have hm (c : ℕ) := Nat.mul_le_mul_left c hP
  have hp (c d : ℕ) := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hP d)
  exact ⟨h.one_le.trans hP, h.k_le.trans hP, h.C_le.trans (hm _), h.X_le.trans hP,
    h.W_le.trans (hm _), fun i => (h.sw_le i).trans hP, h.qconst.trans (hp _ _),
    fun i => (h.qstrat i).trans (hp _ _),
    fun hb i n x y w c => (h.qpay hb i n x y w c).trans (hm _)⟩

/-- The polynomial exponent obtained from the size bound and Lemma 6.5. -/
def smallExponent (k C P : ℕ) : ℕ :=
  let K := 1 + 2 * max 2 (max 3 (2 * k + 2)) * C ^ 2
  K * (40000000 * P ^ 10 + 1) ^ 4 * 16

theorem small_family {CF P : ℕ} (hF : FORBound CF) (hk : 1 ≤ k)
    {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
    {ε : InputNumber} (xs : Modes b → Fin states) (ss : Modes b → Fin k → Fin signals)
    (hv : G.Valid)
    (core : ∀ m, CoreBounds (restart G (xs m) (ss m)) (publicNumbers ε) (fun _ => 1) P)
    (hProd : (∏ i, b i) ≤ P) (hbP : ∀ i, b i ≤ P)
    {g : Modes b → Game k (Fin states) (Fin actions) (Fin signals)}
    (hg : ∀ m, (restart G (xs m) (ss m)).Represents (g m))
    (m : Modes b) (σ : FMProfile k (Fin actions) (Fin signals))
    (hσ : σ ∈ boundedProfiles (fun _ => 1)) (hN : FamilyNash g m σ (ε.value : ℝ)) :
    ∃ (m' : Modes b) (σ' : FMProfile k (Fin actions) (Fin signals)),
      σ' ∈ boundedProfiles (fun _ => 1) ∧ FamilyNash g m' σ' (ε.value : ℝ) ∧
      ∀ i, positiveProbsAtLeast (σ' i) ((2 : ℝ) ^ 2 ^ (smallExponent k CF P))⁻¹ := by
  have hb : ∀ i, 0 < b i := fun i => Nat.zero_lt_of_lt (m i).isLt
  let M := familyMatrix G b hb ε xs ss
  let p := existsForall M
  let W := 40000000 * P ^ 10
  let B := 4 * (W + 1) ^ 2
  have hsize : p.size ≤ W := family_sentence_size G b ε xs ss hb
    core hbP hProd
  have hB : 3 * W + 1 ≤ B := by dsimp only [B]; nlinarith
  have hD : p.matrixDegree ≤ max 3 (2 * k + 2) := by
    change (_ : QFMatrix _).degree ≤ _
    exact deg_relabel (family_matrix_degree G b hb ε xs ss)
  have hBounds : p.clearDenominators.matrixBounds B (max 3 (2 * k + 2)) B :=
    p.matrixBounds_clearDenominators (by omega) hD (by omega)
  have hE : 1 ≤ familyExWidth G b hb ε := by
    unfold familyExWidth GameInput.constantWidth
    omega
  have hU : 1 ≤ familyUnivWidth k states actions signals := by
    let i : Fin k := ⟨0, hk⟩
    have hi : 1 ≤ familyDevWidth k states actions signals := by unfold familyDevWidth; omega
    exact hi.trans (Finset.single_le_sum (f := fun _ : Fin k => familyDevWidth k states actions signals)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hPos (q : Quantifier × ℕ) (hq : q ∈ p.prefixBlocks) : 1 ≤ q.2 := by
    change q ∈ [(.ex, familyExWidth G b hb ε), (.all, familyUnivWidth k states actions signals)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hReal : Sentence.realize p :=
    (realize_existsForall M).mpr (encode_matrix (hb := hb) hv hg m σ hσ hN)
  obtain ⟨x, hx, hsmall⟩ := small_existsForall hF M hPos hBounds hReal
  obtain ⟨m', σ', hb', -, hRow, hN'⟩ := decode_matrix hv hg x hx
  let D := max 3 (2 * k + 2)
  have hPow : witnessExponent CF D B
      [(.ex, familyExWidth G b hb ε), (.all, familyUnivWidth k states actions signals)] ≤
      2 ^ smallExponent k CF P := by
    have hWidths := (size_existsForall_ge M).trans hsize
    refine (witnessExponent_le CF D B _ _ B le_rfl (by omega)).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold smallExponent
    change (1 + 2 * max 2 D * CF ^ 2) * (4 * (W + 1) ^ 2) ^ 2 ≤
      (1 + 2 * max 2 D * CF ^ 2) * (W + 1) ^ 4 * 16
    exact le_of_eq (by ring)
  have hRange := range_small hPow hsmall
  refine ⟨m', σ', hb', hN', fun i => ?_⟩
  have hcard : Fintype.card (σ' i).Mem ≤ 1 := hb' i
  have hMem := Fintype.card_le_one_iff.mp hcard
  constructor
  · intro mem s a ha
    rw [hMem mem (σ' i).m₀, hRow] at ha ⊢
    rcases hRange _ ⟨_, rfl⟩ with hzero | hlow
    · linarith only [hzero, ha]
    · rwa [abs_of_pos ha] at hlow
  · intro mem s a next _
    have hOne : (σ' i).up mem s a next = 1 := by
      have h := ((σ' i).up mem s a).sum_eq_one
      rw [← h, Finset.sum_eq_single next]
      · intro m _ hm
        exact (hm (hMem m next)).elim
      · simp
    rw [hOne]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

end FMS.Sec8.StartFamily

end
