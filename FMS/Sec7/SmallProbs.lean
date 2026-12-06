module

public import FMS.Statements.Sec7.Stationary
public import FMS.Sec6.ThresholdSentence
public import FMS.Sec6.SentenceSize
public import FMS.Sec6.Witness

/-!
# Lemma 7.2: lower-bounded probabilities

Proof route. If a witness exists, the Lemma 6.4 sentence
(`G.nashSentence b θ₀ ε` with the dummy threshold `θ₀ = 0`, resp. `G.thresholdSentence b θ ε`)
is true (`lemma_6_4_nash`, `lemma_6_4_achieve`). It has the form `∃ex ∀un. M`
(`existsForall`) with two nonempty blocks, and its cleared form has polynomially bounded
size, fixed degree and polynomial coefficient bits (`lemma_6_4_size`). Lemma 6.5 (`lemma_6_5`,
from the BPR hypotheses) applied to the existential block gives a valuation `ex` of that block
for which the universal part still holds and every coordinate is `0` or at least `2^{-W}` in
absolute value, with `W = witnessExponent …`. The soundness argument of Lemma 6.4, run on this
particular valuation (`nash_sound_small`, `thr_sound_small`), decodes a witness whose
probabilities are coordinates of `ex` (`ValuesIn`). Probabilities are nonnegative, so each
positive one is at least `2^{-W}`; finally `W ≤ 2^{u₀}` for `u₀` polynomial in the input size
(`witnessExponent_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec7

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

/-! ### Strategies whose probabilities lie in a given set -/

/-- Every action and memory-update probability of `τ` lies in `S`. -/
def ValuesIn {A Sig : Type*} [Fintype A] (τ : FMStrategy A Sig) (S : Set ℝ) : Prop :=
  (∀ m s a, τ.act m s a ∈ S) ∧ ∀ m s a m', τ.up m s a m' ∈ S

theorem ValuesIn.mono {A Sig : Type*} [Fintype A] {τ : FMStrategy A Sig} {S T : Set ℝ}
    (h : ValuesIn τ S) (hST : S ⊆ T) : ValuesIn τ T :=
  ⟨fun m s a => hST (h.1 m s a), fun m s a m' => hST (h.2 m s a m')⟩

theorem valuesIn_decodeStrategy {s b a : ℕ} (x : Fin (stratWidth s b a) → ℝ)
    (h : (strat s b a).realize x) : ValuesIn (decodeStrategy x h) (Set.range x) :=
  ⟨fun _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ => ⟨_, rfl⟩⟩

theorem positiveProbsAtLeast_of_valuesIn {A Sig : Type*} [Fintype A] {τ : FMStrategy A Sig}
    {S : Set ℝ} {p : ℝ} (h : ValuesIn τ S) (hS : ∀ x ∈ S, x = 0 ∨ p ≤ |x|) :
    Statements.positiveProbsAtLeast τ p := by
  refine ⟨fun m s a hpos => ?_, fun m s a m' hpos => ?_⟩
  · rcases hS _ (h.1 m s a) with h0 | hle
    · exact absurd h0 hpos.ne'
    · rwa [abs_of_pos hpos] at hle
  · rcases hS _ (h.2 m s a m') with h0 | hle
    · exact absurd h0 hpos.ne'
    · rwa [abs_of_pos hpos] at hle

/-! ### Lemma 6.5 applied to an `∃∀` sentence -/

/-- The conclusion of `lemma_6_5_stmt` for a fixed constant `C`. -/
def FORBound (C : ℕ) : Prop :=
  ∀ (n₁ s d τ : ℕ) (body : Formula (0 + n₁)),
    let p : Sentence := .block .ex n₁ body
    (∀ q ∈ p.prefixBlocks, 1 ≤ q.2) →
    p.prefixBlocks.IsChain (fun q q' => q.1 ≠ q'.1) →
    p.matrixBounds s d τ →
    Sentence.realize p →
    ∃ x : Fin n₁ → ℝ,
      body.realize (Fin.append Fin.elim0 x) ∧
      ∀ i, x i = 0 ∨
        ((2 : ℝ) ^ (-(witnessExponent C d τ p.prefixBlocks : ℤ)) ≤ |x i| ∧
          |x i| ≤ (2 : ℝ) ^ (witnessExponent C d τ p.prefixBlocks))

theorem body_realize_iff {e u : ℕ} (M : QFMatrix (e + u)) (ex : Fin e → ℝ) :
    (Formula.block .all u (.matrix (M.relabel (Fin.cast (by omega)))) : Formula (0 + e)).realize
      (Fin.append Fin.elim0 ex) ↔ ∀ un, M.realize (Fin.append ex un) := by
  simp only [Formula.realize, QFMatrix.realize_relabel]
  refine forall_congr' fun un => ?_
  have : (Fin.append (Fin.append Fin.elim0 ex) un ∘ Fin.cast (by omega) : Fin (e + u) → ℝ) =
      Fin.append ex un := by
    funext q
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [Function.comp_apply, Fin.append_left]
      rw [show (Fin.cast (by omega) (Fin.castAdd u q) : Fin (0 + e + u)) =
        Fin.castAdd u (Fin.natAdd 0 q) from Fin.ext (by simp)]
      rw [Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, Fin.append_right]
      rw [show (Fin.cast (by omega) (Fin.natAdd e q) : Fin (0 + e + u)) =
        Fin.natAdd (0 + e) q from Fin.ext (by simp)]
      rw [Fin.append_right]
  rw [this]

/-- Lemma 6.5 for a true sentence `∃ex ∀un. M` with two nonempty blocks, stated through the
cleared sentence's parameters. -/
theorem small_existsForall {C : ℕ} (hF : FORBound C) {e u : ℕ} (M : QFMatrix (e + u))
    {s d τ : ℕ} (hpos : ∀ q ∈ (existsForall M).prefixBlocks, 1 ≤ q.2)
    (hmb : (existsForall M).clearDenominators.matrixBounds s d τ)
    (hreal : Sentence.realize (existsForall M)) :
    ∃ ex : Fin e → ℝ, (∀ un, M.realize (Fin.append ex un)) ∧
      ∀ i, ex i = 0 ∨ ((2 : ℝ) ^ witnessExponent C d τ [(.ex, e), (.all, u)])⁻¹ ≤ |ex i| := by
  have hp : (existsForall M).clearDenominators = .block .ex e
      (Formula.block .all u (.matrix (M.relabel (Fin.cast (by omega))))).clearDenominators :=
    rfl
  have hblocks : (existsForall M).clearDenominators.prefixBlocks = [(.ex, e), (.all, u)] := rfl
  rw [hp] at hmb hblocks
  have hreal' := (Sentence.realize_clearDenominators _).mpr hreal
  rw [hp] at hreal'
  obtain ⟨x, hx, hbd⟩ := hF e s d τ _
    (by rw [hblocks]; exact hpos) (by rw [hblocks]; simp) hmb hreal'
  refine ⟨x, (body_realize_iff M x).mp ((Formula.realize_clearDenominators _ _).mp hx),
    fun i => ?_⟩
  rcases hbd i with h0 | ⟨hlo, -⟩
  · exact Or.inl h0
  · right
    rw [hblocks, zpow_neg, zpow_natCast] at hlo
    exact hlo

/-! ### Arithmetic -/

theorem witnessExponent_le (C d τ e u B : ℕ) (hτ : τ ≤ B) (heu : e + u ≤ B) :
    witnessExponent C d τ [(.ex, e), (.all, u)] ≤
      2 ^ ((1 + 2 * max 2 d * C ^ 2) * B ^ 2) := by
  simp only [witnessExponent, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  set D := 2 * max 2 d
  have h1 : τ ≤ 2 ^ B := hτ.trans Nat.lt_two_pow_self.le
  have heu' : C * e * (C * u) ≤ C ^ 2 * B ^ 2 := by
    have : e * u ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    calc C * e * (C * u) = C ^ 2 * (e * u) := by ring
      _ ≤ C ^ 2 * (B * B) := Nat.mul_le_mul_left _ this
      _ = C ^ 2 * B ^ 2 := by ring
  have h2 : D ^ (C * e * (C * u)) ≤ 2 ^ (D * (C ^ 2 * B ^ 2)) :=
    calc D ^ (C * e * (C * u)) ≤ (2 ^ D) ^ (C * e * (C * u)) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (D * (C * e * (C * u))) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * (C ^ 2 * B ^ 2)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ heu')
  have hBB : B ≤ B ^ 2 := by
    rcases Nat.eq_zero_or_pos B with h | h
    · simp [h]
    · rw [sq]; exact Nat.le_mul_of_pos_left B h
  calc τ * D ^ (C * e * (C * u)) ≤ 2 ^ B * 2 ^ (D * (C ^ 2 * B ^ 2)) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (B + D * (C ^ 2 * B ^ 2)) := by rw [pow_add]
    _ ≤ 2 ^ ((1 + D * C ^ 2) * B ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem inv_two_pow_le {W u₀ : ℕ} (h : W ≤ 2 ^ u₀) :
    ((2 : ℝ) ^ 2 ^ u₀)⁻¹ ≤ ((2 : ℝ) ^ W)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)

theorem size_existsForall_ge {e u : ℕ} (M : QFMatrix (e + u)) :
    e + u ≤ (existsForall M).size := by
  simp only [existsForall, Formula.size]
  omega

theorem inputSize_decisionNumbers_zero {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (ε : InputNumber) :
    G.inputSize b (decisionNumbers (.binary 0) ε) = G.inputSize b ![ε] + 3 := by
  simp [GameInput.inputSize, decisionNumbers, List.ofFn_succ, InputNumber.bitSize]
  omega

/-! ### Soundness of the Lemma 6.4 sentences at a given existential valuation -/

open NashLayout in
/-- The soundness argument of `NashLayout.nash_sound`, for a given valuation `exv` of the
existential block: the decoded profile is an `ε`-NE and its probabilities are coordinates
of `exv`. -/
theorem nash_sound_small {k states actions signals rewards entries : ℕ}
    {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
    {θ ε : InputNumber} {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (exv : Fin (Ew G b θ ε) → ℝ)
    (H : ∀ unv, (matrix G b θ ε hb).realize (Fin.append exv unv)) :
    ∃ σ : FMProfile k (Fin actions) (Fin signals),
      game.IsEpsNashBounded b (ε.value : ℝ) σ ∧ ∀ j, ValuesIn (σ j) (Set.range exv) := by
  classical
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
  refine ⟨σ, ⟨(lemma_6_1_profile k signals actions b).2.1 xv hx, ?_⟩, fun j => ?_⟩
  swap
  · have hval : ValuesIn (σ j) (Set.range (fun r => xv (profileIndex b ⟨j, r⟩))) :=
      valuesIn_decodeStrategy (fun r => xv (profileIndex b ⟨j, r⟩)) (hstrat j)
    refine hval.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
  intro σ' hσ' j hσ'eq
  -- the candidate payoff of player `j`
  have hyj : Fin.append exv 0 (yI j) = game.payoff σ j := by
    refine payoffConstraints_sound (decisionNumbers θ ε) hb hx j xI (yI j) (wI j) cI hRep _
      (fun i l => by simp [xv]) (fun t => by simp only [V_cI]; exact hp t)
      (fun r => by simp only [V_cI]; exact hr r) (hcand j).2.1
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
      (actions := actions) b i)) => vals q.1 q.2)
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)) = _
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
        simp [blk, hl, xv]) (fun t => by simp only [V_cI]; exact hp t)
      (fun r => by simp only [V_cI]; exact hr r)
      (by simp [uyI, hunv, vals]; rfl)⟩
  have h1 : Fin.append exv unv (uyI j) = game.payoff σd j := by simp [uyI, hunv, vals]
  have h2 : Fin.append exv unv (yI j) = Fin.append exv 0 (yI j) := by simp [yI]
  have h3 : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) =
      (ε.value : ℝ) := by
    simp only [V_cI]
    exact hext 1
  rw [h1, h2, hyj, h3, hpay] at hdev
  exact hdev

open ThrLayout in
/-- The soundness argument of `ThrLayout.thr_sound`, for a given valuation `exv` of the
existential block: the decoded strategy `ε`-achieves `θ` and its probabilities are
coordinates of `exv`. -/
theorem thr_sound_small {states actions signals rewards entries : ℕ}
    {G : GameInput 2 states actions signals rewards entries} {b : Fin 2 → ℕ}
    {θ ε : InputNumber} {game : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (exv : Fin (Ew G b θ ε) → ℝ)
    (H : ∀ unv, (matrix G b θ ε hb).realize (Fin.append exv unv)) :
    ∃ τ : FMStrategy (Fin actions) (Fin signals),
      game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ ∧
        ValuesIn τ (Set.range exv) := by
  classical
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨hconst, h0, -⟩ := (realize_matrix hb _).mp (H 0)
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
  refine ⟨τ, ⟨⟨initialRows τ, pair_bounded hτ (initialRows_bounded τ (hb 1))⟩,
    fun π hπ => ?_⟩, ?_⟩
  swap
  · refine (valuesIn_decodeStrategy u₀ hu₀).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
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
  have hθ : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 0)) =
      (θ.value : ℝ) := by
    simp only [V_cI]; exact hext 0
  have hε : Fin.append exv unv (cI (G.extraIndex (decisionNumbers θ ε) 1)) =
      (ε.value : ℝ) := by
    simp only [V_cI]; exact hext 1
  rw [hy, hθ, hε, hpay] at hle
  exact hle

/-! ### Lemma 7.2 -/

/-- From the Lemma 6.5 dichotomy with exponent `W ≤ 2^{u₀}`: every element of the range is
`0` or at least `2^{-2^{u₀}}` in absolute value. -/
theorem range_small {n : ℕ} {ex : Fin n → ℝ} {W u₀ : ℕ} (hW : W ≤ 2 ^ u₀)
    (h : ∀ i, ex i = 0 ∨ ((2 : ℝ) ^ W)⁻¹ ≤ |ex i|) :
    ∀ x ∈ Set.range ex, x = 0 ∨ ((2 : ℝ) ^ 2 ^ u₀)⁻¹ ≤ |x| := by
  rintro _ ⟨i, rfl⟩
  rcases h i with h0 | hle
  · exact Or.inl h0
  · exact Or.inr ((inv_two_pow_le hW).trans hle)

/-- **Lemma 7.2**, `ε`-Nash case. -/
theorem lemma_7_2_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_2_nash_stmt := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  intro k
  obtain ⟨Cs, es, hsize⟩ := lemma_6_4_size.1 k
  refine ⟨(1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) * Cs ^ 2 * 4 ^ (2 * es), 2 * es, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hε u₀ ⟨σ₀, hσ₀⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨σ₀, hσ₀, fun j => j.elim0⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · exact absurd hσ₀.1 (not_bounded_of_zero hb σ₀)
  have hreal := (lemma_6_4_nash k _ _ _ _ _ G game b (.binary 0) ε hv hRep hε).mpr ⟨σ₀, hσ₀⟩
  obtain ⟨hpS, -, -, hmb⟩ := hsize states actions signals rewards entries G b (.binary 0) ε
  obtain ⟨eW, uW, hpre, he, hu⟩ := G.nashSentence_prefix_positive b (.binary 0) ε hk hb
  rw [NashLayout.nashSentence_eq G b _ ε hb] at hreal hpS hmb hpre
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (by rw [hpre]; simp [he, hu]) hmb hreal
  obtain ⟨σ, hσ, hvals⟩ := nash_sound_small hv hRep hb exv hexv
  refine ⟨σ, hσ, fun j => positiveProbsAtLeast_of_valuesIn (hvals j) (range_small ?_ hsmall)⟩
  -- the exponent bound
  rw [inputSize_decisionNumbers_zero] at hpS ⊢
  set n := G.inputSize b ![ε]
  set B := Cs * (n + 3 + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hB2 : B ^ 2 ≤ Cs ^ 2 * 4 ^ (2 * es) * (n + 1) ^ (2 * es) := by
    calc B ^ 2 = Cs ^ 2 * (n + 3 + 1) ^ (2 * es) := by simp only [B]; ring
      _ ≤ Cs ^ 2 * (4 * (n + 1)) ^ (2 * es) := by gcongr; omega
      _ = Cs ^ 2 * 4 ^ (2 * es) * (n + 1) ^ (2 * es) := by rw [mul_pow]; ring
  calc (1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) * B ^ 2
      ≤ (1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) *
          (Cs ^ 2 * 4 ^ (2 * es) * (n + 1) ^ (2 * es)) := Nat.mul_le_mul_left _ hB2
    _ = u₀ := by simp only [u₀]; ring

/-- **Lemma 7.2**, `ε`-achieving case. -/
theorem lemma_7_2_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_2_achieve_stmt := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := lemma_6_4_size.2
  refine ⟨(1 + 2 * max 2 (max 3 (2 * 2 + 2)) * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hzs hε u₀ ⟨τ₀, hτ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · obtain ⟨π, hπ⟩ := hτ₀.1
    exact absurd hπ (not_bounded_of_zero hb _)
  have hreal := (lemma_6_4_achieve _ _ _ _ _ G game b θ ε hv hRep hzs hε).mpr ⟨τ₀, hτ₀⟩
  obtain ⟨hpS, -, -, hmb⟩ := hsize states actions signals rewards entries G b θ ε
  obtain ⟨eW, uW, hpre, he, hu⟩ := GameInput.thresholdSentence_prefix_positive G b θ ε hb
  rw [ThrLayout.thresholdSentence_eq G b θ ε hb] at hreal hpS hmb hpre
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (by rw [hpre]; simp [he, hu]) hmb hreal
  obtain ⟨τ, hτ, hvals⟩ := thr_sound_small hv hRep hb exv hexv
  refine ⟨τ, hτ, positiveProbsAtLeast_of_valuesIn hvals (range_small ?_ hsmall)⟩
  set B := Cs * (G.inputSize b (decisionNumbers θ ε) + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [u₀, B]
  ring

end FMS.Sec7

end
