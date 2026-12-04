module

public import FMS.Sec8.MemorylessValue
public import FMS.Sec8.MemorylessOneSided
public import FMS.Sec8.Memoryless
public import FMS.Sec7.Final

/-!
# Corollary 8.7(2): approximately optimal memoryless strategies

`corollary_8_7_approx`. The proof follows the paper,
with the following organisation.

* **Rescaling.** `G' = G.memorylessInput ε` divides the rewards by `s = 4 max 1 ε`; its represented
  game `g'` has payoffs `game.payoff / s` (`Sec7.payoff_scaled`), `E = ε/s` and `δ = E/16`.
* **Nested value run** (`MemorylessValue.lean`). An accepted run `σH` of the Corollary 8.6 search
  on `H' = G'.discountInput Q` gives `|z - val(G)/s| < 3δ₆ < δ` with `δ₆ = δ/8`. Shapley and
  Gillette are used for the original game; the absorbing game of `G'` is that of `G` rescaled.
* **One-sided searches** (`MemorylessOneSided.lean`). Soundness by Lemma 7.6 (best responses of
  the opponent), completeness by Lemma 7.5 (for the maximiser) and its swapped version
  `small_candidates_min` (for the minimiser). Opponents of memory one suffice in both directions
  (`guarantee_min_iff`, `guarantee_max_iff`, Puterman).
* **Error budget** (in units of `G'`, `E = 16δ`). Maximiser: an accepted `σ` guarantees
  `T₋ - 2δ = z - 15δ > val/s - E`; a memoryless `ε'`-optimal strategy (`ε' < ε/2`) guarantees
  `val/s - ε'/s > z - 9δ ≥ T₋ + δ`, the completeness premise. Minimiser: an accepted `π` keeps
  the payoff at most `T₊ + 2δ = z + 15δ < val/s + E`; the promise gives at most `z + 9δ ≤ T₊ + δ - 2δ`.
  The paper's budget suffices.
* **Precisions.** `u` and `u'` dominate the thresholds of Lemma 7.15 (for `H'`), Lemma 7.5 (both
  players) and Lemma 7.6, whose inputs (with the binary thresholds `z ± nδ`) have length at most
  `K (L+1)^42`.

The Gillette constant is known only under `GilletteDiscountRate`, so `cQ` is chosen by a
classical case split on that hypothesis (as in Corollary 8.6). The theorem takes the BPR
hypotheses `QuantifierEliminationBound` and `SamplePointBound` of Lemmas 7.5 and 7.6, as
Corollary 8.6 does.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec7

/-! ### Polynomial domination -/

theorem dom_u {X L K ci ei cm em : ℕ} (hX : X + 1 ≤ K * (L + 1) ^ 42) (hc : ci ≤ cm)
    (he : ei ≤ em) :
    ci * (X + 1) ^ ei ≤ (100 + cm * (K + 1) ^ em) * (L + 1) ^ (42 * em + 7) := by
  have h1 : X + 1 ≤ (K + 1) * (L + 1) ^ 42 :=
    hX.trans (Nat.mul_le_mul_right _ (by omega))
  have hb : 1 ≤ (K + 1) * (L + 1) ^ 42 := Nat.mul_pos (by omega) (by positivity)
  calc ci * (X + 1) ^ ei ≤ cm * ((K + 1) * (L + 1) ^ 42) ^ em :=
        Nat.mul_le_mul hc ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hb he))
    _ = cm * (K + 1) ^ em * (L + 1) ^ (42 * em) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (100 + cm * (K + 1) ^ em) * (L + 1) ^ (42 * em + 7) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem dom_u' {X L K ci ei cm em u : ℕ} (hX : X + 1 ≤ K * (L + 1) ^ 42) (hc : ci ≤ cm)
    (he : ei ≤ em) :
    ci * (X + u + 1) ^ ei ≤ (100 + cm * (K + 1) ^ em) * (L + u + 1) ^ (42 * em + 7) := by
  have hx : X + u + 1 ≤ (K + 1) * (L + u + 1) ^ 42 := by
    have h1 : (L + 1) ^ 42 ≤ (L + u + 1) ^ 42 := Nat.pow_le_pow_left (by omega) _
    have h2 : u ≤ (L + u + 1) ^ 42 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    have h3 := Nat.mul_le_mul_left K h1
    have h4 : (K + 1) * (L + u + 1) ^ 42 = K * (L + u + 1) ^ 42 + (L + u + 1) ^ 42 :=
      add_one_mul _ _
    omega
  have hb : 1 ≤ (K + 1) * (L + u + 1) ^ 42 := Nat.mul_pos (by omega) (by positivity)
  calc ci * (X + u + 1) ^ ei ≤ cm * ((K + 1) * (L + u + 1) ^ 42) ^ em :=
        Nat.mul_le_mul hc ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hb he))
    _ = cm * (K + 1) ^ em * (L + u + 1) ^ (42 * em) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (100 + cm * (K + 1) ^ em) * (L + u + 1) ^ (42 * em + 7) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem dom_u'' {A B L K ci ei cm em u : ℕ} (hX : A + B + 1 ≤ K * (L + 1) ^ 42) (hc : ci ≤ cm)
    (he : ei ≤ em) :
    ci * (A + u + B + 1) ^ ei ≤ (100 + cm * (K + 1) ^ em) * (L + u + 1) ^ (42 * em + 7) := by
  have := dom_u' (X := A + B) (u := u) hX hc he
  rwa [show A + B + u + 1 = A + u + B + 1 by ring] at this

/-! ### Thresholds -/

theorem bitSize_add_natMul (z δ : ℚ) (n : ℕ) (hn : n < 32) :
    (InputNumber.binary (z + n * δ)).bitSize ≤
      2 * ((InputNumber.binary z).bitSize + (InputNumber.binary δ).bitSize + 5) := by
  have h1 := bitSize_add_le z (n * δ)
  have h2 := bitSize_natMul_le n hn δ
  omega

theorem bitSize_sub_natMul (z δ : ℚ) (n : ℕ) (hn : n < 32) :
    (InputNumber.binary (z - n * δ)).bitSize ≤
      2 * ((InputNumber.binary z).bitSize + (InputNumber.binary δ).bitSize + 5) := by
  rw [sub_eq_add_neg]
  have h1 := bitSize_add_le z (-(n * δ))
  have h2 := bitSize_natMul_le n hn δ
  rw [bitSize_neg] at h1
  omega

theorem lower_sub {z ε : ℚ} :
    memorylessLower z ε - 2 * memorylessDelta ε = z - ((15 : ℕ) : ℚ) * memorylessDelta ε := by
  unfold memorylessLower; rw [memorylessDelta_eq]; push_cast; ring

theorem lower_add {z ε : ℚ} :
    memorylessLower z ε + 2 * memorylessDelta ε = z - ((11 : ℕ) : ℚ) * memorylessDelta ε := by
  unfold memorylessLower; rw [memorylessDelta_eq]; push_cast; ring

theorem upper_add {z ε : ℚ} :
    memorylessUpper z ε + memorylessDelta ε = z + ((15 : ℕ) : ℚ) * memorylessDelta ε := by
  unfold memorylessUpper; rw [memorylessDelta_eq]; push_cast; ring

theorem upper_sub {z ε : ℚ} :
    -(memorylessUpper z ε - 3 * memorylessDelta ε) =
      -(z + ((11 : ℕ) : ℚ) * memorylessDelta ε) := by
  unfold memorylessUpper; rw [memorylessDelta_eq]; push_cast; ring

/-! ### Strategies exist only with actions -/

theorem actions_pos_of_strategy {actions signals : ℕ}
    (σ : FMStrategy (Fin actions) (Fin signals)) (sg : Fin signals) : 0 < actions := by
  rcases Nat.eq_zero_or_pos actions with h | h
  · subst h
    have := (σ.act σ.m₀ sg).sum_eq_one
    simp at this
  · exact h

/-! ### Rescaling inequalities -/

theorem up_scale {S v ε D p : ℝ} (hS : 0 < S) (hε : ε = 16 * D * S) (h : v / S - 16 * D ≤ p) :
    v - ε ≤ S * p := by
  have e : v - ε = S * (v / S - 16 * D) := by rw [hε]; field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left h hS.le

theorem down_scale {S v ε D p : ℝ} (hS : 0 < S) (hε : ε = 16 * D * S) (h : p ≤ v / S + 16 * D) :
    S * p ≤ v + ε := by
  have e : v + ε = S * (v / S + 16 * D) := by rw [hε]; field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left h hS.le

theorem half_div_lt {S ε ε' D : ℝ} (hS : 0 < S) (hε : ε = 16 * D * S) (h : ε' < ε / 2) :
    ε' / S < 8 * D := by
  rw [div_lt_iff₀ hS]; rw [hε] at h; linarith

/-! ### Corollary 8.7(2) -/

/-- **Corollary 8.7**, item 2. -/
theorem corollary_8_7_approx (hQE : Hypotheses.QuantifierEliminationBound)
    (hSP : Hypotheses.SamplePointBound) : Statements.corollary_8_7_approx_stmt := by
  classical
  obtain ⟨c7, e7, h7⟩ := Sec7.lemma_7_15_nash hQE hSP 2
  obtain ⟨c5, e5, h5⟩ := Sec7.lemma_7_5_achieve hQE hSP
  obtain ⟨c5', e5', h5'⟩ := small_candidates_min hQE hSP
  obtain ⟨c6, e6, h6⟩ := Sec7.lemma_7_6 hQE hSP 2
  let C : ℕ := if hG : Hypotheses.GilletteDiscountRate then hG.rate.choose else 0
  set cQ : ℕ := C + 26 with hcQ
  set K : ℕ := 1024 * (cQ + 4) ^ 6 + 256 with hK
  set cm : ℕ := c7 + c5 + c5' + c6 with hcm
  set em : ℕ := e7 + e5 + e5' + e6 with hem
  set c : ℕ := 100 + cm * (K + 1) ^ em with hc
  set e : ℕ := 42 * em + 7 with he
  refine ⟨cQ, 7, c, e, ?_⟩
  intro states actions signals rewards entries G game ε one L G' δ δ₆ Q H' u u' val
  have hone : one = fun _ => 1 := rfl
  have hLdef : L = G.inputSize one ![InputNumber.binary ε] := rfl
  have hQdef : Q = cQ * (L + 1) ^ 7 := rfl
  have hudef : u = c * (L + 1) ^ e := rfl
  have hu'def : u' = c * (L + u + 1) ^ e := rfl
  have hδdef : δ = memorylessDelta ε := rfl
  have hδ₆def : δ₆ = zeroSumDelta δ := rfl
  have hG'def : G' = G.memorylessInput ε := rfl
  have hH'def : H' = G'.discountInput Q := rfl
  have hvaldef : val = value game := rfl
  clear_value val u' u H' Q δ₆ δ G' L
  subst hH'def
  have hsum1 : (List.ofFn fun i : Fin 2 => 1 + one i).sum = 4 := by
    rw [hone]; simp [List.ofFn_succ]
  have hLsplit : L = G.gameSize + 4 + (InputNumber.binary ε).bitSize := by
    rw [hLdef, inputSize_single, hsum1]
  have hgs := le_gameSize G
  have hgsL : G.gameSize ≤ L := by omega
  have hεL : (InputNumber.binary ε).bitSize ≤ L := by omega
  have hprecL : G.precision ≤ L := by
    have : G.precision ≤ G.gameSize := by unfold GameInput.gameSize; omega
    omega
  have hstL : states ≤ L := by
    have : states ≤ G.gameSize := by unfold GameInput.gameSize; omega
    omega
  have hL1 : L + 1 ≤ (L + 1) ^ 7 := Nat.le_self_pow (by norm_num) _
  have hQL : L + 1 ≤ Q := by
    rw [hQdef]; calc L + 1 ≤ (L + 1) ^ 7 := hL1
      _ ≤ cQ * (L + 1) ^ 7 := Nat.le_mul_of_pos_left _ (by omega)
  have hprec : G.precision ≤ 2 ^ Q + 1 := by
    have := Nat.lt_two_pow_self (n := Q); omega
  have hc100 : 100 ≤ c := by omega
  have hu1 : 1 ≤ u := by
    have : 0 < c * (L + 1) ^ e := Nat.mul_pos (by omega) (by positivity)
    omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ e := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  set Y := L + u' + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hYe : 100 * Y ^ 7 ≤ c * Y ^ e :=
    Nat.mul_le_mul hc100 (Nat.pow_le_pow_right hY1 (by omega))
  have hY5 : Y ^ 5 ≤ Y ^ 7 := Nat.pow_le_pow_right hY1 (by omega)
  have hY6 : Y ^ 6 ≤ Y ^ 7 := Nat.pow_le_pow_right hY1 (by omega)
  have hYY : Y ≤ Y ^ 6 := Nat.le_self_pow (by omega) _
  have hsum := strategyBits_sum_le actions signals one u Y (by omega) (by omega)
    (fun i => by rw [hone]; omega) (by omega) (by omega) hY1
  have hsum' := strategyBits_sum_le actions signals one u' Y (by omega) (by omega)
    (fun i => by rw [hone]; omega) (by omega) (by omega) hY1
  have hs1 := strategyBits_le (a := actions) (sg := signals) (bb := 1) (v := u) (Y := Y)
    (by omega) (by omega) (by omega) (by omega) hY1
  have hs1' := strategyBits_le (a := actions) (sg := signals) (bb := 1) (v := u') (Y := Y)
    (by omega) (by omega) (by omega) (by omega) hY1
  refine ⟨hprec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have h := fun i => exists_encoding_fits (hσ i) (le_refl u)
    choose enc hfit using h
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.profileBits
    have hb := fun i => ApproxSearch.bitSize_le_strategyBits (enc i) (hσ i).1 (hfit i)
    simp only [Fintype.card_fin] at hb
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    omega
  · intro σ hσ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hσ (le_refl u)
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hσ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · intro i τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.deviationBits
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simp only [Fintype.card_fin] at hb
    have := Finset.single_le_sum
      (f := fun i => ApproxSearch.strategyBits actions signals (one i) u')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro π hπ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hπ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hπ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · unfold ApproxSearch.profileBits
    omega
  · unfold ApproxSearch.deviationBits
    have : (2 : ℕ).size = 2 := by decide
    omega
  · omega
  · intro hSh _hMN hG hP hv hanr hRep hPI hSR hZS hrew hε
    subst hG'def hδdef hδ₆def
    set s := memorylessScale ε with hsdef
    have hs4 : (4 : ℚ) ≤ s := memorylessScale_ge_four
    have hs0 : (0 : ℚ) < s := by linarith
    have hfinj : Function.Injective (fun q : ℚ => q / s) := fun a b h =>
      (div_left_inj₀ hs0.ne').mp h
    have hv' : (G.memorylessInput ε).Valid := valid_mapRewards G hfinj hv
    have hanr' : (G.memorylessInput ε).HasANR := hanr
    have hrew' : ∀ r, ∃ q, (G.memorylessInput ε).reward r = InputNumber.binary q :=
      mapRewards_binary _ _
    obtain ⟨g', hg'⟩ := (G.memorylessInput ε).exists_represents hv'
    obtain ⟨h', hh'⟩ :=
      ((G.memorylessInput ε).discountInput Q).exists_represents (valid_discountInput _ Q hv')
    have hδ0 : 0 < memorylessDelta ε := memorylessDelta_pos hε
    have hδ64 : memorylessDelta ε ≤ 1 / 64 := memorylessDelta_le hε
    have h3δ : 0 < 3 * memorylessDelta ε := by positivity
    have h3δ' : 3 * memorylessDelta ε < 1 / 2 := by linarith
    by_cases hact : 0 < actions
    swap
    · have hno : ∀ σ : FMStrategy (Fin actions) (Fin signals), False := fun σ =>
        hact (actions_pos_of_strategy σ (G.initialSignal 0))
      refine ⟨g', h', hg', hh', ⟨fun _ _ => 0, fun σ _ _ => (hno (σ 0)).elim⟩,
        ⟨fun _ _ => 0, fun σ _ _ => (hno (σ 0)).elim⟩, ?_⟩
      intro evalH eval _ _ z runs
      exact ⟨⟨fun _ σ _ _ => (hno σ).elim, fun ⟨_, _, _, σ, _⟩ => (hno σ).elim⟩,
        ⟨fun _ π _ _ => (hno π).elim, fun ⟨_, _, _, π, _⟩ => (hno π).elim⟩⟩
    -- the nested run on `H' = G'.discountInput Q`
    have hent := entries_pos G hv hact
    have hHv := valid_discountInput (G.memorylessInput ε) Q hv'
    have hHanr : ((G.memorylessInput ε).discountInput Q).HasANR :=
      hasANR_discountInput _ Q hanr' hprec hent
    have hrewH : ∀ r, ∃ q, ((G.memorylessInput ε).discountInput Q).reward r =
        InputNumber.binary q := hrew'
    obtain ⟨h, hH⟩ := (G.discountInput Q).exists_represents (valid_discountInput G Q hv)
    set δ := memorylessDelta ε with hδ
    set δ₆ := zeroSumDelta δ with hδ₆
    have hδ₆e : δ₆ = δ / 8 := zeroSumDelta_memoryless hε
    have hδ₆0 : 0 < δ₆ := by rw [hδ₆e]; positivity
    have hδ₆3 : 0 < δ₆ / 3 := by positivity
    have hδ₆3' : δ₆ / 3 < 1 / 2 := by rw [hδ₆e]; linarith
    -- sizes
    have hbδ : (InputNumber.binary δ).bitSize ≤ L + 10 := by
      have h' : (InputNumber.binary δ).bitSize ≤ (InputNumber.binary ε).bitSize + 10 :=
        bitSize_memorylessDelta hε
      omega
    have hgG' := gameSize_memoryless_le G hε hrew
    have hrwL : rewards ≤ L := by omega
    have hgG'L : (G.memorylessInput ε).gameSize ≤ L + L * (L + 4) := by
      have := Nat.mul_le_mul hrwL (le_refl ((InputNumber.binary ε).bitSize + 4))
      have : L * ((InputNumber.binary ε).bitSize + 4) ≤ L * (L + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hP1 : (L + 1) ^ 2 ≤ (L + 1) ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hsq : L + L * (L + 4) + 4 ≤ 4 * (L + 1) ^ 2 := by
      have e1 : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
      have e2 : L * (L + 4) = L * L + 4 * L := by ring
      omega
    have hLP : L + 1 ≤ (L + 1) ^ 42 := Nat.le_self_pow (by norm_num) _
    have hK256 : 256 * (L + 1) ^ 42 ≤ K * (L + 1) ^ 42 :=
      Nat.mul_le_mul_right _ (by omega)
    set LH := ((G.memorylessInput ε).discountInput Q).inputSize one
      ![InputNumber.binary (δ₆ / 3)] with hLH
    have hLHle : LH + 1 ≤ K * (L + 1) ^ 42 := by
      have e1 : LH = ((G.memorylessInput ε).discountInput Q).gameSize + 4 +
          (InputNumber.binary (δ₆ / 3)).bitSize := by
        rw [hLH, inputSize_single, hsum1]
      have e2 := gameSize_discountInput_le' (G.memorylessInput ε) Q
      have e3 : (InputNumber.binary (δ₆ / 3)).bitSize ≤ (InputNumber.binary δ).bitSize + 8 :=
        bitSize_delta_div_three hδ0
      have e4 : (G.memorylessInput ε).gameSize + Q + 1 ≤ (cQ + 4) * (L + 1) ^ 7 := by
        have h7 : (L + 1) ^ 2 ≤ (L + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have : (cQ + 4) * (L + 1) ^ 7 = cQ * (L + 1) ^ 7 + 4 * (L + 1) ^ 7 := by ring
        rw [hQdef]; omega
      have e5 : ((G.memorylessInput ε).gameSize + Q + 1) ^ 6 ≤ (cQ + 4) ^ 6 * (L + 1) ^ 42 := by
        calc _ ≤ ((cQ + 4) * (L + 1) ^ 7) ^ 6 := Nat.pow_le_pow_left e4 _
          _ = (cQ + 4) ^ 6 * (L + 1) ^ 42 := by rw [mul_pow, ← pow_mul]
      have e7 : K * (L + 1) ^ 42 = 1024 * ((cQ + 4) ^ 6 * (L + 1) ^ 42) + 256 * (L + 1) ^ 42 := by
        rw [hK]; generalize (L + 1) ^ 42 = X; ring
      rw [e7]
      omega
    have hu7 : c7 * (LH + 1) ^ e7 ≤ u := by
      rw [hudef]; exact dom_u hLHle (by omega) (by omega)
    have hu'7 : c7 * (LH + u + 1) ^ e7 ≤ u' := by
      rw [hu'def]; exact dom_u' hLHle (by omega) (by omega)
    obtain ⟨hexH, hallH⟩ := h7 (states + entries) actions signals rewards _
      ((G.memorylessInput ε).discountInput Q) h' one (δ₆ / 3) u u'
      hHv hHanr hh' hrewH hδ₆3 hδ₆3' hu7 hu'7
    have hexE := exists_implements lemma_7_13 lemma_7_14 one u u' (3 * δ)
      hv' hanr' hg' hrew' h3δ h3δ'
    refine ⟨g', h', hg', hh', hexH, hexE, ?_⟩
    intro evalH eval hevalH heval z runs
    -- Gillette
    set lam : ℝ := ((discountHazard Q : ℚ) : ℝ) with hlam
    have hl0 : 0 < lam := hazard_pos_real Q
    have hl1 : lam < 1 := hazard_lt_one_real Q
    have hgill : |valM game - valD game lam| ≤ (2 : ℝ) ^ (-((L + 14 : ℕ) : ℤ)) := by
      refine gillette_bound game G hG hv hRep hrew hact lam (L + 14) (by omega) hl0 hl1 ?_
      refine hazard_le ?_
      have hCdef : hG.rate.choose = C := by simp [C, hG]
      rw [hCdef]
      set m := max 2 actions with hm
      set n := (states * signals ^ 2) ^ 2 with hn
      have hmL : m ≤ L + 2 := by rw [hm]; omega
      have hsg : signals ≤ L := by omega
      have hnL : n ≤ L ^ 6 := by
        rw [hn]
        calc (states * signals ^ 2) ^ 2 ≤ (L * L ^ 2) ^ 2 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul hstL (Nat.pow_le_pow_left hsg _)) _
          _ = L ^ 6 := by ring
      have hb := exponent_budget (C := C) hgsL hmL hnL
      have hQ' : (L + 14) + (G.gameSize + 3) + m * (C * n) ≤ Q := by
        have e1 : cQ * (L + 1) ^ 7 = (C + 16) * (L + 1) ^ 7 + 10 * (L + 1) ^ 7 := by
          rw [hcQ]; ring
        have e2 : 1 ≤ (L + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
        rw [hQdef]; omega
      calc (L + 14) * (zsTau G.gameSize * m ^ (C * n))
          ≤ 2 ^ (L + 14) * (2 ^ (G.gameSize + 3) * 2 ^ (m * (C * n))) :=
            Nat.mul_le_mul (Nat.lt_two_pow_self).le
              (Nat.mul_le_mul le_rfl (pow_le_two_pow_mul m _))
        _ = 2 ^ ((L + 14) + (G.gameSize + 3) + m * (C * n)) := by rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) hQ'
    have hgill2 : |valM game - valD game (discountHazard Q)| ≤ (δ₆ : ℝ) / 2 := by
      have hlow : (2 : ℚ) ^ (-((L + 10 + 3 : ℕ) : ℤ)) ≤ δ₆ := zeroSumDelta_ge hδ0 hbδ
      have h1 : (2 : ℝ) ^ (-((L + 13 : ℕ) : ℤ)) ≤ δ₆ := by
        have := (Rat.cast_le (K := ℝ)).mpr hlow
        push_cast at this ⊢
        exact this
      have h2 : (2 : ℝ) ^ (-((L + 14 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((L + 13 : ℕ) : ℤ)) / 2 := by
        rw [eq_div_iff (by norm_num), show -((L + 14 : ℕ) : ℤ) = -((L + 13 : ℕ) : ℤ) - 1 by
          push_cast; ring, zpow_sub₀ (by norm_num), zpow_one, div_mul_cancel₀ _ (by norm_num)]
      have := hgill
      rw [h2] at this
      change |valM game - valD game lam| ≤ _
      linarith
    have hveq : val = valM game := hvaldef.trans (value_eq_valM game hPI hSR hact)
    -- the value estimate of an accepted run
    have hzc : ∀ σH, runs σH → |((z σH : ℚ) : ℝ) - valM game / s| < 3 * δ₆ ∧
        (InputNumber.binary (z σH)).bitSize ≤ 3 * L + 31 := by
      intro σH hrun
      have hNE := (hallH evalH hevalH).1 σH hrun
      have e3 : (3 : ℝ) * ((δ₆ / 3 : ℚ) : ℝ) = δ₆ := by push_cast; ring
      rw [e3] at hNE
      have hup := hevalH σH 0 (fun i => Or.inl (hrun.1 i))
      have hsound := Sec7.approx_evaluator_sound 2 _ actions signals rewards _ _ h' (δ₆ / 3)
        (max u u') σH 0 (evalH σH 0) hHv hHanr hh' hrewH hδ₆3 hδ₆3' hup
      have hδc : ((δ₆ / 3 : ℚ) : ℝ) / 3 = (δ₆ : ℝ) / 9 := by push_cast; ring
      rw [hδc] at hsound
      constructor
      · exact nested_close G game h h' Q (s := s) (by linarith) hv hRep hH hh' hZS hSh hSR hact
          hδ₆0 hgill2 σH hNE (evalH σH 0) hsound.1 hsound.2
      · have hpay := payoff_scaled (s := s) hH hh' σH 0
        have hP := abs_payoff_le G game h Q hv hRep hH σH _ (abs_reward_le G game hRep hrew)
        have hgL : (2 : ℝ) ^ G.gameSize ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hgsL
        have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs4
        have hp : |h'.payoff σH 0| ≤ 2 ^ L := by
          rw [hpay, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s)]
          rw [div_le_iff₀ (by linarith)]
          calc |h.payoff σH 0| ≤ 2 ^ L := hP.trans hgL
            _ ≤ 2 ^ L * s := le_mul_of_one_le_right (by positivity) (by linarith)
        have hδ₆9 : (δ₆ : ℝ) / 9 ≤ 1 := by
          have : (δ₆ : ℝ) ≤ 1 := by
            have : δ₆ ≤ 1 := by rw [hδ₆e]; linarith
            exact_mod_cast this
          linarith
        have hw : |evalH σH 0| ≤ 2 ^ L + 1 := by
          have h1 := hsound.1
          have h2 := hsound.2
          have : |((evalH σH 0 : ℚ) : ℝ)| ≤ 2 ^ L + 1 := by
            rw [abs_le] at hp ⊢; constructor <;> linarith
          exact_mod_cast this
        have hb := bitSize_value_floorTo_le (t := valueOutputBits δ₆) hw
        have ht : valueOutputBits δ₆ ≤ L + 10 + 3 := valueOutputBits_le hδ0 hbδ
        change (InputNumber.binary (ApproxDyadic.floorTo (valueOutputBits δ₆) (evalH σH 0)).value).bitSize ≤ _
        omega
    -- an accepted run exists
    have hrunex : ∃ σH, runs σH := by
      obtain ⟨σ0, hσ0⟩ := nested_exists G game h h' Q hs0 hv hRep hH hh' hZS hSh hSR hact
      refine (hallH evalH hevalH).2 ⟨σ0, hσ0.1, fun σ' hσ' j hj => ?_⟩
      have := hσ0.2 σ' hσ' j hj
      have : (0 : ℝ) ≤ ((δ₆ / 3 : ℚ) : ℝ) := by exact_mod_cast hδ₆3.le
      linarith
    -- the threshold evaluator
    have hevb : ∀ σ π : FMStrategy (Fin actions) (Fin signals),
        (σ.IsUBitRepresented u 1 ∨ σ.IsUBitRepresented u' 1) →
        (π.IsUBitRepresented u 1 ∨ π.IsUBitRepresented u' 1) →
        g'.payoff ![σ, π] 0 ≤ (eval ![σ, π] 0 : ℝ) ∧
          (eval ![σ, π] 0 : ℝ) < g'.payoff ![σ, π] 0 + δ := by
      intro σ π hσ hπ
      have hup := heval ![σ, π] 0 (fun i => by
        fin_cases i
        · exact hσ
        · exact hπ)
      have hs := Sec7.approx_evaluator_sound 2 _ actions signals rewards _ _ g' (3 * δ)
        (max u u') ![σ, π] 0 _ hv' hanr' hg' hrew' h3δ h3δ' hup
      have e : ((3 * δ : ℚ) : ℝ) / 3 = δ := by push_cast; ring
      rw [e] at hs
      exact hs
    -- sizes of the threshold searches
    have hlog : ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ ≤ (InputNumber.binary δ).bitSize + 5 := by
      have h1 := ceil_logb_le (3 * δ) h3δ
      have e : (((3 * δ : ℚ) : ℝ) / 3) = (δ : ℝ) := by push_cast; ring
      rw [e] at h1
      have h2 := bitSize_natMul_le 3 (by norm_num) δ
      rw [Nat.cast_ofNat] at h2
      omega
    have hthr1 : ∀ x : ℚ, (InputNumber.binary x).bitSize ≤ 8 * L + 92 →
        (G.memorylessInput ε).inputSize one ![InputNumber.binary x] +
          ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ + 1 ≤ K * (L + 1) ^ 42 := by
      intro x hx
      rw [inputSize_single, hsum1]
      omega
    have hthr2 : ∀ x : ℚ, (InputNumber.binary x).bitSize ≤ 8 * L + 92 →
        (G.memorylessInput ε).inputSize one
          (decisionNumbers (InputNumber.binary x) (InputNumber.binary δ)) + 1 ≤
          K * (L + 1) ^ 42 := by
      intro x hx
      rw [inputSize_decision, hsum1]
      omega
    have hεR : (ε : ℝ) = 16 * (δ : ℝ) * (s : ℝ) := by
      have h1 : memorylessTarget ε * s = ε := memorylessTarget_mul
      rw [memorylessDelta_eq] at h1
      have : ε = 16 * δ * s := by rw [← h1]
      exact_mod_cast this
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
    have hδ1 : δ < 1 := by linarith
    have hδR0 : (0 : ℝ) < δ := by exact_mod_cast hδ0
    have hZS' : g'.IsZeroSum := isZeroSum_scaled (s := s) hv hRep hg' hZS
    have hpay : ∀ a b : FMStrategy (Fin actions) (Fin signals),
        g'.payoff ![a, b] 0 = game.payoff ![a, b] 0 / s := fun a b =>
      payoff_scaled (s := s) hRep hg' _ 0
    refine ⟨⟨fun σH σ hrun hacc => ?_, ?_⟩, ⟨fun σH π hrun hacc => ?_, ?_⟩⟩
    · -- maximiser, soundness
      obtain ⟨hzc1, hzb⟩ := hzc σH hrun
      have hθ : memorylessLower (z σH) ε - 2 * δ = z σH - ((15 : ℕ) : ℚ) * δ := lower_sub
      have hb := bitSize_sub_natMul (z σH) δ 15 (by norm_num)
      have hu6 : c6 * ((G.memorylessInput ε).inputSize (fun _ => 1)
          ![InputNumber.binary (memorylessLower (z σH) ε - 2 * δ)] + u +
          ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
        rw [hu'def, hθ]
        exact dom_u'' (hthr1 _ (by omega)) (by omega) (by omega)
      have key := max_sound (h6 states actions signals rewards entries) hv' hg' hrew' hδ0 hδ1 hu6
        (fun σ π hσ hπ => (hevb σ π (Or.inl hσ) (Or.inr hπ)).2) hacc
      have hmem := isMemoryless_of_bounded hacc.1.1
      refine ⟨hmem, (guarantee_min_iff game hP hSR hact σ hmem _).1 fun π hπ => ?_⟩
      have k1 := key π hπ
      rw [hpay, hθ] at k1
      push_cast at k1
      have hz := (abs_lt.1 hzc1).1
      have hδ₆R : (δ₆ : ℝ) = δ / 8 := by rw [hδ₆e]; push_cast; ring
      have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ0
      have hp : valM game / s - 16 * δ ≤ game.payoff ![σ, π] 0 / s := by
        rw [hδ₆R] at hz; linarith
      have := up_scale hsR hεR hp
      rw [mul_div_cancel₀ _ hsR.ne'] at this
      rw [hveq]; exact this
    · -- maximiser, completeness
      rintro ⟨ε', hε'0, hε'lt, σs, hmem, hguar⟩
      refine ⟨hrunex, fun σH hrun => ?_⟩
      obtain ⟨hzc1, hzb⟩ := hzc σH hrun
      have hθ : memorylessLower (z σH) ε + 2 * δ = z σH - ((11 : ℕ) : ℚ) * δ := lower_add
      have hb := bitSize_sub_natMul (z σH) δ 11 (by norm_num)
      have hu5 : c5 * ((G.memorylessInput ε).inputSize (fun _ => 1)
          (decisionNumbers (InputNumber.binary (memorylessLower (z σH) ε + 2 * δ))
            (InputNumber.binary δ)) + 1) ^ e5 ≤ u := by
        rw [hudef, hθ]
        exact dom_u (hthr2 _ (by omega)) (by omega) (by omega)
      have hg := (guarantee_min_iff game hP hSR hact σs hmem _).2 hguar
      refine max_complete (h5 states actions signals rewards entries) hv' hg' hZS' hrew' hδ0 hu5
        (fun σ π hσ hπ => (hevb σ π (Or.inl hσ) (Or.inr hπ)).1) (memoryless_bounded hmem)
        (fun π hπ => ?_)
      have k1 := hg π hπ
      rw [hpay]
      have hθ' : memorylessLower (z σH) ε + δ = z σH - 12 * δ := by
        unfold memorylessLower; rw [memorylessDelta_eq]; ring
      rw [hθ']
      push_cast
      have hz := (abs_lt.1 hzc1).2
      have hδ₆R : (δ₆ : ℝ) = δ / 8 := by rw [hδ₆e]; push_cast; ring
      have hh := half_div_lt hsR hεR hε'lt
      have k2 : (val - ε') / s ≤ game.payoff ![σs, π] 0 / s :=
        div_le_div_of_nonneg_right k1 hsR.le
      rw [sub_div, hveq] at k2
      rw [hδ₆R] at hz
      linarith
    · -- minimiser, soundness
      obtain ⟨hzc1, hzb⟩ := hzc σH hrun
      have hθ : memorylessUpper (z σH) ε + δ = z σH + ((15 : ℕ) : ℚ) * δ := upper_add
      have hb := bitSize_add_natMul (z σH) δ 15 (by norm_num)
      have hu6 : c6 * ((G.memorylessInput ε).inputSize (fun _ => 1)
          ![InputNumber.binary (memorylessUpper (z σH) ε + δ)] + u +
          ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
        rw [hu'def, hθ]
        exact dom_u'' (hthr1 _ (by omega)) (by omega) (by omega)
      have key := min_sound (h6 states actions signals rewards entries) hv' hg' hrew' hδ0 hδ1 hu6
        (fun σ π hσ hπ => (hevb σ π (Or.inr hσ) (Or.inl hπ)).1) hacc
      have hmem := isMemoryless_of_bounded hacc.1.1
      refine ⟨hmem, (guarantee_max_iff game hP hSR hact π hmem _).1 fun σ hσ => ?_⟩
      have k1 := key σ hσ
      rw [hpay, hθ] at k1
      push_cast at k1
      have hz := (abs_lt.1 hzc1).2
      have hδ₆R : (δ₆ : ℝ) = δ / 8 := by rw [hδ₆e]; push_cast; ring
      have hp : game.payoff ![σ, π] 0 / s ≤ valM game / s + 16 * δ := by
        rw [hδ₆R] at hz; linarith
      have := down_scale hsR hεR hp
      rw [mul_div_cancel₀ _ hsR.ne'] at this
      rw [hveq]; exact this
    · -- minimiser, completeness
      rintro ⟨ε', hε'0, hε'lt, πs, hmem, hguar⟩
      refine ⟨hrunex, fun σH hrun => ?_⟩
      obtain ⟨hzc1, hzb⟩ := hzc σH hrun
      have hθ : -(memorylessUpper (z σH) ε - 3 * δ) = -(z σH + ((11 : ℕ) : ℚ) * δ) := upper_sub
      have hb := bitSize_add_natMul (z σH) δ 11 (by norm_num)
      have hu5 : c5' * ((G.memorylessInput ε).inputSize (fun _ => 1)
          (decisionNumbers (InputNumber.binary (-(memorylessUpper (z σH) ε - 3 * δ)))
            (InputNumber.binary δ)) + 1) ^ e5' ≤ u := by
        rw [hudef, hθ]
        refine dom_u (hthr2 _ ?_) (by omega) (by omega)
        rw [bitSize_neg]; omega
      have hg := (guarantee_max_iff game hP hSR hact πs hmem _).2 hguar
      refine min_complete (h5' states actions signals rewards entries) hv' hg' hZS' hrew' hδ0 hu5
        (fun σ π hσ hπ => (hevb σ π (Or.inr hσ) (Or.inl hπ)).2) (memoryless_bounded hmem)
        (fun σ hσ => ?_)
      have k1 := hg σ hσ
      rw [hpay]
      have hθ' : memorylessUpper (z σH) ε - 2 * δ = z σH + 12 * δ := by
        unfold memorylessUpper; rw [memorylessDelta_eq]; ring
      rw [hθ']
      push_cast
      have hz := (abs_lt.1 hzc1).1
      have hδ₆R : (δ₆ : ℝ) = δ / 8 := by rw [hδ₆e]; push_cast; ring
      have hh := half_div_lt hsR hεR hε'lt
      have k2 : game.payoff ![σ, πs] 0 / s ≤ (val + ε') / s :=
        div_le_div_of_nonneg_right k1 hsR.le
      rw [add_div, hveq] at k2
      rw [hδ₆R] at hz
      linarith

end FMS.Sec8.ZeroSum

end
