module

public import FMS.Sec7.ApproxCorrect
public import FMS.Sec6.ElimInit
public import FMS.Sec2.MeanPayoff

/-!
# Theorem 3.3: the approximate searches

Paper: Theorem 3.3 and its proof in Section 7.4.

The search runs Lemma 7.15 on `Gs = main2ScaledInput G s` with `s = main2Scale ε` at tolerance
`δ = ε/(3s)`, so `0 < δ < 1/2` and `3δ·s = ε`.

* **Reward scaling** (`payoff_scaled`). If `G` represents `game` and `Gs` represents `gs`, the
  induced chains of `gs` and `game` have the same transitions and durations, and the rewards of
  `gs` are those of `game` divided by `s` (`Sec6.inducedProb_eq_table`,
  `Sec6.inducedRewardMass_eq_table`), so `gs.payoff = game.payoff / s`
  (`MarkovChain.expectedMPR_div`). `gs` is zero-sum when `game` is (`isZeroSum_scaled`), and
  `Gs.Valid`, `Gs.HasANR` follow from `G.Valid`, `G.HasANR`.
* **Transfer** (`nash_scaled`, `achieves_scaled`). A `3δ`-NE of `gs` is a `3δs = ε`-NE of
  `game`; an `ε'`-NE of `game` with `ε' < ε/3` is an `ε'/s < δ`-NE of `gs`. Likewise for
  achieving `θ/s` in `gs` and `θ` in `game`.
* **Sizes.** Every scaled reward literal and `θ/s` has encoding length at most that of the
  original plus `|ε| + 4` (`bitSize_div_scale`), and `|δ| ≤ |ε| + 7`. So the scaled input length
  is at most `9(L+1)^2`, and Lemma 7.15's precisions are dominated by `u = c(L+1)^e`,
  `u' = c(L+u+1)^e` for `e ≥ 2e₁₅`, `c ≥ c₁₅ 9^{e₁₅}`.
* **Budgets.** Every `u`-bit represented strategy has an encoding fitting `u`
  (`exists_encoding_fits`), within `strategyBits` (`ApproxSearch.bitSize_le_strategyBits`).
  `strategyBits a s b v ≤ 16 Y^5` when `a, s, b, v ≤ Y` (`strategyBits_le`), and `k`, the
  alphabet sizes and the bounds are at most `L`, so the budgets are at most `20 (L+u'+1)^6`.

Lemmas 7.13 and 7.14 are premises, so the theorems are intermediate:
`theorem_3_3_nash_of`, `theorem_3_3_achieve_of`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS FMS.FOR.ExFOR MeasureTheory Filter Topology

/-! ### Scaling the rewards of a chain -/

/-- Dividing the rewards by `s` divides the expected mean-payoff ratio by `s`. -/
theorem _root_.FMS.MarkovChain.expectedMPR_div {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M M' : MarkovChain S} (hP : M'.P = M.P)
    (hd : M'.d = M.d) (s : ℝ) (hr : ∀ i j, M'.r i j = M.r i j / s) (x : S) :
    M'.expectedMPR x = M.expectedMPR x / s := by
  unfold MarkovChain.expectedMPR
  rw [M.runMeasure_congr hP, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [M.ae_tendsto_ratio x] with ω hω
  have hT : Tendsto (fun N => M'.cumReward ω N / M'.cumDuration ω N) atTop
      (𝓝 (M.MPR ω / s)) := by
    refine (hω.div_const s).congr fun N => ?_
    simp only [MarkovChain.cumReward, MarkovChain.cumDuration, hr, hd, ← Finset.sum_div]
    ring
  exact hT.liminf_eq

/-! ### The scaled game -/

section Scaled

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game gs : Game k (Fin states) (Fin actions) (Fin signals)} {s : ℚ}

theorem scaled_valid (hs : s ≠ 0) (hv : G.Valid) : (Statements.main2ScaledInput G s).Valid := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  intro r r' h
  apply hv.2.2.2
  have h' : (G.reward r).value / s = (G.reward r').value / s := h
  exact (div_left_inj₀ hs).mp h'

theorem scaled_hasANR (hanr : G.HasANR) : (Statements.main2ScaledInput G s).HasANR := hanr

theorem scaled_binary : ∀ r, ∃ q, (Statements.main2ScaledInput G s).reward r = InputNumber.binary q :=
  fun _ => ⟨_, rfl⟩

theorem scaled_reward_value (r : Fin rewards) :
    ((Statements.main2ScaledInput G s).reward r).value = (G.reward r).value / s := rfl

/-- Reward scaling: the payoffs of the scaled game are those of the original divided by `s`. -/
theorem payoff_scaled (hRep : G.Represents game)
    (hRs : (Statements.main2ScaledInput G s).Represents gs)
    (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) :
    gs.payoff σ j = game.payoff σ j / s := by
  classical
  have hP : ∀ X Y : Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals),
      gs.inducedProb σ X Y = game.inducedProb σ X Y := by
    intro X Y
    rw [Sec6.inducedProb_eq_table hRs, Sec6.inducedProb_eq_table hRep]
    rfl
  have hM : ∀ X Y : Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals),
      gs.inducedRewardMass σ j X Y = game.inducedRewardMass σ j X Y / s := by
    intro X Y
    rw [Sec6.inducedRewardMass_eq_table hRs, Sec6.inducedRewardMass_eq_table hRep,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hp : (Statements.main2ScaledInput G s).probability t = G.probability t := rfl
    have he : (Statements.main2ScaledInput G s).entry t = G.entry t := rfl
    rw [hp, he, scaled_reward_value]
    split_ifs
    · push_cast; ring
    · simp
  have hinit : gs.initState σ = game.initState σ := by
    simp only [Game.initState, hRep.1, hRep.2.1, hRs.1, hRs.2.1]
    rfl
  unfold Game.payoff
  rw [hinit]
  refine MarkovChain.expectedMPR_div (M := game.inducedChain σ j) (M' := gs.inducedChain σ j)
    ?_ ?_ s ?_ _
  · funext X Y; exact hP X Y
  · funext X Y
    change (if 0 < gs.inducedProb σ X Y then (1 : ℝ) else 0) =
      if 0 < game.inducedProb σ X Y then 1 else 0
    rw [show gs.inducedProb σ X Y = game.inducedProb σ X Y from hP X Y]
  · intro X Y
    change gs.inducedRewardMass σ j X Y / gs.inducedProb σ X Y =
      game.inducedRewardMass σ j X Y / game.inducedProb σ X Y / s
    rw [show gs.inducedProb σ X Y = game.inducedProb σ X Y from hP X Y,
      show gs.inducedRewardMass σ j X Y = game.inducedRewardMass σ j X Y / s from hM X Y]
    ring

theorem entry_probability_nonneg (hv : G.Valid) (t : Fin entries) : 0 ≤ G.probability t := by
  unfold GameInput.probability
  refine div_nonneg ?_ (hv.2.1 _ _).le
  cases h : (G.entry t).coeff with
  | zero => simp [ANRCoeff.number, InputNumber.value]
  | positive f e =>
    simp only [ANRCoeff.number, InputNumber.value]
    positivity

/-- The scaled game of a zero-sum game is zero-sum. -/
theorem isZeroSum_scaled {G : GameInput 2 states actions signals rewards entries}
    {game gs : Game 2 (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game)
    (hRs : (Statements.main2ScaledInput G s).Represents gs) (hzs : game.IsZeroSum) :
    gs.IsZeroSum := by
  classical
  intro v a c t v' hpos
  rw [Sec6.trans_eq_table hRs] at hpos
  obtain ⟨e, -, he⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ => (0 : ℝ)) (by simpa using hpos)
  split_ifs at he with hcond
  swap
  · exact absurd he (lt_irrefl _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
  have hprob : (0 : ℝ) < G.probability e := he
  have hgame : 0 < game.trans v a (Sec6.entryRewards hRep e, t, v') := by
    rw [Sec6.trans_eq_table hRep]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e' => if (G.entry e').source = v ∧
      (G.entry e').action = a ∧ (G.entry e').signal = t ∧ (G.entry e').target = v' ∧
      Sec6.entryRewards hRep e' = Sec6.entryRewards hRep e then (G.probability e' : ℝ) else 0)
      (fun e' _ => by
        split_ifs
        · exact_mod_cast entry_probability_nonneg hv e'
        · exact le_rfl) (Finset.mem_univ e))
    have hc : (G.entry e).source = v ∧ (G.entry e).action = a ∧ (G.entry e).signal = t ∧
        (G.entry e).target = v' ∧ Sec6.entryRewards hRep e = Sec6.entryRewards hRep e :=
      ⟨h1, h2, h3, h4, rfl⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact hprob
  have hz := hzs _ _ _ _ _ hgame
  rw [← h5]
  have he : (Statements.main2ScaledInput G s).entry e = G.entry e := rfl
  simp only [Sec6.entryRewards] at hz ⊢
  rw [scaled_reward_value, scaled_reward_value, he, hz]
  ring

/-- Scaling turns `η`-NE of `gs` into `ηs`-NE of `game` and back. -/
theorem nash_scaled {s : ℝ} (hs : 0 < s)
    (hpay : ∀ σ j, gs.payoff σ j = game.payoff σ j / s) (b : Fin k → ℕ) (η : ℝ)
    (σ : FMProfile k (Fin actions) (Fin signals)) :
    gs.IsEpsNashBounded b η σ ↔ game.IsEpsNashBounded b (η * s) σ := by
  unfold Game.IsEpsNashBounded Game.IsEpsNashWrt
  refine and_congr Iff.rfl (forall₂_congr fun σ' _ => forall₂_congr fun j _ => ?_)
  rw [hpay, hpay, div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]

theorem achieves_scaled {game' gs' : Game 2 (Fin states) (Fin actions) (Fin signals)}
    {s : ℝ} (hs : 0 < s)
    (hpay : ∀ σ j, gs'.payoff σ j = game'.payoff σ j / s)
    (Adm : Set (FMProfile 2 (Fin actions) (Fin signals))) (η θ : ℝ)
    (σ : FMStrategy (Fin actions) (Fin signals)) :
    gs'.EpsAchievesWrt Adm η (θ / s) σ ↔ game'.EpsAchievesWrt Adm (η * s) θ σ := by
  unfold Game.EpsAchievesWrt
  refine and_congr Iff.rfl (forall₂_congr fun π _ => ?_)
  rw [hpay, div_sub' hs.ne', div_le_div_iff_of_pos_right hs, mul_comm s η]

end Scaled

/-! ### Sizes of the scaled input -/

section Sizes

theorem main2Scale_pos {ε : ℚ} (hε : 0 < ε) : 0 < Statements.main2Scale ε := by
  unfold Statements.main2Scale
  split_ifs <;> linarith

theorem bitSize_div_scale (q ε : ℚ) (hε : 0 < ε) :
    (InputNumber.binary (q / Statements.main2Scale ε)).bitSize ≤
      (InputNumber.binary q).bitSize + (InputNumber.binary ε).bitSize + 4 := by
  unfold Statements.main2Scale
  split_ifs with h
  · rw [div_one]; omega
  · have hn : 0 < ε.num := Rat.num_pos.mpr hε
    have hb := bitSize_binary_le_of_eq (q := q / (4 * ε)) (q.num * ε.den)
      (q.den * (4 * ε.num)) (by have := q.den_ne_zero; positivity)
      (by
        conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den ε]
        have := q.den_ne_zero; have := ε.den_ne_zero
        have : (ε.num : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
        push_cast
        field_simp)
      (A := q.num.natAbs.size + ε.den.size) (B := q.den.size + 2 + ε.num.natAbs.size)
      (by
        rw [Int.natAbs_mul, pow_add]
        simpa using Nat.mul_lt_mul'' (natAbs_num_lt q) (Nat.lt_size_self ε.den))
      (by
        rw [Int.natAbs_mul, Int.natAbs_mul, pow_add, pow_add]
        have h1 := Nat.lt_size_self q.den
        have h2 := natAbs_num_lt ε
        simp only [Int.natAbs_natCast]
        have : (4 : ℤ).natAbs = 2 ^ 2 := rfl
        rw [this, ← mul_assoc]
        exact Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) h2)
    simp only [bitSize_binary_eq] at hb ⊢
    omega

theorem scaled_delta_facts {ε : ℚ} (hε : 0 < ε) :
    let s := Statements.main2Scale ε
    let δ := ε / (3 * s)
    0 < δ ∧ δ < 1/2 ∧ 3 * δ * s = ε ∧
      (InputNumber.binary δ).bitSize ≤ (InputNumber.binary ε).bitSize + 7 := by
  intro s δ
  have hs : 0 < s := main2Scale_pos hε
  refine ⟨by positivity, ?_, by simp only [δ]; field_simp, ?_⟩
  · simp only [δ, s, Statements.main2Scale]
    split_ifs with h
    · rw [div_lt_iff₀ (by norm_num)]; linarith
    · rw [div_lt_iff₀ (by push Not at h; nlinarith)]; push Not at h; nlinarith
  · simp only [δ, s, Statements.main2Scale]
    split_ifs with h
    · rw [mul_one]; have := bitSize_div_three ε; omega
    · have he : ε / (3 * (4 * ε)) = (1 : ℤ) / (12 : ℤ) := by
        push_cast; field_simp; ring
      have := bitSize_binary_le_of_eq (q := ε / (3 * (4 * ε))) 1 12 (by norm_num) he
        (A := 1) (B := 4) (by norm_num) (by norm_num)
      omega

variable {k states actions signals rewards entries : ℕ}

theorem gameSize_scaled_le (G : GameInput k states actions signals rewards entries) {ε : ℚ}
    (hε : 0 < ε) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    (Statements.main2ScaledInput G (Statements.main2Scale ε)).gameSize ≤
      G.gameSize + rewards * ((InputNumber.binary ε).bitSize + 4) := by
  have hr : ∀ r : Fin rewards,
      ((Statements.main2ScaledInput G (Statements.main2Scale ε)).reward r).bitSize ≤
        (G.reward r).bitSize + ((InputNumber.binary ε).bitSize + 4) := by
    intro r
    obtain ⟨q, hq⟩ := hrew r
    change (InputNumber.binary ((G.reward r).value / Statements.main2Scale ε)).bitSize ≤ _
    rw [hq]
    have := bitSize_div_scale q ε hε
    simp only [InputNumber.value]
    omega
  have hsum : (List.ofFn fun r =>
      ((Statements.main2ScaledInput G (Statements.main2Scale ε)).reward r).bitSize).sum ≤
      (List.ofFn fun r => (G.reward r).bitSize).sum +
        rewards * ((InputNumber.binary ε).bitSize + 4) := by
    rw [List.sum_ofFn, List.sum_ofFn]
    calc _ ≤ ∑ r : Fin rewards, ((G.reward r).bitSize + ((InputNumber.binary ε).bitSize + 4)) :=
          Finset.sum_le_sum fun r _ => hr r
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  unfold GameInput.gameSize
  exact (by
    have : (Statements.main2ScaledInput G (Statements.main2Scale ε)).precision = G.precision :=
      rfl
    rw [this]
    change _ + (List.ofFn fun r =>
      ((Statements.main2ScaledInput G (Statements.main2Scale ε)).reward r).bitSize).sum +
      (List.ofFn fun t => 1 + 2 * (1 + states.size) +
        k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize).sum ≤ _
    omega)

theorem le_gameSize (G : GameInput k states actions signals rewards entries) :
    k + actions + signals + rewards ≤ G.gameSize := by
  unfold GameInput.gameSize; omega

theorem le_boundSum (b : Fin k → ℕ) (i : Fin k) : b i ≤ (List.ofFn fun i => 1 + b i).sum := by
  rw [List.sum_ofFn]
  have := Finset.single_le_sum (f := fun i => 1 + b i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

/-- The encoding budget of one strategy is at most `16 Y^5`. -/
theorem strategyBits_le {a sg bb v Y : ℕ} (ha : a ≤ Y) (hs : sg ≤ Y) (hb : bb ≤ Y) (hv : v ≤ Y)
    (hY : 1 ≤ Y) : ApproxSearch.strategyBits a sg bb v ≤ 16 * Y ^ 5 := by
  unfold ApproxSearch.strategyBits
  have hsz : bb.size ≤ Y := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hb
  calc 2 * (1 + bb.size) + bb * sg * ((1 + a) * (1 + v) + (a + a * bb) * (2 + 2 * v))
      ≤ 2 * (2 * Y) + Y * Y * ((2 * Y) * (2 * Y) + (2 * Y * Y) * (4 * Y)) := by
        gcongr <;> nlinarith
    _ = 4 * Y + 4 * Y ^ 4 + 8 * Y ^ 5 := by ring
    _ ≤ 16 * Y ^ 5 := by
        have h1 : Y ≤ Y ^ 5 := Nat.le_self_pow (by norm_num) Y
        have h4 : Y ^ 4 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by norm_num)
        omega

theorem strategyBits_sum_le (actions signals : ℕ) (b : Fin k → ℕ) (v Y : ℕ) (ha : actions ≤ Y)
    (hs : signals ≤ Y) (hb : ∀ i, b i ≤ Y) (hv : v ≤ Y) (hk : k ≤ Y) (hY : 1 ≤ Y) :
    ∑ i, ApproxSearch.strategyBits actions signals (b i) v ≤ 16 * Y ^ 6 := by
  calc ∑ i, ApproxSearch.strategyBits actions signals (b i) v ≤ ∑ _i : Fin k, 16 * Y ^ 5 :=
        Finset.sum_le_sum fun i _ => strategyBits_le ha hs (hb i) hv hY
    _ = k * (16 * Y ^ 5) := by simp
    _ ≤ Y * (16 * Y ^ 5) := Nat.mul_le_mul_right _ hk
    _ = 16 * Y ^ 6 := by ring

/-- The precision transfer: a polynomial in a size at most `16 y^2` is dominated. -/
theorem poly_transfer {c e x y : ℕ} (hx : x + 1 ≤ 16 * y ^ 2) (hy : 1 ≤ y) :
    c * (x + 1) ^ e ≤ (20 + c * 16 ^ e) * y ^ (2 * e + 6) := by
  calc c * (x + 1) ^ e ≤ c * (16 * y ^ 2) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = c * 16 ^ e * y ^ (2 * e) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (20 + c * 16 ^ e) * y ^ (2 * e + 6) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hy (by omega))

end Sizes

theorem theorem_3_3_nash_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.theorem_3_3_nash_stmt := by
  intro k hk
  obtain ⟨c15, e15, h15⟩ := lemma_7_15_nash_of hQE hS h713 h714 k
  refine ⟨20 + c15 * 16 ^ e15, 2 * e15 + 6, ?_⟩
  intro states actions signals rewards entries G game b ε L u u' s Gs δ
  have hLdef : L = G.inputSize b ![InputNumber.binary ε] := rfl
  have hudef : u = (20 + c15 * 16 ^ e15) * (L + 1) ^ (2 * e15 + 6) := rfl
  have hu'def : u' = (20 + c15 * 16 ^ e15) * (L + u + 1) ^ (2 * e15 + 6) := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_single G b (InputNumber.binary ε)
  have hkL : k ≤ L := by omega
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ (2 * e15 + 6) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hsum := strategyBits_sum_le actions signals b u (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hsum' := strategyBits_sum_le actions signals b u' (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hY6 : L + u' + 1 ≤ (L + u' + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hYe : (L + u' + 1) ^ 6 ≤ (L + u' + 1) ^ (2 * e15 + 6) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 20 * (L + u' + 1) ^ (2 * e15 + 6) ≤
      (20 + c15 * 16 ^ e15) * (L + u' + 1) ^ (2 * e15 + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  have hksize : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have h := fun i => exists_encoding_fits (hσ i) (le_refl u)
    choose enc hfit using h
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.profileBits
    have hb := fun i => ApproxSearch.bitSize_le_strategyBits (enc i) (hσ i).1 (hfit i)
    simp only [Fintype.card_fin] at hb
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    omega
  · intro i τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.deviationBits
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simp only [Fintype.card_fin] at hb
    have := Finset.single_le_sum
      (f := fun i => ApproxSearch.strategyBits actions signals (b i) u')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · unfold ApproxSearch.profileBits
    omega
  · unfold ApproxSearch.deviationBits
    omega
  · intro hv hanr hRep hrew hε
    have hs : 0 < s := main2Scale_pos hε
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hδ : 0 < δ := (scaled_delta_facts hε).1
    have hδ2 : δ < 1 / 2 := (scaled_delta_facts hε).2.1
    have h3δ : 3 * δ * s = ε := (scaled_delta_facts hε).2.2.1
    have hδsize : (InputNumber.binary δ).bitSize ≤ (InputNumber.binary ε).bitSize + 7 :=
      (scaled_delta_facts hε).2.2.2
    have hGs : Gs.gameSize ≤ G.gameSize + rewards * ((InputNumber.binary ε).bitSize + 4) :=
      gameSize_scaled_le G hε hrew
    obtain ⟨gs, hRs⟩ := Gs.exists_represents (scaled_valid hs.ne' hv)
    refine ⟨gs, hRs, ?_⟩
    have hpay : ∀ σ j, gs.payoff σ j = game.payoff σ j / (s : ℝ) := payoff_scaled hRep hRs
    -- the scaled input length
    have hLs : Gs.inputSize b ![InputNumber.binary δ] + 1 ≤ 16 * (L + 1) ^ 2 := by
      rw [inputSize_single]
      have h2 : rewards * ((InputNumber.binary ε).bitSize + 4) ≤ L * (L + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : L * (L + 4) + 2 * L + 12 ≤ 16 * (L + 1) ^ 2 := by nlinarith
      omega
    have hu15 : c15 * (Gs.inputSize b ![InputNumber.binary δ] + 1) ^ e15 ≤ u := by
      rw [hudef]; exact poly_transfer hLs (by omega)
    have hu'15 : c15 * (Gs.inputSize b ![InputNumber.binary δ] + u + 1) ^ e15 ≤ u' := by
      rw [hu'def]
      refine poly_transfer ?_ (by omega)
      have : 16 * (L + 1) ^ 2 + u ≤ 16 * (L + u + 1) ^ 2 := by nlinarith
      omega
    obtain ⟨hex, hall⟩ := h15 states actions signals rewards entries Gs gs b δ u u'
      (scaled_valid hs.ne' hv) (scaled_hasANR hanr) hRs scaled_binary hδ hδ2 hu15 hu'15
    refine ⟨hex, fun eval heval => ?_⟩
    obtain ⟨h1, h2⟩ := hall eval heval
    have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
    refine ⟨fun σ hσ => ?_, ?_⟩
    · have := (nash_scaled hsR hpay b _ σ).mp (h1 σ hσ)
      rwa [h3δR] at this
    · rintro ⟨ε', hε'0, hε'lt, σ, hσ⟩
      refine h2 ⟨σ, (nash_scaled hsR hpay b _ σ).mpr ⟨hσ.1, fun σ' h' j hj => ?_⟩⟩
      have := hσ.2 σ' h' j hj
      have : (ε : ℝ) / 3 = δ * s := by linarith
      linarith

theorem theorem_3_3_achieve_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.theorem_3_3_achieve_stmt := by
  obtain ⟨c15, e15, h15⟩ := lemma_7_15_achieve_of hQE hS h713 h714
  refine ⟨20 + c15 * 16 ^ e15, 2 * e15 + 6, ?_⟩
  intro states actions signals rewards entries G game b θ ε L u u' s Gs δ
  have hLdef : L = G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) :=
    rfl
  have hudef : u = (20 + c15 * 16 ^ e15) * (L + 1) ^ (2 * e15 + 6) := rfl
  have hu'def : u' = (20 + c15 * 16 ^ e15) * (L + u + 1) ^ (2 * e15 + 6) := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_decision G b (InputNumber.binary θ) (InputNumber.binary ε)
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ (2 * e15 + 6) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hY5 : (L + u' + 1) ^ 5 ≤ (L + u' + 1) ^ (2 * e15 + 6) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 16 * (L + u' + 1) ^ (2 * e15 + 6) ≤
      (20 + c15 * 16 ^ e15) * (L + u' + 1) ^ (2 * e15 + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hσ (le_refl u)
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hσ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · intro τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · have := strategyBits_le (a := actions) (sg := signals) (bb := b 0) (v := u)
      (Y := L + u' + 1) (by omega) (by omega) (by have := hbL 0; omega) (by omega) (by omega)
    omega
  · have := strategyBits_le (a := actions) (sg := signals) (bb := b 1) (v := u')
      (Y := L + u' + 1) (by omega) (by omega) (by have := hbL 1; omega) (by omega) (by omega)
    omega
  · intro hv hanr hRep hzs hrew hε
    have hs : 0 < s := main2Scale_pos hε
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hδ : 0 < δ := (scaled_delta_facts hε).1
    have hδ2 : δ < 1 / 2 := (scaled_delta_facts hε).2.1
    have h3δ : 3 * δ * s = ε := (scaled_delta_facts hε).2.2.1
    have hδsize : (InputNumber.binary δ).bitSize ≤ (InputNumber.binary ε).bitSize + 7 :=
      (scaled_delta_facts hε).2.2.2
    have hθsize : (InputNumber.binary (θ / s)).bitSize ≤
        (InputNumber.binary θ).bitSize + (InputNumber.binary ε).bitSize + 4 :=
      bitSize_div_scale θ ε hε
    have hGs : Gs.gameSize ≤ G.gameSize + rewards * ((InputNumber.binary ε).bitSize + 4) :=
      gameSize_scaled_le G hε hrew
    obtain ⟨gs, hRs⟩ := Gs.exists_represents (scaled_valid hs.ne' hv)
    refine ⟨gs, hRs, ?_⟩
    have hpay : ∀ σ j, gs.payoff σ j = game.payoff σ j / (s : ℝ) := payoff_scaled hRep hRs
    have hLs : Gs.inputSize b (decisionNumbers (InputNumber.binary (θ / s))
        (InputNumber.binary δ)) + 1 ≤ 16 * (L + 1) ^ 2 := by
      rw [inputSize_decision]
      have h2 : rewards * ((InputNumber.binary ε).bitSize + 4) ≤ L * (L + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : L * (L + 4) + 2 * L + 12 ≤ 16 * (L + 1) ^ 2 := by nlinarith
      omega
    have hu15 : c15 * (Gs.inputSize b (decisionNumbers (InputNumber.binary (θ / s))
        (InputNumber.binary δ)) + 1) ^ e15 ≤ u := by
      rw [hudef]; exact poly_transfer hLs (by omega)
    have hu'15 : c15 * (Gs.inputSize b (decisionNumbers (InputNumber.binary (θ / s))
        (InputNumber.binary δ)) + u + 1) ^ e15 ≤ u' := by
      rw [hu'def]
      refine poly_transfer ?_ (by omega)
      have : 16 * (L + 1) ^ 2 + u ≤ 16 * (L + u + 1) ^ 2 := by nlinarith
      omega
    obtain ⟨hex, hall⟩ := h15 states actions signals rewards entries Gs gs b (θ / s) δ u u'
      (scaled_valid hs.ne' hv) (scaled_hasANR hanr) hRs (isZeroSum_scaled hv hRep hRs hzs)
      scaled_binary hδ hδ2 hu15 hu'15
    refine ⟨hex, fun eval heval => ?_⟩
    obtain ⟨h1, h2⟩ := hall eval heval
    have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
    have hθs : ((θ / s : ℚ) : ℝ) = (θ : ℝ) / s := by push_cast; rfl
    refine ⟨fun σ hσ => ?_, ?_⟩
    · have := h1 σ hσ
      rw [hθs, achieves_scaled hsR hpay _ _ _ σ, h3δR] at this
      exact this
    · rintro ⟨ε', hε'0, hε'lt, σ, hσ⟩
      refine h2 ⟨σ, ?_⟩
      rw [hθs, achieves_scaled hsR hpay _ _ _ σ]
      refine ⟨hσ.1, fun π hπ => ?_⟩
      have := hσ.2 π hπ
      have : (ε : ℝ) / 3 = δ * s := by linarith
      linarith

end FMS.Sec7

end
