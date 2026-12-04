module

public import FMS.Sec8.TailApprox
public import FMS.Sec8.ParityExact
public import FMS.Sec8.TailFormula

/-!
# Theorem 3.3 for liminf and limsup objectives

`liminf_transfer_approx_{nash,achieve}` and `limsup_transfer_approx_{nash,achieve}`
(Section 8.3.3): the proof of Theorem 3.3 for parity objectives
(`FMS/Sec8/TailApprox.lean`), carried out once for an arbitrary tail objective
`kind ≠ .parity` and then specialised.

The only differences from parity are in the constant `C` of the perturbation bound (Lemma 7.3).
A parity component value is `0` or `1`; a liminf or limsup component value is a reward of the
game (or `0`), so `C = 2^n` bounds it, as for the mean payoff with binary reward literals
(`abs_value_le_two_pow`, Lemmas 7.5 and 7.6 in `FMS/Sec7/SmallCandidates.lean` and
`FMS/Sec7/BestResponse.lean`). The precisions of Lemmas 7.5 and 7.6 for parity already had room
for that factor, so the constants are those of the parity proofs. Simulation invariance of the
liminf and limsup payoffs needs no premise (`TailTransfer.tailPayoff_eq_of_simulation`), so the
sentence part uses the generic exact transfer (`tail_transfer_nash`, `tail_transfer_achieve`).

* `kindValue kind game` is the rational component value of `kind` (`parityValue`,
  `liminfValue`, `limsupValue`); the payoff is the tail payoff with these values
  (`payoff_eq_tailPayoff`).
* `kind_payoff_close`: Lemma 7.3 applied to rounding, with `C` bounding the absolute rewards.
* `small_probs_*`, `small_candidates_*`, `best_response`: Lemmas 7.2, 7.5 and 7.6.
* `approx_nash`, `approx_achieve`: Theorem 3.3 (1), (2) for `kind`.

The BPR hypotheses stay explicit arguments, as for Theorem 3.3 (`FMS/Sec7/Final.lean`) and the
parity transfer (`FMS/Sec8/ParityApprox.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

namespace TailTransferApprox

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

/-! ### Component values -/

section Values

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- The rational component value of the tail objective `kind`. -/
noncomputable def kindValue (kind : TailKind) (game : Game k S A Sig) (j : Fin k)
    (l : Finset (Fin k → game.rewards)) : ℚ :=
  match kind with
  | .parity => game.parityValue j l
  | .liminf => game.liminfValue j l
  | .limsup => game.limsupValue j l

theorem payoff_eq_tailPayoff (kind : TailKind) (game : Game k S A Sig) (σ : FMProfile k A Sig)
    (j : Fin k) :
    kind.payoff game σ j = game.tailPayoff σ j (fun l => (kindValue kind game j l : ℝ)) := by
  cases kind
  · exact game.parityPayoff_eq_tailPayoff σ j
  · exact game.liminfPayoff_eq_tailPayoff σ j
  · exact game.limsupPayoff_eq_tailPayoff σ j

/-- A liminf or limsup component value is a reward or `0`; a parity value is `0` or `1`. -/
theorem abs_kindValue_le (kind : TailKind) (game : Game k S A Sig) {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : kind = .parity → 1 ≤ C) (hR : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ C) (j : Fin k)
    (l : Finset (Fin k → game.rewards)) : |(kindValue kind game j l : ℝ)| ≤ C := by
  cases kind
  · have h1 := hC1 rfl
    simp only [kindValue, Game.parityValue]
    split_ifs <;> simp [h1, hC0]
  · simp only [kindValue, Game.liminfValue]
    split_ifs with h
    · obtain ⟨r, -, hr⟩ :=
        Finset.exists_mem_eq_inf' h (fun r : Fin k → game.rewards => (r j : ℚ))
      rw [hr]
      exact hR _ (r j).2
    · simpa using hC0
  · simp only [kindValue, Game.limsupValue]
    split_ifs with h
    · obtain ⟨r, -, hr⟩ :=
        Finset.exists_mem_eq_sup' h (fun r : Fin k → game.rewards => (r j : ℚ))
      rw [hr]
      exact hR _ (r j).2
    · simpa using hC0

/-- **Lemma 7.3 for tail payoffs applied to rounding** (`payoff_close`), with `C` bounding the
absolute rewards (and `1 ≤ C` for parity). -/
theorem kind_payoff_close {u : ℕ} (hu : 2 ≤ u) (kind : TailKind) (Gm : Game k S A Sig) {C : ℝ}
    (hC0 : 0 ≤ C) (hC1 : kind = .parity → 1 ≤ C) (hR : ∀ q ∈ Gm.rewards, |(q : ℝ)| ≤ C)
    (b : Fin k → ℕ) (ρ ρ' : FMProfile k A Sig) (hρ : ρ ∈ boundedProfiles b)
    (h : ∀ j, ρ' j = ρ j ∨ ρ' j = roundStrat u (ρ j))
    (hsmall : 4 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
      (Sec7.G u ^ (2 * k) - 1) < 1) (i : Fin k) :
    |kind.payoff Gm ρ' i - kind.payoff Gm ρ i| ≤
      9 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
        (Sec7.G u ^ (2 * k) - 1) * C := by
  rw [payoff_eq_tailPayoff, payoff_eq_tailPayoff]
  choose e he hcl using fun j => exists_stratClose hu (ρ j) (ρ' j) (h j)
  set N := Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j with hN
  set D := Sec7.G u ^ (2 * k) - 1 with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith [one_le_G_pow hu (2 * k)]
  have hd : profileRdist ρ ρ' e ≤ ENNReal.ofReal D := by
    have := profileRdist_le_of_stratClose ρ ρ' e (one_le_G_pow hu 2) hcl
    rwa [← pow_mul] at this
  have hlt : profileRdist ρ ρ' e < ((4 * N : ℕ) : ENNReal)⁻¹ := by
    refine lt_of_le_of_lt hd ?_
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; simp
    · have h4N : (0 : ℝ) < ((4 * N : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h4N,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h4N), inv_eq_one_div, lt_div_iff₀ h4N]
      push_cast
      linarith
  have h73 := tail_solan Gm b ρ ρ' e _ hC0 (abs_kindValue_le kind Gm hC0 hC1 hR i) hρ he hlt i
  have hγ : (profileRdist ρ ρ' e).toReal ≤ D := ENNReal.toReal_le_of_le_ofReal hD0 hd
  have hγ' : 9 * (N : ℝ) * (profileRdist ρ ρ' e).toReal * C ≤ 9 * (N : ℝ) * D * C := by
    gcongr
  exact h73.trans hγ'

end Values

variable {k states actions signals rewards entries : ℕ}

/-! ### The evaluator -/

section Eval

variable {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}

theorem valueBounded_div {v : Finset (Fin k → game.rewards) → ℚ} (hv : ValueBounded G v)
    {s : ℚ} (hs : 1 ≤ s) : ValueBounded G (fun l => v l / s) := by
  intro l
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  obtain ⟨h1, h2⟩ := hv l
  have hs0 : 0 < s := by linarith
  rcases le_or_gt 0 (v l) with h | h
  · have : v l / s ≤ v l := div_le_self h hs
    have : 0 ≤ v l / s := div_nonneg h hs0.le
    constructor <;> linarith
  · have : v l ≤ v l / s := by rw [le_div_iff₀ hs0]; nlinarith
    have : v l / s < 0 := div_neg_of_neg_of_pos h hs0
    constructor <;> linarith

theorem kindValue_valueBounded (hRep : G.Represents game) (kind : TailKind) (j : Fin k) :
    ValueBounded G (kindValue kind game j) := by
  intro l
  obtain ⟨hR0, hR⟩ := induced_maxReward_spec G
  by_cases hk : kind = .parity
  · subst hk
    simp only [kindValue, Game.parityValue]
    split_ifs <;> constructor <;> linarith
  · have hb := abs_kindValue_le kind game (C := ((InducedApprox.maxReward G : ℚ) : ℝ))
      (by exact_mod_cast hR0) (fun h => absurd h hk) (fun q hq => by
        obtain ⟨r, rfl⟩ := (hRep.2.2.1 q).1 hq
        exact_mod_cast hR r) j l
    have hb' : |kindValue kind game j l| ≤ InducedApprox.maxReward G := by exact_mod_cast hb
    rw [abs_le] at hb'
    constructor <;> linarith [hb'.1, hb'.2]

/-- The tail evaluator on the values of `kind` divided by `s` estimates `kind.payoff / s`
within `[w, w + δ/3)`. -/
theorem kind_eval_bounds (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind)
    {b : Fin k → ℕ} {u u' : ℕ} {s δ : ℚ} (hs : 1 ≤ s)
    {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    (heval : TailSearch.Implements G game (fun j l => kindValue kind game j l / s) b u u' δ eval)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {σ : FMProfile k (Fin actions) (Fin signals)} (j : Fin k)
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    kind.payoff game σ j / s ≤ (eval σ j : ℝ) ∧
      (eval σ j : ℝ) < kind.payoff game σ j / s + (δ : ℝ) / 3 := by
  have h := tail_implements_bounds hv hRep heval hδ hδ2 j
    (valueBounded_div (kindValue_valueBounded hRep kind j) hs) hσ
  have he : game.tailPayoff σ j
      (fun l => (((fun j l => kindValue kind game j l / s) j l : ℚ) : ℝ)) =
      kind.payoff game σ j / s := by
    rw [payoff_eq_tailPayoff, ← tailPayoff_div]
    congr 1
    funext l
    push_cast
    rfl
  rw [he] at h
  exact h

end Eval

/-! ### Lemma 7.2 -/

theorem simInv_nash {kind : TailKind} (hk : kind ≠ .parity)
    (game : Game k (Fin states) (Fin actions) (Fin signals)) :
    TailTransfer.TailNash.SimInv game kind :=
  fun e i => TailTransfer.tailPayoff_eq_of_simulation game kind (fun h => absurd h hk) e i

theorem simInv_thr {kind : TailKind} (hk : kind ≠ .parity)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals)) :
    TailTransfer.TailThr.SimInv game kind :=
  fun e i => TailTransfer.tailPayoff_eq_of_simulation game kind (fun h => absurd h hk) e i

/-- **Lemma 7.2 for tail payoffs**, `ε`-Nash case. -/
theorem small_probs_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        (∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
            (ε.value : ℝ) σ) →
        ∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
            (ε.value : ℝ) σ ∧
          ∀ j, Statements.positiveProbsAtLeast (σ j)
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b ![ε] + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := tail_transfer_nash kind k
  refine ⟨(1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hε ⟨σ₀, hσ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · exact absurd hσ₀.1 (not_bounded_of_zero hb σ₀)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G b ε
  have hreal := (hcorr game hv hRep (simInv_nash hkind game)).mpr ⟨σ₀, hσ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  have heq : G.tailNashSentence kind b (.binary 0) ε =
      existsForall (GNash.matrix G b (G.tailBlock kind b) (.binary 0) ε hb) :=
    GNash.nashSentenceWith_eq G b _ _ ε hb
  rw [heq] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G (.binary 0) ε; simp only [GNash.Ew, GNash.Cw]; omega)
      (by
        simp only [GNash.Uw]
        apply Nat.succ_le_of_lt
        apply Finset.sum_pos (fun _ _ => by simp only [GNash.devW]; omega)
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)) hmb hreal
  obtain ⟨σ, hσ, hvals⟩ := nash_sound_small_with hv
    (tailBlock_correct tail_payoff_formula hv hRep kind b) (tailKind_simInvariant kind game) hb
    exv hexv
  refine ⟨σ, hσ, fun j => positiveProbsAtLeast_of_valuesIn (hvals j) (range_small ?_ hsmall)⟩
  set n := G.inputSize b ![ε]
  have hn : G.inputSize b (fun _ : Fin 1 => ε) = n := by
    simp only [n]; congr 1; funext i; fin_cases i; rfl
  rw [hn] at hpS hmb
  set B := Cs * (n + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-- **Lemma 7.2 for tail payoffs**, `ε`-achieving case. -/
theorem small_probs_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        (∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ) →
        ∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ ∧
          Statements.positiveProbsAtLeast τ
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := tail_transfer_achieve kind
  refine ⟨(1 + 2 * max 2 6 * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hε ⟨τ₀, hτ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · obtain ⟨π, hπ⟩ := hτ₀.1
    exact absurd hπ (not_bounded_of_zero hb _)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G b θ ε
  have hreal := (hcorr game hv hRep (simInv_thr hkind game)).mpr ⟨τ₀, hτ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  have heq : G.tailThresholdSentence kind b θ ε =
      existsForall (GThr.matrix G b (G.tailBlock kind b) θ ε hb) :=
    GThr.thresholdSentenceWith_eq G b _ θ ε hb
  rw [heq] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G θ ε; simp only [GThr.Ew, GThr.Cw]; omega)
      (by simp only [GThr.Uw]; omega)) hmb hreal
  obtain ⟨τ, hτ, hvals⟩ := thr_sound_small_with hv
    (tailBlock_correct tail_payoff_formula hv hRep kind b) (tailKind_simInvariant kind game) hb
    exv hexv
  refine ⟨τ, hτ, positiveProbsAtLeast_of_valuesIn hvals (range_small ?_ hsmall)⟩
  set B := Cs * (G.inputSize b (decisionNumbers θ ε) + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-! ### Lemma 7.5 -/

/-- Binary reward literals of size at most `n` have absolute value at most `2^n`. -/
theorem rewards_le_two_pow {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)} (hRep : G.Represents game)
    (hrewbin : ∀ r, ∃ q, G.reward r = InputNumber.binary q) {n : ℕ}
    (hr : ∀ r, (G.reward r).bitSize ≤ n) :
    ∀ q ∈ game.rewards, |(q : ℝ)| ≤ ((2 ^ n : ℕ) : ℝ) := by
  intro q hq
  obtain ⟨r, rfl⟩ := (hRep.2.2.1 q).1 hq
  calc |((G.reward r).value : ℝ)| ≤ 2 ^ (G.reward r).bitSize :=
        abs_value_le_two_pow _ (hrewbin r)
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (hr r)
    _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl

/-- **Lemma 7.5 for tail payoffs**, `ε`-Nash case. -/
theorem small_candidates_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) (k : ℕ)
    (hk1 : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b ![ε] + 1) ^ e ≤ u →
          (∃ σ : FMProfile k (Fin actions) (Fin signals),
            IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
              (ε.value : ℝ) σ) →
          ∃ σ : FMProfile k (Fin actions) (Fin signals),
            FMProfile.IsUBitRepresented σ u b ∧
            IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) σ := by
  obtain ⟨c₀, e₀, h72⟩ := small_probs_nash hQE hS kind hkind k hk1
  refine ⟨c₀ + 2 * k + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hrewbin hεbin hε u hu
    ⟨σ₀, hσ₀⟩
  obtain ⟨σ, hσ, hp⟩ := h72 states actions signals rewards entries G game b ε hv hRep
    hε.le ⟨σ₀, hσ₀⟩
  set n := G.inputSize b ![ε] with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, hr, hnum⟩ := inputSize_bounds G b ![ε]
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hrew := rewards_le_two_pow hRep hrewbin hr
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 0
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hC1 : kind = .parity → (1 : ℝ) ≤ (C : ℝ) := fun _ => by exact_mod_cast hC
  set σ' : FMProfile k (Fin actions) (Fin signals) := fun j => roundStrat u (σ j) with hσ'
  refine ⟨σ', fun j => roundStrat_isUBitRepresented hu2 hK (hσ.1 j) (hp j), ?_⟩
  refine ⟨fun j => roundStrat_mem (hσ.1 j), ?_⟩
  intro σ'' hσ'' j hagree
  have hρ : Function.update σ j (σ'' j) ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = j
    · subst hl; rw [Function.update_self]; exact hσ'' l
    · rw [Function.update_of_ne hl]; exact hσ.1 l
  have h1 := hσ.2 _ hρ j (fun l hl => Function.update_of_ne hl _ _)
  have h2 := kind_payoff_close hu2 kind game hC0 hC1 hrew b _ σ'' hρ (fun l => by
    by_cases hl : l = j
    · left; subst hl; rw [Function.update_self]
    · right; rw [Function.update_of_ne hl, hagree l hl]) hsmall j
  have h3 := kind_payoff_close hu2 kind game hC0 hC1 hrew b σ σ' hσ.1 (fun l => Or.inr rfl)
    hsmall j
  rw [abs_le] at h2 h3
  linarith [h2.2, h3.1]

/-- **Lemma 7.5 for tail payoffs**, `ε`-achieving case: only player 1's strategy is rounded. -/
theorem small_candidates_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
            EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
              (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            τ.IsUBitRepresented u (b 0) ∧
            EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) (θ.value : ℝ) τ := by
  obtain ⟨c₀, e₀, h72⟩ := small_probs_achieve hQE hS kind hkind
  refine ⟨c₀ + 2 * 2 + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hrewbin hεbin hε u hu
    ⟨τ₀, hτ₀⟩
  obtain ⟨τ, hτ, hp⟩ := h72 states actions signals rewards entries G game b θ ε hv hRep
    hε.le ⟨τ₀, hτ₀⟩
  set n := G.inputSize b (decisionNumbers θ ε) with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds (k := 2) hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, hr, hnum⟩ := inputSize_bounds G b (decisionNumbers θ ε)
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hrew := rewards_le_two_pow hRep hrewbin hr
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 1
  have hbig : 512 * (2 + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ 2 * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hC1 : kind = .parity → (1 : ℝ) ≤ (C : ℝ) := fun _ => by exact_mod_cast hC
  obtain ⟨π₀, hπ₀⟩ := hτ.1
  refine ⟨roundStrat u τ, roundStrat_isUBitRepresented hu2 hK (hπ₀ 0) hp, ⟨π₀, ?_⟩, ?_⟩
  · intro l
    fin_cases l
    · exact roundStrat_mem (hπ₀ 0)
    · exact hπ₀ 1
  · intro π hπ
    have hmem : ![τ, π] ∈ boundedProfiles b := by
      intro l
      fin_cases l
      · exact hπ 0
      · exact hπ 1
    have h1 := hτ.2 π hmem
    have h2 := kind_payoff_close hu2 kind game hC0 hC1 hrew b ![τ, π] ![roundStrat u τ, π] hmem
      (by
        intro l
        fin_cases l
        · exact Or.inr rfl
        · exact Or.inl rfl) hsmall 0
    rw [abs_le] at h2
    linarith [h2.1]

/-! ### Lemma 7.6 -/

/-- **Lemma 7.6 for tail payoffs**: `lemma_7_6_stmt` with `kind.payoff` in place of the
mean payoff. -/
theorem best_response (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (k : ℕ) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = kind.payoff game ρ l + θ.value) →
      0 < ε →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < kind.payoff game (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                t - ε < kind.payoff game (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), kind.payoff game (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                kind.payoff game (Function.update σ i τ) j < t + ε) := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  refine ⟨(4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) * (22000000 * 5 ^ 35) *
    5 ^ (35 * (2 * k + 6)) + 2 * k + 16, 35 * (2 * k + 6) + 1, ?_⟩
  intro states actions signals rewards entries G game b u i j σ θ t ε hv hRep hrewbin hσ ht hε
    u' hu'
  obtain ⟨hu₀, hun⟩ := BestResponse.threshold_arith hu'
  have hexp : BestResponse.smallExp k CF (G.inputSize b ![θ]) u + 3 ≤ u' := hu₀
  have hu2 : 2 ≤ u' := by omega
  have hK := exponent_room hexp
  obtain ⟨hk, hs, hsig, hbn, hr, -⟩ := inputSize_bounds G b ![θ]
  have hrew := rewards_le_two_pow hRep hrewbin hr
  have hC0 : (0 : ℝ) ≤ ((2 ^ G.inputSize b ![θ] : ℕ) : ℝ) := by positivity
  have hC1 : kind = .parity → (1 : ℝ) ≤ ((2 ^ G.inputSize b ![θ] : ℕ) : ℝ) :=
    fun _ => by exact_mod_cast Nat.one_le_two_pow
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) *
        2 ^ G.inputSize b ![θ] * 2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) ≤ 2 ^ u' := by
    simp only [Fintype.card_fin]
    have h1 := big_bound b hk hs hsig hbn
    calc 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ G.inputSize b ![θ] *
          2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊)
        = 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ G.inputSize b ![θ] *
          2 ^ G.inputSize b ![θ] * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ := by rw [pow_add]; ring
      _ ≤ 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ]) * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ u' := Nat.pow_le_pow_right (by norm_num) hun
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds
    (BestResponse.one_le_mul_two_pow_ceil hε (G.inputSize b ![θ])) hu2 hbig Nat.one_le_two_pow
  have key : ∀ up : Bool, (∃ τ ∈ boundedStrategies (b i),
      if up then t < kind.payoff game (Function.update σ i τ) j
      else kind.payoff game (Function.update σ i τ) j < t) →
      ∃ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b i) ∧
        (if up then t - ε < kind.payoff game (Function.update σ i τ) j
        else kind.payoff game (Function.update σ i τ) j < t + ε) := by
    rintro up ⟨τ, hτ, hcmp⟩
    have hb : ∀ l, 0 < b l := by
      by_contra hb
      refine not_bounded_of_zero hb (Function.update σ i τ) fun l => ?_
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    obtain ⟨τ', hτ', hpos, hcmp'⟩ :=
      GBR.exists_small_response (pay := kind.payoff game) hF hv
        (tailBlock_correct tail_payoff_formula hv hRep kind b) (tailKind_simInvariant kind game)
        (tail_uniformBounds G kind b) hb u i j σ θ t hσ ht up hτ hcmp
    refine ⟨roundStrat u' τ', roundStrat_isUBitRepresented hu2 hK hτ' hpos, ?_⟩
    have hmem : Function.update σ i τ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have h2 := kind_payoff_close hu2 kind game hC0 hC1 hrew b _
      (Function.update σ i (roundStrat u' τ')) hmem
      (fun l => by
        by_cases hl : l = i
        · subst hl; right; simp
        · left; simp [Function.update_of_ne hl]) hsmall j
    rw [abs_le] at h2
    change if up then t < kind.payoff game (Function.update σ i τ') j
      else kind.payoff game (Function.update σ i τ') j < t at hcmp'
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp' ⊢
      linarith [h2.2]
    · simp only [↓reduceIte] at hcmp' ⊢
      linarith [h2.1]
  exact ⟨key true, key false⟩

/-! ### Theorem 3.3 (1) -/

/-- **Theorem 3.3 for tail objectives**, item (1): `parity_transfer_approx_nash_stmt` for
`kind ≠ .parity` (no `HasNaturalPriorities` premise), with `kind.payoff` and `kindValue kind`. -/
theorem approx_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) :
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMProfile k (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σ u b →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals b u) ∧
      (∀ (i : Fin k) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (b i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + k.size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals b u') ∧
      ApproxSearch.profileBits actions signals b u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals b u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => kindValue kind game j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => kindValue kind game j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) → kind.payoff game σ' j ≤ kind.payoff game σ j + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    kind.payoff game σ' j ≤ kind.payoff game σ j + ε') →
              ApproxSearch.NashSucceeds eval b δ u u')) := by
  intro k hk
  obtain ⟨c5, e5, h5⟩ := small_candidates_nash hQE hS kind hkind k hk
  obtain ⟨c6, e6, h6⟩ := best_response hQE hS kind k
  refine ⟨20 + (c5 + c6) * 4 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game b ε L u u' s δ
  set C := 20 + (c5 + c6) * 4 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b ![InputNumber.binary ε] := rfl
  have hudef : u = C * (L + 1) ^ E := rfl
  have hu'def : u' = C * (L + u + 1) ^ E := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_single G b (InputNumber.binary ε)
  have hkL : k ≤ L := by omega
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ E := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hsum := strategyBits_sum_le actions signals b u (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hsum' := strategyBits_sum_le actions signals b u' (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hY6 : L + u' + 1 ≤ (L + u' + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hYe : (L + u' + 1) ^ 6 ≤ (L + u' + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 20 * (L + u' + 1) ^ E ≤ C * (L + u' + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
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
  intro hv _hanr hRep hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by have : (0 : ℚ) < s := by linarith
                               exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  refine ⟨tail_exists_implements hv hRep _ b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => kind_eval_bounds (σ := σ) hv hRep kind hs1 heval hδ hδ2 j hσ
  -- precisions
  have hε3 : (InputNumber.binary (ε / 3)).bitSize ≤ (InputNumber.binary ε).bitSize + 2 :=
    bitSize_div_three ε
  have hL3 : G.inputSize b ![InputNumber.binary (ε / 3)] ≤ L + 2 :=
    inputSize_single_le G b hε3
  have hu5 : c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + 1) ^ e5
        ≤ c5 * (4 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 4 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 4 ^ e5 ≤ 4 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary ε] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h3 : (InputNumber.binary ε).bitSize ≤ L := by omega
    have hinv : ((ε : ℝ) / 9)⁻¹ = ((((ε / 9 : ℚ) : ℝ)))⁻¹ := by push_cast; rfl
    calc c6 * (G.inputSize b ![InputNumber.binary ε] + u +
          ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (4 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 4 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ C * (L + u + 1) ^ E := poly_mono (by
          have : 4 ^ e6 ≤ 4 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c6 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  refine ⟨?_, ?_⟩
  · -- soundness: every accepted profile is an `ε`-NE
    rintro σ ⟨hσrep, hnot⟩
    refine ⟨fun i => (hσrep i).1, ?_⟩
    intro σ' hσ' j hj
    by_contra hlt
    push Not at hlt
    apply hnot
    have hσ'eq : σ' = Function.update σ j (σ' j) := by
      funext l
      by_cases hl : l = j
      · subst hl; simp
      · rw [Function.update_of_ne hl]; exact hj l hl
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game b u j j σ
      (InputNumber.binary ε) (kind.payoff game σ j + ε) ((ε : ℝ) / 9) hv hRep hrew
      (fun l _ => hσrep l)
      (Or.inr ⟨σ, j, hσrep, by simp [InputNumber.value]⟩) (by positivity)
      u' hu'6).1 ⟨σ' j, hσ' j, by rw [← hσ'eq]; exact hlt⟩
    refine ⟨j, τ, hτ, ?_⟩
    have hA := (hbd j (update_mixed hσrep j hτ)).1
    have hB := (hbd (σ := σ) j (fun l => Or.inl (hσrep l))).2
    have hdiv : kind.payoff game σ j / s + 8 * δ / 3 <
        kind.payoff game (Function.update σ j τ) j / s := by
      rw [div_add' _ _ _ hsR.ne', div_lt_div_iff_of_pos_right hsR]
      have : 8 * (δ : ℝ) / 3 * s = 8 * ε / 9 := by rw [← h3δR]; ring
      linarith
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((eval (Function.update σ j τ) j - eval σ j : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · -- completeness: an `ε'`-NE with `ε' < ε/3` gives an accepting guess
    rintro ⟨ε', hε'0, hε'lt, σ0, hσ0, hσ0nash⟩
    have hε3R : ((InputNumber.binary (ε / 3)).value : ℝ) = (ε : ℝ) / 3 := by
      simp [InputNumber.value]
    obtain ⟨σ, hσrep, hσnash⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary (ε / 3)) hv hRep hrew ⟨_, rfl⟩
      (by simp only [InputNumber.value]; positivity) u hu5
      ⟨σ0, hσ0, fun σ' h' j hj => by
        have := hσ0nash σ' h' j hj
        rw [hε3R]; linarith⟩
    refine ⟨σ, hσrep, ?_⟩
    rintro ⟨i, τ, hτ, hgt⟩
    have hle := hσnash.2 (Function.update σ i τ)
      (fun l => by
        by_cases hl : l = i
        · subst hl; simpa using hτ.1
        · rw [Function.update_of_ne hl]; exact (hσrep l).1)
      i (fun l hl => Function.update_of_ne hl _ _)
    rw [hε3R] at hle
    have hA := (hbd i (update_mixed hσrep i hτ)).2
    have hB := (hbd (σ := σ) i (fun l => Or.inl (hσrep l))).1
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((eval (Function.update σ i τ) i - eval σ i : ℚ) : ℝ) := by
      exact_mod_cast hgt
    push_cast at this
    have hdiv : kind.payoff game (Function.update σ i τ) i / s ≤
        kind.payoff game σ i / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    linarith

/-! ### Theorem 3.3 (2) -/

/-- **Theorem 3.3 for tail objectives**, item (2): `parity_transfer_approx_achieve_stmt` for
`kind ≠ .parity` (no `HasNaturalPriorities` premise), with `kind.payoff` and `kindValue kind`. -/
theorem approx_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (kind : TailKind) (hkind : kind ≠ .parity) :
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => kindValue kind game j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => kindValue kind game j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ kind.payoff game ![σ, π] 0) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ kind.payoff game ![σ, π] 0) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u')) := by
  obtain ⟨c5, e5, h5⟩ := small_candidates_achieve hQE hS kind hkind
  obtain ⟨c6, e6, h6⟩ := best_response hQE hS kind 2
  refine ⟨20 + (c5 + c6) * 8 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game b θ ε L u u' s δ
  set C := 20 + (c5 + c6) * 8 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) :=
    rfl
  have hudef : u = C * (L + 1) ^ E := rfl
  have hu'def : u' = C * (L + u + 1) ^ E := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_decision G b (InputNumber.binary θ) (InputNumber.binary ε)
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ E := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hY5 : (L + u' + 1) ^ 5 ≤ (L + u' + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 16 * (L + u' + 1) ^ E ≤ C * (L + u' + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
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
  intro hv _hanr hRep hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by
    have : (0 : ℚ) < s := by linarith
    exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  have hθs : ((θ / s : ℚ) : ℝ) = (θ : ℝ) / s := by push_cast; rfl
  refine ⟨tail_exists_implements hv hRep _ b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => kind_eval_bounds (σ := σ) hv hRep kind hs1 heval hδ hδ2 j hσ
  -- precisions
  have hL3 : G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) ≤ L + 2 := by
    have := bitSize_div_three ε
    rw [inputSize_decision]; omega
  have hu5 : c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
          (InputNumber.binary (ε / 3))) + 1) ^ e5
        ≤ c5 * (8 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 8 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 8 ^ e5 ≤ 8 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h4 : G.inputSize b ![InputNumber.binary (θ - ε)] ≤ 2 * L + 4 := by
      have := bitSize_sub_le θ ε
      rw [inputSize_single]; omega
    calc c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + u +
          ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (8 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 8 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ C * (L + u + 1) ^ E := poly_mono (by
          have : 8 ^ e6 ≤ 8 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c6 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hpair : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)},
      σ.IsUBitRepresented u (b 0) → τ.IsUBitRepresented u' (b 1) →
      ∀ i, (![σ, τ] i).IsUBitRepresented u (b i) ∨ (![σ, τ] i).IsUBitRepresented u' (b i) := by
    intro σ τ hσ hτ i
    fin_cases i
    · left; simpa using hσ
    · right; simpa using hτ
  have hadm : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)}, σ ∈ boundedStrategies (b 0) →
      τ ∈ boundedStrategies (b 1) → ![σ, τ] ∈ boundedProfiles b := by
    intro σ τ hσ hτ i
    fin_cases i
    · simpa using hσ
    · simpa using hτ
  refine ⟨?_, ?_⟩
  · -- soundness: every accepted strategy `ε`-achieves `θ`
    rintro σ ⟨hσrep, ⟨τ0, hτ0⟩, hnot⟩
    refine ⟨⟨τ0, hadm hσrep.1 hτ0⟩, ?_⟩
    intro π hπ
    by_contra hlt
    push Not at hlt
    apply hnot
    have hupd : ∀ τ : FMStrategy (Fin actions) (Fin signals),
        Function.update ![σ, π] 1 τ = ![σ, τ] := by
      intro τ
      funext i
      fin_cases i <;> simp
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game b u 1 0 ![σ, π]
      (InputNumber.binary (θ - ε)) ((θ : ℝ) - ε) ((ε : ℝ) / 9) hv hRep hrew
      (fun l hl => by
        fin_cases l
        · simpa using hσrep
        · exact absurd rfl hl)
      (Or.inl (by simp [InputNumber.value])) (by positivity)
      u' hu'6).2 ⟨π, hπ 1, by rw [hupd]; linarith⟩
    rw [hupd] at hτpay
    refine ⟨τ, hτ, ?_⟩
    have hB := (hbd 0 (hpair hσrep hτ)).2
    have hdiv : kind.payoff game ![σ, τ] 0 / s + 8 * δ / 3 < (θ : ℝ) / s := by
      rw [div_add' _ _ _ hsR.ne', div_lt_div_iff_of_pos_right hsR]
      have : 8 * (δ : ℝ) / 3 * s = 8 * ε / 9 := by rw [← h3δR]; ring
      linarith
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((θ / s - eval ![σ, τ] 0 : ℚ) : ℝ) := by
      push_cast
      rw [show ((θ : ℝ) / (s : ℝ)) = (θ : ℝ) / s from rfl]
      linarith
    exact_mod_cast this
  · -- completeness: an `ε'`-achieving strategy with `ε' < ε/3` gives an accepting guess
    rintro ⟨ε', hε'0, hε'lt, σ0, ⟨π0, hπ0⟩, hσ0⟩
    have hε3R : ((InputNumber.binary (ε / 3)).value : ℝ) = (ε : ℝ) / 3 := by
      simp [InputNumber.value]
    obtain ⟨σ, hσrep, ⟨π1, hπ1⟩, hσge⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary θ) (InputNumber.binary (ε / 3)) hv hRep hrew ⟨_, rfl⟩
      (by simp only [InputNumber.value]; positivity) u hu5
      ⟨σ0, ⟨π0, hπ0⟩, fun π hπ => by
        have := hσ0 π hπ
        rw [hε3R]; simp only [InputNumber.value]; linarith⟩
    refine ⟨σ, hσrep, ⟨π1, by simpa using hπ1 1⟩, ?_⟩
    rintro ⟨τ, hτ, hgt⟩
    have hle := hσge τ (hadm hσrep.1 hτ.1)
    rw [hε3R] at hle
    simp only [InputNumber.value] at hle
    have hA := (hbd 0 (hpair hσrep hτ)).1
    have : 7 / 3 * (δ : ℝ) < (θ : ℝ) / s - (eval ![σ, τ] 0 : ℝ) := by
      have h' := (Rat.cast_lt (K := ℝ)).mpr hgt
      rw [Rat.cast_mul, Rat.cast_sub, hθs] at h'
      have h73 : ((7 / 3 : ℚ) : ℝ) = 7 / 3 := by norm_num
      rwa [h73] at h'
    have hdiv : (θ : ℝ) / s ≤ kind.payoff game ![σ, τ] 0 / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
    linarith

end TailTransferApprox

open TailTransferApprox in
theorem liminf_transfer_approx_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.liminf_transfer_approx_nash_stmt :=
  approx_nash hQE hS .liminf (by decide)

open TailTransferApprox in
theorem liminf_transfer_approx_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.liminf_transfer_approx_achieve_stmt :=
  approx_achieve hQE hS .liminf (by decide)

open TailTransferApprox in
theorem limsup_transfer_approx_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.limsup_transfer_approx_nash_stmt :=
  approx_nash hQE hS .limsup (by decide)

open TailTransferApprox in
theorem limsup_transfer_approx_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.limsup_transfer_approx_achieve_stmt :=
  approx_achieve hQE hS .limsup (by decide)

end FMS.Sec8

end
