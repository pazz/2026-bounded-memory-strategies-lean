module

public import FMS.Sec7.Final
public import FMS.Sec8.Public
public import FMS.Sec8.PublicSentenceProof
public import FMS.Sec8.PublicSentenceSize
public import FMS.Sec8.PublicSearchProof
public import FMS.Sec8.Safety
public import FMS.Sec8.StayInSet
public import FMS.Sec8.Quitting
public import FMS.Sec8.PublicQuitProof
public import FMS.Sec8.PublicSurvivalProof
public import FMS.Sec8.StartFamily
public import FMS.Statements.Sec8.PublicComplexity

/-!
# §8 complexity, public memory: Corollaries 8.2, 8.3, 8.5, Theorem 8.4

The mean-payoff and survival searches share the same family rounding argument.
The quitting search uses a periodic witness that fits the chosen polynomial bound.
-/

@[expose] public section

namespace FMS.Sec8

open FMS.Statements FMS.ObservedGame

open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput
open FMS.Sec8.PublicSentence FMS.Sec8.PublicNash

private theorem exists_lifted_profile {k states actions signals : ℕ} {b : Fin k → ℕ}
    (q : PublicRows (Fin states × (Fin k → Fin signals)) (fun _ : Fin k => Fin actions) b) :
    ∃ σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b)),
      σ ∈ boundedProfiles (fun _ => 1) ∧ publicStationary b σ = q.paired := by
  let σ := fun i => liftStrat i (q.paired i)
  refine ⟨σ, fun i => liftStrat_mem i (q.paired i), ?_⟩
  funext i
  have h : Function.update σ i (liftStrat i (q.paired i)) = σ := Function.update_eq_self i σ
  simpa only [h] using publicStationary_update_self σ i (q.paired i)

theorem corollary_8_2_exact : corollary_8_2_exact_stmt := by
  intro k _
  obtain ⟨C, e, hSize⟩ := public_sentence_bounds k
  refine ⟨C, e, fun states actions signals rewards entries G b ε => ?_⟩
  obtain ⟨hSize, hInt, hMatrix, hDepth⟩ := hSize G b (.binary ε)
  refine ⟨hSize, hInt, hMatrix, hDepth, ?_⟩
  intro hMDP game hValid hRep _ _ _
  rw [Sentence.realize_clearDenominators]
  by_cases hb : ∀ i, 0 < b i
  · obtain ⟨g, hg⟩ := exists_games (b := b) hValid
    rw [realize_iff_family hb hValid hg]
    constructor
    · rintro ⟨m, σ, hσ, hN⟩
      obtain ⟨q, hq⟩ := exists_paired_decode (states := states) (signals := signals) σ
      exact ⟨m, q, hq ▸ (pubNash_iff hMDP hRep hg m hσ _).mp hN⟩
    · rintro ⟨m, q, hN⟩
      obtain ⟨σ, hσ, hdecode⟩ := exists_lifted_profile q
      refine ⟨m, σ, hσ, (pubNash_iff hMDP hRep hg m hσ _).mpr ?_⟩
      rwa [hdecode]
  · rw [publicNashSentence, dite_eq_right hb]
    exact ⟨fun h => (FMS.Sec6.realize_existsForall_falsity h).elim,
      fun ⟨m, _, _⟩ => (hb fun i => Nat.zero_lt_of_lt (m i).isLt).elim⟩

private theorem sampling_bounds_aux {n : ℕ} (p : Formula n) {τ s d S : ℕ}
    (h : p.matrixBounds s d τ) (hS : p.size ≤ S) : p.matrixBounds S (S + 2) τ := by
  induction p with
  | matrix q =>
    exact ⟨q.atomCount_le_size.trans (by simp only [Formula.size] at hS; omega),
      q.degree_le_size.trans (by simp only [Formula.size] at hS; omega), h.2.2⟩
  | block q w body ih =>
    exact ih h (by simp only [Formula.size] at hS; omega)

theorem corollary_8_2_exact_sample : corollary_8_2_exact_sample_stmt := by
  classical
  intro k _
  obtain ⟨C, e, hSize⟩ := public_sentence_bounds k
  let D := if h : Hypotheses.AlgebraicFormulaSampling then (h.sample 1).choose else 0
  refine ⟨(3 * C + 2) ^ D, e * D, ?_⟩
  intro states actions signals rewards entries G b hb ε
  constructor
  · intro hSample hTrue
    let p := G.publicNashCompanion b hb (.binary ε)
    let L := G.inputSize b ![InputNumber.binary ε]
    let n := 0 + G.publicNashExWidth b hb (.binary ε)
    let B := C * (L + 1) ^ e
    obtain ⟨hSz, _, hMB, _⟩ := hSize G b (.binary ε)
    rw [publicNashSentence_eq _ _ hb] at hSz hMB hTrue
    change ∃ a, p.realize (Fin.append Fin.elim0 a) at hTrue
    change 1 + _ + p.clearDenominators.size ≤ B at hSz
    have hMB' : p.clearDenominators.matrixBounds B (max 3 (2 * k + 2)) B := hMB
    have hpref : p.clearDenominators.prefixBlocks.length ≤ 1 := by
      rw [Formula.prefixBlocks_clearDenominators]
      exact le_rfl
    obtain ⟨a, ha⟩ := hTrue
    have hExists : ∃ v, p.clearDenominators.realize v :=
      ⟨_, (p.realize_clearDenominators _).mpr ha⟩
    have hD : D = (hSample.sample 1).choose := dif_pos hSample
    obtain ⟨w, v, hDec, hReal, hBits⟩ := (hSample.sample 1).choose_spec.2 n B
      p.clearDenominators hpref (sampling_bounds_aux _ hMB' le_rfl) hExists
    refine ⟨w, v, hDec, (p.realize_clearDenominators _).mp hReal, hBits.trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    rw [← hD]
    have hn : n ≤ B := by dsimp only [n]; omega
    have hsum : n + p.clearDenominators.size + B + 2 ≤ (3 * C + 2) * (L + 1) ^ e := by
      have hOne : 1 ≤ (L + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hSize' : p.clearDenominators.size ≤ B := by omega
      rw [Nat.add_mul, Nat.mul_assoc]
      change n + p.clearDenominators.size + B + 2 ≤ 3 * B + 2 * (L + 1) ^ e
      omega
    calc
      _ ≤ ((3 * C + 2) * (L + 1) ^ e) ^ D := Nat.pow_le_pow_left hsum _
      _ = _ := by rw [mul_pow, ← pow_mul]
  · intro hMDP game hValid hRep _ _ _ v hv
    obtain ⟨g, hg⟩ := exists_games (b := b) hValid
    obtain ⟨m, σ, hσ, hSel, hRow, hN⟩ :=
      decode_matrix hValid hg _ (decode_companion_matrix v hv)
    exact ⟨m, σ, hσ, hSel, hRow, exists_paired_decode σ, (pubNash_iff hMDP hRep hg m hσ _).mp hN⟩

open FMS.Sec6 FMS.Sec7 FMS.Sec8.PublicSearchProof


/-- Lemma 6.5 gives an equilibrium of the whole expansion family with controlled
positive action probabilities. Each memory-update row has one entry, of mass one. -/
private theorem public_family_small (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (δ : InputNumber),
      let N := publicStates k states signals b
      let A := publicActions actions b
      let u₀ := c * (G.inputSize b (fun _ : Fin 1 => δ) + 1) ^ e
      ∀ (g : Modes b → Game k (Fin N) (Fin A) (Fin N)),
        (∀ m, (G.publicInput b m).Represents (g m)) → G.Valid →
        (∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          σ ∈ boundedProfiles (fun _ => 1) ∧
            PubNash (states := states) (actions := actions) (signals := signals) (b := b)
              g m σ (δ.value : ℝ)) →
        ∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          σ ∈ boundedProfiles (fun _ => 1) ∧
            PubNash (states := states) (actions := actions) (signals := signals) (b := b)
              g m σ (δ.value : ℝ) ∧
            ∀ i, positiveProbsAtLeast (σ i) ((2 : ℝ) ^ 2 ^ u₀)⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨C, e, hsize⟩ := public_sentence_bounds k
  let D := max 3 (2 * k + 2)
  let K := 1 + 2 * max 2 D * CF ^ 2
  refine ⟨K * C ^ 2, 2 * e, ?_⟩
  intro states actions signals rewards entries G b δ N A u₀ g hg hv hN
  obtain ⟨m₀, σ₀, hσ₀, hN₀⟩ := hN
  have hb (i : Fin k) : 0 < b i := Nat.zero_lt_of_lt (m₀ i).isLt
  have hreal := (realize_iff_family hb hv hg).mpr ⟨m₀, σ₀, hσ₀, hN₀⟩
  obtain ⟨hSz, _, hmb, _⟩ := hsize G b δ
  obtain ⟨eW, uW, hpre, he, hu⟩ := G.publicNashSentence_prefix_positive b δ hk hb
  rw [publicNashSentence, dite_eq_left hb] at hreal hSz hmb hpre
  obtain ⟨x, hx, hsmall⟩ := small_existsForall hF (G.publicNashMatrix b hb δ)
    (by rw [hpre]; simp [he, hu]) hmb hreal
  obtain ⟨m, σ, hσ, _, hRow, hNash⟩ := decode_matrix hv hg x hx
  refine ⟨m, σ, hσ, hNash, fun i => ?_⟩
  let L := G.inputSize b (fun _ : Fin 1 => δ)
  let B := C * (L + 1) ^ e
  have hPow : witnessExponent CF D B
      [(.ex, G.publicNashExWidth b hb δ), (.all, publicNashUnivWidth k states actions signals b)] ≤
      2 ^ u₀ := by
    have hEU : G.publicNashExWidth b hb δ + publicNashUnivWidth k states actions signals b ≤ B := by
      have := (existsForall (G.publicNashMatrix b hb δ)).clearDenominators.boundVarCount_le_size
      simp only [Formula.boundVarCount_clearDenominators, existsForall, Formula.boundVarCount,
        add_zero] at this
      exact this.trans hSz
    refine (witnessExponent_le CF D B _ _ B le_rfl hEU).trans ?_
    have hEq : K * B ^ 2 = u₀ := by
      change K * (C * (L + 1) ^ e) ^ 2 = (K * C ^ 2) * (L + 1) ^ (2 * e)
      rw [mul_pow, ← pow_mul, Nat.mul_comm e 2, Nat.mul_assoc]
    rw [hEq]
  have hRange := range_small hPow hsmall
  have hcard : Fintype.card (σ i).Mem ≤ 1 := hσ i
  have hMem := Fintype.card_le_one_iff.mp hcard
  constructor
  · intro mem s a ha
    rw [hMem mem (σ i).m₀, hRow] at ha ⊢
    rcases hRange _ ⟨_, rfl⟩ with hzero | hlow
    · linarith
    · rwa [abs_of_pos ha] at hlow
  · intro mem s a next _
    have hOne : (σ i).up mem s a next = 1 := by
      have h := ((σ i).up mem s a).sum_eq_one
      rw [← h, Finset.sum_eq_single next]
      · intro m _ hm
        exact (hm (hMem m next)).elim
      · simp
    rw [hOne]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

/-- Round all rows of a small-probability witness, preserving the payoff bound
uniformly over the family's starts and unilateral deviations. -/
private theorem round_family_at {k S A Sig R E n u u₀ : ℕ} {b : Fin k → ℕ}
    {inputs : Modes b → GameInput k S A Sig R E}
    {g : Modes b → Game k (Fin S) (Fin A) (Fin Sig)}
    {δ : ℚ} (hδ : 0 < δ)
    (hSize : ∀ m, (inputs m).inputSize (PublicSearch.one k) ![InputNumber.binary δ] ≤ n)
    (hRep : ∀ m, (inputs m).Represents (g m))
    (hbin : ∀ m r, ∃ q, (inputs m).reward r = .binary q)
    (huK : u₀ + 3 ≤ u) (hun : 9 + (2 * k + 4) * n ≤ u)
    (m : Modes b) (σ : FMProfile k (Fin A) (Fin Sig))
    (hσ : σ ∈ boundedProfiles (PublicSearch.one k))
    (hNash : StartFamily.FamilyNash g m σ (δ : ℝ))
    (hp : ∀ i, positiveProbsAtLeast (σ i) ((2 : ℝ) ^ 2 ^ u₀)⁻¹) :
    ∃ σ' : FMProfile k (Fin A) (Fin Sig),
      FMProfile.IsUBitRepresented σ' u (PublicSearch.one k) ∧
      StartFamily.FamilyNash g m σ' (2 * (δ : ℝ)) := by
  classical
  let ν := InputNumber.binary δ
  have hu2 : 2 ≤ u := by omega
  have mem_update {ρ : FMProfile k (Fin A) (Fin Sig)}
      (hρ : ρ ∈ boundedProfiles (PublicSearch.one k)) (i : Fin k)
      {τ : FMStrategy (Fin A) (Fin Sig)} (hτ : τ ∈ boundedStrategies 1) :
      Function.update ρ i τ ∈ boundedProfiles (PublicSearch.one k) := by
    intro j
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using hτ
    · rw [Function.update_of_ne h]; exact hρ j
  let σ' : FMProfile k (Fin A) (Fin Sig) := fun j => roundStrat u (σ j)
  refine ⟨σ', fun j => roundStrat_isUBitRepresented hu2 (exponent_room huK) (hσ j) (hp j), ?_⟩
  let C := 2 ^ n
  let D := Fintype.card (Fin S) * Fintype.card (Fin Sig) ^ k * ∏ _ : Fin k, (1 : ℕ)
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have herr (m₁ : Modes b) :
      (∀ q ∈ (g m₁).rewards, |(q : ℝ)| ≤ C) ∧
      4 * (D : ℝ) * (FMS.Sec7.G u ^ (2 * k) - 1) < 1 ∧
      18 * (D : ℝ) * (FMS.Sec7.G u ^ (2 * k) - 1) * C ≤ (δ : ℝ) := by
    let I := inputs m₁
    have hnI : I.inputSize (PublicSearch.one k) ![ν] ≤ n := hSize m₁
    obtain ⟨hkI, hsI, hsigI, hbI, hrI, hnumI⟩ := inputSize_bounds I (PublicSearch.one k) ![ν]
    have hrew : ∀ q ∈ (g m₁).rewards, |(q : ℝ)| ≤ C := by
      intro q hq
      obtain ⟨r, rfl⟩ := ((hRep m₁).2.2.1 q).mp hq
      calc
        |((I.reward r).value : ℝ)| ≤ 2 ^ (I.reward r).bitSize :=
          abs_value_le_two_pow _ (hbin m₁ r)
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ((hrI r).trans hnI)
        _ = C := by simp [C]
    have hδn : 1 ≤ (δ : ℝ) * 2 ^ n := by
      have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ.le
      calc
        1 ≤ (δ : ℝ) * 2 ^ ν.bitSize := one_le_value_mul_two_pow ν ⟨δ, rfl⟩ hδ
        _ ≤ (δ : ℝ) * 2 ^ n := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) ((hnumI 0).trans hnI)) hδR
    have hbig : 512 * (k + 1) * (D + 1) * C * 2 ^ n ≤ 2 ^ u := by
      simp only [D, Fintype.card_fin, C]
      exact (big_bound (PublicSearch.one k) (hkI.trans hnI) (hsI.trans hnI)
        (hsigI.trans hnI) (fun j => (hbI j).trans hnI)).trans
          (Nat.pow_le_pow_right (by norm_num) hun)
    exact ⟨hrew, rounding_error_bounds hδn hu2 hbig hC⟩
  intro i m' τ hτ
  let m₁ := Function.update m i m'
  have hσ' : σ' ∈ boundedProfiles (PublicSearch.one k) := fun j => roundStrat_mem (hσ j)
  have hOld := hNash i m' τ hτ
  have hDev := payoff_close hu2 (g m₁) C hC (herr m₁).1 (PublicSearch.one k)
    (Function.update σ i τ) (Function.update σ' i τ)
    (mem_update hσ i hτ) (mem_update hσ' i hτ)
    (fun j => by
      by_cases h : j = i
      · subst j; left; simp only [Function.update_self]
      · right; simp only [Function.update_of_ne h, σ']) (herr m₁).2.1 i
  have hBase := payoff_close hu2 (g m) C hC (herr m).1 (PublicSearch.one k)
    σ σ' hσ hσ' (fun _ => Or.inr rfl) (herr m).2.1 i
  rw [abs_le] at hDev hBase
  have hError := (herr m).2.2
  dsimp only [m₁] at hDev
  change (g (Function.update m i m')).payoff (Function.update σ i τ) i ≤
    (g m).payoff σ i + (δ : ℝ) at hOld
  change 18 * (↑(Fintype.card (Fin S) * Fintype.card (Fin Sig) ^ k *
    ∏ j, PublicSearch.one k j) : ℝ) * (FMS.Sec7.G u ^ (2 * k) - 1) * C ≤ δ at hError
  linarith only [hOld, hError, hDev.2, hBase.1]

/-- The small-probability and rounding argument for a public Nash witness. The bound must
work simultaneously for the candidate start and all unilateral changes of initial modes. -/
private theorem rounded_public_family (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let s := main2Scale ε
      let δ := ε / (3 * s)
      let N := publicStates k states signals b
      let A := publicActions actions b
      ∀ (g : Modes b → Game k (Fin N) (Fin A) (Fin N)),
        (∀ m, ((G.publicInput b m).mapRewards (· / s)).Represents (g m)) →
        G.Valid → (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
        ∀ u, c * (L + 1) ^ e ≤ u →
        (∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          σ ∈ boundedProfiles (fun _ => 1) ∧
            PubNash (states := states) (actions := actions) (signals := signals) (b := b)
              g m σ (δ : ℝ)) →
        ∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          FMProfile.IsUBitRepresented σ u (PublicSearch.one k) ∧
            PubNash (states := states) (actions := actions) (signals := signals) (b := b)
              g m σ (2 * (δ : ℝ)) := by
  obtain ⟨c₀, e₀, hSmall⟩ := public_family_small hQE hS k hk
  let K := 13 * (k + 3) * 3 + 2 * k + 6
  let d := 2 * (3 * k + 2) + (k + 1) * (2 * k + 1)
  let K' := K * 16 ^ d + 1
  refine ⟨(c₀ + 2 * k + 16) * K' ^ (e₀ + 1), (2 * d) * (e₀ + 1), ?_⟩
  intro states actions signals rewards entries G b ε L s δ N A g hg hv hbin hε u hu hWitness
  classical
  let H := G.mapRewards (· / s)
  have hs := main2Scale_pos hε
  have hv' : H.Valid := scaled_valid hs.ne' hv
  have hHg (m : Modes b) : (H.publicInput b m).Represents (g m) := hg m
  have hδ := (scaled_delta_facts hε).1
  have hδsize : (InputNumber.binary δ).bitSize ≤ (InputNumber.binary ε).bitSize + 7 :=
    (scaled_delta_facts hε).2.2.2
  have hSizeG := gameSize_scaled_le G hε hbin
  let L' := H.inputSize b ![InputNumber.binary δ]
  have hL : L' + 1 ≤ 16 * (L + 1) ^ 2 := by
    have hL₀ : L = _ := inputSize_single G b (.binary ε)
    have hG : G.gameSize ≤ L := by omega
    have hNum : (InputNumber.binary ε).bitSize ≤ L := by omega
    have hR : rewards ≤ L := by have := le_gameSize G; omega
    have hMul := Nat.mul_le_mul hR (show (InputNumber.binary ε).bitSize + 4 ≤ L + 4 by omega)
    have hG' : H.gameSize ≤ G.gameSize + rewards * ((InputNumber.binary ε).bitSize + 4) := hSizeG
    have hU : (List.ofFn fun i => 1 + b i).sum ≤ L := by omega
    have hL' : L' + 1 ≤ 2 * L + L * (L + 4) + 8 := by
      dsimp only [L']
      rw [inputSize_single]
      omega
    exact hL'.trans (by nlinarith)
  let n := K * 16 ^ d * (L + 1) ^ (2 * d)
  let ν := InputNumber.binary δ
  have hGsize (m : Modes b) : (H.publicInput b m).inputSize (PublicSearch.one k) ![ν] ≤ n := by
    have hBound := public_expansion_size H b m ν
    rw [inputSize_decisionNumbers_zero] at hBound
    have hn : K * (L' + 1) ^ d ≤ n := by
      refine (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hL d)).trans_eq ?_
      dsimp only [n]
      rw [mul_pow, ← pow_mul, Nat.mul_assoc]
    have heq : (fun _ : Fin 1 => ν) = ![ν] := by
      funext i
      fin_cases i
      rfl
    dsimp only at hBound
    rw [heq] at hBound
    have hI := hBound.trans hn
    change (H.publicInput b m).inputSize (PublicSearch.one k) ![ν] + 3 + _ + 1 ≤ n at hI
    omega
  have hLn : L' ≤ n := by
    have hd : 1 ≤ d := by dsimp only [d]; omega
    have hK : 1 ≤ K := by dsimp only [K]; omega
    calc
      L' ≤ 16 * (L + 1) ^ 2 := by omega
      _ ≤ (16 * (L + 1) ^ 2) ^ d := Nat.le_self_pow (by omega) _
      _ ≤ K * (16 * (L + 1) ^ 2) ^ d := Nat.le_mul_of_pos_left _ hK
      _ = n := by dsimp only [n]; rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  have hn' : n + 1 ≤ K' * (L + 1) ^ (2 * d) := by
    let M := (L + 1) ^ (2 * d)
    change K * 16 ^ d * M + 1 ≤ (K * 16 ^ d + 1) * M
    rw [Nat.add_mul (K * 16 ^ d) 1 M, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _
  have hu'' : (c₀ + 2 * k + 16) * (n + 1) ^ (e₀ + 1) ≤ u := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _))
    rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
    exact hu
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu''
  let u₀ := c₀ * (L' + 1) ^ e₀
  have huK : u₀ + 3 ≤ u := by
    have h := Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (show L' + 1 ≤ n + 1 by omega) e₀)
    exact (Nat.add_le_add_right h 3).trans hu₀
  have hu2 : 2 ≤ u := by omega
  obtain ⟨m, σ, hσ, hNash, hp⟩ := hSmall H b ν g hHg hv' hWitness
  obtain ⟨σ', hRep', hN'⟩ := round_family_at (inputs := fun m => H.publicInput b m)
    hδ hGsize hHg (fun _ _ => ⟨_, rfl⟩) huK hun m σ hσ hNash hp
  exact ⟨m, σ', hRep', hN'⟩

/-- Mean-payoff search at any precision above the rounding threshold. -/
private theorem mean_search_at (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ)
      (ε : ℚ) (u u' : ℕ),
      c * (G.inputSize b ![InputNumber.binary ε] + 1) ^ e ≤ u → 2 ≤ u' →
      let δ := ε / (3 * main2Scale ε)
      let N := publicStates k states signals b
      let A := publicActions actions b
      let inputs := fun m => (G.publicInput b m).mapRewards (· / main2Scale ε)
      Hypotheses.FiniteAverageMDP → G.Valid → G.HasANR → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
      ∃ games : Modes b → Game k (Fin N) (Fin A) (Fin N),
        (∀ m, (inputs m).Represents (games m)) ∧
        (∃ eval, PublicSearch.Implements inputs games u u' δ eval) ∧
        ∀ eval, PublicSearch.Implements inputs games u u' δ eval →
          (∀ m σ, PublicSearch.NashAccepts eval δ u u' m σ →
            (∃ q, PublicRows.paired q = publicStationary b σ) ∧
            game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
              (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
              (ε : ℝ) (publicStationary b σ)) ∧
          ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
              ∃ (m : Modes b) (q : PublicRows (Fin states × (Fin k → Fin signals))
                (fun _ : Fin k => Fin actions) b),
                game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                  (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
                  ε' q.paired) → PublicSearch.NashSucceeds eval δ u u') := by
  classical
  obtain ⟨c₀, e₀, hRound⟩ := rounded_public_family hQE hS k hk
  refine ⟨c₀, e₀, ?_⟩
  intro states actions signals rewards entries G game b ε u u' hu₀ hu'
  dsimp only
  intro hMDP hV hANR hRep hBin hε
  let s := main2Scale ε
  let δ := ε / (3 * s)
  let inputs := fun m => (G.publicInput b m).mapRewards (· / s)
  have hs : 0 < s := main2Scale_pos hε
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨hδ, hδ₂, hErr, _⟩ := scaled_delta_facts hε
  have hErrR : 3 * (δ : ℝ) * (s : ℝ) = ε := by exact_mod_cast hErr
  have hV' (m : Modes b) : (inputs m).Valid := scaled_valid hs.ne' (valid_publicInput G b m hV)
  have hANR' (m : Modes b) : (inputs m).HasANR := hasANR_publicInput G b m hANR
  obtain ⟨g, hg⟩ := exists_games (b := b) hV
  have hgs (m : Modes b) := exists_represents (inputs m) (hV' m)
  let gs := fun m => (hgs m).choose
  have hRep' (m : Modes b) : (inputs m).Represents (gs m) := (hgs m).choose_spec
  have hBin' (m : Modes b) (r : Fin rewards) :
      ∃ q, (inputs m).reward r = InputNumber.binary q := ⟨_, rfl⟩
  refine ⟨gs, hRep', exists_evaluator hV' hANR' hRep' hBin' hδ hδ₂, ?_⟩
  intro eval heval
  constructor
  · intro m σ hσ
    refine ⟨exists_paired_decode σ, ?_⟩
    rw [← hErrR]
    exact mean_payoff_sound hMDP hRep hg hRep' hV' hANR' hs hδ hδ₂ hu' heval m σ hσ
  · rintro ⟨ε', -, hε', m, q, hN⟩
    obtain ⟨σ, hσ, hDecode⟩ := exists_lifted_profile q
    have hPub : PubNash (states := states) (actions := actions) (signals := signals) (b := b) g m σ ε' :=
      (pubNash_iff hMDP hRep hg m hσ _).mpr (hDecode.symm ▸ hN)
    have hScaled : PubNash (states := states) (actions := actions) (signals := signals) (b := b)
        gs m σ (δ : ℝ) := by
      intro i m' τ hτ
      rw [payoff_scaled (hg _) (hRep' _), payoff_scaled (hg _) (hRep' _)]
      have hh := hPub i m' τ hτ
      have hε's : ε' ≤ (δ : ℝ) * s := by linarith
      apply (div_le_iff₀ hsR).2
      rw [add_mul, div_mul_cancel₀ _ hsR.ne']
      exact hh.trans (add_le_add_right hε's _)
    obtain ⟨m', σ', hBits, hRegret⟩ := hRound G b ε gs hRep' hV hBin hε u hu₀
      ⟨m, σ, hσ, hScaled⟩
    exact ⟨m', σ', accepts_of_family_regret hV' hANR' hRep' hBin' hδ hδ₂ heval m' hBits hRegret⟩

theorem corollary_8_2_approx (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) : corollary_8_2_approx_stmt := by
  classical
  intro k hk
  obtain ⟨c₀, e₀, hSearch⟩ := mean_search_at hQE hS k hk
  let c := max 21 c₀
  let e := max ((2 * k + 2) * 6) e₀
  refine ⟨c, e, ?_⟩
  intro states actions signals rewards entries G game b ε
  dsimp only
  let L := G.inputSize b ![InputNumber.binary ε]
  let u := c * (L + 1) ^ e
  let u' := c * (L + u + 1) ^ e
  have hu : u ≤ u' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hu' : 2 ≤ u' := by
    have hc : 21 ≤ c := le_max_left _ _
    exact (by omega : 2 ≤ c).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hbgt := budget_poly G b (.binary ε) hu
  have hbgt' : 21 * (L + u' + 1) ^ ((2 * k + 2) * 6) ≤ c * (L + u' + 1) ^ e :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨profile_encoding u, deviation_encoding hk u', hbgt.1.trans hbgt', hbgt.2.trans hbgt', ?_⟩
  intro hMDP hV hANR hRep _ _ hBin hε
  have hu₀ : c₀ * (L + 1) ^ e₀ ≤ u :=
    Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  exact hSearch G game b ε u u' hu₀ hu' hMDP hV hANR hRep hBin hε

/-- A common scale bounds the table length and the induced-chain dimension for
every initial-mode vector of the scaled survival expansion. -/
private theorem survival_size_poly {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (safe : Fin k → Fin states → Bool) (ε : ℚ) (hε : 0 < ε) (m : Modes b) :
    let L := G.inputSize b ![InputNumber.binary ε]
    let s := main2Scale ε
    let δ := ε / (3 * s)
    let N := publicStates k states signals b
    let E := publicEntries k signals entries b
    let I := ((G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)).mapRewards (· / s)
    let K := 13 * (k + 3) * 3 + 2 * k + 6
    let d := 2 * (3 * k + 2) + (k + 1) * (2 * k + 1)
    let Q := 2 ^ k
    let C := (k + 3) * (Q + 4) * (2 * Q + 16) + 15 + Q + 2 * k + 12
    I.inputSize (PublicSearch.one k) (decisionNumbers (.binary 0) (.binary δ)) +
        stateCount (states := survivalStates k N E) (signals := N) (PublicSearch.one k) + 1 ≤
      C * K ^ (k + 6) * (L + 1) ^ (d * (k + 6)) := by
  intro L s δ N E I K d Q C
  let P := G.publicInput b m
  let S := P.survivalInput (publicSafe (signals := signals) b safe)
  let x := P.inputSize (PublicSearch.one k) (decisionNumbers (.binary 0) (.binary ε)) +
    stateCount (states := N) (signals := N) (PublicSearch.one k) + 1
  have hx : 1 ≤ x := by dsimp only [x]; omega
  have hx₂ : x ≤ x ^ 2 := Nat.le_self_pow (by decide) _
  have hx₀ : 1 ≤ x ^ 2 := hx.trans hx₂
  have hSize : P.gameSize + 1 ≤ x := by
    dsimp only [x]
    unfold GameInput.inputSize
    omega
  have hDims : k + N + publicActions actions b + N + rewards + E + P.precision ≤ P.gameSize := by
    unfold GameInput.gameSize
    omega
  have hN : N ≤ x := by omega
  have hE : E + 1 ≤ x := by omega
  have hNum : (InputNumber.binary ε).bitSize ≤ x := by
    dsimp only [x]
    rw [inputSize_decisionNumbers_zero, inputSize_single]
    omega
  have hSurv : survivalStates k N E ≤ Q * x ^ 2 := by
    calc
      _ ≤ x * (Q * x) := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ hE)
      _ = _ := by ring
  have hEnt : survivalEntries k E ≤ Q * x ^ 2 := by
    calc
      _ ≤ x * (Q * x) := Nat.mul_le_mul (by omega : E ≤ x) (Nat.mul_le_mul_left _ hE)
      _ = _ := by ring
  have hSurv' : survivalStates k (publicStates k states signals b) (publicEntries k signals entries b) ≤ Q * x ^ 2 := hSurv
  have hEnt' : survivalEntries k (publicEntries k signals entries b) ≤ Q * x ^ 2 := hEnt
  let Cs := (k + 3) * (Q + 4) * (2 * Q + 16)
  have hS : S.gameSize ≤ Cs * x ^ 4 := by
    refine (gameSize_survivalInput_le P _).trans ?_
    calc
      _ ≤ (k + 3) * ((Q + 4) * x ^ 2) * ((2 * Q + 16) * x ^ 2) := by
        have hP : P.gameSize ≤ x ^ 2 := (by omega : P.gameSize ≤ x).trans hx₂
        have hN' : publicStates k states signals b ≤ x ^ 2 := hN.trans hx₂
        have hR' : rewards ≤ x ^ 2 := (by omega : rewards ≤ x).trans hx₂
        have hA' : publicActions actions b ≤ x ^ 2 :=
          (by omega : publicActions actions b ≤ x).trans hx₂
        have hPrec' : P.precision ≤ x ^ 2 := (by omega : P.precision ≤ x).trans hx₂
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_
        · rw [Nat.add_mul Q 4]
          exact (by omega)
        · rw [Nat.add_mul (2 * Q) 16, Nat.mul_assoc]
          omega
      _ = _ := by dsimp only [Cs]; ring
  have hScaled := gameSize_scaled_le S hε (fun _ => ⟨_, rfl⟩)
  change I.gameSize ≤ S.gameSize + (rewards + 2) * ((InputNumber.binary ε).bitSize + 4) at hScaled
  have hProd : (rewards + 2) * ((InputNumber.binary ε).bitSize + 4) ≤ 15 * x ^ 2 := by
    exact (Nat.mul_le_mul (show rewards + 2 ≤ 3 * x by omega)
      (show (InputNumber.binary ε).bitSize + 4 ≤ 5 * x by omega)).trans_eq (by ring)
  have hδSize : (InputNumber.binary δ).bitSize ≤ x + 7 :=
    ((scaled_delta_facts hε).2.2.2).trans (Nat.add_le_add_right hNum 7)
  have hInput : I.inputSize (PublicSearch.one k) (decisionNumbers (.binary 0) (.binary δ)) =
      I.gameSize + 2 * k + (InputNumber.binary δ).bitSize + 3 := by
    rw [inputSize_decisionNumbers_zero, inputSize_single, List.sum_ofFn]
    simp [PublicSearch.one]
    omega
  have hChain : stateCount (states := survivalStates k N E) (signals := N) (PublicSearch.one k) ≤
      Q * x ^ (k + 2) := by
    change (survivalStates k N E) * ((∏ _ : Fin k, (1 : ℕ)) * ∏ _ : Fin k, N) ≤ _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, one_mul]
    exact (Nat.mul_le_mul hSurv (Nat.pow_le_pow_left hN k)).trans_eq (by rw [Nat.mul_assoc, ← pow_add, Nat.add_comm 2])
  let z := x ^ (k + 6)
  have hxZ : x ≤ z := Nat.le_self_pow (by omega) _
  have hZ : 1 ≤ z := hx.trans hxZ
  have h₁ := Nat.pow_le_pow_right hx (show 4 ≤ k + 6 by omega)
  have h₂ := Nat.pow_le_pow_right hx (show 2 ≤ k + 6 by omega)
  have h₃ := Nat.pow_le_pow_right hx (show k + 2 ≤ k + 6 by omega)
  have hNz : I.inputSize (PublicSearch.one k) (decisionNumbers (.binary 0) (.binary δ)) +
      stateCount (states := survivalStates k N E) (signals := N) (PublicSearch.one k) + 1 ≤ C * z := by
    rw [hInput]
    have h₄ : S.gameSize ≤ Cs * z := hS.trans (Nat.mul_le_mul_left Cs h₁)
    have h₅ : (rewards + 2) * ((InputNumber.binary ε).bitSize + 4) ≤ 15 * z := hProd.trans (Nat.mul_le_mul_left 15 h₂)
    have h₆ : stateCount (states := survivalStates k N E) (signals := N) (PublicSearch.one k) ≤ Q * z := hChain.trans (Nat.mul_le_mul_left Q h₃)
    have h₇ : 2 * k + 11 + x ≤ (2 * k + 12) * z := by
      refine (Nat.add_le_add (Nat.le_mul_of_pos_right _ hZ) hxZ).trans_eq ?_
      ring
    change _ ≤ (Cs + 15 + Q + 2 * k + 12) * z
    calc
      _ ≤ Cs * z + 15 * z + Q * z + (2 * k + 12) * z := by omega
      _ = _ := by ring
  have hxL : x ≤ K * (L + 1) ^ d := public_expansion_size G b m (.binary ε)
  refine hNz.trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hxL (k + 6))).trans_eq ?_)
  rw [mul_pow, ← pow_mul, Nat.mul_assoc]


/-- The common precision must round a witness for the entire family of survival
inputs, including every start obtained by changing one player's initial mode. -/
private theorem survival_rounding (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ {states actions signals rewards entries : ℕ}
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
      (safe : Fin k → Fin states → Bool) (ε : ℚ) (u : ℕ),
      let N := publicStates k states signals b
      let A := publicActions actions b
      let E := publicEntries k signals entries b
      let s := main2Scale ε
      let δ := ε / (3 * s)
      let L := G.inputSize b ![InputNumber.binary ε]
      ∀ (g : Modes b → Game k (Fin (survivalStates k N E)) (Fin A) (Fin N)),
        (∀ m, (((G.publicInput b m).survivalInput
          (publicSafe (signals := signals) b safe)).mapRewards (· / s)).Represents (g m)) →
        G.Valid → 0 < ε → c * (L + 1) ^ e ≤ u →
        (∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          σ ∈ boundedProfiles (PublicSearch.one k) ∧
          ∀ i (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin N)), τ ∈ boundedStrategies 1 →
            (g (Function.update m i m')).payoff (Function.update σ i τ) i ≤
              (g m).payoff σ i + (δ : ℝ)) →
        ∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin N)),
          FMProfile.IsUBitRepresented σ u (PublicSearch.one k) ∧
          ∀ i (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin N)), τ ∈ boundedStrategies 1 →
            (g (Function.update m i m')).payoff (Function.update σ i τ) i ≤
              (g m).payoff σ i + 2 * (δ : ℝ) := by
  obtain ⟨CF, _, hF⟩ := lemma_6_5 hQE hS
  let K₀ := 13 * (k + 3) * 3 + 2 * k + 6
  let d₀ := 2 * (3 * k + 2) + (k + 1) * (2 * k + 1)
  let Q := 2 ^ k
  let K := ((k + 3) * (Q + 4) * (2 * Q + 16) + 15 + Q + 2 * k + 12) * K₀ ^ (k + 6)
  let d := d₀ * (k + 6)
  let F := 1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2
  let c₀ := F * 40000001 ^ 4 * 16
  refine ⟨(c₀ + 2 * k + 16) * (K + 1) ^ 201, d * 201, ?_⟩
  intro states actions signals rewards entries G b safe ε u N A E s δ L g hg hV hε hu hWitness
  obtain ⟨m₀, σ₀, hσ₀, hN₀⟩ := hWitness
  let unscaled := fun m : Modes b =>
    (G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)
  let inputs := fun m : Modes b => (unscaled m).mapRewards (· / s)
  let ν := InputNumber.binary δ
  let n := K * (L + 1) ^ d
  have hSize (m : Modes b) : (inputs m).inputSize (PublicSearch.one k)
      (decisionNumbers (.binary 0) ν) +
      stateCount (states := survivalStates k N E) (signals := N) (PublicSearch.one k) + 1 ≤ n :=
    survival_size_poly G b safe ε hε m
  have hSize' (m : Modes b) : (inputs m).inputSize (PublicSearch.one k) ![ν] ≤ n := by
    have h := hSize m
    rw [inputSize_decisionNumbers_zero] at h
    omega
  have hPos : 1 ≤ n := by
    have h := hSize m₀
    omega
  have hOne : 1 ≤ (L + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hSizeU : n + 1 ≤ (K + 1) * (L + 1) ^ d := by
    change K * (L + 1) ^ d + 1 ≤ _
    rw [Nat.add_mul K 1, Nat.one_mul]
    exact Nat.add_le_add_left hOne _
  have hu' : (c₀ + 2 * k + 16) * (n + 1) ^ (200 + 1) ≤ u := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSizeU _))
    rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
    exact hu
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu'
  let x := c₀ * (n + 1) ^ 200
  let P := n ^ 5
  have hK : 1 ≤ K := by
    change 0 < _ * K₀ ^ (k + 6)
    have hK₀ : 0 < K₀ := by dsimp only [K₀]; omega
    have hC : 0 < (k + 3) * (Q + 4) * (2 * Q + 16) + 15 + Q + 2 * k + 12 :=
      (by decide : 0 < 12).trans_le (Nat.le_add_left 12 _)
    exact Nat.mul_pos hC (Nat.pow_pos hK₀)
  have hd₀ : k + 1 ≤ d₀ := by dsimp only [d₀]; omega
  have hd₁ : k + 1 ≤ d := hd₀.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd : k ≤ d := (Nat.le_succ _).trans hd₁
  have hM : L + 1 ≤ n := by
    have hd' : 0 < d := by omega
    exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hK)
  have hP : n ≤ P := Nat.le_self_pow (by decide) _
  have hModes (i : Fin k) : b i ≤ L + 1 := by
    have h := le_boundSum b i
    change b i ≤ G.inputSize b ![InputNumber.binary ε] + 1
    unfold GameInput.inputSize
    omega
  have hProd : (∏ i, b i) ≤ P := by
    have h : (∏ i, b i) ≤ (L + 1) ^ k := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => hModes i)
    exact h.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans
      ((Nat.le_mul_of_pos_left _ hK).trans hP))
  let base := inputs m₀
  let xs := fun m : Modes b => (inputs m).initial
  let ss := fun m : Modes b => (inputs m).initialSignal
  have hRestart (m : Modes b) : StartFamily.restart base (xs m) (ss m) = inputs m := rfl
  have hRep' (m : Modes b) : (StartFamily.restart base (xs m) (ss m)).Represents (g m) := by
    rw [hRestart]
    exact hg m
  have hV₀ : base.Valid :=
    scaled_valid (G := unscaled m₀) (s := s) (main2Scale_pos hε).ne'
      (valid_survivalInput (G.publicInput b m₀) (publicSafe (signals := signals) b safe)
        (valid_publicInput G b m₀ hV))
  have hCore (m : Modes b) :
      CoreBounds (StartFamily.restart base (xs m) (ss m)) (decisionNumbers (.binary 0) ν)
        (PublicSearch.one k) P := by
    rw [hRestart]
    exact (coreBounds (inputs m) (decisionNumbers (.binary 0) ν) (PublicSearch.one k)).mono
      (Nat.pow_le_pow_left (hSize m) 5)
  obtain ⟨m, σ, hσ, hNash, hsmall⟩ := StartFamily.small_family
    (G := base) (b := b) (ε := ν) (g := g) (P := P)
    hF hk xs ss hV₀ hCore hProd
    (fun i => (hModes i).trans (hM.trans hP)) hRep' m₀ σ₀ hσ₀ hN₀
  have hExponent : StartFamily.smallExponent k CF P ≤ x := by
    have h₅₀ : 1 ≤ n ^ 50 := Nat.one_le_pow _ _ hPos
    have h₁ : 40000000 * P ^ 10 + 1 ≤ 40000001 * n ^ 50 := by
      change 40000000 * (n ^ 5) ^ 10 + 1 ≤ _
      rw [← pow_mul]
      change 40000000 * n ^ 50 + 1 ≤ (40000000 + 1) * n ^ 50
      rw [Nat.add_mul 40000000 1, Nat.one_mul]
      exact Nat.add_le_add_left h₅₀ _
    calc
      StartFamily.smallExponent k CF P ≤ F * (40000001 * n ^ 50) ^ 4 * 16 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
      _ = c₀ * n ^ 200 := by
        change F * (40000001 * n ^ 50) ^ 4 * 16 = (F * 40000001 ^ 4 * 16) * n ^ 200
        rw [mul_pow, ← pow_mul n 50 4]
        ac_rfl
      _ ≤ x := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hsmall' (i : Fin k) : positiveProbsAtLeast (σ i) ((2 : ℝ) ^ 2 ^ x)⁻¹ := by
    have h := inv_two_pow_le (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hExponent)
    exact ⟨fun mem sig act hp => h.trans ((hsmall i).1 mem sig act hp),
      fun mem sig act mem' hp => h.trans ((hsmall i).2 mem sig act mem' hp)⟩
  obtain ⟨σ', hBits, hRegret⟩ := round_family_at (inputs := inputs)
    (scaled_delta_facts hε).1 hSize' hg (fun _ _ => ⟨_, rfl⟩)
    hu₀ hun m σ hσ hNash hsmall'
  exact ⟨m, σ', hBits, hRegret⟩

set_option maxHeartbeats 350000 in
theorem theorem_8_4 (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) : theorem_8_4_stmt := by
  classical
  intro k hk
  obtain ⟨c₀, e₀, hRound⟩ := survival_rounding hQE hS k hk
  let c := max 21 c₀
  let e := max ((2 * k + 2) * 6) e₀
  refine ⟨c, e, ?_⟩
  intro states actions signals rewards entries G game safe b ε L u u' s δ N A E X inputs decode
  have hu : u ≤ u' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hu' : 2 ≤ u' := by
    have hc : 21 ≤ c := le_max_left _ _
    exact (by omega : 2 ≤ c).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hbgt := budget_poly G b (.binary ε) hu
  have hbgt' : 21 * (L + u' + 1) ^ ((2 * k + 2) * 6) ≤ c * (L + u' + 1) ^ e :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨profile_encoding u, deviation_encoding hk u', hbgt.1.trans hbgt', hbgt.2.trans hbgt', ?_⟩
  intro hMDP hV hANR hRep _ _ hε
  let unscaled := fun m => (G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)
  have hs : 0 < s := main2Scale_pos hε
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨hδ, hδ₂, hErr, _⟩ := scaled_delta_facts hε
  have hErrR : 3 * (δ : ℝ) * (s : ℝ) = ε := by exact_mod_cast hErr
  have hV₀ (m : Modes b) : (unscaled m).Valid :=
    valid_survivalInput (G.publicInput b m) (publicSafe (signals := signals) b safe)
      (valid_publicInput G b m hV)
  have hV' (m : Modes b) : (inputs m).Valid :=
    scaled_valid (G := unscaled m) (s := s) hs.ne' (hV₀ m)
  have hANR' (m : Modes b) : (inputs m).HasANR :=
    hasANR_survivalInput (G.publicInput b m) (publicSafe (signals := signals) b safe)
      (hasANR_publicInput G b m hANR)
  let g := fun m => (exists_represents (unscaled m) (hV₀ m)).choose
  let gs := fun m => (exists_represents (inputs m) (hV' m)).choose
  have hg (m : Modes b) : (unscaled m).Represents (g m) :=
    (exists_represents _ (hV₀ m)).choose_spec
  have hgs (m : Modes b) : (inputs m).Represents (gs m) :=
    (exists_represents _ (hV' m)).choose_spec
  have hBin (m : Modes b) (r : Fin (rewards + 2)) :
      ∃ q, (inputs m).reward r = InputNumber.binary q := ⟨_, rfl⟩
  have hPay (m₀ m : Modes b) (σ : FMProfile k (Fin A) (Fin N))
      (hσ : σ ∈ boundedProfiles (PublicSearch.one k)) (i : Fin k) :
      (gs m).payoff σ i =
        (game.asObserved.withPublicModes b m₀).expected (stationaryProfile (decode σ))
          (game.asObserved.start, m) (safetyObjective {y | safe i y.1.1 = true}) / s :=
    (payoff_scaled (hg m) (hgs m) σ i).trans
      (congrArg (· / (s : ℝ)) (PublicSurvivalProof.payoff_survival hV hRep safe (hg m) σ hσ m₀ i))
  have hDev (m : Modes b) (σ : FMProfile k (Fin A) (Fin N))
      (hσ : σ ∈ boundedProfiles (PublicSearch.one k))
      (i : Fin k) (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin N))
      (hτ : τ ∈ boundedStrategies 1) :
      (gs (Function.update m i m')).payoff (Function.update σ i τ) i =
        (game.asObserved.withPublicModes b m).expected
          (Function.update (stationaryProfile (decode σ)) i
             (fun _ => decode (Function.update σ i τ) i))
          (game.asObserved.start, Function.update m i m')
          (safetyObjective {y | safe i y.1.1 = true}) / s := by
    have h := hPay m (Function.update m i m') (Function.update σ i τ) (update_mem_one hσ i hτ) i
    have hp := stationaryProfile_publicStationary_update (L := Fin k → game.rewards)
      (states := states) (signals := signals) (actions := actions) (b := b) σ i τ
    apply h.trans
    exact congrArg (fun P => (game.asObserved.withPublicModes b m).expected P
      (game.asObserved.start, Function.update m i m') (safetyObjective {y | safe i y.1.1 = true}) / s) hp
  refine ⟨gs, hgs, exists_evaluator hV' hANR' hgs hBin hδ hδ₂, ?_⟩
  intro eval heval
  constructor
  · intro m σ hσ
    refine ⟨exists_paired_decode σ, ?_⟩
    have hBound : σ ∈ boundedProfiles (PublicSearch.one k) := fun j => (hσ.1 j).1
    intro i m' _ q _
    have : Nonempty (Fin actions × Fin (b i)) :=
      Traj.nonempty_of_distr (decode σ i (game.asObserved.start, m))
    obtain ⟨d, hd⟩ := exists_dirac_safety hMDP (game.asObserved.withPublicModes b m)
      (decode σ) i {y | safe i y.1.1 = true} (game.asObserved.start, Function.update m i m')
    apply (hd q).trans
    letI : DecidableEq (Fin actions × Fin (b i)) := Classical.decEq _
    let τ := liftStrat i (fun y => Distr.dirac (d y))
    have hτ : τ.IsUBitRepresented u' 1 := lift_dirac_represented hu' i d
    have hRow : decode (Function.update σ i τ) i = fun y => Distr.dirac (d y) :=
      publicStationary_update_self σ i _
    have hτEq := hDev m σ hBound i m' τ hτ.1
    rw [hRow] at hτEq
    have h := accepted_deviation_bound (δ := δ) (inputs := inputs) (games := gs)
      hV' hANR' hgs hBin hδ hδ₂ heval m hσ i m' hτ
    rw [hτEq, hPay m m σ hBound i] at h
    have h' := mul_le_mul_of_nonneg_right h hsR.le
    rw [add_mul, div_mul_cancel₀ _ hsR.ne', div_mul_cancel₀ _ hsR.ne', hErrR] at h'
    exact h'
  · rintro ⟨ε', -, hε', m, q, hN⟩
    obtain ⟨σ, hσ, hDecode⟩ := exists_lifted_profile q
    have hN' : game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
        (fun i => safetyObjective {y | safe i y.1.1 = true}) ε' (decode σ) := by
      change game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
        (fun i => safetyObjective {y | safe i y.1.1 = true}) ε' (publicStationary b σ)
      exact hDecode.symm ▸ hN
    have hFam : ∀ i (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin N)), τ ∈ boundedStrategies 1 →
        (gs (Function.update m i m')).payoff (Function.update σ i τ) i ≤
          (gs m).payoff σ i + (δ : ℝ) := by
      intro i m' τ hτ
      rw [hDev m σ hσ i m' τ hτ, hPay m m σ hσ i]
      apply (div_le_iff₀ hsR).2
      rw [add_mul, div_mul_cancel₀ _ hsR.ne']
      have h := hN' i m' (Set.mem_univ _) (fun _ => decode (Function.update σ i τ) i)
        (Set.mem_univ _)
      have hδ' : ε' ≤ (δ : ℝ) * s := by linarith only [hErrR, hε']
      exact h.trans (add_le_add_right hδ' _)
    have hu₀ : c₀ * (L + 1) ^ e₀ ≤ u :=
      Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    obtain ⟨m', σ', hBits, hRegret⟩ := hRound G b safe ε u gs hgs hV hε hu₀ ⟨m, σ, hσ, hFam⟩
    exact ⟨m', σ', accepts_of_family_regret hV' hANR' hgs hBin hδ hδ₂ heval m' hBits hRegret⟩

theorem corollary_8_3_search (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) : corollary_8_3_search_stmt := by
  have hSearch := theorem_8_4 hQE hS
  intro k hk
  obtain ⟨c, e, h⟩ := hSearch k hk
  refine ⟨c, e, ?_⟩
  intro states actions signals rewards entries G game safe ε
  obtain ⟨hProfile, hDeviation, hSize, hSize', hEval⟩ :=
    h states actions signals rewards entries G game safe (fun _ => 2 ^ k) ε
  refine ⟨hProfile, hDeviation, hSize, hSize', ?_⟩
  intro hSafety hMDP hValid hANR hRep hInfo hReveals hActions hε
  obtain ⟨games, hGames, hExists, hCorrect⟩ := hEval hMDP hValid hANR hRep hInfo hReveals hε
  refine ⟨games, hGames, hExists, ?_⟩
  intro eval hImpl
  obtain ⟨hSound, hComplete⟩ := hCorrect eval hImpl
  refine ⟨hSound, hComplete ?_⟩
  have hNonempty : ∀ _ : Fin k, Nonempty (Fin actions) := fun _ => ⟨⟨0, hActions⟩⟩
  obtain ⟨m, q, hNash⟩ := @corollary_8_3_exists hSafety k hk _ _ _
    inferInstance inferInstance (fun _ => inferInstance) hNonempty game.asObserved
    (fun i => {x | safe i x.1 = true})
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  exact ⟨0, le_rfl, by linarith, m, q, hNash⟩

/-- Convert the unary quitting input length to the length charged by mean-payoff search. -/
private theorem quit_input_size (k C e : ℕ) : ∃ K : ℕ, ∀
    (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ),
    let Lq := QuitRewards.unaryInputSize r ε
    let b : Fin k → ℕ := fun _ => C * (Lq + 1) ^ e
    (quitInput r).inputSize b ![InputNumber.binary ε] + 1 ≤ K * (Lq + 1) ^ (max 1 e) := by
  let Q := 2 ^ k
  let R := 1 + Q * k
  let T := 4 + Q + 2 + Q + R + Q * Q + 2 + 3 + 5
  let F := (k + 3) * (1 + R + Q * Q)
  refine ⟨F * (T + 1) + k * (1 + C) + 2, ?_⟩
  intro r ε Lq b
  have hL : 1 ≤ Lq + 1 := Nat.succ_pos _
  have hR : QuitInput.rewardCount r ≤ R := QuitInput.rewardCount_le r
  have hU : ∑ s, ∑ i, QuitRewards.unaryRatSize (r s i) ≤ Lq := by
    change _ ≤ QuitRewards.unaryRatSize ε + _
    omega
  have hG : (quitInput r).gameSize ≤ F * (T + Lq) := by
    have h := gameSize_quitInput_le r
    change (quitInput r).gameSize ≤ (k + 3) * (1 + QuitInput.rewardCount r + Q * Q) *
      (4 + Q + 2 + Q + QuitInput.rewardCount r + Q * Q + 2 +
        (3 + ∑ s, ∑ i, QuitRewards.unaryRatSize (r s i)) + 5) at h
    refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_)
    · exact Nat.add_le_add_right (Nat.add_le_add_left hR 1) _
    · dsimp only [T]
      omega
  have hT : T + Lq ≤ (T + 1) * (Lq + 1) := by
    exact (show T + Lq ≤ T + Lq + (T * Lq + 1) by omega).trans_eq (by ring)
  have hε : (InputNumber.binary ε).bitSize ≤ Lq + 1 := by
    have h := GameInput.size_le_self' ε.num.natAbs
    have h' := GameInput.size_le_self' ε.den
    rw [bitSize_binary_eq]
    change _ ≤ (ε.num.natAbs + ε.den + 1) + (∑ s, ∑ i, QuitRewards.unaryRatSize (r s i)) + 1
    omega
  rw [inputSize_single, List.sum_ofFn]
  have hB : ∑ i, (1 + b i) ≤ (k * (1 + C)) * (Lq + 1) ^ max 1 e := by
    change ∑ _i : Fin k, (1 + C * (Lq + 1) ^ e) ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hPow := Nat.pow_le_pow_right hL (le_max_right 1 e)
    have hPow' := Nat.one_le_pow (max 1 e) (Lq + 1) hL
    rw [Nat.add_mul 1 C, Nat.one_mul]
    exact Nat.add_le_add hPow' (Nat.mul_le_mul_left C hPow)
  have hPow : Lq + 1 ≤ (Lq + 1) ^ max 1 e :=
    Nat.le_self_pow (by have : 1 ≤ max 1 e := le_max_left _ _; omega) _
  have hG' := hG.trans (Nat.mul_le_mul_left F (hT.trans (Nat.mul_le_mul_left _ hPow)))
  rw [← Nat.mul_assoc] at hG'
  have he' := hε.trans hPow
  have hPow' := hL.trans hPow
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm 2, Nat.mul_two]
  omega

/-- A quitting witness transferred to the encoded game with the polynomial mode budget. -/
private theorem quit_witness_encoded
    (hC : Hypotheses.QuittingContinuationCycle) (hS : Hypotheses.QuittingStageToEquilibrium)
    {k : ℕ} (hk : 1 ≤ k)
    (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ) (hε : 0 < ε)
    (hn : QuitRewards.IsNormalized (fun S i => (r S i : ℝ)))
    (qgame : Game k (Fin (2 ^ k)) (Fin 2) (Fin (2 ^ k))) (hq : (quitInput r).Represents qgame) :
    let B := QuitNum.Cp k * (QuitRewards.unaryInputSize r ε + 1) ^ (163 * k)
    let b : Fin k → ℕ := fun _ => B
    ∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
      ∃ (m : Modes b) (q : PublicRows (Fin (2 ^ k) × (Fin k → Fin (2 ^ k)))
          (fun _ : Fin k => Fin 2) b),
        qgame.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
          (fun i => meanObjective fun w : Fin k → qgame.rewards => ((w i : ℚ) : ℝ)) ε' q.paired := by
  obtain ⟨period, seq, ε', hB, hper, hε'₀, hε', hNE⟩ :=
    PublicQuitProof.periodic_small hC hS hk r ε hε hn
  exact ⟨ε', hε'₀, hε', _, _, PublicQuitProof.encoded_of_periodic seq hper hB hq ε' hNE⟩

theorem corollary_8_5 (hQE : Hypotheses.QuantifierEliminationBound)
    (hS : Hypotheses.SamplePointBound) : corollary_8_5_stmt := by
  intro k hk
  let C := QuitNum.Cp k
  let e := 163 * k
  obtain ⟨K, hK⟩ := quit_input_size k C e
  obtain ⟨c₀, d₀, hSearch⟩ := mean_search_at hQE hS k hk
  let j := max 1 e
  let p := (2 * k + 2) * 6
  let c := max (21 * (K + 1) ^ p) (c₀ * K ^ d₀)
  let d := max (j * p) (j * d₀)
  refine ⟨C, e, c, d, ?_⟩
  intro r ε Lq B b u u' s δ N A X inputs decode
  let L := (quitInput r).inputSize b ![InputNumber.binary ε]
  have hSize : L + 1 ≤ K * (Lq + 1) ^ j := hK r ε
  have hu : u ≤ u' := by
    change c * (Lq + 1) ^ d ≤ c * (Lq + u + 1) ^ d
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcu : 21 ≤ c := by
    have h : 1 ≤ (K + 1) ^ p := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact (Nat.le_mul_of_pos_right _ h).trans (le_max_left _ _)
  have hu' : 2 ≤ u' := (by omega : 2 ≤ c).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hRound : c₀ * (L + 1) ^ d₀ ≤ u := by
    calc
      _ ≤ c₀ * (K * (Lq + 1) ^ j) ^ d₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
      _ = c₀ * K ^ d₀ * (Lq + 1) ^ (j * d₀) := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ u := Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have hbgt := budget_poly (quitInput r) b (.binary ε) hu
  let M := Lq + u' + 1
  have hLM : L + u' + 1 ≤ (K + 1) * M ^ j := by
    have h₁ := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (show Lq + 1 ≤ M by omega) j)
    have h₂ : M ≤ M ^ j := Nat.le_self_pow (by have : 1 ≤ j := le_max_left _ _; omega) _
    rw [Nat.add_mul K 1, Nat.one_mul]
    omega
  have hBud : 21 * (L + u' + 1) ^ p ≤ c * M ^ d := by
    calc
      _ ≤ 21 * ((K + 1) * M ^ j) ^ p :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLM _)
      _ = (21 * (K + 1) ^ p) * M ^ (j * p) := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨profile_encoding u, deviation_encoding hk u', hbgt.1.trans hBud, hbgt.2.trans hBud, ?_⟩
  intro hCycle hStage hMDP hε hnorm qgame hRep
  obtain ⟨games, hGames, hEval, hCorrect⟩ := hSearch (quitInput r) qgame b ε u u' hRound hu'
    hMDP (valid_quitInput r) (hasANR_quitInput r) hRep (fun _ => ⟨_, rfl⟩) hε
  refine ⟨games, hGames, hEval, fun eval he => ?_⟩
  obtain ⟨hSound, hComplete⟩ := hCorrect eval he
  exact ⟨hSound, hComplete (quit_witness_encoded hCycle hStage hk r ε hε hnorm qgame hRep)⟩

end FMS.Sec8

end
