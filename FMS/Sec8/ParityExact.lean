module

public import FMS.Sec8.TailSize
public import FMS.Sec6.Main

/-!
# §8 exact transfer of Theorem 3.2 to parity, liminf and limsup objectives

Proofs of `parity_transfer_exact_nash_stmt`, `parity_transfer_exact_achieve_stmt`,
`liminf_transfer_exact_{nash,achieve}_stmt` and `limsup_transfer_exact_{nash,achieve}_stmt`
(`FMS/Statements/Sec8/ParityExact.lean`). `tail_payoff_formula` is in
`FMS/Sec8/TailFormula.lean`.

As for Theorem 3.2 (`FMS/Sec6/Main.lean`): correctness is Lemma 6.4 with the tail block
(`TailTransfer.TailNash.tailNash_iff`, `TailTransfer.TailThr.tailThr_iff`), whose payoff is
simulation invariant (`TailTransfer.tailPayoff_eq_of_simulation`; for parity this uses
`HasNaturalPriorities`, a premise of the parity statements); the size bound is
`TailSize.tailNashSentence_size_le` (resp. `tailThresholdSentence_size_le`) at the scale of §6,
turned into a bound in `inputSize` by `scale_le`; denominators are cleared by `final_bounds`; the
degree is `max 3 (2k+2)` (`TailSize.tailNashSentence_matrixDegree`). The unused threshold
`.binary 0` of the Nash sentence adds `3` to the input size, absorbed by the factor `4 ^ e`.
-/

@[expose] public section

namespace FMS.Sec8

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Statements

private theorem integerCoefficientBound_mono {n : ℕ} (p : QFMatrix n) {τ τ' : ℕ}
    (h : τ ≤ τ') (hp : p.integerCoefficientBound τ) : p.integerCoefficientBound τ' := by
  induction p with
  | truth | falsity => trivial
  | atom op p q =>
    intro factors
    obtain ⟨h1, h2⟩ := hp factors
    exact ⟨h1, h2.trans h⟩
  | neg p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    exact ⟨ihp hp.1, ihq hp.2⟩

private theorem matrixBounds_mono {n : ℕ} (p : Formula n) {s s' d τ τ' : ℕ}
    (hs : s ≤ s') (hτ : τ ≤ τ') (hp : p.matrixBounds s d τ) : p.matrixBounds s' d τ' := by
  induction p with
  | matrix p =>
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1.trans hs, h2, integerCoefficientBound_mono p hτ h3⟩
  | block q w body ih => exact ih hp

private theorem inputSize_nash {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (ε : InputNumber) :
    G.inputSize b (decisionNumbers (.binary 0) ε) =
      G.inputSize b (fun _ : Fin 1 => ε) + 3 := by
  simp [GameInput.inputSize, decisionNumbers, List.ofFn_succ, InputNumber.bitSize]
  omega

/-- Theorem 3.2 (1) with the tail block, for any objective whose payoff is simulation
invariant. -/
theorem tail_transfer_nash (kind : TailKind) (k : ℕ) : ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.tailNashSentence kind b (.binary 0) ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → TailTransfer.TailNash.SimInv game kind →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                IsEpsNashWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
                  (ε.value : ℝ) σ)) := by
  refine ⟨3 * (30000000 * 2 ^ 40) ^ 2 * 4 ^ (2 * (40 * (2 * k + 1))), 2 * (40 * (2 * k + 1)), ?_⟩
  intro states actions signals rewards entries G b ε
  obtain ⟨-, hpsize, hint, hmb⟩ := final_bounds (G.tailNashSentence kind b (.binary 0) ε)
    (K := 30000000 * 2 ^ 40) (by norm_num)
    ((TailSize.tailNashSentence_size_le G kind b (.binary 0) ε).trans (scale_le G b _))
    (TailSize.tailNashSentence_matrixDegree G kind b (.binary 0) ε)
  set S := G.inputSize b (fun _ : Fin 1 => ε)
  have hB : 3 * (30000000 * 2 ^ 40) ^ 2 * (G.inputSize b (decisionNumbers (.binary 0) ε) + 1) ^
        (2 * (40 * (2 * k + 1))) ≤
      3 * (30000000 * 2 ^ 40) ^ 2 * 4 ^ (2 * (40 * (2 * k + 1))) * (S + 1) ^ (2 * (40 * (2 * k + 1))) := by
    rw [inputSize_nash, mul_assoc _ (4 ^ _), ← mul_pow]
    gcongr
    omega
  refine ⟨hpsize.trans hB, hint, matrixBounds_mono _ hB hB hmb, ?_, ?_⟩
  · rw [Formula.altDepth_clearDenominators]
    exact G.nashSentenceWith_altDepth_le b _ _ _
  · intro game hV hR hsim
    rw [Sentence.realize_clearDenominators]
    exact TailTransfer.TailNash.tailNash_iff kind hV hR hsim

/-- Theorem 3.2 (2) with the tail block, for any objective whose payoff is simulation
invariant. -/
theorem tail_transfer_achieve (kind : TailKind) : ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := (G.tailThresholdSentence kind b θ ε).clearDenominators
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → TailTransfer.TailThr.SimInv game kind →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                EpsAchievesWrtPayoff (fun σ j => kind.payoff game σ j) (boundedProfiles b)
                  (ε.value : ℝ) (θ.value : ℝ) τ)) := by
  refine ⟨3 * (30000000 * 2 ^ 40) ^ 2, 2 * (40 * (2 * 2 + 1)), ?_⟩
  intro states actions signals rewards entries G b θ ε
  obtain ⟨-, hpsize, hint, hmb⟩ := final_bounds (G.tailThresholdSentence kind b θ ε)
    (K := 30000000 * 2 ^ 40) (by norm_num)
    ((TailSize.tailThresholdSentence_size_le G kind b θ ε).trans (scale_le G b _))
    (TailSize.tailThresholdSentence_matrixDegree G kind b θ ε)
  refine ⟨hpsize, hint, hmb, ?_, ?_⟩
  · rw [Formula.altDepth_clearDenominators]
    exact G.thresholdSentenceWith_altDepth_le b _ _ _
  · intro game hV hR hsim
    rw [Sentence.realize_clearDenominators]
    exact TailTransfer.TailThr.tailThr_iff kind hV hR hsim

theorem parity_transfer_exact_nash : parity_transfer_exact_nash_stmt := by
  intro k _
  obtain ⟨C, e, h⟩ := tail_transfer_nash .parity k
  refine ⟨C, e, fun states actions signals rewards entries G b ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b ε
  exact ⟨h1, h2, h3, h4, fun game hV hR hnat _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .parity (fun _ => hnat) e i)⟩

theorem parity_transfer_exact_achieve : parity_transfer_exact_achieve_stmt := by
  obtain ⟨C, e, h⟩ := tail_transfer_achieve .parity
  refine ⟨C, e, fun states actions signals rewards entries G b θ ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b θ ε
  exact ⟨h1, h2, h3, h4, fun game hV hR hnat _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .parity (fun _ => hnat) e i)⟩

theorem liminf_transfer_exact_nash : liminf_transfer_exact_nash_stmt := by
  intro k _
  obtain ⟨C, e, h⟩ := tail_transfer_nash .liminf k
  refine ⟨C, e, fun states actions signals rewards entries G b ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b ε
  exact ⟨h1, h2, h3, h4, fun game hV hR _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .liminf (fun h => nomatch h) e i)⟩

theorem liminf_transfer_exact_achieve : liminf_transfer_exact_achieve_stmt := by
  obtain ⟨C, e, h⟩ := tail_transfer_achieve .liminf
  refine ⟨C, e, fun states actions signals rewards entries G b θ ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b θ ε
  exact ⟨h1, h2, h3, h4, fun game hV hR _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .liminf (fun h => nomatch h) e i)⟩

theorem limsup_transfer_exact_nash : limsup_transfer_exact_nash_stmt := by
  intro k _
  obtain ⟨C, e, h⟩ := tail_transfer_nash .limsup k
  refine ⟨C, e, fun states actions signals rewards entries G b ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b ε
  exact ⟨h1, h2, h3, h4, fun game hV hR _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .limsup (fun h => nomatch h) e i)⟩

theorem limsup_transfer_exact_achieve : limsup_transfer_exact_achieve_stmt := by
  obtain ⟨C, e, h⟩ := tail_transfer_achieve .limsup
  refine ⟨C, e, fun states actions signals rewards entries G b θ ε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h states actions signals rewards entries G b θ ε
  exact ⟨h1, h2, h3, h4, fun game hV hR _ => h5 game hV hR
    (fun e i => TailTransfer.tailPayoff_eq_of_simulation game .limsup (fun h => nomatch h) e i)⟩

end FMS.Sec8

end
