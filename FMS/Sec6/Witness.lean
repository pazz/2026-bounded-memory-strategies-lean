module

public import FMS.Statements.Sec6
public import FMS.Hypotheses

/-!
# Witness magnitudes for FO(ℝ) sentences (Lemma 6.5)

`lemma_6_5`: from the BPR hypotheses `QuantifierEliminationBound` and `SamplePointBound`
(`FMS/Hypotheses.lean`, derivation in the Lean development). With `A`, `B` their constants,
`D = max 2 d` and `E = ∏_{ℓ ≥ 2} (A n_ℓ)`: eliminate the tail prefix of the body to a matrix
in the first block's variables (degree `≤ D^E`, bits `≤ τ D^{A n₁ E}`), sample a satisfying
point of it (exponent `τ D^{(A+B) n₁ E}`), and compare termwise with `witnessExponent` for
`C = A + B`.
-/

@[expose] public section

namespace FMS.Sec6

open FMS.FOR

private theorem matrixBounds_mono {n : ℕ} (p : Formula n) {s d d' τ : ℕ} (hd : d ≤ d')
    (h : p.matrixBounds s d τ) : p.matrixBounds s d' τ := by
  induction p with
  | matrix M => exact ⟨h.1, h.2.1.trans hd, h.2.2⟩
  | block _ _ body ih => exact ih h

private theorem append_elim0_natAdd {n : ℕ} (y : Fin (0 + n) → ℝ) :
    Fin.append (Fin.elim0 : Fin 0 → ℝ) (fun i => y (Fin.natAdd 0 i)) = y := by
  funext j
  refine Fin.addCases (fun i => i.elim0) (fun i => ?_) j
  simp only [Fin.append_right]

theorem lemma_6_5 (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : FMS.Statements.lemma_6_5_stmt := by
  obtain ⟨A, hA, elim⟩ := hQE.eliminate
  obtain ⟨Bc, hB, sample⟩ := hS.sample
  refine ⟨A + Bc, by omega, ?_⟩
  intro n₁ s d τ body p hpos _ hmb hreal
  set D := max 2 d with hD
  have hD2 : 2 ≤ D := le_max_left _ _
  have hblocks : p.prefixBlocks = (.ex, n₁) :: body.prefixBlocks := rfl
  have htail : ∀ q ∈ body.prefixBlocks, 1 ≤ q.2 := fun q hq =>
    hpos q (by rw [hblocks]; exact List.mem_cons_of_mem _ hq)
  have hmbD : body.matrixBounds s D τ := matrixBounds_mono body (le_max_right _ _) hmb
  obtain ⟨M, hMdeg, hMbits, hMeq⟩ := elim (0 + n₁) s D τ body hD2 htail hmbD
  set E := (body.prefixBlocks.map fun q => A * q.2).prod with hE
  have hEpos : 0 < E := by
    rw [hE]
    refine List.prod_pos fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact Nat.mul_pos hA (htail q hq)
  have hDE : 2 ≤ D ^ E := hD2.trans (Nat.le_self_pow hEpos.ne' D)
  obtain ⟨x₀, hx₀⟩ := hreal
  obtain ⟨y, hy, hybd⟩ := sample (0 + n₁) (D ^ E) (τ * D ^ (A * (0 + n₁) * E)) M hDE hMdeg
    hMbits ⟨_, (hMeq _).mpr hx₀⟩
  refine ⟨fun i => y (Fin.natAdd 0 i), ?_, fun i => ?_⟩
  · rw [append_elim0_natAdd]; exact (hMeq y).mp hy
  -- the exponent comparison
  have hEle : E ≤ (body.prefixBlocks.map fun q => (A + Bc) * q.2).prod := by
    rw [hE]
    refine List.prod_le_prod fun q _ => ?_
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hexp : τ * D ^ (A * (0 + n₁) * E) * (D ^ E) ^ (Bc * (0 + n₁)) ≤
      witnessExponent (A + Bc) d τ p.prefixBlocks := by
    rw [witnessExponent, hblocks, List.map_cons, List.prod_cons, ← hD, ← pow_mul, mul_assoc,
      ← pow_add]
    refine Nat.mul_le_mul_left τ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) ?_))
    have : A * (0 + n₁) * E + E * (Bc * (0 + n₁)) = (A + Bc) * n₁ * E := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hEle
  rcases hybd (Fin.natAdd 0 i) with h0 | ⟨hlo, hhi⟩
  · exact Or.inl h0
  · refine Or.inr ⟨le_trans ?_ hlo, hhi.trans ?_⟩
    · exact zpow_le_zpow_right₀ one_le_two
        (by exact_mod_cast neg_le_neg (Int.ofNat_le.mpr hexp))
    · exact pow_le_pow_right₀ one_le_two hexp

end FMS.Sec6

end
