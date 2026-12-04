module

public import FMS.Sec2.Decompose
public import FMS.Statements.Sec5.Summary

/-!
# Lemma 5.6: summaries preserve the expected mean-payoff ratio

`lemma_5_6`: if `M'` is a summary of `M` (`IsSummary` with embeddings
`e : S ↪ A`, `e' : T ↪ A`), then `𝔼^M_s[MPR] = 𝔼^{M'}_t[MPR]` whenever `e s = e' t`.

As in the paper: pick, for each pair of
corresponding BSCCs `C`, `f C`, a shared representative `e x = e' y` with `x ∈ C`, `y ∈ f C`
(clause 1). By the decomposition `expectedMPR_eq_sum` (`FMS/Sec2/Decompose.lean`, the equation in the
proof of Lemma 5.6 with Lemma 5.3 built in),
`𝔼^M_s[MPR] = ∑_C ℙ^M_s(Reach C) · cycleRatio^M x` and likewise in `M'` with the sum
reindexed along `f`. The reach probabilities agree by clause 2 and the cycle ratios by
clause 3.
-/

@[expose] public section

namespace FMS.Sec5

open MarkovChain

theorem lemma_5_6 : Statements.lemma_5_6_stmt := by
  intro S _ _ _ _ T _ _ _ _ A M M' e e' ⟨f, h1, h2, h3⟩ s t hst
  -- a shared representative for each pair of corresponding BSCCs
  have hrep : ∀ C : M.BSCC, ∃ x ∈ C.val, ∃ y ∈ (f C).val, e x = e' y := by
    intro C
    obtain ⟨⟨b, hb⟩, hcommon⟩ := h1 C
    obtain ⟨⟨y, hy, hyb⟩, -⟩ := hcommon ▸ hb
    obtain ⟨⟨x, hx, hxb⟩, -⟩ := hb
    exact ⟨x, hx, y, hy, hxb.trans hyb.symm⟩
  choose x hx y hy hxy using hrep
  rw [M.expectedMPR_eq_sum x hx s, M'.expectedMPR_eq_sum (fun C' => y (f.symm C'))
    (fun C' => by simpa using hy (f.symm C')) t,
    ← Equiv.sum_comp f (fun C' => M'.reachProb t C'.val * M'.cycleRatio (y (f.symm C')))]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [h2 C s t hst, h3 (x C) (y C) (hxy C) ⟨C.val, C.2, hx C⟩]

end FMS.Sec5

end
