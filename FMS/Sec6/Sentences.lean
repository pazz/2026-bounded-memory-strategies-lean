module

public import FMS.Sec6.ElimDegree
public import FMS.Sec6.Padding
public import FMS.Sec6.Strategy

/-!
# Lemma 6.4: the ∃∀ sentences of Step 3

* `lemma_6_4_depth`: both sentences are `existsForall M` with one existential and one
  universal block, alternation depth at most 2 and matrix degree at most `max 3 (2k+2)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

theorem altDepth_existsForall {e u : ℕ} (M : QFMatrix (e + u)) :
    (existsForall M).altDepth ≤ 2 := by
  simp only [existsForall, Formula.altDepth, Formula.altDepthFrom]
  split_ifs <;> simp

theorem prefixBlocks_existsForall {e u : ℕ} (M : QFMatrix (e + u)) :
    (existsForall M).prefixBlocks = [(.ex, e), (.all, u)] := rfl

theorem degree_relabel_le {m n : ℕ} (f : Fin m → Fin n) (p : QFMatrix m) :
    (p.relabel f).degree ≤ p.degree := deg_relabel le_rfl

theorem lemma_6_4_depth : Statements.lemma_6_4_depth_stmt := by
  refine ⟨fun k states actions signals rewards entries G b θ ε => ?_,
    fun states actions signals rewards entries G b θ ε => ?_⟩
  · by_cases hb : ∀ i, 0 < b i
    · have hpos := G.nashSentence_prefix_positive b θ ε
      rw [GameInput.nashSentence, dif_pos hb] at hpos ⊢
      refine ⟨altDepth_existsForall _, _, _, _, rfl, ?_, fun hk _ => ?_⟩
      · apply deg_conj (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
        apply deg_allOf_ofFn
        intro i
        refine deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
          (deg_allOf_cons (degree_payoffConstraints _ _ _ _ _ _ _ _ _)
            (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
              (by omega))) (degree_payoffConstraints _ _ _ _ _ _ _ _ _))
              (deg_le (pdeg_var (by omega)) (pdeg_sum_cons (pdeg_var (by omega))
                (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)))) deg_allOf_nil))
      · obtain ⟨eW, uW, hpre, h1, h2⟩ := hpos hk hb
        rw [prefixBlocks_existsForall] at hpre
        simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hpre
        exact ⟨hpre.1 ▸ h1, hpre.2 ▸ h2⟩
    · rw [GameInput.nashSentence, dif_neg hb]
      exact ⟨altDepth_existsForall _, 0, 0, _, rfl, deg_falsity, fun _ h => absurd h hb⟩
  · by_cases hb : ∀ i, 0 < b i
    · have hpos := G.thresholdSentence_prefix_positive b θ ε hb
      rw [GameInput.thresholdSentence, dif_pos hb] at hpos ⊢
      refine ⟨altDepth_existsForall _, _, _, _, rfl, ?_, fun _ => ?_⟩
      · refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
          (deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
            (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
              (by omega))) (degree_payoffConstraints _ _ _ _ _ _ _ _ _))
              (deg_le (pdeg_sum_cons (pdeg_var (by omega)) (pdeg_sum_cons
                (pdeg_monomial (by simp)) pdeg_sum_nil)) (pdeg_var (by omega)))) deg_allOf_nil))
      · obtain ⟨eW, uW, hpre, h1, h2⟩ := hpos
        rw [prefixBlocks_existsForall] at hpre
        simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hpre
        exact ⟨hpre.1 ▸ h1, hpre.2 ▸ h2⟩
    · rw [GameInput.thresholdSentence, dif_neg hb]
      exact ⟨altDepth_existsForall _, 0, 0, _, rfl, deg_falsity, fun h => absurd h hb⟩

theorem realize_existsForall {e u : ℕ} (M : QFMatrix (e + u)) :
    Sentence.realize (existsForall M) ↔ ∃ ex : Fin e → ℝ, ∀ un : Fin u → ℝ,
      M.realize (Fin.append ex un) := by
  simp only [Sentence.realize, existsForall, Formula.realize, QFMatrix.realize_relabel]
  refine exists_congr fun ex => forall_congr' fun un => ?_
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

end FMS.Sec6

end
