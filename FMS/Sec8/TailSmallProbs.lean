module

public import FMS.Sec8.BlockSentence
public import FMS.Defs.FORClear
public import FMS.Defs.ExFORWitness

/-!
# Size and nonempty blocks of the threshold sentence

These bounds let the weighted threshold search apply the sample-point estimate of Lemma 6.5.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

theorem constantWidth_pos (G : GameInput k states actions signals rewards entries)
    (θ ε : InputNumber) : 1 ≤ G.constantWidth (decisionNumbers θ ε) := by
  change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε))
  omega

theorem existsForall_prefix_pos {e u : ℕ} (M : QFMatrix (e + u)) (he : 1 ≤ e) (hu : 1 ≤ u) :
    ∀ q ∈ (existsForall M).prefixBlocks, 1 ≤ q.2 := by
  intro q hq
  have : (existsForall M).prefixBlocks = [(.ex, e), (.all, u)] := rfl
  rw [this] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem size_clear_existsForall_ge {e u : ℕ} (M : QFMatrix (e + u)) :
    e + u ≤ (existsForall M).clearDenominators.size := by
  have hp : (existsForall M).clearDenominators = .block .ex e
      (Formula.block .all u (.matrix (M.relabel (Fin.cast (by omega))))).clearDenominators :=
    rfl
  rw [hp]
  simp only [Formula.clearDenominators, Formula.size]
  omega

end FMS.Sec8

end
