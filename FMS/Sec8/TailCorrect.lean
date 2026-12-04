module

public import FMS.Sec8.BlockSentence
public import FMS.Sec8.TailBlock
public import FMS.Sec8.TailSolan

/-!
# Correctness of the tail payoff block at a valuation

From the frozen `tail_payoff_formula_stmt` (correctness of the block in its standalone layout)
and the naturality of the block in its variable maps (`relabel_tailPayoffConstraints`), the
tail block satisfies `BlockCorrect` for `kind.payoff game` (`tailBlock_correct`). Tail payoffs
are invariant under simulations (`tailKind_simInvariant`). Hence the §6 Nash and threshold
sentences with the tail block are sound at every valuation of their existential block
(`nash_sound_small_with`, `thr_sound_small_with`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries : ℕ}

/-- Tail payoffs are invariant under simulations. -/
theorem tailKind_simInvariant (kind : TailKind) (game : Game k (Fin states) (Fin actions)
    (Fin signals)) : SimInvariant (kind.payoff game) := by
  intro σ σ' e i
  cases kind <;> exact tailPayoff_eq_of_simulation game e i _

section Layout

variable (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
  (P : G.PayoffBlock b) {n extra : ℕ} (numbers : Fin extra → InputNumber)

/-- The variable map from the standalone layout of `payoffMatrixWith` into a larger layout
with maps `xI, yI, wI, cI`. -/
def standaloneMap (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n)
    (yI : Fin n) (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n) :
    Fin (G.payoffWidthWith numbers b P) → Fin n :=
  Fin.append (fun p => xI ((profileIndex b).symm p).1 ((profileIndex b).symm p).2)
    (Fin.append (fun _ : Fin 1 => yI) (Fin.append wI cI))

variable (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n)
    (yI : Fin n) (wI : Fin P.width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n)

theorem standaloneMap_x (i j) :
    standaloneMap G b P numbers xI yI wI cI (Fin.castAdd _ (profileIndex b ⟨i, j⟩)) =
      xI i j := by
  simp only [standaloneMap, Fin.append_left]
  exact congrArg (fun p : (Σ l : Fin k, Fin (stratWidth signals (b l) actions)) => xI p.1 p.2)
    ((profileIndex b).symm_apply_apply ⟨i, j⟩)

theorem standaloneMap_y :
    standaloneMap G b P numbers xI yI wI cI
      (Fin.natAdd (profileWidth signals actions b) (Fin.castAdd _ (0 : Fin 1))) = yI := by
  simp [standaloneMap]

theorem standaloneMap_w (j) :
    standaloneMap G b P numbers xI yI wI cI
      (Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.castAdd _ j))) = wI j := by
  simp [standaloneMap]

theorem standaloneMap_c (j) :
    standaloneMap G b P numbers xI yI wI cI
      (Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.natAdd _ j))) = cI j := by
  simp [standaloneMap]

/-- The values of a valuation along `standaloneMap` form a standalone assignment. -/
theorem comp_standaloneMap (V : Fin n → ℝ) (xv : Fin (profileWidth signals actions b) → ℝ)
    (hxv : ∀ l j, V (xI l j) = xv (profileIndex b ⟨l, j⟩)) :
    V ∘ standaloneMap G b P numbers xI yI wI cI =
      G.payoffAssignmentWith numbers b P xv (V yI) (V ∘ wI) (V ∘ cI) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun q => ?_) q
  · obtain ⟨⟨l, j⟩, rfl⟩ := (profileIndex b).surjective p
    change V (standaloneMap G b P numbers xI yI wI cI (Fin.castAdd _ (profileIndex b ⟨l, j⟩))) = _
    rw [standaloneMap_x]
    simp [GameInput.payoffAssignmentWith, hxv]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · obtain rfl : q = 0 := Subsingleton.elim _ _
      change V (standaloneMap G b P numbers xI yI wI cI (Fin.natAdd _ (Fin.castAdd _ 0))) = _
      rw [standaloneMap_y]
      simp [GameInput.payoffAssignmentWith]
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · change V (standaloneMap G b P numbers xI yI wI cI
          (Fin.natAdd _ (Fin.natAdd 1 (Fin.castAdd _ q)))) = _
        rw [standaloneMap_w]
        simp [GameInput.payoffAssignmentWith]
      · change V (standaloneMap G b P numbers xI yI wI cI
          (Fin.natAdd _ (Fin.natAdd 1 (Fin.natAdd _ q)))) = _
        rw [standaloneMap_c]
        simp [GameInput.payoffAssignmentWith]

end Layout

/-- The tail block with arbitrary variable maps is the relabelling of its standalone layout. -/
theorem tailBlock_constraints_eq (G : GameInput k states actions signals rewards entries)
    (kind : TailKind) (b : Fin k → ℕ) {n extra : ℕ} (numbers : Fin extra → InputNumber)
    (hb : ∀ i, 0 < b i) (i : Fin k)
    (xI : (l : Fin k) → Fin (stratWidth signals (b l) actions) → Fin n) (yI : Fin n)
    (wI : Fin (G.tailBlock kind b).width → Fin n) (cI : Fin (G.constantWidth numbers) → Fin n) :
    (G.tailBlock kind b).constraints numbers hb i xI yI wI cI =
      (G.payoffMatrixWith numbers b (G.tailBlock kind b) hb i).relabel
        (standaloneMap G b (G.tailBlock kind b) numbers xI yI wI cI) := by
  refine Eq.trans ?_ (relabel_tailPayoffConstraints G _ kind numbers b hb i _ _ _ _).symm
  change G.tailPayoffConstraints kind numbers b hb i xI yI wI cI = _
  congr 1
  · funext l j; exact (standaloneMap_x G b (G.tailBlock kind b) numbers xI yI wI cI l j).symm
  · exact (standaloneMap_y G b (G.tailBlock kind b) numbers xI yI wI cI).symm
  · funext j; exact (standaloneMap_w G b (G.tailBlock kind b) numbers xI yI wI cI j).symm
  · funext j; exact (standaloneMap_c G b (G.tailBlock kind b) numbers xI yI wI cI j).symm

/-- **Lemma 6.3 for the tail block at a valuation**, from `tail_payoff_formula_stmt`. -/
theorem tailBlock_correct (hstmt : Statements.tail_payoff_formula_stmt)
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)} (hv : G.Valid)
    (hRep : G.Represents game) (kind : TailKind) (b : Fin k → ℕ) :
    BlockCorrect G b (G.tailBlock kind b) (kind.payoff game) where
  sound := by
    intro n extra numbers hb i xI yI wI cI V xv hx hxv hc hP
    rw [tailBlock_constraints_eq, QFMatrix.realize_relabel,
      comp_standaloneMap G b _ numbers xI yI wI cI V xv hxv] at hP
    exact ((hstmt k states actions signals rewards entries extra G game numbers kind hv hRep
      b hb i xv hx (V yI)).1 (V ∘ cI) hc).mp ⟨_, hP⟩
  complete := by
    intro n extra numbers hb i xI yI wI cI xv hx
    obtain ⟨⟨c₀, hc₀, huniq⟩, -⟩ :=
      exFO_constants k states actions signals rewards entries extra G numbers hv
    obtain ⟨wv, hw⟩ := ((hstmt k states actions signals rewards entries extra G game numbers
      kind hv hRep b hb i xv hx (kind.payoff game (decodeProfileAssignment xv hx) i)).1 c₀
      hc₀).mpr rfl
    refine ⟨wv, fun V hwV hxv hc hy => ?_⟩
    rw [tailBlock_constraints_eq, QFMatrix.realize_relabel,
      comp_standaloneMap G b _ numbers xI yI wI cI V xv hxv, hy, huniq _ hc]
    have : V ∘ wI = wv := funext hwV
    rw [this]
    exact hw

end FMS.Sec8

end
