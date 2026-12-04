module

public import FMS.Sec6.ElimChain
public import FMS.Sec6.ElimSpec

/-!
# One scheduled step of the §6 elimination system

`Inv I A M K` says that the snapshot values `A` describe the chain `M` on the state type `S`,
numbered by `I : Fin N ≃ S`: state indicators are `0` or `1`, edges at deleted states are
absent, between surviving states an edge is present iff its probability is positive, the rows
of surviving states in `M` are the snapshot rows (zero towards deleted states), the labels of
surviving edges are the snapshot labels, index `0` survives, every index below `K` survives,
and every surviving index `≥ K` other than `0` is absorbing in `M`.

For each step: soundness (the step constraints and `Inv` before give `Inv` after, for a chain
with the same value at the start) and completeness (a next snapshot satisfying the step
constraints exists).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR.ExFOR

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {N : ℕ}

/-- The snapshot invariant (see the module docstring). -/
structure Inv (I : Fin N ≃ S) (A : SnapVal N) (M : MarkovChain S) (K : ℕ) (h0 : 0 < N) :
    Prop where
  e01 : ∀ x, A.e x = 0 ∨ A.e x = 1
  pe_deleted : ∀ x y, A.e x = 0 ∨ A.e y = 0 → A.pe x y = 0
  pe_iff : ∀ x y, A.e x = 1 → A.e y = 1 →
    (A.pe x y = 1 ∧ 0 < A.p x y) ∨ (A.pe x y = 0 ∧ A.p x y = 0)
  row : ∀ x y, A.e x = 1 → M.P (I x) (I y) = if A.e y = 1 then A.p x y else 0
  label : ∀ x y, A.e x = 1 → A.e y = 1 → 0 < A.p x y →
    M.r (I x) (I y) = A.r x y ∧ M.d (I x) (I y) = A.d x y
  start : A.e ⟨0, h0⟩ = 1
  below : ∀ x : Fin N, x.val < K → A.e x = 1
  absorbing : ∀ x : Fin N, A.e x = 1 → K ≤ x.val → x.val ≠ 0 → M.P (I x) (I x) = 1

namespace Inv

variable {I : Fin N ≃ S} {A : SnapVal N} {M : MarkovChain S} {K : ℕ} {h0 : 0 < N}

theorem p_nonneg (h : Inv I A M K h0) {x y : Fin N} (hx : A.e x = 1) (hy : A.e y = 1) :
    0 ≤ A.p x y := by
  rcases h.pe_iff x y hx hy with h | h
  · exact h.2.le
  · exact h.2.ge

/-- An index with positive indicator is surviving. -/
theorem e_eq_one_of_ne_zero (h : Inv I A M K h0) {x : Fin N} (hx : A.e x ≠ 0) : A.e x = 1 :=
  (h.e01 x).resolve_left hx

/-- The sum of the indicators of the exits of a surviving `z` is positive iff `z` has a
surviving successor other than itself with positive probability. -/
theorem exit_pos_iff (h : Inv I A M K h0) {z : Fin N} (hz : A.e z = 1) :
    0 < ∑ x ∈ Finset.univ.erase z, A.pe z x ↔
      ∃ x, x ≠ z ∧ A.e x = 1 ∧ 0 < A.p z x := by
  have hval (x : Fin N) : A.pe z x = 0 ∨ (A.pe z x = 1 ∧ A.e x = 1 ∧ 0 < A.p z x) := by
    rcases h.e01 x with hx | hx
    · exact Or.inl (h.pe_deleted z x (Or.inr hx))
    · rcases h.pe_iff z x hz hx with h' | h'
      · exact Or.inr ⟨h'.1, hx, h'.2⟩
      · exact Or.inl h'.1
  constructor
  · intro hpos
    by_contra hne
    push Not at hne
    refine (not_lt.mpr (Finset.sum_nonpos fun x hx => ?_)) hpos
    rcases hval x with h' | h'
    · exact h'.le
    · exact absurd h'.2.2 (not_lt.mpr (hne x (Finset.ne_of_mem_erase hx) h'.2.1))
  · rintro ⟨x, hxz, hx, hp⟩
    refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ _⟩, ?_⟩
    · rcases hval y with h' | h'
      · exact h'.ge
      · rw [h'.1]; exact zero_le_one
    · rcases h.pe_iff z x hz hx with h' | h'
      · rw [h'.1]; exact one_pos
      · exact absurd h'.2 hp.ne'

theorem p_eq_zero_of_deleted (h : Inv I A M K h0) {x y : Fin N} (hx : A.e x = 1)
    (hy : A.e y = 1) (hpe : A.pe x y = 0) : A.p x y = 0 := by
  rcases h.pe_iff x y hx hy with h' | h'
  · rw [hpe] at h'; norm_num at h'
  · exact h'.2

/-- Row sums of surviving rows, read in the snapshot. -/
theorem row_sum (h : Inv I A M K h0) {x : Fin N} (hx : A.e x = 1) :
    ∑ y, (if A.e y = 1 then A.p x y else 0) = 1 := by
  have hs := M.P_row_sum (I x)
  rw [← Equiv.sum_comp I] at hs
  exact Eq.trans (Finset.sum_congr rfl fun y _ => (h.row x y hx).symm) hs

/-- `Inv` only depends on the surviving data of the snapshot. -/
theorem congr (h : Inv I A M K h0) {B : SnapVal N} (he : B.e = A.e)
    (hpe : ∀ x y, A.e x = 1 → A.e y = 1 → B.pe x y = A.pe x y ∧ B.p x y = A.p x y)
    (hlab : ∀ x y, A.e x = 1 → A.e y = 1 → 0 < A.p x y → B.r x y = A.r x y ∧ B.d x y = A.d x y)
    (hdel : ∀ x y, A.e x = 0 ∨ A.e y = 0 → B.pe x y = 0) : Inv I B M K h0 where
  e01 x := he ▸ h.e01 x
  pe_deleted x y hxy := hdel x y (by rwa [he] at hxy)
  pe_iff x y hx hy := by
    rw [he] at hx hy
    rw [(hpe x y hx hy).1, (hpe x y hx hy).2]; exact h.pe_iff x y hx hy
  row x y hx := by
    rw [he] at hx ⊢
    rw [h.row x y hx]
    split_ifs with hy
    · rw [(hpe x y hx hy).2]
    · rfl
  label x y hx hy hp := by
    rw [he] at hx hy
    rw [(hpe x y hx hy).2] at hp
    rw [(hlab x y hx hy hp).1, (hlab x y hx hy hp).2]; exact h.label x y hx hy hp
  start := he ▸ h.start
  below x hx := he ▸ h.below x hx
  absorbing x hx := h.absorbing x (he ▸ hx)

end Inv

variable {I : Fin N ≃ S} {A B : SnapVal N} {M : MarkovChain S} {K : ℕ} {h0 : 0 < N}

/-- **Loop step, soundness.** -/
theorem loop_sound (h : Inv I A M K h0) {z : Fin N} (hs : LoopSpec A B z) (hzK : z.val < K) :
    ∃ M' : MarkovChain S, Inv I B M' K h0 ∧
      M'.expectedMPR (I ⟨0, h0⟩) = M.expectedMPR (I ⟨0, h0⟩) ∧
      (0 < ∑ x ∈ Finset.univ.erase z, B.pe z x → B.p z z = 0) := by
  obtain ⟨hse, hzz, hcopy, hzrow⟩ := hs
  have he : B.e = A.e := funext hse
  have hz : A.e z = 1 := h.below z hzK
  have hexitB : (∑ x ∈ Finset.univ.erase z, B.pe z x) = ∑ x ∈ Finset.univ.erase z, A.pe z x :=
    Finset.sum_congr rfl fun y hy => (hzrow y (Finset.ne_of_mem_erase hy)).1
  -- the deleted-edge condition holds after the step in all cases
  have hdel : (B.pe z z = 0 ∨ B.pe z z = A.pe z z) →
      ∀ x y, A.e x = 0 ∨ A.e y = 0 → B.pe x y = 0 := by
    intro hzz' x y hxy
    by_cases hx : x = z
    · subst hx
      by_cases hy : y = x
      · subst hy; rcases hxy with h' | h' <;> rw [hz] at h' <;> norm_num at h'
      · rw [(hzrow y hy).1]; exact h.pe_deleted x y hxy
    · rw [(hcopy x y hx).1]; exact h.pe_deleted x y hxy
  rcases hzz with ⟨hexit, hB0⟩ | ⟨hnoexit, hB1⟩
  · by_cases hloop : A.pe z z = 1
    · -- the loop at `z` is eliminated
      have hq : 0 < A.p z z := by
        rcases h.pe_iff z z hz hz with h' | h'
        · exact h'.2
        · rw [hloop] at h'; norm_num at h'
      obtain ⟨x, hxz, hx, hpx⟩ := (h.exit_pos_iff hz).mp hexit
      have hrow := h.row_sum hz
      have hq1 : A.p z z < 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), if_pos hz] at hrow
        have hle : A.p z x ≤ ∑ y ∈ Finset.univ.erase z, (if A.e y = 1 then A.p z y else 0) := by
          have := Finset.single_le_sum (f := fun y => if A.e y = 1 then A.p z y else 0)
            (fun y _ => by split_ifs with hy; exacts [h.p_nonneg hz hy, le_rfl])
            (Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩)
          simpa [hx] using this
        linarith
      have hMq : M.P (I z) (I z) = A.p z z := by rw [h.row z z hz, if_pos hz]
      have hloopM : 0 < M.P (I z) (I z) := hMq ▸ hq
      have hexitM : M.P (I z) (I z) < 1 := hMq ▸ hq1
      refine ⟨M.eliminateLoop (I z) hloopM hexitM, ?_, ?_, fun _ => hB0.2.1⟩
      · have hexitProb : M.exitProb (I z) = 1 - A.p z z := by rw [M.exitProb_eq, hMq]
        have hrem : A.pe z z = 1 ∧ B.pe z z = 0 := ⟨hloop, hB0.1⟩
        have hzy (y : Fin N) (hy : y ≠ z) : B.p z y * (1 - A.p z z) = A.p z y ∧
            B.r z y = A.r z y + A.p z z / (1 - A.p z z) * A.r z z ∧
            B.d z y = A.d z y + A.p z z / (1 - A.p z z) * A.d z z := by
          rcases (hzrow y hy).2 with ⟨_, h1, h2, h3⟩ | ⟨hn, _⟩
          · have hne : (1 - A.p z z) ≠ 0 := by linarith
            refine ⟨by linarith, ?_, ?_⟩
            · field_simp; linarith
            · field_simp; linarith
          · exact absurd hrem hn
        refine
          { e01 := fun x => he ▸ h.e01 x
            pe_deleted := fun x y hxy => hdel (Or.inl hB0.1) x y (by rwa [he] at hxy)
            pe_iff := ?_
            row := ?_
            label := ?_
            start := he ▸ h.start
            below := fun x hx => he ▸ h.below x hx
            absorbing := ?_ }
        · intro x y hx hy
          rw [he] at hx hy
          by_cases hxz : x = z
          · subst hxz
            by_cases hyz : y = x
            · subst y; exact Or.inr ⟨hB0.1, hB0.2.1⟩
            · rw [(hzrow y hyz).1]
              have hne : (1 - A.p x x) ≠ 0 := by linarith
              have hp : B.p x y = A.p x y / (1 - A.p x x) := by
                rw [← (hzy y hyz).1]; field_simp
              rw [hp]
              rcases h.pe_iff x y hx hy with h' | h'
              · exact Or.inl ⟨h'.1, div_pos h'.2 (by linarith)⟩
              · exact Or.inr ⟨h'.1, by rw [h'.2, zero_div]⟩
          · rw [(hcopy x y hxz).1, (hcopy x y hxz).2.1]; exact h.pe_iff x y hx hy
        · intro x y hx
          rw [he] at hx ⊢
          by_cases hxz : x = z
          · subst hxz
            change (if I x = I x then M.loopElimRow (I x) _ else M.row (I x)) (I y) = _
            rw [if_pos rfl]
            change (if I y = I x then 0 else M.P (I x) (I y) / M.exitProb (I x)) = _
            by_cases hyz : y = x
            · subst y; rw [if_pos rfl, if_pos hx, hB0.2.1]
            · rw [if_neg (fun h' => hyz (I.injective h')), h.row x y hx, hexitProb]
              split_ifs with hy
              · have hne : (1 - A.p x x) ≠ 0 := by linarith
                rw [← (hzy y hyz).1]; field_simp
              · rw [zero_div]
          · rw [M.eliminateLoop_P_of_ne (I y) (fun h' => hxz (I.injective h')), h.row x y hx]
            split_ifs with hy
            · rw [(hcopy x y hxz).2.1]
            · rfl
        · intro x y hx hy hp
          rw [he] at hx hy
          by_cases hxz : x = z
          · subst hxz
            by_cases hyz : y = x
            · subst y; rw [hB0.2.1] at hp; exact absurd hp (lt_irrefl _)
            · have hne : (1 - A.p x x) ≠ 0 := by linarith
              have hApos : 0 < A.p x y := by
                have : A.p x y = B.p x y * (1 - A.p x x) := (hzy y hyz).1.symm
                rw [this]; exact mul_pos hp (by linarith)
              have hMpos : M.P (I x) (I y) ≠ 0 := by rw [h.row x y hx, if_pos hy]; exact hApos.ne'
              have hyx : I y ≠ I x := fun h' => hyz (I.injective h')
              have hl := h.label x y hx hy hApos
              have hll := h.label x x hx hx hq
              simp only [eliminateLoop, loopElimLabel, ne_eq, not_true_eq_false, ite_false,
                hyx, false_or, hMpos, ite_false]
              rw [hl.1, hl.2, hll.1, hll.2, hexitProb, (hzy y hyz).2.1, (hzy y hyz).2.2, hMq]
              exact ⟨rfl, rfl⟩
          · have hxz' : I x ≠ I z := fun h' => hxz (I.injective h')
            rw [(hcopy x y hxz).2.1] at hp
            have hl := h.label x y hx hy hp
            simp only [eliminateLoop, loopElimLabel, ne_eq, hxz', not_false_eq_true, ite_true]
            rw [hl.1, hl.2, (hcopy x y hxz).2.2.1, (hcopy x y hxz).2.2.2]
            exact ⟨rfl, rfl⟩
        · intro x hx hxK hx0
          rw [he] at hx
          have hxz : x ≠ z := fun h' => by subst h'; omega
          rw [M.eliminateLoop_P_of_ne (I x) (fun h' => hxz (I.injective h'))]
          exact h.absorbing x hx hxK hx0
      · exact (FMS.Sec5.lemma_5_13 S M (I z) hloopM hexitM _).symm
    · -- no loop to eliminate: nothing changes
      have hA0 : A.pe z z = 0 := by
        rcases h.e01 z with h' | h'
        · exact h.pe_deleted z z (Or.inl h')
        · rcases h.pe_iff z z h' h' with h'' | h''
          · exact absurd h''.1 hloop
          · exact h''.1
      have hAp0 : A.p z z = 0 := h.p_eq_zero_of_deleted hz hz hA0
      refine ⟨M, h.congr he ?_ ?_ (hdel (Or.inl hB0.1)), rfl, fun _ => hB0.2.1⟩
      · intro x y hx hy
        by_cases hxz : x = z
        · subst hxz
          by_cases hyz : y = x
          · subst y; exact ⟨hB0.1.trans hA0.symm, hB0.2.1.trans hAp0.symm⟩
          · refine ⟨(hzrow y hyz).1, ?_⟩
            rcases (hzrow y hyz).2 with ⟨hr, _⟩ | ⟨_, hc⟩
            · exact absurd hr.1 hloop
            · exact hc.1
        · exact ⟨(hcopy x y hxz).1, (hcopy x y hxz).2.1⟩
      · intro x y hx hy hp
        by_cases hxz : x = z
        · subst hxz
          by_cases hyz : y = x
          · subst y; rw [hAp0] at hp; exact absurd hp (lt_irrefl _)
          · rcases (hzrow y hyz).2 with ⟨hr, _⟩ | ⟨_, hc⟩
            · exact absurd hr.1 hloop
            · exact ⟨hc.2.1, hc.2.2⟩
        · exact ⟨(hcopy x y hxz).2.2.1, (hcopy x y hxz).2.2.2⟩
  · -- `z` has no exit: nothing changes
    have hnotrem : ¬ (A.pe z z = 1 ∧ B.pe z z = 0) := fun h' => by
      rw [hB1.1] at h'; norm_num at h'
    refine ⟨M, h.congr he ?_ ?_ ?_, rfl, fun hpos => absurd (hexitB ▸ hpos) hnoexit⟩
    · intro x y hx hy
      by_cases hxz : x = z
      · subst hxz
        by_cases hyz : y = x
        · subst y
          refine ⟨?_, hB1.2.1⟩
          rw [hB1.1]
          rcases h.pe_iff x x hx hx with h' | h'
          · exact h'.1.symm
          · -- the loop carries the whole row
            exfalso
            have hrow := h.row_sum hx
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos hx, h'.2, zero_add]
              at hrow
            have hzero : ∀ y ∈ Finset.univ.erase x, (if A.e y = 1 then A.p x y else 0) = 0 := by
              intro y hy
              split_ifs with hy'
              · by_contra hne
                exact hnoexit ((h.exit_pos_iff hx).mpr ⟨y, Finset.ne_of_mem_erase hy, hy',
                  lt_of_le_of_ne (h.p_nonneg hx hy') (Ne.symm hne)⟩)
              · rfl
            rw [Finset.sum_eq_zero hzero] at hrow
            norm_num at hrow
        · refine ⟨(hzrow y hyz).1, ?_⟩
          rcases (hzrow y hyz).2 with ⟨hr, _⟩ | ⟨_, hc⟩
          · exact absurd hr hnotrem
          · exact hc.1
      · exact ⟨(hcopy x y hxz).1, (hcopy x y hxz).2.1⟩
    · intro x y hx hy hp
      by_cases hxz : x = z
      · subst hxz
        by_cases hyz : y = x
        · subst y; exact ⟨hB1.2.2.1, hB1.2.2.2⟩
        · rcases (hzrow y hyz).2 with ⟨hr, _⟩ | ⟨_, hc⟩
          · exact absurd hr hnotrem
          · exact ⟨hc.2.1, hc.2.2⟩
      · exact ⟨(hcopy x y hxz).2.2.1, (hcopy x y hxz).2.2.2⟩
    · intro x y hxy
      by_cases hx : x = z
      · subst hx
        by_cases hy : y = x
        · subst hy; rcases hxy with h' | h' <;> rw [hz] at h' <;> norm_num at h'
        · rw [(hzrow y hy).1]; exact h.pe_deleted x y hxy
      · rw [(hcopy x y hx).1]; exact h.pe_deleted x y hxy

theorem Inv.loop_lt_one (h : Inv I A M K h0) {z : Fin N} (hz : A.e z = 1)
    (hexit : 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x) : A.p z z < 1 := by
  obtain ⟨x, hxz, hx, hpx⟩ := (h.exit_pos_iff hz).mp hexit
  have hrow := h.row_sum hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), if_pos hz] at hrow
  have hle : A.p z x ≤ ∑ y ∈ Finset.univ.erase z, (if A.e y = 1 then A.p z y else 0) := by
    have := Finset.single_le_sum (f := fun y => if A.e y = 1 then A.p z y else 0)
      (fun y _ => by split_ifs with hy; exacts [h.p_nonneg hz hy, le_rfl])
      (Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩)
    simpa [hx] using this
  linarith

open Classical in
/-- The snapshot after the loop step at `z`, as computed by Definition 5.11. -/
noncomputable def loopNext (A : SnapVal N) (z : Fin N) : SnapVal N :=
  let hasExit := 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x
  let removed := hasExit ∧ A.pe z z = 1
  let q := A.p z z
  { e := A.e
    pe := fun x y => if x = z ∧ y = z then (if hasExit then 0 else 1) else A.pe x y
    p := fun x y => if x = z then (if y = z then (if hasExit then 0 else q)
      else if removed then A.p z y / (1 - q) else A.p z y) else A.p x y
    r := fun x y => if x = z then (if y = z then (if hasExit then 0 else A.r z z)
      else if removed then A.r z y + q / (1 - q) * A.r z z else A.r z y) else A.r x y
    d := fun x y => if x = z then (if y = z then (if hasExit then 0 else A.d z z)
      else if removed then A.d z y + q / (1 - q) * A.d z z else A.d z y) else A.d x y }

/-- **Loop step, completeness.** -/
theorem loop_complete (h : Inv I A M K h0) {z : Fin N} (hzK : z.val < K) :
    LoopSpec A (loopNext A z) z := by
  have hz : A.e z = 1 := h.below z hzK
  refine ⟨fun x => rfl, ?_, fun x y hx => ?_, fun y hy => ?_⟩
  · by_cases hexit : 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x
    · exact Or.inl ⟨hexit, by simp only [loopNext, and_self, ↓reduceIte, hexit]⟩
    · exact Or.inr ⟨hexit, by simp only [loopNext, and_self, ↓reduceIte, hexit]⟩
  · simp [loopNext, hx]
  · refine ⟨by simp [loopNext, hy], ?_⟩
    by_cases hrem : 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x ∧ A.pe z z = 1
    · have hq := h.loop_lt_one hz hrem.1
      have hne : 1 - A.p z z ≠ 0 := by linarith
      refine Or.inl ⟨⟨hrem.2, by simp only [loopNext, and_self, ↓reduceIte, hrem.1]⟩, ?_⟩
      simp only [loopNext, hy, hrem, and_self, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · refine Or.inr ⟨fun h' => hrem ⟨?_, h'.1⟩, ?_⟩
      · by_contra hn; have := h'.2; simp only [loopNext, and_self, ↓reduceIte, hn] at this
        norm_num at this
      · simp only [loopNext, hy, hrem, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩

end FMS.Sec6

end
