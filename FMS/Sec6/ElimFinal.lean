module

public import FMS.Sec6.ElimSteps

/-!
# The final snapshot of the §6 elimination system

After the last loop step every surviving index other than `0` is absorbing and index `0` is
absorbing or loop-free with exit; the final equations then compute the terminal formula of
§5.3 (`expectedMPR_terminal_of_succ`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR.ExFOR

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {N : ℕ} {I : Fin N ≃ S} {B : SnapVal N} {M : MarkovChain S} {h0 : 0 < N}

/-- The value of the final chain at the start, read in the final snapshot. -/
theorem final_value (h : Inv I B M 1 h0)
    (hloop0 : 0 < ∑ x ∈ Finset.univ.erase ⟨0, h0⟩, B.pe ⟨0, h0⟩ x → B.p ⟨0, h0⟩ ⟨0, h0⟩ = 0) :
    (∀ x : Fin N, x ≠ ⟨0, h0⟩ → B.e x = 1 → 0 < B.d x x ∧ B.p x x = 1) ∧
    (B.pe ⟨0, h0⟩ ⟨0, h0⟩ = 1 → 0 < B.d ⟨0, h0⟩ ⟨0, h0⟩ ∧
      M.expectedMPR (I ⟨0, h0⟩) = B.r ⟨0, h0⟩ ⟨0, h0⟩ / B.d ⟨0, h0⟩ ⟨0, h0⟩) ∧
    (B.pe ⟨0, h0⟩ ⟨0, h0⟩ = 0 → M.expectedMPR (I ⟨0, h0⟩) =
      ∑ x ∈ Finset.univ.erase ⟨0, h0⟩, B.pe ⟨0, h0⟩ x * (B.p ⟨0, h0⟩ x * (B.r x x / B.d x x))) := by
  set o : Fin N := ⟨0, h0⟩
  have ho := h.start
  -- surviving indices other than the start are absorbing, with positive loop duration
  have habs (x : Fin N) (hxo : x ≠ o) (hx : B.e x = 1) :
      M.P (I x) (I x) = 1 ∧ B.p x x = 1 ∧ 0 < B.d x x := by
    have hx0 : x.val ≠ 0 := fun h' => hxo (Fin.ext h')
    have hP := h.absorbing x hx (by omega) hx0
    have hp : B.p x x = 1 := by rw [h.row x x hx, if_pos hx] at hP; exact hP
    refine ⟨hP, hp, ?_⟩
    rw [← (h.label x x hx hx (by rw [hp]; norm_num)).2]
    exact M.d_pos _ _ (by rw [hP]; norm_num)
  -- a positive loop at the start carries the whole row
  have hstart_abs (hpos : 0 < B.p o o) : B.p o o = 1 := by
    have hnoexit : ¬ 0 < ∑ x ∈ Finset.univ.erase o, B.pe o x := fun h' =>
      by rw [hloop0 h'] at hpos; exact lt_irrefl _ hpos
    have hrow := h.row_sum ho
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), if_pos ho,
      Finset.sum_eq_zero fun y hy => ?_, add_zero] at hrow
    · exact hrow
    · split_ifs with hy'
      · by_contra hne
        exact hnoexit ((h.exit_pos_iff ho).mpr ⟨y, Finset.ne_of_mem_erase hy, hy',
          lt_of_le_of_ne (h.p_nonneg ho hy') (Ne.symm hne)⟩)
      · rfl
  have hMo (y : Fin N) : M.P (I o) (I y) = if B.e y = 1 then B.p o y else 0 := h.row o y ho
  have hsucc : ∀ j, 0 < M.P (I o) j → M.IsAbsorbing j := by
    intro j hj
    obtain ⟨y, rfl⟩ := I.surjective j
    rw [hMo y] at hj
    split_ifs at hj with hy
    · by_cases hyo : y = o
      · subst hyo
        show M.P (I o) (I o) = 1
        rw [hMo o, if_pos ho, hstart_abs hj]
      · exact (habs y hyo hy).1
    · exact absurd hj (lt_irrefl _)
  have hval := expectedMPR_terminal_of_succ M (I o) hsucc
  refine ⟨fun x hxo hx => ⟨(habs x hxo hx).2.2, (habs x hxo hx).2.1⟩, fun hpe => ?_, fun hpe => ?_⟩
  · have hpos : 0 < B.p o o := by
      rcases h.pe_iff o o ho ho with h' | h'
      · exact h'.2
      · rw [hpe] at h'; norm_num at h'
    have hp1 := hstart_abs hpos
    have hA : M.IsAbsorbing (I o) := by show M.P (I o) (I o) = 1; rw [hMo o, if_pos ho, hp1]
    have hl := h.label o o ho ho hpos
    refine ⟨?_, ?_⟩
    · rw [← hl.2]; exact M.d_pos _ _ (by rw [hA]; norm_num)
    · rw [hval, terminalValue, if_pos hA, hl.1, hl.2]
  · have hp0 : B.p o o = 0 := h.p_eq_zero_of_deleted ho ho hpe
    have hA : ¬ M.IsAbsorbing (I o) := by
      show M.P (I o) (I o) ≠ 1; rw [hMo o, if_pos ho, hp0]; norm_num
    rw [hval, terminalValue, if_neg hA]
    have hmap : (Finset.univ.erase o).map I.toEmbedding = Finset.univ.erase (I o) := by
      rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxo := Finset.ne_of_mem_erase hx
    simp only [Equiv.coe_toEmbedding]
    rw [hMo x]
    split_ifs with hxe
    · rcases h.pe_iff o x ho hxe with h' | h'
      · have hl := h.label x x hxe hxe (by rw [(habs x hxo hxe).2.1]; norm_num)
        rw [h'.1, one_mul, hl.1, hl.2]
      · rw [h'.1, h'.2]; simp
    · rw [h.pe_deleted o x (Or.inr ((h.e01 x).resolve_right hxe))]; simp

/-- **Final step, soundness.** -/
theorem final_sound (h : Inv I B M 1 h0)
    (hloop0 : 0 < ∑ x ∈ Finset.univ.erase ⟨0, h0⟩, B.pe ⟨0, h0⟩ x → B.p ⟨0, h0⟩ ⟨0, h0⟩ = 0)
    {val : Fin N → ℝ} {y : ℝ} (hf : FinalSpec B ⟨0, h0⟩ val y) :
    y = M.expectedMPR (I ⟨0, h0⟩) := by
  obtain ⟨hd, h1, h2⟩ := final_value h hloop0
  obtain ⟨hy, hcase, hother⟩ := hf
  rw [hy]
  rcases hcase with ⟨hpe, hv⟩ | ⟨hpe, hv⟩
  · obtain ⟨hdpos, hval⟩ := h1 hpe
    rw [hval, eq_div_iff hdpos.ne', hv]
  · rw [h2 hpe, hv]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxo := Finset.ne_of_mem_erase hx
    by_cases hxe : B.e x = 1
    · rcases hother x hxo with ⟨_, hvx⟩ | hx0
      · rw [show val x = B.r x x / B.d x x by rw [eq_div_iff (hd x hxo hxe).1.ne', hvx]]
      · rw [hx0] at hxe; norm_num at hxe
    · rw [h.pe_deleted _ x (Or.inr ((h.e01 x).resolve_right hxe))]; simp

/-- **Final step, completeness.** -/
theorem final_complete (h : Inv I B M 1 h0)
    (hloop0 : 0 < ∑ x ∈ Finset.univ.erase ⟨0, h0⟩, B.pe ⟨0, h0⟩ x → B.p ⟨0, h0⟩ ⟨0, h0⟩ = 0) :
    FinalSpec B ⟨0, h0⟩
      (fun x => if x = ⟨0, h0⟩ then M.expectedMPR (I ⟨0, h0⟩) else B.r x x / B.d x x)
      (M.expectedMPR (I ⟨0, h0⟩)) := by
  obtain ⟨hd, h1, h2⟩ := final_value h hloop0
  refine ⟨by simp, ?_, fun x hxo => ?_⟩
  · rcases h.pe_iff _ _ h.start h.start with ⟨hpe, _⟩ | ⟨hpe, _⟩
    · obtain ⟨hdpos, hval⟩ := h1 hpe
      refine Or.inl ⟨hpe, ?_⟩
      simp only [ite_true]
      rw [hval]; field_simp
    · refine Or.inr ⟨hpe, ?_⟩
      simp only [ite_true]
      rw [h2 hpe]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]
  · rcases h.e01 x with hx | hx
    · exact Or.inr hx
    · refine Or.inl ⟨hx, ?_⟩
      simp only [hxo, ite_false]
      field_simp [(hd x hxo hx).1.ne']

end FMS.Sec6

end
