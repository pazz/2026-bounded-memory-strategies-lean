module

public import FMS.Statements.Sec4.SimpleOnePlayer
public import FMS.Sec4.OnePlayer

@[expose] public section

namespace FMS.Sec4

open Statements Statements.LowerBound OnePlayer

/-- The one-player construction is simple when the number of clauses is dyadic. -/
theorem theorem_3_4_dyadic_simple : Statements.theorem_3_4_dyadic_simple_stmt := by
  intro n m inst φ hφ hpow
  classical
  obtain ⟨i, hi⟩ := hpow
  refine ⟨?_, m + 1, absorbedWithin φ⟩
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨0, ?_⟩
    intro a a' h
    have : a = a' := by
      funext j
      fin_cases j
      exact h
    subst a'
    rfl
  · intro s hs
    rcases transGen_cases φ s s hs with ⟨-, h⟩ | h
    · exact h
    · exact absurd h (lt_irrefl _)
  · refine ⟨Finset.univ.image (fun j : Fin n => LBState.clause j 0), i,
      (fun s _ => s.sig), ?_, ?_⟩
    · rw [Finset.card_image_of_injective]
      · simpa using hi
      · intro x y h
        simpa using h
    · intro a ⟨t, s⟩
      have hinj : Function.Injective fun j : Fin n => (LBState.clause j 0 : LBState n m) :=
        fun x y h => by simpa using h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      change (∑ j : Fin n, if (LBState.clause j 0).emit = (t, s) then (1 / n : ℝ) else 0) = _
      split_ifs with h
      · obtain ⟨hs, ht⟩ := h
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
        have ht' : t = fun _ => (LBState.clause j 0 : LBState n m).sig := ht
        rw [Finset.sum_eq_single j]
        · simp [LBState.emit, ht']
        · intro j' _ hj'
          simp [LBState.emit, hj']
        · simp
      · apply Finset.sum_eq_zero
        intro j _
        rw [ite_eq_right]
        intro heq
        apply h
        have heq' : (LBState.clause j 0 : LBState n m).emit = (t, s) := heq
        cases heq'
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl⟩
  · intro s hs a
    rw [trans_of_ne_init φ s hs]
    exact ⟨(lbStep φ s (a 0)).emit, by simp [Distr.dirac]⟩

end FMS.Sec4

end
