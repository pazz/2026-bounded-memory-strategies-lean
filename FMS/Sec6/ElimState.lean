module

public import FMS.Sec6.ElimSteps

/-!
# The state step of the §6 elimination system

Soundness and completeness of `StateSpec` for the invariant `Inv` of `FMS/Sec6/ElimSteps.lean`.
A kept state is absorbing; a state without exit and without entry is deleted without changing
the chain; a state with an exit (and, after the loop step, without loop) is eliminated by
`eliminateStateFull`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR.ExFOR

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {N : ℕ} {I : Fin N ≃ S} {A B : SnapVal N} {M : MarkovChain S} {K : ℕ} {h0 : 0 < N}

namespace StateSpec

variable {z : Fin N}

theorem e_of_ne (hs : StateSpec A B z) {x : Fin N} (hx : x ≠ z) : B.e x = A.e x := by
  have := hs.1 x; rwa [if_neg hx] at this

theorem e_z (hs : StateSpec A B z) :
    KeepGuard A z ∧ B.e z = 1 ∨ ¬ KeepGuard A z ∧ B.e z = 0 := by
  have := hs.1 z; rwa [if_pos rfl] at this

theorem edge (hs : StateSpec A B z) {x y : Fin N} (hx : x ≠ z) (hy : y ≠ z) :
    StateEdgeSpec A B z x y := by
  have := hs.2 x y
  rwa [if_neg (fun h => hx h.1), if_neg (fun h => h.elim hx hy)] at this

theorem at_z (hs : StateSpec A B z) {x y : Fin N} (hxy : x = z ∨ y = z) :
    (B.e z = 1 ∧ (B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧
        B.d x y = A.d x y)) ∨ (¬ B.e z = 1 ∧ B.pe x y = 0) := by
  have := hs.2 x y
  by_cases h2 : x = z ∧ y = z
  · rw [if_pos h2] at this
    rcases this with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, h'.2.1⟩
  · rwa [if_neg h2, if_pos hxy] at this

/-- An edge between two other states that does not use the path through a deleted `z` keeps
its data. -/
theorem edge_nopath (hs : StateSpec A B z) {x y : Fin N} (hx : x ≠ z) (hy : y ≠ z)
    (h01 : A.pe x y = 0 ∨ A.pe x y = 1) (hnp : ¬(B.e z = 0 ∧ A.pe x z = 1 ∧ A.pe z y = 1)) :
    B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧ B.d x y = A.d x y := by
  obtain ⟨hpres, hlab⟩ := hs.edge hx hy
  refine ⟨?_, ?_⟩
  · rcases hpres with ⟨⟨hd, hdp⟩, h1⟩ | ⟨_, h2⟩
    · rcases hdp with hdir | hpath
      · rw [h1, hdir]
      · exact absurd ⟨hd, hpath⟩ hnp
    · exact h2
  · rcases hlab with ⟨hup, _⟩ | ⟨_, hc⟩
    · exact absurd hup hnp
    · exact hc

/-- Edges keep their data when `z` is kept. -/
theorem edge_keep (hs : StateSpec A B z) (hBz : B.e z = 1) (x y : Fin N)
    (h01 : A.pe x y = 0 ∨ A.pe x y = 1) :
    B.pe x y = A.pe x y ∧ B.p x y = A.p x y ∧ B.r x y = A.r x y ∧ B.d x y = A.d x y := by
  by_cases hxy : x = z ∨ y = z
  · rcases hs.at_z hxy with h' | h'
    · exact h'.2
    · exact absurd hBz h'.1
  · push Not at hxy
    exact hs.edge_nopath hxy.1 hxy.2 h01 (fun h' => by rw [hBz] at h'; norm_num at h')

end StateSpec

theorem Inv.lowerK (h : Inv I A M K h0) {K' : ℕ} (hK : K' ≤ K)
    (habs : ∀ x : Fin N, A.e x = 1 → K' ≤ x.val → x.val < K → x.val ≠ 0 →
      M.P (I x) (I x) = 1) : Inv I A M K' h0 :=
  { h with
    below := fun x hx => h.below x (by omega)
    absorbing := fun x hx hxK hx0 => by
      by_cases hlt : x.val < K
      · exact habs x hx hxK hlt hx0
      · exact h.absorbing x hx (by omega) hx0 }

theorem Inv.sum_zero_iff (h : Inv I A M K h0) {z : Fin N} {f : Fin N → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ∑ x ∈ Finset.univ.erase z, f x = 0 ↔ ∀ x, x ≠ z → f x = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by rcases hf x with h | h <;> rw [h]; norm_num)]
  simp [Finset.mem_erase]

/-- **State step, soundness.** `z` survives the loop step and has no loop if it has an exit. -/
theorem state_sound (h : Inv I A M K h0) {z : Fin N} (hs : StateSpec A B z)
    (hzK : z.val + 1 = K) (hz0 : z.val ≠ 0)
    (hloop : 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x → A.p z z = 0) :
    ∃ M' : MarkovChain S, Inv I B M' z.val h0 ∧
      M'.expectedMPR (I ⟨0, h0⟩) = M.expectedMPR (I ⟨0, h0⟩) := by
  have hz : A.e z = 1 := h.below z (by omega)
  have hpe01 (x y : Fin N) : A.pe x y = 0 ∨ A.pe x y = 1 := by
    rcases h.e01 x with hx | hx
    · exact Or.inl (h.pe_deleted x y (Or.inl hx))
    rcases h.e01 y with hy | hy
    · exact Or.inl (h.pe_deleted x y (Or.inr hy))
    rcases h.pe_iff x y hx hy with h' | h'
    · exact Or.inr h'.1
    · exact Or.inl h'.1
  have hz0' : (⟨0, h0⟩ : Fin N) ≠ z := fun h' => hz0 (by rw [← h'])
  have hsum01 (x : Fin N) : A.pe z x = 0 ∨ A.pe z x = 1 := hpe01 z x
  rcases hs.e_z with ⟨hkeep, hBz⟩ | ⟨hnkeep, hBz⟩
  · -- `z` is kept: it is absorbing and nothing changes
    have he : B.e = A.e := by
      funext x; by_cases hx : x = z
      · rw [hx, hBz, hz]
      · exact hs.e_of_ne hx
    have hk (x y : Fin N) := hs.edge_keep hBz x y (hpe01 x y)
    have h1 : Inv I B M K h0 := h.congr he (fun x y _ _ => ⟨(hk x y).1, (hk x y).2.1⟩)
      (fun x y _ _ _ => (hk x y).2.2)
      (fun x y hxy => (hk x y).1.trans (h.pe_deleted x y hxy))
    refine ⟨M, h1.lowerK (by omega) fun x hx hxK hxlt hx0 => ?_, rfl⟩
    have hxz : x = z := Fin.ext (by omega)
    subst x
    have hexit0 := (h.sum_zero_iff hsum01).mp hkeep.2.2
    have hrow := h.row_sum hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), if_pos hz,
      Finset.sum_eq_zero fun y hy => ?_, add_zero] at hrow
    · rw [h.row z z hz, if_pos hz, hrow]
    · split_ifs with hy'
      · exact h.p_eq_zero_of_deleted hz hy' (hexit0 y (Finset.ne_of_mem_erase hy))
      · rfl
  · have hBe (x : Fin N) (hx : B.e x = 1) : x ≠ z ∧ A.e x = 1 := by
      have hxz : x ≠ z := fun h' => by rw [h', hBz] at hx; norm_num at hx
      exact ⟨hxz, (hs.e_of_ne hxz) ▸ hx⟩
    have hBe01 (x : Fin N) : B.e x = 0 ∨ B.e x = 1 := by
      by_cases hx : x = z
      · rw [hx]; exact Or.inl hBz
      · rw [hs.e_of_ne hx]; exact h.e01 x
    have hBstart : B.e ⟨0, h0⟩ = 1 := by rw [hs.e_of_ne hz0']; exact h.start
    have hBbelow (x : Fin N) (hx : x.val < z.val) : B.e x = 1 := by
      have hxz : x ≠ z := fun h' => by rw [h'] at hx; exact lt_irrefl _ hx
      rw [hs.e_of_ne hxz]; exact h.below x (by omega)
    have hdelz (x y : Fin N) (hxy : x = z ∨ y = z) : B.pe x y = 0 := by
      rcases hs.at_z hxy with h' | h'
      · rw [hBz] at h'; norm_num at h'
      · exact h'.2
    by_cases hexit : 0 < ∑ x ∈ Finset.univ.erase z, A.pe z x
    · -- `z` is eliminated
      have hAzz : A.p z z = 0 := hloop hexit
      have hZ : M.P (I z) (I z) = 0 := by rw [h.row z z hz, if_pos hz, hAzz]
      have hIz (x : Fin N) (hx : x ≠ z) : I x ≠ I z := fun h' => hx (I.injective h')
      set M' := eliminateStateFull M (I z) hZ
      have hrowM' (x y : Fin N) (hx : x ≠ z) (hy : y ≠ z) :
          M'.P (I x) (I y) = M.P (I x) (I y) + M.P (I x) (I z) * M.P (I z) (I y) := by
        rw [eliminateStateFull_P_of_ne M hZ (hIz x hx), if_neg (hIz y hy)]
      -- the new probability and labels of an edge between two other surviving states
      have hnew (x y : Fin N) (hx : x ≠ z) (hy : y ≠ z) (hxA : A.e x = 1) (hyA : A.e y = 1) :
          B.p x y = A.p x y + A.p x z * A.p z y ∧
          ((B.pe x y = 1 ∧ 0 < B.p x y) ∨ (B.pe x y = 0 ∧ B.p x y = 0)) ∧
          (0 < B.p x y →
            B.r x y = (A.p x y * A.r x y + A.p x z * A.p z y * (A.r x z + A.r z y)) /
              (A.p x y + A.p x z * A.p z y) ∧
            B.d x y = (A.p x y * A.d x y + A.p x z * A.p z y * (A.d x z + A.d z y)) /
              (A.p x y + A.p x z * A.p z y)) := by
        obtain ⟨hpres, hlab⟩ := hs.edge hx hy
        have hxy01 := h.pe_iff x y hxA hyA
        have hxz01 := h.pe_iff x z hxA hz
        have hzy01 := h.pe_iff z y hz hyA
        by_cases hpath : A.pe x z = 1 ∧ A.pe z y = 1
        · have hpos : 0 < A.p x z * A.p z y := by
            rcases hxz01 with h1 | h1
            · rcases hzy01 with h2 | h2
              · exact mul_pos h1.2 h2.2
              · rw [h2.1] at hpath; norm_num at hpath
            · rw [h1.1] at hpath; norm_num at hpath
          have hpe1 : B.pe x y = 1 := by
            rcases hpres with ⟨_, h1⟩ | ⟨hn, _⟩
            · exact h1
            · exact absurd ⟨hBz, Or.inr hpath⟩ hn
          rcases hlab with ⟨_, hl⟩ | ⟨hn, _⟩
          · rcases hl with ⟨hdir, hp, hr, hd⟩ | ⟨hndir, hp, hr, hd⟩
            · have hApos : 0 < A.p x y := by
                rcases hxy01 with h1 | h1
                · exact h1.2
                · rw [h1.1] at hdir; norm_num at hdir
              have hBpos : 0 < B.p x y := by rw [hp]; linarith
              refine ⟨hp, Or.inl ⟨hpe1, hBpos⟩, fun _ => ⟨?_, ?_⟩⟩
              · rw [← hp, eq_div_iff hBpos.ne', hr]; ring
              · rw [← hp, eq_div_iff hBpos.ne', hd]; ring
            · have hA0 : A.p x y = 0 := by
                rcases hxy01 with h1 | h1
                · exact absurd h1.1 hndir
                · exact h1.2
              refine ⟨by rw [hp, hA0, zero_add], Or.inl ⟨hpe1, by rw [hp]; exact hpos⟩,
                fun _ => ⟨?_, ?_⟩⟩
              · rw [hr, hA0]; field_simp; ring
              · rw [hd, hA0]; field_simp; ring
          · exact absurd ⟨hBz, hpath⟩ hn
        · have hprod : A.p x z * A.p z y = 0 := by
            by_cases h1 : A.pe x z = 1
            · have h2 : A.pe z y ≠ 1 := fun h2 => hpath ⟨h1, h2⟩
              rcases hzy01 with h3 | h3
              · exact absurd h3.1 h2
              · rw [h3.2, mul_zero]
            · rcases hxz01 with h3 | h3
              · exact absurd h3.1 h1
              · rw [h3.2, zero_mul]
          have hc := hs.edge_nopath hx hy (hpe01 x y) (fun h' => hpath h'.2)
          refine ⟨by rw [hc.2.1, hprod, add_zero], ?_, fun hp => ⟨?_, ?_⟩⟩
          · rw [hc.1, hc.2.1]; exact hxy01
          · rw [hc.2.1] at hp
            rw [hprod, zero_mul, add_zero, add_zero, hc.2.2.1]; field_simp
          · rw [hc.2.1] at hp
            rw [hprod, zero_mul, add_zero, add_zero, hc.2.2.2]; field_simp
      have hAP (x y : Fin N) (hx : A.e x = 1) (hy : A.e y = 1) :
          M.P (I x) (I y) = A.p x y := by rw [h.row x y hx, if_pos hy]
      have hmul (x y : Fin N) (hx : A.e x = 1) (hy : A.e y = 1) :
          M.P (I x) (I y) * M.r (I x) (I y) = A.p x y * A.r x y ∧
          M.P (I x) (I y) * M.d (I x) (I y) = A.p x y * A.d x y := by
        rw [hAP x y hx hy]
        rcases h.pe_iff x y hx hy with h' | h'
        · rw [(h.label x y hx hy h'.2).1, (h.label x y hx hy h'.2).2]; exact ⟨rfl, rfl⟩
        · rw [h'.2]; simp
      have hmul2 (x y : Fin N) (hx : A.e x = 1) (hy : A.e y = 1) :
          M.P (I x) (I z) * M.P (I z) (I y) * (M.r (I x) (I z) + M.r (I z) (I y)) =
            A.p x z * A.p z y * (A.r x z + A.r z y) ∧
          M.P (I x) (I z) * M.P (I z) (I y) * (M.d (I x) (I z) + M.d (I z) (I y)) =
            A.p x z * A.p z y * (A.d x z + A.d z y) := by
        rw [hAP x z hx hz, hAP z y hz hy]
        by_cases hp : 0 < A.p x z * A.p z y
        · have h1 : 0 < A.p x z := by
            rcases (h.p_nonneg hx hz).lt_or_eq with h1 | h1
            · exact h1
            · rw [← h1, zero_mul] at hp; exact absurd hp (lt_irrefl _)
          have h2 : 0 < A.p z y := by
            rcases (h.p_nonneg hz hy).lt_or_eq with h2 | h2
            · exact h2
            · rw [← h2, mul_zero] at hp; exact absurd hp (lt_irrefl _)
          rw [(h.label x z hx hz h1).1, (h.label x z hx hz h1).2, (h.label z y hz hy h2).1,
            (h.label z y hz hy h2).2]
          exact ⟨rfl, rfl⟩
        · have h0' : A.p x z * A.p z y = 0 :=
            le_antisymm (not_lt.mp hp) (mul_nonneg (h.p_nonneg hx hz) (h.p_nonneg hz hy))
          rw [h0']; simp
      have hpathfree (x y : Fin N) (hx : x ≠ z) (hy : y ≠ z) (hxy : A.e x = 0 ∨ A.e y = 0) :
          ¬(B.e z = 0 ∧ A.pe x z = 1 ∧ A.pe z y = 1) := by
        rintro ⟨_, h1, h2⟩
        rcases hxy with h' | h'
        · rw [h.pe_deleted x z (Or.inl h')] at h1; norm_num at h1
        · rw [h.pe_deleted z y (Or.inr h')] at h2; norm_num at h2
      refine ⟨M', ⟨hBe01, ?_, ?_, ?_, ?_, hBstart, hBbelow, ?_⟩,
        expectedMPR_eliminateStateFull M hZ (hIz _ hz0')⟩
      · intro x y hxy
        by_cases hz' : x = z ∨ y = z
        · exact hdelz x y hz'
        · push Not at hz'
          rw [hs.e_of_ne hz'.1, hs.e_of_ne hz'.2] at hxy
          rw [(hs.edge_nopath hz'.1 hz'.2 (hpe01 x y) (hpathfree x y hz'.1 hz'.2 hxy)).1]
          exact h.pe_deleted x y hxy
      · intro x y hx hy
        obtain ⟨hxz, hxA⟩ := hBe x hx
        obtain ⟨hyz, hyA⟩ := hBe y hy
        exact (hnew x y hxz hyz hxA hyA).2.1
      · intro x y hx
        obtain ⟨hxz, hxA⟩ := hBe x hx
        by_cases hyz : y = z
        · subst y
          rw [eliminateStateFull_P_of_ne M hZ (hIz x hxz), if_pos rfl, if_neg]
          rw [hBz]; norm_num
        · rw [hrowM' x y hxz hyz, hs.e_of_ne hyz, h.row x y hxA, h.row z y hz, hAP x z hxA hz]
          split_ifs with hyA
          · exact (hnew x y hxz hyz hxA hyA).1.symm
          · simp
      · intro x y hx hy hp
        obtain ⟨hxz, hxA⟩ := hBe x hx
        obtain ⟨hyz, hyA⟩ := hBe y hy
        have hn := (hnew x y hxz hyz hxA hyA).2.2 hp
        have hden : M.stateElimProb (I z) (I x) (I y) = A.p x y + A.p x z * A.p z y := by
          rw [stateElimProb, hAP x y hxA hyA, hAP x z hxA hz, hAP z y hz hyA]
        simp only [M', eliminateStateFull, hIz x hxz, ite_false, stateElimLabel]
        rw [hden, (hmul x y hxA hyA).1, (hmul x y hxA hyA).2, (hmul2 x y hxA hyA).1,
          (hmul2 x y hxA hyA).2, hn.1, hn.2]
        exact ⟨rfl, rfl⟩
      · intro x hx hxK hx0
        obtain ⟨hxz, hxA⟩ := hBe x hx
        have hxK' : K ≤ x.val := by
          have : x.val ≠ z.val := fun h' => hxz (Fin.ext h')
          omega
        have habs := h.absorbing x hxA hxK' hx0
        rw [hrowM' x x hxz hxz, habs]
        have hxz0 : M.P (I x) (I z) = 0 := by
          have := M.not_edge_of_absorbing habs (Ne.symm (hIz x hxz))
          exact le_antisymm (not_lt.mp this) (M.P_nonneg _ _)
        rw [hxz0, zero_mul, add_zero]
    · -- `z` has no exit and no entry: it is deleted without changing the chain
      have hexit0 : ∑ x ∈ Finset.univ.erase z, A.pe z x = 0 := by
        refine le_antisymm (not_lt.mp hexit) (Finset.sum_nonneg fun x _ => ?_)
        rcases hsum01 x with h' | h' <;> rw [h'] <;> norm_num
      have hin0 : ∀ x, x ≠ z → A.pe x z = 0 := by
        refine (h.sum_zero_iff (fun x => hpe01 x z)).mp (le_antisymm ?_ ?_)
        · by_contra hlt
          exact hnkeep ⟨hz, lt_of_not_ge hlt, hexit0⟩
        · exact Finset.sum_nonneg fun x _ => by rcases hpe01 x z with h' | h' <;> rw [h'] <;> norm_num
      have hc (x y : Fin N) (hx : x ≠ z) (hy : y ≠ z) :=
        hs.edge_nopath hx hy (hpe01 x y) (fun h' => by rw [hin0 x hx] at h'; norm_num at h')
      refine ⟨M, ⟨hBe01, ?_, ?_, ?_, ?_, hBstart, hBbelow, ?_⟩, rfl⟩
      · intro x y hxy
        by_cases hz' : x = z ∨ y = z
        · exact hdelz x y hz'
        · push Not at hz'
          rw [hs.e_of_ne hz'.1, hs.e_of_ne hz'.2] at hxy
          rw [(hc x y hz'.1 hz'.2).1]
          exact h.pe_deleted x y hxy
      · intro x y hx hy
        obtain ⟨hxz, hxA⟩ := hBe x hx
        obtain ⟨hyz, hyA⟩ := hBe y hy
        rw [(hc x y hxz hyz).1, (hc x y hxz hyz).2.1]
        exact h.pe_iff x y hxA hyA
      · intro x y hx
        obtain ⟨hxz, hxA⟩ := hBe x hx
        by_cases hyz : y = z
        · subst y
          rw [h.row x z hxA, if_pos hz, hBz, if_neg (by norm_num)]
          exact h.p_eq_zero_of_deleted hxA hz (hin0 x hxz)
        · rw [h.row x y hxA, hs.e_of_ne hyz, (hc x y hxz hyz).2.1]
      · intro x y hx hy hp
        obtain ⟨hxz, hxA⟩ := hBe x hx
        obtain ⟨hyz, hyA⟩ := hBe y hy
        have hc' := hc x y hxz hyz
        rw [hc'.2.1] at hp
        rw [hc'.2.2.1, hc'.2.2.2]
        exact h.label x y hxA hyA hp
      · intro x hx hxK hx0
        obtain ⟨hxz, hxA⟩ := hBe x hx
        have hxK' : K ≤ x.val := by
          have : x.val ≠ z.val := fun h' => hxz (Fin.ext h')
          omega
        exact h.absorbing x hxA hxK' hx0

open Classical in
/-- The snapshot after the state step at `z` (Definition 5.8 on the surviving states). -/
noncomputable def stateNext (A : SnapVal N) (z : Fin N) : SnapVal N :=
  let keep := KeepGuard A z
  let path x y := ¬ keep ∧ A.pe x z = 1 ∧ A.pe z y = 1
  let lab (L : Fin N → Fin N → ℝ) (x y : Fin N) : ℝ :=
    if x = z ∧ y = z then (if keep then L x y else 0)
    else if x = z ∨ y = z then L x y
    else if path x y then
      (if A.pe x y = 1 then
        (A.p x y * L x y + (A.p x z * (A.p z y * L x z) + A.p x z * (A.p z y * L z y))) /
          (A.p x y + A.p x z * A.p z y)
       else L x z + L z y)
    else L x y
  { e := fun x => if x = z then (if keep then 1 else 0) else A.e x
    pe := fun x y =>
      if x = z ∧ y = z then (if keep then A.pe x y else 0)
      else if x = z ∨ y = z then (if keep then A.pe x y else 0)
      else if ¬ keep ∧ (A.pe x y = 1 ∨ A.pe x z = 1 ∧ A.pe z y = 1) then 1 else A.pe x y
    p := fun x y =>
      if x = z ∧ y = z then (if keep then A.p x y else 0)
      else if x = z ∨ y = z then A.p x y
      else if path x y then
        (if A.pe x y = 1 then A.p x y + A.p x z * A.p z y else A.p x z * A.p z y)
      else A.p x y
    r := lab A.r
    d := lab A.d }

/-- **State step, completeness.** -/
theorem state_complete (h : Inv I A M K h0) (z : Fin N) : StateSpec A (stateNext A z) z := by
  classical
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · by_cases hx : x = z
    · rw [hx]
      by_cases hk : KeepGuard A z <;> simp [stateNext, hk]
    · simp [stateNext, hx]
  · by_cases hxy : x = z ∧ y = z
    · rw [hxy.1, hxy.2]
      by_cases hk : KeepGuard A z <;> simp [stateNext, hk]
    · by_cases hor : x = z ∨ y = z
      · rw [if_neg hxy, if_pos hor]
        by_cases hk : KeepGuard A z <;> simp [stateNext, hk, hxy, hor]
      · rw [if_neg hxy, if_neg hor]
        push Not at hor
        have hez : (stateNext A z).e z = 0 ↔ ¬ KeepGuard A z := by
          by_cases hk : KeepGuard A z <;> simp [stateNext, hk]
        have hsurv {u v : Fin N} (huv : A.pe u v = 1) : A.e u = 1 ∧ A.e v = 1 := by
          have hne : A.pe u v ≠ 0 := by rw [huv]; norm_num
          refine ⟨(h.e01 u).resolve_left fun h' => hne (h.pe_deleted u v (Or.inl h')),
            (h.e01 v).resolve_left fun h' => hne (h.pe_deleted u v (Or.inr h'))⟩
        by_cases hk : KeepGuard A z
        · simp [StateEdgeSpec, stateNext, hk, hor.1, hor.2]
        by_cases hpath : A.pe x z = 1 ∧ A.pe z y = 1
        · by_cases hdir : A.pe x y = 1
          · obtain ⟨hx, hy⟩ := hsurv hdir
            obtain ⟨-, hz⟩ := hsurv hpath.1
            have hpos : 0 < A.p x y + A.p x z * A.p z y := by
              have h1 : 0 < A.p x y := by
                rcases h.pe_iff x y hx hy with h' | h'
                · exact h'.2
                · rw [hdir] at h'; norm_num at h'
              have := mul_nonneg (h.p_nonneg hx hz) (h.p_nonneg hz hy)
              linarith
            simp only [StateEdgeSpec, stateNext, hk, hor.1, hor.2, hpath, hdir, and_self,
              not_false_eq_true, true_or, ite_true, ite_false, or_self, false_and, and_true,
              true_and, not_true_eq_false, false_or, if_false]
            exact Or.inl (Or.inl ⟨by field_simp, by field_simp⟩)
          · simp [StateEdgeSpec, stateNext, hk, hor.1, hor.2, hpath, hdir]
        · simp [StateEdgeSpec, stateNext, hk, hor.1, hor.2, hpath]
          by_cases hd : A.pe x y = 1
          · exact Or.inl hd
          · exact Or.inr ⟨hd, fun h' => absurd h' hd⟩

end FMS.Sec6

end
