module

public import FMS.Sec6.ElimState
public import FMS.Sec6.ElimFinal

/-!
# The fixed schedule of the §6 elimination system

For a sequence of snapshot values, the loop and state steps at the indices `N-1, …, 0`
(`scheduleConstraints`) carry the invariant from the first snapshot to the last
(`schedule_sound`), and the sequence computed by `loopNext` and `stateNext` satisfies them
(`schedule_complete`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.MarkovChain FMS.FOR.ExFOR


/-- The index processed in iteration `t`. -/
def schedIdx (n t : ℕ) (ht : t < n) : Fin n := ⟨n - 1 - t, by omega⟩

/-- The schedule of steps on a sequence of snapshot values. -/
def SchedSpec (n : ℕ) (snap : ℕ → SnapVal n) : Prop :=
  ∀ t (ht : t < n), LoopSpec (snap (2 * t)) (snap (2 * t + 1)) (schedIdx n t ht) ∧
    (t + 1 < n → StateSpec (snap (2 * t + 1)) (snap (2 * t + 2)) (schedIdx n t ht))

/-- The loop-done condition at the start after the last loop step. -/
def LoopDone {n : ℕ} (B : SnapVal n) (z : Fin n) : Prop :=
  0 < ∑ x ∈ Finset.univ.erase z, B.pe z x → B.p z z = 0

open Classical in
/-- The snapshot sequence computed from a first snapshot. -/
noncomputable def schedSeq (n : ℕ) (A₀ : SnapVal n) : ℕ → SnapVal n
  | 0 => A₀
  | j + 1 =>
    if h : j / 2 < n then
      (if j % 2 = 0 then loopNext (schedSeq n A₀ j) (schedIdx n (j / 2) h)
        else stateNext (schedSeq n A₀ j) (schedIdx n (j / 2) h))
    else schedSeq n A₀ j

theorem schedSeq_loop {N : ℕ} (A₀ : SnapVal N) (t : ℕ) (ht : t < N) :
    schedSeq N A₀ (2 * t + 1) = loopNext (schedSeq N A₀ (2 * t)) (schedIdx N t ht) := by
  have h1 : (2 * t) / 2 = t := by omega
  have h2 : (2 * t) % 2 = 0 := by omega
  rw [schedSeq, dif_pos (by omega)]
  simp only [h2, ite_true]
  congr 2 <;> simp [h1]

theorem schedSeq_state {N : ℕ} (A₀ : SnapVal N) (t : ℕ) (ht : t < N) :
    schedSeq N A₀ (2 * t + 2) = stateNext (schedSeq N A₀ (2 * t + 1)) (schedIdx N t ht) := by
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  rw [schedSeq, dif_pos (by omega)]
  simp only [h2, one_ne_zero, ite_false]
  congr 2 <;> simp [h1]

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {N : ℕ} {I : Fin N ≃ S} {M₀ : MarkovChain S} {h0 : 0 < N}

theorem sched_inv {snap : ℕ → SnapVal N} (hs : SchedSpec N snap)
    (hinit : Inv I (snap 0) M₀ N h0) :
    ∀ t, t < N → ∃ M : MarkovChain S, Inv I (snap (2 * t)) M (N - t) h0 ∧
      M.expectedMPR (I ⟨0, h0⟩) = M₀.expectedMPR (I ⟨0, h0⟩) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨M₀, by simpa using hinit, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨M, hM, hv⟩ := ih (by omega)
    obtain ⟨hl, hst⟩ := hs t (by omega)
    obtain ⟨M', hM', hv', hdone⟩ :=
      loop_sound hM hl (show (schedIdx N t (by omega)).val < N - t by simp [schedIdx]; omega)
    obtain ⟨M'', hM'', hv''⟩ := state_sound hM' (hst ht)
      (by simp [schedIdx]; omega) (by simp [schedIdx]; omega) hdone
    refine ⟨M'', ?_, hv''.trans (hv'.trans hv)⟩
    have : (schedIdx N t (by omega)).val = N - (t + 1) := by simp [schedIdx]; omega
    rw [this] at hM''
    simpa [Nat.mul_succ] using hM''

/-- **Schedule, soundness.** -/
theorem schedule_sound {snap : ℕ → SnapVal N} (hs : SchedSpec N snap)
    (hinit : Inv I (snap 0) M₀ N h0) :
    ∃ M : MarkovChain S, Inv I (snap (2 * N - 1)) M 1 h0 ∧
      M.expectedMPR (I ⟨0, h0⟩) = M₀.expectedMPR (I ⟨0, h0⟩) ∧
      LoopDone (snap (2 * N - 1)) ⟨0, h0⟩ := by
  obtain ⟨M, hM, hv⟩ := sched_inv hs hinit (N - 1) (by omega)
  have hz : schedIdx N (N - 1) (by omega) = ⟨0, h0⟩ := Fin.ext (by simp [schedIdx])
  obtain ⟨M', hM', hv', hdone⟩ := loop_sound hM ((hs (N - 1) (by omega)).1)
    (show (schedIdx N (N - 1) (by omega)).val < N - (N - 1) by simp [schedIdx]; omega)
  have h2 : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
  have h3 : N - (N - 1) = 1 := by omega
  rw [h2, h3] at hM'
  rw [h2, hz] at hdone
  exact ⟨M', hM', hv'.trans hv, hdone⟩

/-- **Schedule, completeness.** -/
theorem schedule_complete {A₀ : SnapVal N} (hinit : Inv I A₀ M₀ N h0) :
    SchedSpec N (schedSeq N A₀) := by
  have key : ∀ t, t < N → ∃ M : MarkovChain S, Inv I (schedSeq N A₀ (2 * t)) M (N - t) h0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨M₀, by simpa [schedSeq] using hinit⟩
    | succ t ih =>
      intro ht
      obtain ⟨M, hM⟩ := ih (by omega)
      have hlt : (schedIdx N t (by omega)).val < N - t := by simp [schedIdx]; omega
      have hl := loop_complete hM hlt
      rw [← schedSeq_loop A₀ t (by omega)] at hl
      obtain ⟨M', hM', _, hdone⟩ := loop_sound hM hl hlt
      have hst := state_complete hM' (schedIdx N t (by omega))
      rw [← schedSeq_state A₀ t (by omega)] at hst
      obtain ⟨M'', hM'', _⟩ := state_sound hM' hst
        (by simp [schedIdx]; omega) (by simp [schedIdx]; omega) hdone
      refine ⟨M'', ?_⟩
      have : (schedIdx N t (by omega)).val = N - (t + 1) := by simp [schedIdx]; omega
      rw [this] at hM''
      simpa [Nat.mul_succ] using hM''
  intro t ht
  obtain ⟨M, hM⟩ := key t ht
  have hlt : (schedIdx N t ht).val < N - t := by simp [schedIdx]; omega
  have hl := loop_complete hM hlt
  rw [← schedSeq_loop A₀ t ht] at hl
  refine ⟨hl, fun _ => ?_⟩
  obtain ⟨M', hM', _, _⟩ := loop_sound hM hl hlt
  have hst := state_complete hM' (schedIdx N t ht)
  rwa [← schedSeq_state A₀ t ht] at hst

end FMS.Sec6

end
