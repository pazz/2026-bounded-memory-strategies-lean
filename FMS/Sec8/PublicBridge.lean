module

public import FMS.Sec2.PlayReward
public import FMS.Sec8.Traj
public import FMS.Sec8.Observed
public import FMS.Sec6.ElimInit
public import FMS.Defs.Applications.PublicInput

/-!
# §8 public memory: payoffs of an encoded expansion as observed-game payoffs

Generic bridge. Let `gm` be a game and `σ` a finite-memory profile, and let `H` be a fully
observed game with stationary rows `P`. Suppose every reachable record `e` of the chain
`gm.implChain σ` (an invariant `Inv`) has a current observed state `π e`, and the
records map to observed nodes `f e = (π e, some (act e, lab e))` so that the transition mass of
`implChain` into a fibre of `f` is the transition of `H` under `P`. Then the induced-chain
payoff of `gm` is the expected mean payoff of `P` in `H` (`payoff_eq_expected_of_lump`).
The `implChain` run starts with the padded record `implStart`, which is mapped to the
initial node `(y₀, none)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.PublicBridge

open MeasureTheory ProbabilityTheory Filter FMS.ObservedGame

/-- Decidable equality of observed nodes (instance search does not unfold `Node` well). -/
instance instDecidableEqNode {k : ℕ} {X L : Type*} {A : Fin k → Type*} [DecidableEq X]
    [∀ i, DecidableEq (A i)] [DecidableEq L] [∀ i, Fintype (A i)] : DecidableEq (Node X A L) :=
  inferInstanceAs (DecidableEq (X × Option (((i : Fin k) → A i) × L)))

section Generic

variable {k : ℕ} {S A Sig : Type} [Fintype S] [Fintype A] [Fintype Sig]
  [DecidableEq S] [DecidableEq Sig]
  (gm : Game k S A Sig) (σ : FMProfile k A Sig)
  {Y L : Type} {B : Fin k → Type} [Fintype Y] [Fintype L] [∀ i, Fintype (B i)]
  [DecidableEq Y] [∀ i, DecidableEq (B i)] [DecidableEq L]
  (H : ObservedGame k Y B L) (P : Stationary Y B) (y₀ : Y)
  (π : gm.MixedStep (Game.implProfile σ) → Y)
  (act : gm.MixedStep (Game.implProfile σ) → (i : Fin k) → B i)
  (lab : gm.MixedStep (Game.implProfile σ) → L)

/-- The observed node of a record. -/
def nodeOf (e : gm.MixedStep (Game.implProfile σ)) : Node Y B L := (π e, some (act e, lab e))

/-- The trace map: the initial node, then the nodes of the records. -/
def traceOf (ω : ℕ → gm.MixedStep (Game.implProfile σ)) : Trace Y B L :=
  fun t => if t = 0 then (y₀, none) else nodeOf gm σ π act lab (ω t)

theorem next_stationary (h : Past Y B L) (x : Y) :
    H.next (stationaryProfile P) h x = H.next (stationaryProfile P) [] x := rfl

theorem runMeasure_eq_traj {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (M : MarkovChain T) (t : T) :
    M.runMeasure t = Kernel.trajMeasure (X := fun _ => T) (Distr.dirac t).toPMF.toMeasure
      M.histKernel := by
  rw [MarkovChain.runMeasure, FMS.Sec8.Traj.toMeasure_dirac]

theorem histKernel_eq {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (M : MarkovChain T) (n : ℕ)
    (z : (i : Finset.Iic n) → T) :
    M.histKernel n z = (M.row (z ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toPMF.toMeasure := by
  simp only [MarkovChain.histKernel, MarkovChain.stepKernel, Kernel.comap_apply,
    Kernel.ofFunOfCountable, Kernel.coe_mk]

variable (Inv : gm.MixedStep (Game.implProfile σ) → Prop)

include gm in
/-- **Lumping onto an observed game.** -/
theorem map_run_eq_playLaw
    (hstart : Inv (gm.implStart σ)) (hπ0 : π (gm.implStart σ) = y₀)
    (hinv : ∀ e e', Inv e → 0 < (gm.implChain σ).P e e' → Inv e')
    (hstep : ∀ e, Inv e → ∀ y, ∑ e', (if nodeOf gm σ π act lab e' = y then
      (gm.implChain σ).P e e' else 0) = H.next (stationaryProfile P) [] (π e) y) :
    ((gm.implChain σ).runMeasure (gm.implStart σ)).map (traceOf gm σ y₀ π act lab) =
      H.playLaw (stationaryProfile P) y₀ := by
  rw [runMeasure_eq_traj, playLaw_eq]
  refine FMS.Sec8.Traj.map_trajMeasure_of_adapted (Distr.dirac (gm.implStart σ))
    (fun n z => (gm.implChain σ).row (z ⟨n, Finset.mem_Iic.2 le_rfl⟩))
    (gm.implChain σ).histKernel (histKernel_eq _) _
    (H.stageD (stationaryProfile P)) _ (H.historyKernel_eq _) _
    (fun t ω ω' h => by simp only [traceOf, h t le_rfl]) (fun y => ?_) (fun n ω hg y => ?_)
  · simp only [traceOf]
    rw [Finset.sum_eq_single (gm.implStart σ)]
    · simp [Distr.dirac, eq_comm]
    · intro b _ hb; simp [Distr.dirac, hb]
    · simp
  · -- the invariant along good prefixes
    have hω0 : ω 0 = gm.implStart σ := by
      have := hg.1
      by_contra hne
      simp [Distr.dirac, hne] at this
    have hInv : ∀ t ≤ n, Inv (ω t) := by
      intro t ht
      induction t with
      | zero => rw [hω0]; exact hstart
      | succ t ih =>
        have hpos := hg.2 t (by omega)
        exact hinv _ _ (ih (by omega)) (by simpa [MarkovChain.row] using hpos)
    have hcur : (traceOf gm σ y₀ π act lab ω n).1 = π (ω n) := by
      rcases n with _ | n
      · simp [traceOf, hω0, hπ0]
      · simp [traceOf, nodeOf]
    rw [H.stageD_frestrictLe, next_stationary, hcur, ← hstep _ (hInv n le_rfl) y]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [traceOf, MarkovChain.row, Function.update_self, Nat.add_one_ne_zero, if_false]
    split_ifs <;> rfl

theorem rewardAt_traceOf (rlab : L → ℝ) (ω : ℕ → gm.MixedStep (Game.implProfile σ)) (t : ℕ) :
    rewardAt rlab (traceOf gm σ y₀ π act lab ω) t = rlab (lab (ω (t + 1))) := by
  simp [rewardAt, traceOf, nodeOf]

theorem measurable_traceOf : Measurable (traceOf gm σ y₀ π act lab) :=
  FMS.Sec8.Traj.measurable_of_adapted _ (gm.implStart σ)
    (fun t ω ω' h => by simp only [traceOf, h t le_rfl])

include gm in
/-- **The bridge.** -/
theorem payoff_eq_expected_of_lump
    (hstart : Inv (gm.implStart σ)) (hπ0 : π (gm.implStart σ) = y₀)
    (hinv : ∀ e e', Inv e → 0 < (gm.implChain σ).P e e' → Inv e')
    (hstep : ∀ e, Inv e → ∀ y, ∑ e', (if nodeOf gm σ π act lab e' = y then
      (gm.implChain σ).P e e' else 0) = H.next (stationaryProfile P) [] (π e) y)
    (rlab : L → ℝ) (j : Fin k) (hr : ∀ e, rlab (lab e) = ((e.1.reward j : ℚ) : ℝ)) :
    gm.payoff σ j = H.expected (stationaryProfile P) y₀ (meanObjective rlab) := by
  rw [← gm.play_payoff_eq_payoff σ j, Game.playPayoff, Game.playExpectedObjective,
    Game.playMeasure_eq_map, ObservedGame.expected,
    ← map_run_eq_playLaw gm σ H P y₀ π act lab Inv hstart hπ0 hinv hstep,
    integral_map (gm.measurable_playOf σ).aemeasurable
      (gm.measurable_LMP j).aestronglyMeasurable,
    integral_map (measurable_traceOf gm σ y₀ π act lab).aemeasurable
      (measurable_meanObjective rlab).aestronglyMeasurable]
  congr 1
  funext ω
  simp only [meanObjective, Game.LMP, rewardAt_traceOf, hr]
  rfl

end Generic


section Public

open FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {game : Game k (Fin states) (Fin actions) (Fin signals)} {m : Modes b}
  {gm : Game k (Fin (publicStates k states signals b)) (Fin (publicActions actions b))
    (Fin (publicStates k states signals b))}

/-- Rewards of the expansion as rewards of the original game (same literals). -/
def labelMap (hRep : G.Represents game) (hRm : (G.publicInput b m).Represents gm)
    (r : Fin k → gm.rewards) : Fin k → game.rewards :=
  fun i => ⟨(r i : ℚ), by
    obtain ⟨q, hq⟩ := (hRm.2.2.1 _).mp (r i).2
    exact (hRep.2.2.1 _).mpr ⟨q, hq⟩⟩

theorem probability_publicInput (t : Fin entries) (sv : Fin k → Fin signals) (mm : Modes b)
    (nm : Fin k → Fin (publicModeBound b)) :
    (G.publicInput b m).probability (publicEntryIndex b (t, (sv, mm), nm)) = G.probability t := by
  unfold GameInput.probability
  rw [publicInput_entry]
  dsimp only
  rw [rowMass_publicInput]

theorem entryRewards_publicInput (hRep : G.Represents game)
    (hRm : (G.publicInput b m).Represents gm) (t : Fin entries) (sv : Fin k → Fin signals)
    (mm : Modes b) (nm : Fin k → Fin (publicModeBound b)) (r : Fin k → gm.rewards) :
    Sec6.entryRewards hRm (publicEntryIndex b (t, (sv, mm), nm)) = r ↔
      Sec6.entryRewards hRep t = labelMap hRep hRm r := by
  simp only [funext_iff, Subtype.ext_iff, Sec6.entryRewards, labelMap, publicInput_entry]
  rfl

theorem trans_public (hRep : G.Represents game) (hRm : (G.publicInput b m).Represents gm)
    (v : Fin states) (sv : Fin k → Fin signals) (mm : Modes b) (a : Fin k → Fin actions)
    (n : Fin k → Fin (publicModeBound b)) (r : Fin k → gm.rewards)
    (s' : Fin k → Fin (publicStates k states signals b)) (v' : Fin states)
    (sv' : Fin k → Fin signals) (mm' : Modes b) :
    gm.trans (publicIndex b (v, sv, mm)) (fun i => publicAction b (a i, n i))
        (r, s', publicIndex b (v', sv', mm')) =
      if s' = (fun _ => publicIndex b (v', sv', mm')) ∧ mm' = (fun i => publicClamp mm i (n i))
      then game.trans v a (labelMap hRep hRm r, sv', v') else 0 := by
  classical
  rw [Sec6.trans_eq_table hRm, ← (publicEntryIndex (entries := entries) b).sum_comp]
  simp only [Fintype.sum_prod_type, probability_publicInput, entryRewards_publicInput hRep hRm,
    publicInput_entry]
  have hact : ∀ (t : Fin entries) (n' : Fin k → Fin (publicModeBound b)),
      ((fun i => publicAction b ((G.entry t).action i, n' i)) =
        fun i => publicAction b (a i, n i)) ↔ ((G.entry t).action = a ∧ n' = n) := by
    intro t n'
    constructor
    · intro h
      have h' := fun i => Prod.mk.inj ((publicAction b).injective (congrFun h i))
      exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩
    · rintro ⟨h1, rfl⟩; rw [h1]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Sec6.trans_eq_table hRep]
    refine Finset.sum_congr rfl fun t _ => ?_
    have key : ∀ sv'' mm'' n'', (publicIndex b ((G.entry t).source, sv'', mm'') =
          publicIndex b (v, sv, mm) ∧
        (fun i => publicAction b ((G.entry t).action i, n'' i)) =
          (fun i => publicAction b (a i, n i)) ∧
        (fun _ => publicIndex b ((G.entry t).target, (G.entry t).signal,
          fun i => publicClamp mm'' i (n'' i))) =
          (fun _ : Fin k => publicIndex b (v', sv', fun i => publicClamp mm i (n i))) ∧
        publicIndex b ((G.entry t).target, (G.entry t).signal,
          fun i => publicClamp mm'' i (n'' i)) =
          publicIndex b (v', sv', fun i => publicClamp mm i (n i)) ∧
        Sec6.entryRewards hRep t = labelMap hRep hRm r) ↔
        ((sv'' = sv ∧ mm'' = mm ∧ n'' = n) ∧
          ((G.entry t).source = v ∧ (G.entry t).action = a ∧ (G.entry t).signal = sv' ∧
            (G.entry t).target = v' ∧ Sec6.entryRewards hRep t = labelMap hRep hRm r)) := by
      intro sv'' mm'' n''
      rw [hact, (publicIndex b).injective.eq_iff, (publicIndex b).injective.eq_iff]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, -, ⟨h7, h8, -⟩, h10⟩
        exact ⟨⟨h2, h3, h5⟩, h1, h4, h8, h7, h10⟩
      · rintro ⟨⟨rfl, rfl, rfl⟩, h4, h5, h6, h7, h8⟩
        exact ⟨⟨h4, rfl, rfl⟩, ⟨h5, rfl⟩, by rw [h7, h6], ⟨h7, h6, rfl⟩, h8⟩
    simp only [key, ite_and]
    simp
  · refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun sv'' _ =>
      Finset.sum_eq_zero fun mm'' _ => Finset.sum_eq_zero fun n'' _ => ?_
    refine ite_eq_right_iff.mpr fun hc => absurd hc ?_
    rintro ⟨hs, ha, hsg, ht, -⟩
    rw [(publicIndex b).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := (hact t n'').mp ha
    obtain ⟨-, -, rfl⟩ := hs
    apply h
    refine ⟨?_, ?_⟩
    · rw [← hsg, ht]
    · rw [(publicIndex b).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq] at ht
      exact ht.2.2.symm

/-- Decoding of a public-observation code. -/
def decode (c : Fin (publicStates k states signals b)) :
    (Fin states × (Fin k → Fin signals)) × Modes b :=
  ((((publicIndex b).symm c).1, ((publicIndex b).symm c).2.1), ((publicIndex b).symm c).2.2)

@[simp] theorem decode_publicIndex (v : Fin states) (sv : Fin k → Fin signals) (mm : Modes b) :
    decode (publicIndex b (v, sv, mm)) = ((v, sv), mm) := by
  simp [decode]

theorem publicIndex_decode (c : Fin (publicStates k states signals b)) :
    publicIndex b ((decode c).1.1, (decode c).1.2, (decode c).2) = c := by
  simp [decode]

/-- Decoding of an expanded action at mode vector `mm`. -/
def decAct (mm : Modes b) (i : Fin k) (c : Fin (publicActions actions b)) :
    Fin actions × Fin (b i) :=
  (((publicAction b).symm c).1, publicClamp mm i ((publicAction b).symm c).2)

theorem image_apply_of_injective {X Z : Type*} [Fintype X] [Fintype Z] (p : Distr X)
    {f : X → Z} (hf : Function.Injective f) (x : X) : p.image f (f x) = p x := by
  rw [Distr.image_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hf.eq_iff, hy]
  · simp

theorem labelMap_bijective (hRep : G.Represents game) (hRm : (G.publicInput b m).Represents gm) :
    Function.Bijective (labelMap hRep hRm) := by
  refine ⟨fun r r' h => funext fun i => Subtype.ext ?_, fun l => ?_⟩
  · have := congrFun h i
    simpa [labelMap] using congrArg Subtype.val this
  · refine ⟨fun i => ⟨(l i : ℚ), ?_⟩, funext fun i => rfl⟩
    obtain ⟨q, hq⟩ := (hRep.2.2.1 _).mp (l i).2
    exact (hRm.2.2.1 _).mpr ⟨q, hq⟩

/-- The row of the expansion at a public observation, summed over the outcomes with a given
observed node. -/
theorem inner_public (hRep : G.Represents game) (hRm : (G.publicInput b m).Represents gm)
    (v : Fin states) (sv : Fin k → Fin signals) (mm : Modes b)
    (α : Fin k → Fin (publicActions actions b))
    (y1 : (Fin states × (Fin k → Fin signals)) × Modes b)
    (u : (i : Fin k) → Fin actions × Fin (b i)) (l : Fin k → game.rewards) :
    (∑ r : Fin k → gm.rewards, ∑ s' : Fin k → Fin (publicStates k states signals b),
      ∑ x' : Fin (publicStates k states signals b),
        if ((decode x', some ((fun i => (((publicAction b).symm (α i)).1, (decode x').2 i)),
            labelMap hRep hRm r)) : Node _ (fun i => Fin actions × Fin (b i)) (Fin k → game.rewards)) =
            (y1, some (u, l))
        then gm.trans (publicIndex b (v, sv, mm)) α (r, s', x') else 0) =
      if (∀ i, decAct mm i (α i) = u i) ∧ y1.2 = (fun i => (u i).2) then
        game.trans v (fun i => (u i).1) (l, y1.1.2, y1.1.1) else 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin k → Fin actions, a = fun i => ((publicAction b).symm (α i)).1 :=
    ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin k → Fin (publicModeBound b),
    n = fun i => ((publicAction b).symm (α i)).2 := ⟨_, rfl⟩
  have hα : α = fun i => publicAction b (a i, n i) := by rw [ha, hn]; exact publicAction_eta b α
  have ha' : ∀ i, ((publicAction b).symm (α i)).1 = a i := fun i => by rw [ha]
  simp only [ha']
  -- reindex the target by public observations
  have step1 : ∀ r s', (∑ x' : Fin (publicStates k states signals b),
      if ((decode x', some ((fun i => (a i, (decode x').2 i)), labelMap hRep hRm r)) :
          Node _ (fun i => Fin actions × Fin (b i)) (Fin k → game.rewards)) = (y1, some (u, l))
      then gm.trans (publicIndex b (v, sv, mm)) α (r, s', x') else 0) =
      if (fun i => (a i, y1.2 i)) = u ∧ labelMap hRep hRm r = l then
        gm.trans (publicIndex b (v, sv, mm)) α
          (r, s', publicIndex b (y1.1.1, y1.1.2, y1.2)) else 0 := by
    intro r s'
    rw [Finset.sum_eq_single (publicIndex b (y1.1.1, y1.1.2, y1.2))]
    · simp only [decode_publicIndex, Prod.mk.injEq, Option.some.injEq, true_and]
    · intro x' _ hx'
      rw [if_neg]
      simp only [Prod.mk.injEq, not_and]
      intro h1
      exact absurd (by rw [← h1, publicIndex_decode]) hx'
    · simp
  simp only [step1]
  rw [hα]
  simp only [trans_public hRep hRm]
  -- collapse the signal vector
  have step2 : ∀ r, (∑ s' : Fin k → Fin (publicStates k states signals b),
      if (fun i => (a i, y1.2 i)) = u ∧ labelMap hRep hRm r = l then
        (if s' = (fun _ => publicIndex b (y1.1.1, y1.1.2, y1.2)) ∧
            y1.2 = (fun i => publicClamp mm i (n i))
          then game.trans v a (labelMap hRep hRm r, y1.1.2, y1.1.1) else 0) else 0) =
      if (fun i => (a i, y1.2 i)) = u ∧ labelMap hRep hRm r = l ∧
          y1.2 = (fun i => publicClamp mm i (n i)) then
        game.trans v a (labelMap hRep hRm r, y1.1.2, y1.1.1) else 0 := by
    intro r
    simp only [ite_and]
    rw [Finset.sum_eq_single (fun _ => publicIndex b (y1.1.1, y1.1.2, y1.2))]
    · simp
    · intro s' _ hs'; simp [hs']
    · simp
  simp only [step2]
  -- collapse the reward vector
  rw [Fintype.sum_bijective _ (labelMap_bijective hRep hRm) _
    (fun l' => if (fun i => (a i, y1.2 i)) = u ∧ l' = l ∧
          y1.2 = (fun i => publicClamp mm i (n i)) then game.trans v a (l', y1.1.2, y1.1.1) else 0)
    (fun _ => rfl)]
  -- compare the conditions
  have hu : (fun i => (a i, y1.2 i)) = u ∧ y1.2 = (fun i => publicClamp mm i (n i)) ↔
      (∀ i, decAct mm i (publicAction b (a i, n i)) = u i) ∧ y1.2 = (fun i => (u i).2) := by
    simp only [decAct, Equiv.symm_apply_apply, funext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, (h2 i).symm.trans (h1 i).2⟩, fun i => (h1 i).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, h2 i⟩, fun i => (h2 i).trans (h1 i).2.symm⟩
  by_cases h1 : (fun i => (a i, y1.2 i)) = u
  · simp only [h1, true_and, ite_and, if_true, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases h2 : y1.2 = (fun i => publicClamp mm i (n i))
    · have ha2 : a = fun i => (u i).1 := funext fun i => congrArg Prod.fst (congrFun h1 i)
      rw [if_pos h2, if_pos (hu.mp ⟨h1, h2⟩).1, if_pos (hu.mp ⟨h1, h2⟩).2, ha2]
    · rw [if_neg h2]
      split_ifs with hA hB
      · exact absurd (hu.mpr ⟨hA, hB⟩).2 h2
      · rfl
      · rfl
  · simp only [h1, false_and, if_false, Finset.sum_const_zero]
    rw [if_neg (fun h' => h1 (hu.mpr h').1)]

/-- The public-mode model of `game.asObserved`, one stage under stationary rows. -/
theorem next_public (P : Stationary ((Fin states × (Fin k → Fin signals)) × Modes b)
      (fun i => Fin actions × Fin (b i))) (m₁ : Modes b)
    (x : (Fin states × (Fin k → Fin signals)) × Modes b)
    (y1 : (Fin states × (Fin k → Fin signals)) × Modes b)
    (u : (i : Fin k) → Fin actions × Fin (b i)) (l : Fin k → game.rewards) :
    (game.asObserved.withPublicModes b m₁).next (stationaryProfile P) [] x (y1, some (u, l)) =
      (∏ i, P i x (u i)) * (if y1.2 = (fun i => (u i).2) then
        game.trans x.1.1 (fun i => (u i).1) (l, y1.1.2, y1.1.1) else 0) := by
  classical
  rw [ObservedGame.next]
  simp only [Distr.mix_apply, Distr.independent_apply]
  rw [Finset.sum_eq_single u]
  · congr 1
    rw [Distr.image_apply, Finset.sum_eq_single (l, y1)]
    · simp only [if_pos rfl]
      simp only [ObservedGame.withPublicModes, Game.asObserved]
      by_cases h : y1.2 = fun i => (u i).2
      · rw [if_pos h]
        have : (y1 : (Fin states × (Fin k → Fin signals)) × Modes b) =
            (y1.1, fun i => (u i).2) := by rw [← h]
        rw [this, image_apply_of_injective _ (f := fun p : (Fin k → game.rewards) ×
            (Fin states × (Fin k → Fin signals)) => (p.1, (p.2, fun i => (u i).2)))
            (fun p q h => by simpa [Prod.ext_iff] using h) (l, y1.1)]
        rw [show ((l, y1.1) : (Fin k → game.rewards) × (Fin states × (Fin k → Fin signals))) =
            (fun p : (Fin k → game.rewards) × (Fin k → Fin signals) × Fin states =>
              (p.1, (p.2.2, p.2.1))) (l, y1.1.2, y1.1.1) from rfl,
          image_apply_of_injective _ (fun p q h => by simpa [Prod.ext_iff, and_comm] using h)]
        simp only [ite_true]
      · rw [if_neg h, Distr.image_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg]
        intro hp
        apply h
        rw [← (Prod.mk.inj hp).2]
    · intro p _ hp
      rw [if_neg]
      intro h
      apply hp
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.2.2 h.1
    · simp
  · intro u' _ hu'
    rw [Distr.image_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => ?_)
    rw [if_neg]
    intro h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact hu' h.2.1
  · simp

theorem next_public_none (P : Stationary ((Fin states × (Fin k → Fin signals)) × Modes b)
      (fun i => Fin actions × Fin (b i))) (m₁ : Modes b)
    (x y1 : (Fin states × (Fin k → Fin signals)) × Modes b) :
    (game.asObserved.withPublicModes b m₁).next (stationaryProfile P) [] x (y1, none) = 0 := by
  classical
  rw [ObservedGame.next]
  simp only [Distr.mix_apply]
  refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
  rw [Distr.image_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [if_neg]
  simp

section Lump

variable (hRep : G.Represents game) (hRm : (G.publicInput b m).Represents gm)
  (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b)))

/-- Current public observation of a record. -/
def piP (e : gm.MixedStep (Game.implProfile σ)) :
    (Fin states × (Fin k → Fin signals)) × Modes b :=
  decode (Game.Step.state e.1)

/-- The joint public action of a record (original action, new own mode). -/
def actP (e : gm.MixedStep (Game.implProfile σ)) : (i : Fin k) → Fin actions × Fin (b i) :=
  fun i => (((publicAction b).symm (Game.Step.act e.1 i)).1, (decode (Game.Step.state e.1)).2 i)

/-- The reward label of a record. -/
def labP (e : gm.MixedStep (Game.implProfile σ)) : Fin k → game.rewards :=
  labelMap hRep hRm (Game.Step.reward e.1)

theorem step_state_mk (a : Fin k → Fin (publicActions actions b)) (r : Fin k → gm.rewards)
    (s : Fin k → Fin (publicStates k states signals b)) (x : Fin (publicStates k states signals b)) :
    Game.Step.state (G := gm) (a, r, s, x) = x := rfl
theorem step_act_mk (a : Fin k → Fin (publicActions actions b)) (r : Fin k → gm.rewards)
    (s : Fin k → Fin (publicStates k states signals b)) (x : Fin (publicStates k states signals b)) :
    Game.Step.act (G := gm) (a, r, s, x) = a := rfl
theorem step_reward_mk (a : Fin k → Fin (publicActions actions b)) (r : Fin k → gm.rewards)
    (s : Fin k → Fin (publicStates k states signals b)) (x : Fin (publicStates k states signals b)) :
    Game.Step.reward (G := gm) (a, r, s, x) = r := rfl
theorem step_sig_mk (a : Fin k → Fin (publicActions actions b)) (r : Fin k → gm.rewards)
    (s : Fin k → Fin (publicStates k states signals b)) (x : Fin (publicStates k states signals b)) :
    Game.Step.sig (G := gm) (a, r, s, x) = s := rfl

theorem sum_implChain_ite {Z : Type} [DecidableEq Z] (e : gm.MixedStep (Game.implProfile σ))
    (F : gm.Step → Z) (z : Z) :
    ∑ e' : gm.MixedStep (Game.implProfile σ), (if F e'.1 = z then (gm.implChain σ).P e e' else 0) =
      ∑ st : gm.Step, if F st = z then
        (∏ i, (σ i).act (e.2 i) (Game.Step.sig e.1 i) (Game.Step.act st i)) *
          gm.trans (Game.Step.state e.1) (Game.Step.act st)
            (Game.Step.reward st, Game.Step.sig st, Game.Step.state st) else 0 := by
  classical
  have hsplit : ∀ f : gm.MixedStep (Game.implProfile σ) → ℝ,
      ∑ e', f e' = ∑ st : gm.Step, ∑ mem : (i : Fin k) → (σ i).Mem, f (st, mem) :=
    fun f => Fintype.sum_prod_type f
  rw [hsplit]
  refine Finset.sum_congr rfl fun st _ => ?_
  split_ifs with h
  · show ∑ mem : (i : Fin k) → (σ i).Mem, (∏ i, (σ i).act (e.2 i) (Game.Step.sig e.1 i)
        (Game.Step.act st i) * (σ i).up (e.2 i) (Game.Step.sig e.1 i) (Game.Step.act st i)
          (mem i)) * gm.trans (Game.Step.state e.1) (Game.Step.act st)
            (Game.Step.reward st, Game.Step.sig st, Game.Step.state st) = _
    rw [← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun i m' => (σ i).act (e.2 i) (Game.Step.sig e.1 i)
      (Game.Step.act st i) * (σ i).up (e.2 i) (Game.Step.sig e.1 i) (Game.Step.act st i) m')]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Distr.sum_eq_one, mul_one]
  · simp

include hRep hRm in
theorem hstep_public (hσ : σ ∈ boundedProfiles (fun _ => 1)) (m₁ : Modes b)
    (e : gm.MixedStep (Game.implProfile σ))
    (hInv : Game.Step.sig e.1 = fun _ => Game.Step.state e.1)
    (y : Node ((Fin states × (Fin k → Fin signals)) × Modes b)
      (fun i => Fin actions × Fin (b i)) (Fin k → game.rewards)) :
    ∑ e', (if nodeOf gm σ (piP σ) (actP σ) (labP hRep hRm σ) e' = y then
      (gm.implChain σ).P e e' else 0) =
      (game.asObserved.withPublicModes b m₁).next (stationaryProfile (publicStationary b σ)) []
        (piP σ e) y := by
  have hmem : ∀ i, (e.2 i : (σ i).Mem) = (σ i).m₀ := fun i => by
    haveI : Subsingleton (σ i).Mem := Fintype.card_le_one_iff_subsingleton.mp (hσ i)
    exact Subsingleton.elim (α := (σ i).Mem) _ _
  refine Eq.trans (Eq.trans ?_ (sum_implChain_ite σ e (fun st : gm.Step =>
    ((decode (Game.Step.state st),
      some ((fun i => (((publicAction b).symm (Game.Step.act st i)).1,
        (decode (Game.Step.state st)).2 i)), labelMap hRep hRm (Game.Step.reward st))) :
        Node ((Fin states × (Fin k → Fin signals)) × Modes b) (fun i => Fin actions × Fin (b i))
          (Fin k → game.rewards))) y)) ?_
  · rfl
  simp only [hmem, hInv]
  set c := Game.Step.state e.1 with hc
  have hcd : c = publicIndex b ((decode c).1.1, (decode c).1.2, (decode c).2) :=
    (publicIndex_decode c).symm
  change ∑ st : (Fin k → Fin (publicActions actions b)) × (Fin k → gm.rewards) ×
    (Fin k → Fin (publicStates k states signals b)) × Fin (publicStates k states signals b), _ = _
  simp only [Fintype.sum_prod_type]
  simp only [step_state_mk, step_act_mk, step_reward_mk, step_sig_mk]
  rcases y with ⟨y1, _ | ⟨u, l⟩⟩
  · rw [next_public_none]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp
  · rw [next_public]
    have hin := fun α => inner_public hRep hRm (decode c).1.1 (decode c).1.2 (decode c).2 α y1 u l
    rw [← hcd] at hin
    have hL : ∀ α : Fin k → Fin (publicActions actions b),
        (∑ r : Fin k → gm.rewards, ∑ s' : Fin k → Fin (publicStates k states signals b),
          ∑ x' : Fin (publicStates k states signals b),
          if ((decode x', some ((fun i => (((publicAction b).symm (α i)).1, (decode x').2 i)),
              labelMap hRep hRm r)) : Node _ (fun i => Fin actions × Fin (b i))
                (Fin k → game.rewards)) = (y1, some (u, l))
          then (∏ i, (σ i).act (σ i).m₀ c (α i)) * gm.trans c α (r, s', x') else 0) =
        (∏ i, (σ i).act (σ i).m₀ c (α i)) *
          (if (∀ i, decAct (decode c).2 i (α i) = u i) ∧ y1.2 = (fun i => (u i).2) then
            game.trans (decode c).1.1 (fun i => (u i).1) (l, y1.1.2, y1.1.1) else 0) := by
      intro α
      rw [← hin α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      split_ifs <;> simp
    -- the decoded rows
    have hP : ∀ i, publicStationary b σ i (piP σ e) (u i) =
        ∑ cc, if decAct (decode c).2 i cc = u i then (σ i).act (σ i).m₀ c cc else 0 := by
      intro i
      simp only [publicStationary, piP]
      rw [← hc, ← hcd, Distr.image_apply]
      refine Finset.sum_congr rfl fun cc _ => ?_
      congr
    simp only [hP]
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => (hL α).trans ?_
    rw [Fintype.prod_ite_zero]
    simp only [piP, ← hc]
    by_cases hA : ∀ i, decAct (decode c).2 i (α i) = u i
    · by_cases hB : y1.2 = fun i => (u i).2
      · rw [if_pos ⟨hA, hB⟩, if_pos hA, if_pos hB]
      · rw [if_neg (fun h => hB h.2), if_neg hB]
        simp
    · rw [if_neg (fun h => hA h.1), if_neg hA]
      simp
include hRep hRm in
theorem trans_public_pos (c : Fin (publicStates k states signals b))
    (α : Fin k → Fin (publicActions actions b)) (r : Fin k → gm.rewards)
    (s' : Fin k → Fin (publicStates k states signals b)) (x' : Fin (publicStates k states signals b))
    (h : 0 < gm.trans c α (r, s', x')) : s' = fun _ => x' := by
  rw [← publicIndex_decode c, ← publicIndex_decode x', publicAction_eta b α,
    trans_public hRep hRm] at h
  split_ifs at h with hc
  · rw [hc.1, publicIndex_decode]
  · exact absurd h (lt_irrefl _)

include hRep hRm in
/-- **Payoffs of the expansion.** For a one-mode profile `σ` of the expansion with initial
modes `m`, the payoff of player `j` is the expected mean payoff of the decoded public rows
in the public-mode model of `game.asObserved`, from `((s₀, 𝐬₀), m)`. -/
theorem payoff_public (hσ : σ ∈ boundedProfiles (fun _ => 1)) (m₁ : Modes b) (j : Fin k) :
    gm.payoff σ j = (game.asObserved.withPublicModes b m₁).expected
      (stationaryProfile (publicStationary b σ)) ((game.s₀, game.sig₀), m)
      (meanObjective fun r : Fin k → game.rewards => ((r j : ℚ) : ℝ)) := by
  refine payoff_eq_expected_of_lump gm σ (game.asObserved.withPublicModes b m₁)
    (publicStationary b σ) ((game.s₀, game.sig₀), m) (piP σ) (actP σ) (labP hRep hRm σ)
    (fun e => Game.Step.sig e.1 = fun _ => Game.Step.state e.1) ?_ ?_ ?_
    (fun e he y => hstep_public hRep hRm σ hσ m₁ e he y) _ j (fun e => rfl)
  · show gm.sig₀ = fun _ => gm.s₀
    rw [hRm.1, hRm.2.1]
    rfl
  · show decode gm.s₀ = _
    rw [hRm.1, hRep.1, hRep.2.1]
    exact decode_publicIndex _ _ _
  · intro e e' _ hpos
    have hpos' : 0 < gm.trans (Game.Step.state e.1) (Game.Step.act e'.1)
        (Game.Step.reward e'.1, Game.Step.sig e'.1, Game.Step.state e'.1) := by
      rw [Game.implChain_P] at hpos
      exact pos_of_mul_pos_right hpos (Finset.prod_nonneg fun i _ => mul_nonneg
        (Distr.nonneg _ _) (Distr.nonneg _ _))
    exact trans_public_pos hRep hRm _ _ _ _ _ hpos'

end Lump

end Public

end FMS.Sec8.PublicBridge

end
