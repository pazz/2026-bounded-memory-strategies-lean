module

public import FMS.Sec8.PublicNash
public import FMS.Sec8.Safety

/-!
# Projection of the survival-expanded chain

Transitions of the survival table retain their original entry in a tag. Summing a
test function of the next record over a transition can therefore be done over
table entries and memory updates.
-/

@[expose] public section

namespace FMS.Sec8.PublicSurvivalProof

open FMS.ObservedGame FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6 FMS.Sec8.PublicBridge

section Table

variable {k S A Sig R T : ℕ} {G : GameInput k S A Sig R T}
  {gm : Game k (Fin S) (Fin A) (Fin Sig)}
  (σ : FMProfile k (Fin A) (Fin Sig))

abbrev Mem (σ : FMProfile k (Fin A) (Fin Sig)) := ∀ j, (σ j).Mem

def reorder :
    (((Fin k → Fin Sig) × Fin S × Mem σ) × ((Fin k → Fin A) × (Fin k → gm.rewards))) ≃
      gm.MixedStep (Game.implProfile σ) where
  toFun x := ((x.2.1, x.2.2, x.1.1, x.1.2.1), x.1.2.2)
  invFun x := ((x.1.sig, x.1.state, x.2), (x.1.act, x.1.reward))
  left_inv _ := rfl
  right_inv _ := rfl

def recordOf (hRep : G.Represents gm) (t : Fin T) (m : Mem σ) :
    gm.MixedStep (Game.implProfile σ) :=
  (((G.entry t).action, entryRewards hRep t, (G.entry t).signal, (G.entry t).target), m)

/-- The sum of a test function times the record transition probability, expressed by
summing over the input table. -/
theorem sum_records_eq_table (hRep : G.Represents gm)
    (e : gm.MixedStep (Game.implProfile σ)) (f : gm.MixedStep (Game.implProfile σ) → ℝ) :
    ∑ e', f e' * (gm.implChain σ).P e e' =
      ∑ t, if (G.entry t).source = e.1.state then
        ∑ m : Mem σ, f (recordOf σ hRep t m) *
          Game.jointProb σ e.2 e.1.sig (G.entry t).action m * (G.probability t : ℝ) else 0 := by
  classical
  rw [← (reorder (gm := gm) σ).sum_comp]
  rw [Fintype.sum_prod_type]
  let U := (Fin k → Fin Sig) × Fin S × Mem σ
  let F (z : U) (a : Fin k → Fin A) (c : Fin k → gm.rewards) :=
    f ((a, c, z.1, z.2.1), z.2.2) * Game.jointProb σ e.2 e.1.sig a z.2.2
  let term (z : U) (t : Fin T) (a : Fin k → Fin A) (c : Fin k → gm.rewards) : ℝ :=
    F z a c * (if (G.entry t).source = e.1.state ∧ (G.entry t).action = a ∧
      (G.entry t).signal = z.1 ∧ (G.entry t).target = z.2.1 ∧ entryRewards hRep t = c
      then (G.probability t : ℝ) else 0)
  have hTerm (z : U) :
      ∑ ar : (Fin k → Fin A) × (Fin k → gm.rewards),
        f (reorder (gm := gm) σ (z, ar)) *
          (gm.implChain σ).P e (reorder σ (z, ar)) =
      ∑ t, if (G.entry t).source = e.1.state ∧ (G.entry t).target = z.2.1 ∧
        (G.entry t).signal = z.1 then
        F z (G.entry t).action (entryRewards hRep t) * (G.probability t : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    have hs (a : Fin k → Fin A) (c : Fin k → gm.rewards) :
        f (reorder (gm := gm) σ (z, (a, c))) *
            (gm.implChain σ).P e (reorder σ (z, (a, c))) = ∑ t, term z t a c := by
      rw [Game.implChain_P_eq]
      change f ((a, c, z.1, z.2.1), z.2.2) * (_ * gm.trans e.1.state a (c, z.1, z.2.1)) = _
      rw [← mul_assoc, trans_eq_table hRep, Finset.mul_sum]
      rfl
    simp only [hs]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      sum_sum_table hRep t e.1.state z.1 z.2.1 (F z)
  simp only [hTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∑ z : (Fin k → Fin Sig) × Fin S × Mem σ, _) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (G.entry t).signal]
  · rw [Finset.sum_eq_single (G.entry t).target]
    · simp only [and_true]
      split <;> simp [F, recordOf, *]
    · intro x _ hx
      exact Finset.sum_eq_zero fun m _ => by simp [hx, Ne.symm hx]
    · simp
  · intro y _ hy
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => by simp [hy, Ne.symm hy]
  · simp

end Table

section Survival

variable {k S A Sig R T : ℕ} (G : GameInput k S A Sig R T)
  (safe : Fin k → Fin S → Bool)

theorem survival_probability (t : Fin T) (F : Fin k → Fin 2) (tag : Fin (T + 1)) :
    (G.survivalInput safe).probability (survivalEntryIndex (t, F, tag)) = G.probability t := by
  simp only [GameInput.probability, survivalInput_entry, rowMass_survivalInput]

end Survival


section Project

variable {k S A Sig R T : ℕ}
  {G : GameInput k S A Sig R T} {safe : Fin k → Fin S → Bool}
  {gm : Game k (Fin S) (Fin A) (Fin Sig)}
  {gs : Game k (Fin (survivalStates k S T)) (Fin A) (Fin Sig)}
  (σ : FMProfile k (Fin A) (Fin Sig))

abbrev Decoded (k S T : ℕ) := Fin S × (Fin k → Fin 2) × Fin (T + 1)

def decodeState (x : Fin (survivalStates k S T)) : Decoded k S T := survivalIndex.symm x

/-- Erase flags and recover the original reward label from the entry tag. The
initial padding record has the base game's initial label. -/
noncomputable def project (hRep : G.Represents gm) (e : gs.MixedStep (Game.implProfile σ)) :
    gm.MixedStep (Game.implProfile σ) :=
  let x := decodeState e.1.state
  ((e.1.act, Fin.lastCases (gm.startStep σ).reward (entryRewards hRep) x.2.2, e.1.sig, x.1), e.2)

theorem project_record (hRep : G.Represents gm) (hg : (G.survivalInput safe).Represents gs)
    (t : Fin T) (F : Fin k → Fin 2) (tag : Fin (T + 1)) (m : Mem σ) :
    project σ hRep (recordOf σ hg (survivalEntryIndex (t, F, tag)) m) = recordOf σ hRep t m := by
  simp only [project, recordOf, Game.Step.act, Game.Step.state, Game.Step.sig, survivalInput_entry,
    decodeState, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
  rfl

theorem transition_project (hRep : G.Represents gm) (hg : (G.survivalInput safe).Represents gs)
    (e : gs.MixedStep (Game.implProfile σ)) (f : gm.MixedStep (Game.implProfile σ) → ℝ) :
    ∑ e', f (project σ hRep e') * (gs.implChain σ).P e e' =
      ∑ z, f z * (gm.implChain σ).P (project σ hRep e) z := by
  classical
  rw [sum_records_eq_table σ hg, sum_records_eq_table σ hRep,
    ← (survivalEntryIndex (k := k) (entries := T)).sum_comp]
  simp only [Fintype.sum_prod_type]
  let x := decodeState e.1.state
  have he : survivalIndex x = e.1.state := Equiv.apply_symm_apply _ _
  have hCond (t : Fin T) (fv : Fin k → Fin 2) (tag : Fin (T + 1)) :
      survivalIndex ((G.entry t).source, fv, tag) = e.1.state ↔
        (G.entry t).source = x.1 ∧ fv = x.2.1 ∧ tag = x.2.2 := by
    rw [← he]
    constructor
    · intro h
      have h' := survivalIndex.injective h
      exact ⟨congrArg Prod.fst h', congrArg (fun y => y.2.1) h', congrArg (fun y => y.2.2) h'⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact congrArg survivalIndex (Prod.ext h₁ (Prod.ext h₂ h₃))
  conv_lhs =>
    arg 2
    ext t
    arg 2
    ext fv
    arg 2
    ext tag
    rw [survival_probability G safe t fv tag]
    simp only [project_record, survivalInput_entry]
    simp only [hCond]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single x.2.1]
  · rw [Finset.sum_eq_single x.2.2]
    · simp only [and_true]
      rfl
    · intro tag _ h
      simp only [h, and_false, ite_false]
    · simp
  · intro fv _ h
    exact Finset.sum_eq_zero fun tag _ => by simp [h]
  · simp

/-- A positive transition comes from a table entry matching the complete outcome. -/
theorem entry_of_positive {sm am qm rm tm : ℕ} {I : GameInput k sm am qm rm tm}
    {g : Game k (Fin sm) (Fin am) (Fin qm)} (hI : I.Represents g)
    {x : Fin sm} {a : Fin k → Fin am} {l : Fin k → g.rewards}
    {sg : Fin k → Fin qm} {y : Fin sm} (h : 0 < g.trans x a (l, sg, y)) :
    ∃ t, (I.entry t).source = x ∧ (I.entry t).action = a ∧ (I.entry t).signal = sg ∧
      (I.entry t).target = y ∧ entryRewards hI t = l := by
  classical
  by_contra he
  rw [trans_eq_table hI] at h
  have hz : (∑ t, if (I.entry t).source = x ∧ (I.entry t).action = a ∧
      (I.entry t).signal = sg ∧ (I.entry t).target = y ∧ entryRewards hI t = l
      then (I.probability t : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    exact if_neg (fun ht => he ⟨t, ht⟩)
  linarith only [hz, h]

/-- The flag recurrence and the reward readout on each positive transition. -/
theorem survival_step_spec (hg : (G.survivalInput safe).Represents gs)
    {e e' : gs.MixedStep (Game.implProfile σ)} (hp : 0 < (gs.implChain σ).P e e') :
    (decodeState e'.1.state).2.1 = survivalStep safe (decodeState e.1.state).2.1
      (decodeState e'.1.state).1 ∧
      ∀ i, (e'.1.reward i : ℚ) = ((decodeState e'.1.state).2.1 i).val := by
  obtain ⟨t, ht, -, -, ht', hl⟩ := entry_of_positive hg (gs.trans_pos_of_implChain_P_pos σ hp)
  obtain ⟨⟨t, f, tag⟩, rfl⟩ := (survivalEntryIndex (k := k) (entries := T)).surjective t
  simp only [survivalInput_entry] at ht ht' hl
  simp only [Game.recOf] at ht ht' hl
  erw [← ht, ← ht']
  simp only [decodeState, Equiv.symm_apply_apply]
  refine ⟨trivial, fun i => ?_⟩
  rw [← hl]
  change ((G.survivalInput safe).reward _).value = _
  simp only [survivalInput_entry, survivalInput, Equiv.symm_apply_apply, InputNumber.value,
    Fin.val_castLE]

end Project


section Payoff

open MeasureTheory Filter
open scoped Topology

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {game : Game k (Fin states) (Fin actions) (Fin signals)} {m : Modes b}

local notation "N" => publicStates k states signals b
local notation "A" => publicActions actions b
local notation "T" => publicEntries k signals entries b
local notation "J" => Game k (Fin (survivalStates k N T)) (Fin A) (Fin N)

private theorem survival_signal
    {safe : Fin k → Fin N → Bool} {gs : J}
    (hg : ((G.publicInput b m).survivalInput safe).Represents gs)
    (σ : FMProfile k (Fin A) (Fin N)) {e e' : gs.MixedStep (Game.implProfile σ)}
    (hp : 0 < (gs.implChain σ).P e e') :
    e'.1.sig = fun _ => (decodeState e'.1.state).1 := by
  obtain ⟨t, -, -, hsig, ht, -⟩ := entry_of_positive hg (gs.trans_pos_of_implChain_P_pos σ hp)
  obtain ⟨⟨t, f, tag⟩, rfl⟩ := (survivalEntryIndex (k := k) (entries := T)).surjective t
  simp only [survivalInput_entry, Game.recOf] at hsig ht
  erw [← hsig, ← ht]
  simp only [decodeState, Equiv.symm_apply_apply]
  rfl

/-- The induced survival payoff equals expected safety under the decoded profile. -/
theorem payoff_survival (hv : G.Valid) (hRep : G.Represents game)
    (safe : Fin k → Fin states → Bool) {gs : J}
    (hg : ((G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)).Represents gs)
    (σ : FMProfile k (Fin A) (Fin N)) (hσ : σ ∈ boundedProfiles (fun _ => 1)) (m₀ : Modes b) (i : Fin k) :
    gs.payoff σ i = (game.asObserved.withPublicModes b m₀).expected
      (stationaryProfile (publicStationary b σ)) (game.asObserved.start, m)
      (safetyObjective {y | safe i y.1.1 = true}) := by
  classical
  let I := G.publicInput b m
  let S := publicSafe (signals := signals) b safe
  obtain ⟨gm, hRm⟩ := exists_represents I (valid_publicInput G b m hv)
  let H := game.asObserved.withPublicModes b m₀
  let y₀ := (game.asObserved.start, m)
  let pr := project (gs := gs) σ hRm
  let π := fun e => piP σ (pr e)
  let act := fun e => actP σ (pr e)
  let lab := fun e => labP hRep hRm σ (pr e)
  let Inv := fun e : gs.MixedStep (Game.implProfile σ) => e.1.sig = fun _ => (decodeState e.1.state).1
  have hdecode₀ : decodeState (gs.implStart σ).1.state =
      (I.initial, survivalStep S (fun _ => 1) I.initial, Fin.last T) := by
    change decodeState gs.s₀ = _
    rw [hg.1]
    exact Equiv.symm_apply_apply _ _
  have hInv₀ : Inv (gs.implStart σ) := by
    change gs.sig₀ = fun _ => (decodeState (gs.implStart σ).1.state).1
    rw [hdecode₀, hg.2.1]
    rfl
  have hπ (e : gs.MixedStep (Game.implProfile σ)) : π e = decode (decodeState e.1.state).1 := rfl
  have hπ₀ : π (gs.implStart σ) = y₀ := by
    rw [hπ, hdecode₀]
    change decode (publicIndex b (G.initial, G.initialSignal, m)) = _
    rw [decode_publicIndex]
    exact congrArg (fun z => (z, m)) (Prod.ext hRep.1.symm hRep.2.1.symm)
  have hInv (e e' : gs.MixedStep (Game.implProfile σ)) (_ : Inv e)
      (h : 0 < (gs.implChain σ).P e e') : Inv e' := survival_signal hg σ h
  have hRow (e : gs.MixedStep (Game.implProfile σ)) (he : Inv e) (z : Node _ _ _) :
      ∑ e', (if nodeOf gs σ π act lab e' = z then (gs.implChain σ).P e e' else 0) =
        H.next (stationaryProfile (publicStationary b σ)) [] (π e) z := by
    let f : gm.MixedStep (Game.implProfile σ) → ℝ :=
      fun e' => if nodeOf gm σ (piP σ) (actP σ) (labP hRep hRm σ) e' = z then 1 else 0
    have he' : (pr e).1.sig = fun _ => (pr e).1.state := he
    have h := transition_project σ hRm hg e f
    have h' := hstep_public hRep hRm σ hσ m₀ (pr e) he' z
    simp only [f, ite_mul, zero_mul, one_mul] at h
    exact h.trans h'
  let μ := (gs.implChain σ).runMeasure (gs.implStart σ)
  let tr := traceOf gs σ y₀ π act lab
  have hLaw : μ.map tr = H.playLaw (stationaryProfile (publicStationary b σ)) y₀ :=
    map_run_eq_playLaw gs σ H _ y₀ π act lab Inv hInv₀ hπ₀ hInv hRow
  have hTr : Measurable tr := measurable_traceOf gs σ y₀ π act lab
  have hGood : ∀ᵐ ω ∂μ, ∀ n, Traj.Good (Distr.dirac (gs.implStart σ))
      (fun n z => (gs.implChain σ).row (z ⟨n, Finset.mem_Iic.2 le_rfl⟩)) n ω := by
    dsimp only [μ]
    rw [runMeasure_eq_traj]
    exact Traj.ae_good _ _ _ (histKernel_eq _)
  rw [← gs.play_payoff_eq_payoff σ i, Game.playPayoff, Game.playExpectedObjective,
    Game.playMeasure_eq_map, ObservedGame.expected, ← hLaw,
    integral_map (gs.measurable_playOf σ).aemeasurable (gs.measurable_LMP i).aestronglyMeasurable,
    integral_map hTr.aemeasurable (measurable_safetyObjective _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hGood] with ω hω
  have h0 : ω 0 = gs.implStart σ := by
    have hp := (hω 0).1
    by_contra hn
    simp [Distr.dirac, hn] at hp
  have hpos (t : ℕ) : 0 < (gs.implChain σ).P (ω t) (ω (t + 1)) :=
    (hω (t + 1)).2 t t.lt_succ_self
  let f : ℕ → Fin 2 := fun t => (decodeState (ω t).1.state).2.1 i
  have hSt (t : ℕ) : (tr ω t).1 = decode (decodeState (ω t).1.state).1 := by
    cases t with
    | zero => rw [h0, ← hπ, hπ₀]; rfl
    | succ t => simp only [tr, traceOf, Nat.add_one_ne_zero, ite_false, nodeOf, hπ]
  have hFlag : ∀ t, f t = 1 ↔ ∀ n ≤ t, safe i (tr ω n).1.1.1 = true := by
    intro t
    induction t with
    | zero =>
      have hz : f 0 = survivalStep S (fun _ => 1) I.initial i := by
        dsimp only [f]
        rw [h0, hdecode₀]
      have he : (∀ n ≤ 0, safe i (tr ω n).1.1.1 = true) ↔ safe i (tr ω 0).1.1.1 = true := by
        constructor
        · exact fun h => h _ le_rfl
        · intro h n hn
          obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
          exact h
      rw [hz, he, hSt, h0, hdecode₀]
      simp [survivalStep, S, publicSafe, decode]
    | succ t ih =>
      have hF := congrFun (survival_step_spec σ hg (hpos t)).1 i
      change f (t + 1) = _ at hF
      rw [hF]
      have hEq : S i (decodeState (ω (t + 1)).1.state).1 = safe i (tr ω (t + 1)).1.1.1 := by
        rw [hSt]
        rfl
      change (if f t = 1 ∧ S i (decodeState (ω (t + 1)).1.state).1 = true then (1 : Fin 2) else 0) = 1 ↔ _
      rw [hEq]
      split
      · rename_i h
        exact ⟨fun _ n hn => (Nat.lt_or_eq_of_le hn).elim
          (fun hlt => ih.mp h.1 n (by omega)) (fun hEq => hEq ▸ h.2), fun _ => rfl⟩
      · rename_i h
        constructor
        · intro h'; exact (by decide : (0 : Fin 2) ≠ 1) h' |>.elim
        · intro hs
          exact (h ⟨ih.mpr (fun n hn => hs n (by omega)), hs _ le_rfl⟩).elim
  have hReward (t : ℕ) : (((gs.playOf σ ω t).reward i : ℚ) : ℝ) = (f (t + 1)).val := by
    exact_mod_cast (survival_step_spec σ hg (hpos t)).2 i
  change liminf (fun n => (∑ t ∈ Finset.range n, (((gs.playOf σ ω t).reward i : ℚ) : ℝ)) /
        (n : ℝ)) atTop = safetyObjective {y | safe i y.1.1 = true} (tr ω)
  simp only [hReward, safetyObjective, Set.mem_setOf_eq]
  by_cases hall : ∀ t, safe i (tr ω t).1.1.1 = true
  · rw [if_pos hall]
    have h1 (t : ℕ) : f t = 1 := (hFlag t).2 fun n _ => hall n
    simp only [h1, Fin.val_one, Nat.cast_one]
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨T₀, hT₀⟩ := hall
    have hZero (t : ℕ) (ht : T₀ ≤ t) : (f (t + 1)).val = 0 := by
      have hne : f (t + 1) ≠ 1 := fun h => hT₀ ((hFlag _).1 h T₀ (by omega))
      have hlt := (f (t + 1)).isLt
      by_contra hn
      apply hne
      exact Fin.ext (by change (f (t + 1)).val = 1; omega)
    have hz := tendsto_inv_mul_sum_of_eventually_zero (fun t => ((f (t + 1)).val : ℝ)) T₀
      (fun t ht => by simp [hZero t ht])
    exact Tendsto.liminf_eq (hz.congr fun n => (div_eq_inv_mul _ _).symm)

end Payoff

end FMS.Sec8.PublicSurvivalProof

end
