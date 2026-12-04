module

public import FMS.Sec8.TailChain
public import FMS.Sec6.Elimination
public import FMS.Sec7.InducedInput
public import FMS.Statements.Sec8.ParityExact

/-!
# The tail payoff formula (`tail_payoff_formula_stmt`)

The Lemma 6.3 analogue for parity, liminf and limsup objectives: a witness of
`GameInput.tailPayoffConstraints kind` (`Defs/Applications/ParitySentence.lean`) exists iff
`y = kind.payoff game σ i` for the decoded profile `σ` (`tail_payoff_formula`).

Proof (`realize_tail`, `tail_sound`, `tail_complete`), on the chain indices numbered by
`initIndex`:

* **Labelled masses** (`realize_labelConstraints`): `lab u v ρ` is the table sum `labMass`. Its
  total over `ρ` is `inducedProb` (`sum_labMass`), and a label has positive mass iff it carries
  the payoff player's reward of a positive-mass reward vector of `labelledMass`
  (`labMass_pos_iff`, `labMass_pos_of_labelledMass`). This compares reward *values*, so the
  injectivity of reward literals is not needed; `G.Valid` is used for nonnegative probabilities
  and for the constants of `𝒞_G`.
* **Closure** (`realize_closure`): `reach s u v = 1` iff there is a path of length `≤ 2^s`
  (`Ctx.Rnd`); after `closureRounds N = N.size` rounds this is reachability (`Ctx.rnd_last`,
  `2^N.size > N`, shortest paths are shorter than `N`).
* **Bottom states and labels** (`realize_component`): `bottom u = 1` iff `u` is recurrent
  (`MarkovChainFacts.isRecurrent_iff`); `occ u ρ = 1` iff `ρ` occurs on a positive edge between
  states reachable from `u`, which carries exactly the rewards of
  `componentLabels {Y | Reachable u Y}` (`Ctx.occ_labels`).
* **Component values** (`realize_componentValue`): the formula pins `value u` to `cvRaw`, the
  parity of the largest occurring priority (`bad_iff`) or the least/largest occurring reward
  constant (`extremum_iff_sInf`, `extremum_iff_sSup`, with `0` for no label), which is the
  component value `cvOf` of `Game.parityPayoff`, `liminfPayoff`, `limsupPayoff`
  (`cvRaw_eq_cvOf`).
* **Values** (`realize_valueConstraints`): bottom states carry their component value, the other
  states satisfy the first-step equation. `Game.tailValue` (the tail payoff from every state,
  `Game.tailChain_expectedMPR_eq`) solves this system (`tailValue_of_mem`,
  `tailValue_firstStep`), and the system has no other solution
  (`MarkovChainFacts.eq_of_firstStep`): no zero boundary is needed because every BSCC state is
  pinned (`FMS/Sec8/TailChain.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FMS.Sec8.TailFormula

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}

/-! ### Labelled masses -/

/-- The mass of the transitions `X → Y` whose reward index for `player` is `ρ`, as a table sum. -/
noncomputable def labMass (G : GameInput k states actions signals rewards entries)
    (σ : FMProfile k (Fin actions) (Fin signals)) (player : Fin k)
    (X Y : Fin states × ((j : Fin k) → (σ j).Mem) × (Fin k → Fin signals)) (ρ : Fin rewards) :
    ℝ :=
  ∑ t, if (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧ (G.entry t).signal = Y.2.2 ∧
      (G.entry t).reward player = ρ then
    (G.probability t : ℝ) * Game.jointProb σ X.2.1 X.2.2 (G.entry t).action Y.2.1 else 0

theorem labMass_nonneg (hv : G.Valid) (σ : FMProfile k (Fin actions) (Fin signals))
    (player : Fin k) (X Y) (ρ : Fin rewards) : 0 ≤ labMass G σ player X Y ρ :=
  Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact mul_nonneg (Sec7.probability_nonneg hv t) (Game.jointProb_nonneg σ _ _ _ _)
    · exact le_rfl

theorem sum_labMass (hRep : G.Represents game) (σ : FMProfile k (Fin actions) (Fin signals))
    (player : Fin k) (X Y : game.InducedState σ) :
    ∑ ρ, labMass G σ player X Y ρ = game.inducedProb σ X Y := by
  rw [inducedProb_eq_table hRep σ X Y]
  unfold labMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single ((G.entry t).reward player)]
  · by_cases h : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2
    · rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, rfl⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩), ite_eq_right h]
  · intro ρ _ hρ
    exact ite_eq_right fun h' => hρ h'.2.2.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `labelledMass` as a table sum. -/
theorem labelledMass_eq_table (hRep : G.Represents game)
    (σ : FMProfile k (Fin actions) (Fin signals)) (X Y : game.InducedState σ)
    (r : Fin k → game.rewards) :
    game.labelledMass σ X Y r = ∑ t, if (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 ∧ entryRewards hRep t = r then
      (G.probability t : ℝ) * Game.jointProb σ X.2.1 X.2.2 (G.entry t).action Y.2.1 else 0 := by
  unfold Game.labelledMass
  simp only [trans_eq_table hRep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hP : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 ∧ entryRewards hRep t = r
  · rw [ite_eq_left hP, Finset.sum_eq_single (G.entry t).action]
    · rw [ite_eq_left ⟨hP.1, rfl, hP.2.2.1, hP.2.1, hP.2.2.2⟩, mul_comm]
    · intro a _ ha; rw [ite_eq_right (fun h => ha h.2.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hP]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right (fun h => hP ⟨h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩), mul_zero]

private theorem exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra hne
  push Not at hne
  exact absurd h (not_lt.mpr (Finset.sum_nonpos fun i _ => hne i))

/-- A label with positive mass carries the payoff player's reward of a positive-mass reward
vector, and conversely. -/
theorem labMass_pos_iff (hv : G.Valid) (hRep : G.Represents game)
    (σ : FMProfile k (Fin actions) (Fin signals)) (player : Fin k)
    (X Y : game.InducedState σ) (ρ : Fin rewards) :
    0 < labMass G σ player X Y ρ → ∃ r, 0 < game.labelledMass σ X Y r ∧
      ((r player : ℚ)) = (G.reward ρ).value := by
  intro h
  obtain ⟨t, ht⟩ := exists_pos_of_sum_pos h
  by_cases hc : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 ∧ (G.entry t).reward player = ρ
  · rw [ite_eq_left hc] at ht
    refine ⟨entryRewards hRep t, ?_, by simp [entryRewards, hc.2.2.2]⟩
    rw [labelledMass_eq_table hRep]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t' => if (G.entry t').source = X.1 ∧
      (G.entry t').target = Y.1 ∧ (G.entry t').signal = Y.2.2 ∧
      entryRewards hRep t' = entryRewards hRep t then (G.probability t' : ℝ) *
        Game.jointProb σ X.2.1 X.2.2 (G.entry t').action Y.2.1 else 0) (fun t' _ => ?_)
      (Finset.mem_univ t))
    · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, rfl⟩]
      exact ht
    · split_ifs
      · exact mul_nonneg (Sec7.probability_nonneg hv t') (Game.jointProb_nonneg σ _ _ _ _)
      · exact le_rfl
  · rw [ite_eq_right hc] at ht
    exact absurd ht (lt_irrefl 0)

theorem labMass_pos_of_labelledMass (hv : G.Valid) (hRep : G.Represents game)
    (σ : FMProfile k (Fin actions) (Fin signals)) (player : Fin k)
    (X Y : game.InducedState σ) (r : Fin k → game.rewards)
    (h : 0 < game.labelledMass σ X Y r) :
    ∃ ρ, 0 < labMass G σ player X Y ρ ∧ ((r player : ℚ)) = (G.reward ρ).value := by
  rw [labelledMass_eq_table hRep] at h
  obtain ⟨t, ht⟩ := exists_pos_of_sum_pos h
  by_cases hc : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
      (G.entry t).signal = Y.2.2 ∧ entryRewards hRep t = r
  · rw [ite_eq_left hc] at ht
    refine ⟨(G.entry t).reward player, ?_, by rw [← hc.2.2.2]; rfl⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t' => if (G.entry t').source = X.1 ∧
      (G.entry t').target = Y.1 ∧ (G.entry t').signal = Y.2.2 ∧
      (G.entry t').reward player = (G.entry t).reward player then (G.probability t' : ℝ) *
        Game.jointProb σ X.2.1 X.2.2 (G.entry t').action Y.2.1 else 0) (fun t' _ => ?_)
      (Finset.mem_univ t))
    · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1, rfl⟩]
      exact ht
    · split_ifs
      · exact mul_nonneg (Sec7.probability_nonneg hv t') (Game.jointProb_nonneg σ _ _ _ _)
      · exact le_rfl
  · rw [ite_eq_right hc] at ht
    exact absurd ht (lt_irrefl 0)

/-! ### Small real-valued facts -/

/-- The `0/1` value of a proposition. -/
noncomputable def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem flag_of {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_of_not {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag, h]

theorem flag_eq_one {P : Prop} : flag P = 1 ↔ P := by
  by_cases h : P <;> simp [flag, h]

theorem flag_eq_zero {P : Prop} : flag P = 0 ↔ ¬ P := by
  by_cases h : P <;> simp [flag, h]

theorem flag_iff {P : Prop} {v : ℝ} : (P ∧ v = 1) ∨ (¬ P ∧ v = 0) ↔ v = flag P := by
  by_cases h : P <;> simp [flag, h]

theorem flag_congr {P Q : Prop} (h : P ↔ Q) : flag P = flag Q := by
  rw [propext h]

theorem extremum_iff_sInf {R : ℕ} (O : Fin R → Prop) (f : Fin R → ℝ) (v : ℝ) :
    ((∀ ρ, ¬ O ρ) ∧ v = 0) ∨ ((∃ ρ, O ρ ∧ v = f ρ) ∧ ∀ ρ, O ρ → v ≤ f ρ) ↔
      v = sInf {q | ∃ ρ, O ρ ∧ q = f ρ} := by
  set T := {q | ∃ ρ, O ρ ∧ q = f ρ}
  have hfin : T.Finite := by
    refine (Set.finite_range f).subset ?_
    rintro q ⟨ρ, -, rfl⟩
    exact ⟨ρ, rfl⟩
  by_cases hex : ∃ ρ, O ρ
  · obtain ⟨ρ0, hρ0⟩ := hex
    have hne : T.Nonempty := ⟨_, ρ0, hρ0, rfl⟩
    have hleast : IsLeast T (sInf T) :=
      ⟨hne.csInf_mem hfin, fun q hq => csInf_le hfin.bddBelow hq⟩
    have hmemT : ∀ ρ, O ρ → f ρ ∈ T := fun ρ hρ => ⟨ρ, hρ, rfl⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨ρ, hρ, hv⟩, hle⟩)
      · exact absurd hρ0 (h ρ0)
      · refine (IsLeast.csInf_eq (s := T) ⟨hv ▸ hmemT ρ hρ, ?_⟩).symm
        rintro q ⟨ρ', hρ', rfl⟩
        exact hle ρ' hρ'
    · intro hv
      obtain ⟨ρ, hρ, hq⟩ := hleast.1
      refine Or.inr ⟨⟨ρ, hρ, hv.trans hq⟩, fun ρ' hρ' => ?_⟩
      rw [hv]; exact hleast.2 (hmemT ρ' hρ')
  · push Not at hex
    have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨ρ, hρ, _⟩ => hex ρ hρ
    rw [hT, Real.sInf_empty]
    constructor
    · rintro (⟨-, hv⟩ | ⟨⟨ρ, hρ, -⟩, -⟩)
      · exact hv
      · exact absurd hρ (hex ρ)
    · exact fun hv => Or.inl ⟨hex, hv⟩

theorem extremum_iff_sSup {R : ℕ} (O : Fin R → Prop) (f : Fin R → ℝ) (v : ℝ) :
    ((∀ ρ, ¬ O ρ) ∧ v = 0) ∨ ((∃ ρ, O ρ ∧ v = f ρ) ∧ ∀ ρ, O ρ → f ρ ≤ v) ↔
      v = sSup {q | ∃ ρ, O ρ ∧ q = f ρ} := by
  set T := {q | ∃ ρ, O ρ ∧ q = f ρ}
  have hfin : T.Finite := by
    refine (Set.finite_range f).subset ?_
    rintro q ⟨ρ, -, rfl⟩
    exact ⟨ρ, rfl⟩
  by_cases hex : ∃ ρ, O ρ
  · obtain ⟨ρ0, hρ0⟩ := hex
    have hne : T.Nonempty := ⟨_, ρ0, hρ0, rfl⟩
    have hgreat : IsGreatest T (sSup T) :=
      ⟨hne.csSup_mem hfin, fun q hq => le_csSup hfin.bddAbove hq⟩
    have hmemT : ∀ ρ, O ρ → f ρ ∈ T := fun ρ hρ => ⟨ρ, hρ, rfl⟩
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨ρ, hρ, hv⟩, hle⟩)
      · exact absurd hρ0 (h ρ0)
      · refine (IsGreatest.csSup_eq (s := T) ⟨hv ▸ hmemT ρ hρ, ?_⟩).symm
        rintro q ⟨ρ', hρ', rfl⟩
        exact hle ρ' hρ'
    · intro hv
      obtain ⟨ρ, hρ, hq⟩ := hgreat.1
      refine Or.inr ⟨⟨ρ, hρ, hv.trans hq⟩, fun ρ' hρ' => ?_⟩
      rw [hv]; exact hgreat.2 (hmemT ρ' hρ')
  · push Not at hex
    have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨ρ, hρ, _⟩ => hex ρ hρ
    rw [hT, Real.sSup_empty]
    constructor
    · rintro (⟨-, hv⟩ | ⟨⟨ρ, hρ, -⟩, -⟩)
      · exact hv
      · exact absurd hρ (hex ρ)
    · exact fun hv => Or.inl ⟨hex, hv⟩

theorem bad_iff {R : ℕ} (O : Fin R → Prop) [DecidablePred O] (prio : Fin R → ℕ) :
    (∃ ρ, ¬ Even (prio ρ) ∧ O ρ ∧ ∀ ρ', prio ρ < prio ρ' → ¬ O ρ') ↔
      ¬ Even ((Finset.univ.filter O).sup prio) := by
  constructor
  · rintro ⟨ρ, hodd, hρ, hmax⟩
    have hmem : ρ ∈ Finset.univ.filter O := by simp [hρ]
    have : (Finset.univ.filter O).sup prio = prio ρ := by
      refine le_antisymm (Finset.sup_le fun ρ' hρ' => ?_) (Finset.le_sup hmem)
      by_contra hlt
      exact hmax ρ' (lt_of_not_ge hlt) (by simpa using hρ')
    rwa [this]
  · intro hodd
    have hne : (Finset.univ.filter O).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sup_empty] at hodd
      exact hodd (by decide)
    obtain ⟨ρ, hρ, hsup⟩ := Finset.exists_mem_eq_sup _ hne prio
    refine ⟨ρ, hsup ▸ hodd, by simpa using hρ, fun ρ' hlt hρ' => ?_⟩
    have := Finset.le_sup (f := prio) (show ρ' ∈ Finset.univ.filter O by simp [hρ'])
    omega

/-! ### Realisation lemmas for the pieces of the formula -/

section Realize

variable {n : ℕ}

@[simp] theorem realize_isOne (f : Fin n) (V : Fin n → ℝ) : (isOne f).realize V ↔ V f = 1 := by
  simp [isOne]

@[simp] theorem realize_isZero (f : Fin n) (V : Fin n → ℝ) : (isZero f).realize V ↔ V f = 0 := by
  simp [isZero]

theorem realize_present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R)
    (V : Fin n → ℝ) : (tw.present x y ρ).realize V ↔ 0 < V (tw.lab x y ρ) := by
  simp [TailWitness.present]

end Realize

/-! ### Component values -/

/-- The component value of `Game.parityPayoff`, `liminfPayoff`, `limsupPayoff`. -/
noncomputable def cvOf (game : Game k (Fin states) (Fin actions) (Fin signals)) (kind : TailKind)
    (j : Fin k) : Finset (Fin k → game.rewards) → ℝ :=
  match kind with
  | .parity => fun labels => if Even (labels.sup fun r => ((r j : ℚ).floor).toNat) then 1 else 0
  | .liminf => fun labels => sInf ((fun r : Fin k → game.rewards => (r j : ℝ)) '' ↑labels)
  | .limsup => fun labels => sSup ((fun r : Fin k → game.rewards => (r j : ℝ)) '' ↑labels)

theorem payoff_eq_tailPayoff (kind : TailKind) (σ : FMProfile k (Fin actions) (Fin signals))
    (j : Fin k) : kind.payoff game σ j = game.tailPayoff σ j (cvOf game kind j) := by
  cases kind <;> rfl

/-- The component value computed by the formula from the occurring labels `O`. -/
noncomputable def cvRaw (G : GameInput k states actions signals rewards entries) (kind : TailKind)
    (O : Fin rewards → Prop) : ℝ :=
  match kind with
  | .parity => by classical exact if Even ((Finset.univ.filter O).sup G.priority) then 1 else 0
  | .liminf => sInf {q | ∃ ρ, O ρ ∧ q = ((G.reward ρ).value : ℝ)}
  | .limsup => sSup {q | ∃ ρ, O ρ ∧ q = ((G.reward ρ).value : ℝ)}

/-- `cvRaw` and `cvOf` agree when the occurring labels carry exactly the `j`-rewards of `labels`. -/
theorem cvRaw_eq_cvOf (kind : TailKind) (j : Fin k) (O : Fin rewards → Prop)
    (labels : Finset (Fin k → game.rewards))
    (h1 : ∀ ρ, O ρ → ∃ r ∈ labels, ((r j : ℚ)) = (G.reward ρ).value)
    (h2 : ∀ r ∈ labels, ∃ ρ, O ρ ∧ ((r j : ℚ)) = (G.reward ρ).value) :
    cvRaw G kind O = cvOf game kind j labels := by
  classical
  have hset : {q : ℝ | ∃ ρ, O ρ ∧ q = ((G.reward ρ).value : ℝ)} =
      (fun r : Fin k → game.rewards => (r j : ℝ)) '' ↑labels := by
    ext q
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨r, hr, hrv⟩ := h1 ρ hρ
      exact ⟨r, hr, by simp [hrv]⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨ρ, hρ, hrv⟩ := h2 r hr
      exact ⟨ρ, hρ, by simp [hrv]⟩
  cases kind
  · have himg : (Finset.univ.filter O).image (fun ρ => (G.reward ρ).value) =
        labels.image (fun r => ((r j : ℚ))) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        obtain ⟨r, hr, hrv⟩ := h1 ρ hρ
        exact ⟨r, hr, hrv⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨ρ, hρ, hrv⟩ := h2 r hr
        exact ⟨ρ, hρ, hrv.symm⟩
    have hsup : (Finset.univ.filter O).sup G.priority =
        labels.sup fun r => ((r j : ℚ).floor).toNat := by
      have e1 := Finset.sup_image (Finset.univ.filter O) (fun ρ => (G.reward ρ).value)
        (fun q : ℚ => (q.floor).toNat)
      have e2 := Finset.sup_image labels (fun r => ((r j : ℚ))) (fun q : ℚ => (q.floor).toNat)
      rw [himg, e2] at e1
      exact e1.symm
    simp only [cvRaw, cvOf, hsup]
  · simp only [cvRaw, cvOf, hset]
  · simp only [cvRaw, cvOf, hset]

/-! ### The witness layout -/

/-- A witness vector with the given named parts, in the order of `tailWitnessAt`. -/
def witnessVec {N R : ℕ} (lab : Fin N → Fin N → Fin R → ℝ)
    (reach : Fin (closureRounds N + 1) → Fin N → Fin N → ℝ) (bottom : Fin N → ℝ)
    (out occ : Fin N → Fin R → ℝ) (value : Fin N → ℝ) : Fin (tailWitnessWidth N R) → ℝ :=
  Fin.append (fun i => lab (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2 (finProdFinEquiv.symm i).2)
    (Fin.append (fun i => reach (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2)
      (Fin.append bottom (Fin.append (fun i => out (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm i).2)
        (Fin.append (fun i => occ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) value))))

section Layout

variable {N R n : ℕ} {lab : Fin N → Fin N → Fin R → ℝ}
  {reach : Fin (closureRounds N + 1) → Fin N → Fin N → ℝ} {bottom : Fin N → ℝ}
  {out occ : Fin N → Fin R → ℝ} {value : Fin N → ℝ}
  {wI : Fin (tailWitnessWidth N R) → Fin n} {V : Fin n → ℝ}
  (hV : ∀ j, V (wI j) = witnessVec lab reach bottom out occ value j)
include hV

theorem witnessVec_lab (x y : Fin N) (ρ : Fin R) : V ((tailWitnessAt wI).lab x y ρ) = lab x y ρ := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

theorem witnessVec_reach (s : Fin (closureRounds N + 1)) (x y : Fin N) :
    V ((tailWitnessAt wI).reach s x y) = reach s x y := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

theorem witnessVec_bottom (x : Fin N) : V ((tailWitnessAt wI).bottom x) = bottom x := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

theorem witnessVec_out (x : Fin N) (ρ : Fin R) : V ((tailWitnessAt wI).out x ρ) = out x ρ := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

theorem witnessVec_occ (x : Fin N) (ρ : Fin R) : V ((tailWitnessAt wI).occ x ρ) = occ x ρ := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

theorem witnessVec_value (x : Fin N) : V ((tailWitnessAt wI).value x) = value x := by
  exact (hV _).trans (by simp only [witnessVec, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply])

end Layout

/-! ### The semantic objects on chain indices -/

/-- A decoded profile and a payoff player, with everything the formula reads. -/
structure Ctx (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) where
  hb : ∀ i, 0 < b i
  xv : Fin (profileWidth signals actions b) → ℝ
  hx : (stratProfile signals actions b).realize xv
  player : Fin k

namespace Ctx

variable {b : Fin k → ℕ} (c : Ctx G game b)

/-- The decoded profile. -/
noncomputable abbrev σ : FMProfile k (Fin actions) (Fin signals) := decodeProfileAssignment c.xv c.hx

/-- The induced chain of the payoff player. -/
noncomputable abbrev J : MarkovChain (game.InducedState c.σ) := game.inducedChain c.σ c.player

/-- The numbering of the induced states by chain indices. -/
noncomputable def idx :
    Fin (GameInput.stateCount (states := states) (signals := signals) b) ≃ game.InducedState c.σ :=
  initIndex c.hb c.hx (G := G) (game := game)

/-- Paths of length at most `2^s`. -/
def Rnd (s : ℕ) (u v : Fin (GameInput.stateCount (states := states) (signals := signals) b)) :
    Prop :=
  PathWithin (fun u v => 0 < game.inducedProb c.σ (c.idx u) (c.idx v)) (2 ^ s) u v

variable (u v z : Fin (GameInput.stateCount (states := states) (signals := signals) b))

noncomputable def P : ℝ := game.inducedProb c.σ (c.idx u) (c.idx v)
noncomputable def Lab (ρ : Fin rewards) : ℝ := labMass G c.σ c.player (c.idx u) (c.idx v) ρ
def Edge : Prop := 0 < c.P u v
def Rch : Prop := Relation.ReflTransGen c.Edge u v
def Bot : Prop := c.J.IsRecurrent (c.idx u)
def Out (ρ : Fin rewards) : Prop := ∃ z, 0 < c.Lab u z ρ
def Occ (ρ : Fin rewards) : Prop := ∃ y, c.Rch u y ∧ c.Out y ρ
def compSet : Set (game.InducedState c.σ) := {Y | c.J.Reachable (c.idx u) Y}

variable {u v z}

theorem rch_iff : c.Rch u v ↔ c.J.Reachable (c.idx u) (c.idx v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  · have key : ∀ X Y, c.J.Reachable X Y → c.Rch (c.idx.symm X) (c.idx.symm Y) := by
      intro X Y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine ih.tail ?_
        change 0 < game.inducedProb c.σ (c.idx (c.idx.symm _)) (c.idx (c.idx.symm _))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hbc
    intro h
    simpa using key _ _ h

theorem bot_iff : c.Bot u ↔ ∀ y, c.Rch u y → c.Rch y u := by
  rw [Bot, MarkovChainFacts.isRecurrent_iff]
  constructor
  · intro h y hy
    rw [rch_iff] at hy ⊢
    exact h _ hy
  · intro h Y hY
    have := h (c.idx.symm Y) (by rw [rch_iff]; simpa using hY)
    rw [rch_iff] at this
    simpa using this

theorem rnd_zero : c.Rnd 0 u v ↔ u = v ∨ c.Edge u v := by
  rw [Rnd, pow_zero, pathWithin_one]; rfl

theorem rnd_succ (s : ℕ) : c.Rnd (s + 1) u z ↔ ∃ y, c.Rnd s u y ∧ c.Rnd s y z := by
  rw [Rnd, pow_succ, mul_comm, pathWithin_double]; rfl

theorem rnd_last :
    c.Rnd (closureRounds (GameInput.stateCount (states := states) (signals := signals) b)) u v ↔
      c.Rch u v := by
  rw [Rnd, Rch, reflTransGen_iff_pathWithin]
  · rfl
  · rw [Fintype.card_fin]
    exact (lt_two_pow_closureRounds _).le

theorem sum_lab (hRep : G.Represents game) : ∑ ρ, c.Lab u v ρ = c.P u v :=
  sum_labMass hRep c.σ c.player _ _

theorem edge_iff (hv : G.Valid) (hRep : G.Represents game) :
    c.Edge u v ↔ ∃ ρ, 0 < c.Lab u v ρ := by
  rw [Edge, ← c.sum_lab hRep]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact absurd h (not_lt.mpr (Finset.sum_nonpos fun ρ _ => hne ρ))
  · rintro ⟨ρ, hρ⟩
    exact lt_of_lt_of_le hρ (Finset.single_le_sum (f := fun ρ => c.Lab u v ρ)
      (fun ρ _ => labMass_nonneg hv _ _ _ _ _) (Finset.mem_univ ρ))

/-- The occurring labels of `u` carry exactly the rewards of `componentLabels (compSet u)`. -/
theorem occ_labels (hv : G.Valid) (hRep : G.Represents game) :
    (∀ ρ, c.Occ u ρ → ∃ r ∈ game.componentLabels c.σ (c.compSet u),
      ((r c.player : ℚ)) = (G.reward ρ).value) ∧
    (∀ r ∈ game.componentLabels c.σ (c.compSet u), ∃ ρ, c.Occ u ρ ∧
      ((r c.player : ℚ)) = (G.reward ρ).value) := by
  constructor
  · rintro ρ ⟨y, hy, z, hz⟩
    obtain ⟨r, hr, hrv⟩ := labMass_pos_iff hv hRep c.σ c.player _ _ ρ hz
    refine ⟨r, ?_, hrv⟩
    simp only [Game.componentLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    have hy' : c.J.Reachable (c.idx u) (c.idx y) := (c.rch_iff).mp hy
    refine ⟨c.idx y, hy', c.idx z, hy'.tail ?_, hr⟩
    exact lt_of_lt_of_le hr (game.labelledMass_le_inducedProb c.σ _ _ r)
  · intro r hr
    simp only [Game.componentLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨X, hX, Y, -, hXY⟩ := hr
    obtain ⟨ρ, hρ, hrv⟩ := labMass_pos_of_labelledMass hv hRep c.σ c.player X Y r hXY
    refine ⟨ρ, ⟨c.idx.symm X, (c.rch_iff).mpr (by rw [Equiv.apply_symm_apply]; exact hX),
      c.idx.symm Y, ?_⟩, hrv⟩
    simpa [Lab] using hρ

theorem cvRaw_occ (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind) :
    cvRaw G kind (c.Occ u) = cvOf game kind c.player (game.componentLabels c.σ (c.compSet u)) :=
  cvRaw_eq_cvOf kind c.player _ _ (c.occ_labels hv hRep).1 (c.occ_labels hv hRep).2

theorem compSet_eq {C : Set (game.InducedState c.σ)} (hC : c.J.IsBSCC C) (hu : c.idx u ∈ C) :
    c.compSet u = C := by
  ext Y
  exact ⟨fun h => c.J.mem_of_isBSCC_reachable hC hu h, fun h => hC.2.2 _ hu Y h⟩

end Ctx

/-! ### Reading the formula -/

section Reading

variable {extra n : ℕ} (numbers : Fin extra → InputNumber) {b : Fin k → ℕ} (c : Ctx G game b)
  (xI : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
  (cI : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)
  (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n)

theorem labSum_eq (hxV : ∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t)
    (X Y : GameInput.ChainState k states signals b) (ρ : Fin rewards) :
    ((G.labelOutcomes c.player X.1 Y.1 Y.2.2 ρ).map fun t => ((1 : ℚ) : ℝ) *
      ((cI (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
        [xI i (actionIndex (X.2.2 i) (X.2.1 i) ((G.entry t).action i)),
          xI i (updateIndex (X.2.2 i) (X.2.1 i) ((G.entry t).action i) (Y.2.1 i))]).flatten).map
            V).prod).sum =
    labMass G c.σ c.player X Y ρ := by
  simp only [List.map_cons, List.prod_cons, hcV, prod_flatten_pairs, hxV, GameInput.labelOutcomes]
  rw [sum_filter_ofFn]
  unfold labMass
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs
  · push_cast; rw [one_mul]; rfl
  · rfl

theorem realize_labelConstraints (hxV : ∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t) :
    (G.labelConstraints numbers b c.hb c.player xI cI tw).realize V ↔
      ∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ := by
  simp only [GameInput.labelConstraints, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_eq, realize_var', realize_mk, List.map_map, Function.comp_def]
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun ρ => ?_
  rw [labSum_eq numbers c xI cI V hxV hcV]
  rfl

theorem realize_closure (hv : G.Valid) (hRep : G.Represents game)
    (hlab : ∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ) :
    (closureConstraints tw).realize V ↔
      ∀ s u v, V (tw.reach s u v) = flag (c.Rnd s.val u v) := by
  have hbase : ∀ x y, (if x = y then isOne (tw.reach 0 x y) else
      boolFlag (anyOf (List.ofFn fun ρ => tw.present x y ρ)) (tw.reach 0 x y)).realize V ↔
      V (tw.reach 0 x y) = flag (c.Rnd 0 x y) := by
    intro x y
    split_ifs with hxy
    · subst hxy
      rw [realize_isOne, flag_of (c.rnd_zero.mpr (Or.inl rfl))]
    · rw [realize_boolFlag, realize_anyOf, flag_iff]
      refine Eq.congr_right (flag_congr ?_)
      simp only [List.mem_ofFn, exists_exists_eq_and, realize_present, hlab]
      rw [c.rnd_zero, ← c.edge_iff hv hRep]
      simp [hxy]
  have hstep : ∀ (s : Fin (closureRounds (GameInput.stateCount (states := states)
      (signals := signals) b))) x z,
      (boolFlag (anyOf (List.ofFn fun y =>
        .conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))))
        (tw.reach s.succ x z)).realize V ↔
      V (tw.reach s.succ x z) = flag (∃ y, V (tw.reach s.castSucc x y) = 1 ∧
        V (tw.reach s.castSucc y z) = 1) := by
    intro s x z
    rw [realize_boolFlag, realize_anyOf, flag_iff]
    simp only [List.mem_ofFn, exists_exists_eq_and, realize_conj, realize_isOne]
  simp only [closureConstraints, realize_conj, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨h0, h1⟩ s
    induction s using Fin.induction with
    | zero => exact fun u v => (hbase u v).mp (h0 u v)
    | succ s ih =>
      intro x z
      rw [(hstep s x z).mp (h1 s x z)]
      refine flag_congr ?_
      rw [Fin.val_succ, c.rnd_succ]
      simp only [ih, flag_eq_one, Fin.val_castSucc]
  · intro h
    refine ⟨fun x y => (hbase x y).mpr (by simpa using h 0 x y), fun s x z => (hstep s x z).mpr ?_⟩
    rw [h s.succ]
    refine flag_congr ?_
    rw [Fin.val_succ, c.rnd_succ]
    simp only [h, flag_eq_one, Fin.val_castSucc]

theorem realize_component (hlab : ∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ)
    (hreach : ∀ s u v, V (tw.reach s u v) = flag (c.Rnd s.val u v)) :
    (componentConstraints tw).realize V ↔
      (∀ u, V (tw.bottom u) = flag (c.Bot u)) ∧ (∀ u ρ, V (tw.out u ρ) = flag (c.Out u ρ)) ∧
        (∀ u ρ, V (tw.occ u ρ) = flag (c.Occ u ρ)) := by
  have hR : ∀ u v, V (tw.reachable u v) = 1 ↔ c.Rch u v := by
    intro u v
    rw [TailWitness.reachable, hreach, flag_eq_one, Fin.val_last, c.rnd_last]
  simp only [componentConstraints, realize_allOf', List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    realize_boolFlag, realize_anyOf, exists_exists_eq_and, realize_imp, realize_isOne,
    realize_conj, realize_present, hR, hlab, flag_iff]
  have hocc : ∀ (ho : ∀ u ρ, V (tw.out u ρ) = flag (c.Out u ρ)) x ρ,
      flag (∃ y, c.Rch x y ∧ V (tw.out y ρ) = 1) = flag (c.Occ x ρ) := by
    intro ho x ρ
    refine flag_congr ?_
    simp only [ho, flag_eq_one]
    rfl
  constructor
  · rintro ⟨hb, ho, hoc⟩
    refine ⟨fun u => (hb u).trans (flag_congr (c.bot_iff).symm), ho,
      fun x ρ => (hoc x ρ).trans (hocc ho x ρ)⟩
  · rintro ⟨hb, ho, hoc⟩
    exact ⟨fun u => (hb u).trans (flag_congr c.bot_iff), ho,
      fun x ρ => (hoc x ρ).trans (hocc ho x ρ).symm⟩

theorem realize_componentValue (kind : TailKind) (u)
    (hocc : ∀ ρ, V (tw.occ u ρ) = flag (c.Occ u ρ))
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) :
    (G.componentValue kind numbers cI tw u).realize V ↔ V (tw.value u) = cvRaw G kind (c.Occ u) := by
  classical
  cases kind
  · have hbad := bad_iff (c.Occ u) G.priority
    simp only [GameInput.componentValue, realize_casesOn, realize_anyOf, List.mem_map,
      List.mem_filter, List.mem_ofFn, realize_conj, realize_allOf', realize_isOne, realize_isZero,
      hocc, flag_eq_one, flag_eq_zero, decide_eq_true_eq, id, exists_exists_eq_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff, true_and, exists_exists_and_eq_and,
      exists_eq', forall_apply_eq_imp_iff₂, List.mem_filter, decide_eq_true_eq, List.mem_ofFn,
      exists_eq]
    rw [hbad]
    change _ ↔ V (tw.value u) = if Even ((Finset.univ.filter (c.Occ u)).sup G.priority) then 1 else 0
    by_cases he : Even ((Finset.univ.filter (c.Occ u)).sup G.priority) <;> simp [he]
  · simp only [GameInput.componentValue, extremumValue, realize_disj, realize_conj, realize_allOf',
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_isZero, realize_isOne,
      realize_anyOf, exists_exists_eq_and, realize_eq, realize_var', realize_imp, realize_le, hocc,
      hrV, flag_eq_one, flag_eq_zero]
    exact extremum_iff_sInf (c.Occ u) (fun ρ => ((G.reward ρ).value : ℝ)) _
  · simp only [GameInput.componentValue, extremumValue, realize_disj, realize_conj, realize_allOf',
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_isZero, realize_isOne,
      realize_anyOf, exists_exists_eq_and, realize_eq, realize_var', realize_imp, realize_le, hocc,
      hrV, flag_eq_one, flag_eq_zero]
    exact extremum_iff_sSup (c.Occ u) (fun ρ => ((G.reward ρ).value : ℝ)) _

theorem realize_valueConstraints (hRep : G.Represents game) (kind : TailKind)
    (hN : 0 < GameInput.stateCount (states := states) (signals := signals) b) (yI : Fin n)
    (hlab : ∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ)
    (hbot : ∀ u, V (tw.bottom u) = flag (c.Bot u))
    (hocc : ∀ u ρ, V (tw.occ u ρ) = flag (c.Occ u ρ))
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) :
    (G.valueConstraints kind numbers cI hN tw yI).realize V ↔
      V yI = V (tw.value ⟨0, hN⟩) ∧ ∀ u, (c.Bot u → V (tw.value u) = cvRaw G kind (c.Occ u)) ∧
        (¬ c.Bot u → V (tw.value u) = ∑ z, c.P u z * V (tw.value z)) := by
  have hsum : ∀ u, (sum (List.ofFn fun z => sum (List.ofFn fun ρ =>
      monomial 1 [tw.lab u z ρ, tw.value z]))).realize V = ∑ z, c.P u z * V (tw.value z) := by
    intro u
    simp only [elim_realize_sum, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      elim_realize_monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Rat.cast_one, one_mul, hlab]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, c.sum_lab hRep]
  simp only [GameInput.valueConstraints, realize_conj, realize_eq, realize_var', realize_allOf',
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_casesOn, realize_isOne,
    hbot, flag_eq_one, realize_componentValue numbers c cI V tw kind _ (hocc _) hrV, hsum]
  refine and_congr Iff.rfl (forall_congr' fun u => ?_)
  by_cases h : c.Bot u <;> simp [h]

/-- **Reading the tail payoff formula.** For a witness of the formula, every part has its
intended value, and the values solve the first-step system with the component values pinned on
the bottom states; and conversely. -/
theorem realize_tail (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind)
    (yI : Fin n)
    (wI : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (hxV : ∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) :
    (G.tailPayoffConstraints kind numbers b c.hb c.player xI yI wI cI).realize V ↔
      (∀ u v ρ, V ((tailWitnessAt wI).lab u v ρ) = c.Lab u v ρ) ∧
      (∀ s u v, V ((tailWitnessAt wI).reach s u v) = flag (c.Rnd s.val u v)) ∧
      (∀ u, V ((tailWitnessAt wI).bottom u) = flag (c.Bot u)) ∧ (∀ u ρ, V ((tailWitnessAt wI).out u ρ) = flag (c.Out u ρ)) ∧
      (∀ u ρ, V ((tailWitnessAt wI).occ u ρ) = flag (c.Occ u ρ)) ∧
      V yI = V ((tailWitnessAt wI).value ⟨0, G.stateCount_pos b c.hb⟩) ∧
      ∀ u, (c.Bot u → V ((tailWitnessAt wI).value u) = cvRaw G kind (c.Occ u)) ∧
        (¬ c.Bot u → V ((tailWitnessAt wI).value u) = ∑ z, c.P u z * V ((tailWitnessAt wI).value z)) := by
  simp only [GameInput.tailPayoffConstraints, realize_allOf', List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  rw [realize_labelConstraints numbers c xI cI V (tailWitnessAt wI) hxV hcV]
  constructor
  · rintro ⟨hl, hc, hcomp, hval⟩
    have hr := (realize_closure c V (tailWitnessAt wI) hv hRep hl).mp hc
    obtain ⟨hb, ho, hoc⟩ := (realize_component c V (tailWitnessAt wI) hl hr).mp hcomp
    exact ⟨hl, hr, hb, ho, hoc,
      (realize_valueConstraints numbers c cI V (tailWitnessAt wI) hRep kind _ yI hl hb hoc hrV).mp hval⟩
  · rintro ⟨hl, hr, hb, ho, hoc, hval⟩
    exact ⟨hl, (realize_closure c V (tailWitnessAt wI) hv hRep hl).mpr hr,
      (realize_component c V (tailWitnessAt wI) hl hr).mpr ⟨hb, ho, hoc⟩,
      (realize_valueConstraints numbers c cI V (tailWitnessAt wI) hRep kind _ yI hl hb hoc hrV).mpr hval⟩

end Reading

/-! ### Soundness and completeness -/

section Core

variable {extra n : ℕ} (numbers : Fin extra → InputNumber) {b : Fin k → ℕ} (c : Ctx G game b)
  (xI : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (yI : Fin n)
  (wI : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
    rewards) → Fin n)
  (cI : Fin (G.constantWidth numbers) → Fin n)

theorem Ctx.idx_zero (hRep : G.Represents game) :
    c.idx ⟨0, G.stateCount_pos b c.hb⟩ = game.initState c.σ :=
  initIndex_zero c.hb c.hx hRep

theorem Ctx.sum_reindex (X : game.InducedState c.σ) (f : game.InducedState c.σ → ℝ) :
    ∑ z, c.P (c.idx.symm X) z * f (c.idx z) = ∑ Y, c.J.P X Y * f Y := by
  rw [← Equiv.sum_comp c.idx (fun Y => c.J.P X Y * f Y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Ctx.P, Equiv.apply_symm_apply]
  rfl

theorem Ctx.tailValue_bot (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind) {u}
    (hu : c.Bot u) :
    game.tailValue c.σ c.player (cvOf game kind c.player) (c.idx u) = cvRaw G kind (c.Occ u) := by
  obtain ⟨C, hC, huC⟩ := hu
  rw [game.tailValue_of_mem c.σ c.player _ hC huC, c.cvRaw_occ hv hRep kind,
    c.compSet_eq hC huC]

/-- **Soundness**: a witness of the tail formula gives the tail payoff. -/
theorem tail_sound (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind) (V : Fin n → ℝ)
    (hxV : ∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value)
    (h : (G.tailPayoffConstraints kind numbers b c.hb c.player xI yI wI cI).realize V) :
    V yI = kind.payoff game c.σ c.player := by
  obtain ⟨-, -, -, -, -, hy, hval⟩ :=
    (realize_tail numbers c xI cI V hv hRep kind yI wI hxV hcV hrV).mp h
  have heq : (fun X => V ((tailWitnessAt wI).value (c.idx.symm X))) =
      game.tailValue c.σ c.player (cvOf game kind c.player) := by
    refine MarkovChainFacts.eq_of_firstStep c.J (fun X hX => ?_) (fun X hX => ?_)
      (fun X hX => game.tailValue_firstStep c.σ c.player _ hX)
    · have hb : c.Bot (c.idx.symm X) := by
        change c.J.IsRecurrent (c.idx (c.idx.symm X)); rwa [Equiv.apply_symm_apply]
      have := c.tailValue_bot hv hRep kind hb
      rw [Equiv.apply_symm_apply] at this
      exact ((hval _).1 hb).trans this.symm
    · have hb : ¬ c.Bot (c.idx.symm X) := by
        change ¬ c.J.IsRecurrent (c.idx (c.idx.symm X)); rwa [Equiv.apply_symm_apply]
      have := c.sum_reindex X (fun Y => V ((tailWitnessAt wI).value (c.idx.symm Y)))
      simp only [Equiv.symm_apply_apply] at this
      exact ((hval _).2 hb).trans this
  have h0 := congrFun heq (c.idx ⟨0, G.stateCount_pos b c.hb⟩)
  simp only [Equiv.symm_apply_apply] at h0
  rw [hy, h0, c.idx_zero hRep, payoff_eq_tailPayoff, Game.tailPayoff_eq_tailValue]

/-- **Completeness**: the intended values are a witness. -/
theorem tail_complete (hv : G.Valid) (hRep : G.Represents game) (kind : TailKind) :
    ∃ wv : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
        rewards) → ℝ,
      ∀ V : Fin n → ℝ, (∀ j, V (wI j) = wv j) →
        (∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩)) →
        (∀ t, V (cI (G.probIndex numbers t)) = G.probability t) →
        (∀ r, V (cI (G.rewardIndex numbers r)) = (G.reward r).value) →
        V yI = kind.payoff game c.σ c.player →
        (G.tailPayoffConstraints kind numbers b c.hb c.player xI yI wI cI).realize V := by
  set tv := fun u => game.tailValue c.σ c.player (cvOf game kind c.player) (c.idx u)
  refine ⟨witnessVec c.Lab (fun s u v => flag (c.Rnd s.val u v)) (fun u => flag (c.Bot u))
    (fun u ρ => flag (c.Out u ρ)) (fun u ρ => flag (c.Occ u ρ)) tv,
    fun V hV hxV hcV hrV hy => ?_⟩
  refine (realize_tail numbers c xI cI V hv hRep kind yI wI hxV hcV hrV).mpr
    ⟨witnessVec_lab hV, witnessVec_reach hV, witnessVec_bottom hV, witnessVec_out hV,
      witnessVec_occ hV, ?_, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [witnessVec_value hV, hy, payoff_eq_tailPayoff, Game.tailPayoff_eq_tailValue]
    simp only [tv, c.idx_zero hRep]
  · rw [witnessVec_value hV]
    exact c.tailValue_bot hv hRep kind hu
  · simp only [witnessVec_value hV]
    have := c.sum_reindex (c.idx u) (game.tailValue c.σ c.player (cvOf game kind c.player))
    rw [Equiv.symm_apply_apply] at this
    rw [this]
    exact game.tailValue_firstStep c.σ c.player _ hu

end Core

/-! ### The Lemma 6.3 analogue -/

/-- The tail formula in the standalone layout `Ψᵢ(x⃗, y, w⃗; c⃗)`. -/
theorem payoffMatrixWith_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (numbers : Fin extra → InputNumber) (kind : TailKind) (hv : G.Valid) (hRep : G.Represents game)
    (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ)
    (c : Fin (G.constantWidth numbers) → ℝ) (hc : (G.constantMatrix numbers).realize c) :
    (∃ w, (G.payoffMatrixWith numbers b (G.tailBlock kind b) hb i).realize
        (G.payoffAssignmentWith numbers b (G.tailBlock kind b) x y w c)) ↔
      y = kind.payoff game (decodeProfileAssignment x hx) i := by
  obtain ⟨hp, -, hr, -⟩ := ((exFO_constants k states actions signals rewards entries extra G
    numbers hv).2.1 c hc)
  let ctx : Ctx G game b := ⟨hb, x, hx, i⟩
  let Wd := G.payoffWidthWith numbers b (G.tailBlock kind b)
  let TW := (G.tailBlock kind b).width
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin Wd :=
    Fin.castAdd _ (profileIndex b ⟨j, l⟩)
  let yI : Fin Wd := Fin.natAdd (profileWidth signals actions b) (Fin.castAdd _ (0 : Fin 1))
  let wI (j : Fin TW) : Fin Wd :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.castAdd _ j))
  let cI (j : Fin (G.constantWidth numbers)) : Fin Wd :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.natAdd _ j))
  have hV (w : Fin TW → ℝ) :
      let V := G.payoffAssignmentWith numbers b (G.tailBlock kind b) x y w c
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧ (∀ j, V (wI j) = w j) ∧
        (∀ j, V (cI j) = c j) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [GameInput.payoffAssignmentWith, xI, yI, wI, cI, Fin.append_left, Fin.append_right]
  change (∃ w, (G.tailPayoffConstraints kind numbers b ctx.hb ctx.player xI yI wI cI).realize
    (G.payoffAssignmentWith numbers b (G.tailBlock kind b) x y w c)) ↔ _
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hx', hy, -, hc'⟩ := hV w
    rw [← hy]
    exact tail_sound numbers ctx xI yI wI cI hv hRep kind _ hx'
      (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr]) hw
  · intro hy
    obtain ⟨wv, hwv⟩ := tail_complete numbers ctx xI yI wI cI hv hRep kind
    obtain ⟨hx', hy', hw', hc'⟩ := hV wv
    exact ⟨wv, hwv _ hw' hx' (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr])
      (hy'.trans hy)⟩

/-- The tail value formula `∃ c⃗ w⃗, 𝒞_G(c⃗) ∧ Ψᵢ(x⃗, y, w⃗; c⃗)`. -/
theorem tailValueFormula_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (numbers : Fin extra → InputNumber) (kind : TailKind) (hv : G.Valid) (hRep : G.Represents game)
    (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ) :
    (G.tailValueFormula kind numbers b hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
      y = kind.payoff game (decodeProfileAssignment x hx) i := by
  have hC := exFO_constants k states actions signals rewards entries extra G numbers hv
  let ctx : Ctx G game b := ⟨hb, x, hx, i⟩
  let XC := profileWidth signals actions b
  let WC := tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
    rewards
  let CC := G.constantWidth numbers
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin ((XC + 1) + (CC + WC)) :=
    Fin.castAdd _ (Fin.castAdd 1 (profileIndex b ⟨j, l⟩))
  let yI : Fin ((XC + 1) + (CC + WC)) := Fin.castAdd _ (Fin.natAdd XC (0 : Fin 1))
  let cI (j : Fin CC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.castAdd WC j)
  let wI (j : Fin WC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.natAdd CC j)
  have hV (cw : Fin (CC + WC) → ℝ) :
      let V := Fin.append (Fin.append x (fun _ : Fin 1 => y)) cw
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧
        (∀ j, V (wI j) = cw (Fin.natAdd CC j)) ∧ (∀ j, V (cI j) = cw (Fin.castAdd WC j)) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [xI, yI, wI, cI, Fin.append_left, Fin.append_right] <;> erw [Fin.append_right]
  change (∃ cw : Fin (CC + WC) → ℝ,
    ((G.constantMatrix numbers).relabel cI).realize (Fin.append (Fin.append x (fun _ => y)) cw) ∧
    (G.tailPayoffConstraints kind numbers b ctx.hb ctx.player xI yI wI cI).realize
      (Fin.append (Fin.append x (fun _ => y)) cw)) ↔ _
  constructor
  · rintro ⟨cw, hcm, hw⟩
    obtain ⟨hx', hy, -, hc'⟩ := hV cw
    rw [QFMatrix.realize_relabel] at hcm
    have hcm' : (G.constantMatrix numbers).realize (fun j => cw (Fin.castAdd WC j)) := by
      convert hcm using 1; funext j; exact (hc' j).symm
    obtain ⟨hp, -, hr, -⟩ := hC.2.1 _ hcm'
    rw [← hy]
    exact tail_sound numbers ctx xI yI wI cI hv hRep kind _ hx'
      (fun t => by rw [hc', hp]) (fun r => by rw [hc', hr]) hw
  · intro hy
    obtain ⟨cc, hcc, -⟩ := hC.1
    obtain ⟨hp, -, hr, -⟩ := hC.2.1 cc hcc
    obtain ⟨wv, hwv⟩ := tail_complete numbers ctx xI yI wI cI hv hRep kind
    refine ⟨Fin.append cc wv, ?_, ?_⟩
    · rw [QFMatrix.realize_relabel]
      convert hcc using 1; funext j; simp only [Function.comp_apply, cI]
      erw [Fin.append_right, Fin.append_left]
    · obtain ⟨hx', hy', hw', hc'⟩ := hV (Fin.append cc wv)
      refine hwv _ (fun j => by rw [hw', Fin.append_right]) hx'
        (fun t => by rw [hc', Fin.append_left, hp]) (fun r => by rw [hc', Fin.append_left, hr])
        (hy'.trans hy)

end FMS.Sec8.TailFormula

namespace FMS.Sec8

/-- **Tail payoff formula** (the Lemma 6.3 analogue for parity, liminf and limsup objectives). -/
theorem tail_payoff_formula : Statements.tail_payoff_formula_stmt := by
  intro k states actions signals rewards entries extra G game numbers kind hv hRep b hb i x hx y
  exact ⟨fun c hc => TailFormula.payoffMatrixWith_iff numbers kind hv hRep b hb i x hx y c hc,
    TailFormula.tailValueFormula_iff numbers kind hv hRep b hb i x hx y⟩

end FMS.Sec8

end
