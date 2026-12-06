module

public import FMS.Sec8.TailChain
public import FMS.Sec6.Elimination
public import FMS.Sec7.InducedInput
public import FMS.Defs.Applications.ParitySentence
public import FMS.Defs.FORClear
public import FMS.Defs.ExFORWitness

/-!
# Correctness of labelled support and occurrence constraints

The matrix tests the labelled transition masses, computes support reachability, and
identifies the rewards of each bottom component. The weighted payoff formula reuses
these constraints with its Boolean formulas over occurring rewards.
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

theorem flag_eq_one {P : Prop} : flag P = 1 ↔ P := by
  by_cases h : P <;> simp [flag, h]

theorem flag_iff {P : Prop} {v : ℝ} : (P ∧ v = 1) ∨ (¬ P ∧ v = 0) ↔ v = flag P := by
  by_cases h : P <;> simp [flag, h]

theorem flag_congr {P Q : Prop} (h : P ↔ Q) : flag P = flag Q := by
  rw [propext h]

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

end Reading

/-! ### Soundness and completeness -/

section Core

variable {b : Fin k → ℕ} (c : Ctx G game b)

theorem Ctx.idx_zero (hRep : G.Represents game) :
    c.idx ⟨0, G.stateCount_pos b c.hb⟩ = game.initState c.σ :=
  initIndex_zero c.hb c.hx hRep

theorem Ctx.sum_reindex (X : game.InducedState c.σ) (f : game.InducedState c.σ → ℝ) :
    ∑ z, c.P (c.idx.symm X) z * f (c.idx z) = ∑ Y, c.J.P X Y * f Y := by
  rw [← Equiv.sum_comp c.idx (fun Y => c.J.P X Y * f Y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Ctx.P, Equiv.apply_symm_apply]
  rfl

end Core

end FMS.Sec8.TailFormula

end
