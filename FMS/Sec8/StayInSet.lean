module

public import FMS.Sec8.Safety

/-!
# §8 stay-in-a-set games: existence of a public equilibrium (Corollary 8.3)

Proof of `corollary_8_3_exists_stmt`. Let `Gs` be the game whose actions also choose a mode
in `Fin (2^k)` (`modeGame`), with survival flags (`withSurvival`). The flags at a state record
whether each player has stayed safe so far, including the current state. Flags persist, so
`Hypotheses.PersistentSafetyEquilibrium` gives a stationary equilibrium `p*` of `Gs`.

The public rows `rows p*` let each player keep in its own register the flags through the
previous state (`enc`). It recomputes the current flags locally (`survivalUpdate`), plays the
action marginal of `p*` there, and stores the new flags. A player reads only its own register,
so a deviator's register cannot mislead the others.

Any profile in which some players (`honest`) use these rows, while the others use arbitrary
policies of the public-mode game, is the image of a profile of `Gs` under an adapted map
(`traceMap`). That map replaces honest mode choices by the encoded flags and reads a
deviator's modes off its own past mode choices. A deviator in `Gs` runs its public-mode policy
on the reconstructed public history (`recon`). The safety payoffs agree, because the flags
along a play are the running survival indicators.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Stay

open MeasureTheory ProbabilityTheory Finset Filter Classical FMS.ObservedGame
open scoped FMS.ObservedGame

variable {k : ℕ} {X L : Type} {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]

/-- `2^k` modes for every player. -/
abbrev bm (k : ℕ) : Fin k → ℕ := fun _ => 2 ^ k

/-- Flags encoded as modes. -/
noncomputable def enc (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Actions also choose a mode, which does not affect the transition. -/
noncomputable def modeGame (G : ObservedGame k X A L) :
    ObservedGame k X (fun j => A j × Fin (bm k j)) L where
  start := G.start
  trans x u := G.trans x (fun j => (u j).1)

variable (G : ObservedGame k X A L) (safe : Fin k → Set X)

/-- The survival-flag game. -/
noncomputable abbrev Gs := (modeGame G).withSurvival safe

/-- The public-mode game (its transitions do not depend on the initial modes). -/
noncomputable abbrev H := G.withPublicModes (bm k) (fun _ => enc k fun _ => true)

/-- Public rows from a stationary profile of `Gs`. -/
noncomputable def rows (ps : Stationary (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j))) :
    PublicRows X A (bm k) where
  act j x m := (ps j (x, survivalUpdate safe ((enc k).symm (m j)) x)).image Prod.fst
  up j x m _ := Distr.dirac (enc k (survivalUpdate safe ((enc k).symm (m j)) x))

variable (honest : Fin k → Prop) (Minit : Modes (bm k))

/-- Honest players store the flags; others keep their own choice. -/
noncomputable def hfix (f : Fin k → Bool) (a : (j : Fin k) → A j × Fin (bm k j)) :
    (j : Fin k) → A j × Fin (bm k j) :=
  fun j => ((a j).1, if honest j then enc k f else (a j).2)

/-- Modes after a completed stage of `Gs` (or the initial modes). -/
noncomputable def modesOf :
    Option ((X × (Fin k → Bool)) × ((j : Fin k) → A j × Fin (bm k j)) × L) → Modes (bm k)
  | none => Minit
  | some e => fun j => if honest j then enc k e.1.2 else (e.2.1 j).2

/-- The completed stage of the public-mode game for a stage of `Gs`, given the previous one. -/
noncomputable def reconEntry
    (prev : Option ((X × (Fin k → Bool)) × ((j : Fin k) → A j × Fin (bm k j)) × L))
    (e : (X × (Fin k → Bool)) × ((j : Fin k) → A j × Fin (bm k j)) × L) :
    (X × Modes (bm k)) × ((j : Fin k) → A j × Fin (bm k j)) × L :=
  ((e.1.1, modesOf honest Minit prev), hfix honest e.1.2 e.2.1, e.2.2)

/-- Reconstruct the public history. -/
noncomputable def reconAux :
    Option ((X × (Fin k → Bool)) × ((j : Fin k) → A j × Fin (bm k j)) × L) →
    List ((X × (Fin k → Bool)) × ((j : Fin k) → A j × Fin (bm k j)) × L) →
    List ((X × Modes (bm k)) × ((j : Fin k) → A j × Fin (bm k j)) × L)
  | _, [] => []
  | prev, e :: es => reconEntry honest Minit prev e :: reconAux (some e) es

theorem reconAux_append (prev) (l : List ((X × (Fin k → Bool)) ×
    ((j : Fin k) → A j × Fin (bm k j)) × L)) (e) :
    reconAux honest Minit prev (l ++ [e]) =
      reconAux honest Minit prev l ++ [reconEntry honest Minit (l.getLast?.or prev) e] := by
  induction l generalizing prev with
  | nil => simp [reconAux]
  | cons x l ih =>
    simp only [List.cons_append, reconAux, ih]
    congr 3
    cases l with
    | nil => simp
    | cons y l =>
      simp only [List.getLast?_cons_cons]
      rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)]
      rfl

/-- Modes along a trace of `Gs`. -/
noncomputable def modesAt (ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)
    (t : ℕ) : Modes (bm k) :=
  if t = 0 then Minit else fun j => if honest j then enc k (ω (t - 1)).1.2 else
    match (ω t).2 with
    | some al => (al.1 j).2
    | none => Minit j

/-- The adapted map from traces of `Gs` to traces of the public-mode game. -/
noncomputable def traceMap (ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)
    (t : ℕ) : Node (X × Modes (bm k)) (fun j => A j × Fin (bm k j)) L :=
  (((ω t).1.1, modesAt honest Minit ω t),
    (ω t).2.map fun al => (hfix honest (ω (t - 1)).1.2 al.1, al.2))

/-- A deviator's policy of the public-mode game, run on the reconstructed history. -/
noncomputable def devPolicy (j : Fin k)
    (q : Policy (X × Modes (bm k)) (fun j => A j × Fin (bm k j)) L j) :
    Policy (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L j :=
  fun h s => q (reconAux honest Minit none h) (s.1, modesOf honest Minit h.getLast?)

theorem pos_image {Y Z : Type*} [Fintype Y] [Fintype Z] {p : Distr Y} {f : Y → Z} {z : Z}
    (h : 0 < p.image f z) : ∃ y, f y = z ∧ 0 < p y := by
  by_contra hc
  push Not at hc
  rw [Distr.image_apply, Finset.sum_eq_zero fun y _ => by
    split_ifs with hy
    · exact le_antisymm (hc y hy) (p.nonneg y)
    · rfl] at h
  exact lt_irrefl _ h

theorem pos_mix {Y Z : Type*} [Fintype Y] [Fintype Z] {p : Distr Y} {q : Y → Distr Z} {z : Z}
    (h : 0 < p.mix q z) : ∃ y, 0 < p y ∧ 0 < q y z := by
  by_contra hc
  push Not at hc
  rw [Distr.mix_apply, Finset.sum_eq_zero fun y _ => by
    rcases (p.nonneg y).lt_or_eq with hp | hp
    · rw [le_antisymm (hc y hp) ((q y).nonneg z), mul_zero]
    · rw [← hp, zero_mul]] at h
  exact lt_irrefl _ h

theorem gs_next_pos {P : Profile (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L}
    {h} {s : X × (Fin k → Bool)} {y : Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L}
    (hy : 0 < (Gs G safe).next P h s y) :
    (∃ al, y.2 = some al) ∧ y.1.2 = survivalUpdate safe s.2 y.1.1 := by
  simp only [next] at hy
  obtain ⟨a, -, ha⟩ := pos_mix hy
  obtain ⟨ly, hly, hly'⟩ := pos_image ha
  simp only [withSurvival] at hly'
  obtain ⟨ly0, hly0, -⟩ := pos_image hly'
  subst hly hly0
  exact ⟨⟨_, rfl⟩, rfl⟩

theorem gs_good {_inst : DecidableEq (Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)}
    {P : Profile (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L} {n : ℕ}
    {ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L}
    (hg : FMS.Sec8.Traj.Good (Distr.dirac (((Gs G safe).start, none) : Node _ _ _))
      ((Gs G safe).stageD P) n ω) :
    ω 0 = ((Gs G safe).start, none) ∧ ∀ t < n, (∃ al, (ω (t + 1)).2 = some al) ∧
      (ω (t + 1)).1.2 = survivalUpdate safe (ω t).1.2 (ω (t + 1)).1.1 := by
  refine ⟨?_, fun t ht => ?_⟩
  · have := hg.1
    simp only [Distr.dirac] at this
    by_contra hne
    simp [hne] at this
  · have := hg.2 t ht
    rw [(Gs G safe).stageD_frestrictLe] at this
    exact gs_next_pos G safe this

theorem pastOf_succ {Y : Type*} {B : Fin k → Type*} {Lb : Type*} {n : ℕ} {ω : Trace (k := k) Y B Lb}
    {al} (h : (ω (n + 1)).2 = some al) :
    pastOf n.succ ω = pastOf n ω ++ [((ω n).1, al.1, al.2)] := by
  unfold pastOf
  rw [List.range_succ, List.filterMap_append]
  simp [h]

theorem traceMap_succ {ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L} {n : ℕ}
    {al} (h : (ω (n + 1)).2 = some al) :
    (traceMap honest Minit ω (n + 1)).2 = some (hfix honest (ω n).1.2 al.1, al.2) := by
  simp [traceMap, h]

/-- On good traces the public history is reconstructed from the history of `Gs`. -/
theorem recon_pastOf {ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L}
    (n : ℕ) (hs : ∀ t < n, ∃ al, (ω (t + 1)).2 = some al) :
    reconAux honest Minit none (pastOf n ω) = pastOf n (traceMap honest Minit ω) ∧
      modesOf honest Minit (pastOf n ω).getLast? = modesAt honest Minit ω n := by
  induction n with
  | zero => exact ⟨by simp [pastOf, reconAux], by simp [pastOf, modesOf, modesAt]⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t ht => hs t (by omega)
    obtain ⟨al, hal⟩ := hs n n.lt_succ_self
    rw [pastOf_succ hal, pastOf_succ (traceMap_succ honest Minit hal), reconAux_append, ih1]
    refine ⟨?_, ?_⟩
    · simp only [Option.or_none, reconEntry, ih2]
      rfl
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, modesOf,
        modesAt]
      funext j
      simp [hal]

theorem image_id' {Y : Type*} [Fintype Y] (p : Distr Y) : p.image (fun y => y) = p := by
  ext y
  rw [Distr.image_apply, Finset.sum_ite_eq']
  simp

theorem independent_image {B C : Fin k → Type*} [∀ j, Fintype (B j)] [∀ j, Fintype (C j)]
    (P : (j : Fin k) → Distr (B j)) (g : (j : Fin k) → B j → C j) :
    (Distr.independent P).image (fun a j => g j (a j)) =
      Distr.independent fun j => (P j).image (g j) := by
  ext c
  simp only [Distr.image_apply, Distr.independent_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, funext_iff]

theorem traceMap_update (ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)
    (n : ℕ) (y : X × (Fin k → Bool)) (a : (j : Fin k) → A j × Fin (bm k j)) (l : L) :
    traceMap honest Minit (Function.update ω (n + 1) (y, some (a, l))) (n + 1) =
      ((y.1, fun j => (hfix honest (ω n).1.2 a j).2), some (hfix honest (ω n).1.2 a, l)) := by
  simp only [traceMap, modesAt, Function.update_self, Nat.add_sub_cancel,
    Function.update_of_ne (show n ≠ n + 1 by omega), Nat.add_one_ne_zero, ↓reduceIte,
    Option.map_some, hfix]

/-- The flags at time `n` are recomputed by an honest register. -/
theorem flags_recompute {ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L} {n : ℕ}
    (hMinit : ∀ j, honest j → Minit j = enc k fun _ => true)
    (h0 : ω 0 = ((Gs G safe).start, none))
    (hs : ∀ t < n, (∃ al, (ω (t + 1)).2 = some al) ∧
      (ω (t + 1)).1.2 = survivalUpdate safe (ω t).1.2 (ω (t + 1)).1.1)
    (j : Fin k) (hj : honest j) :
    survivalUpdate safe ((enc k).symm (modesAt honest Minit ω n j)) (ω n).1.1 = (ω n).1.2 := by
  cases n with
  | zero =>
    simp only [modesAt, ↓reduceIte, hMinit j hj, Equiv.symm_apply_apply, h0]
    rfl
  | succ m =>
    simp only [modesAt, Nat.add_one_ne_zero, ↓reduceIte, hj, Nat.add_sub_cancel,
      Equiv.symm_apply_apply]
    exact ((hs m m.lt_succ_self).2).symm

variable (ps : Stationary (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)))
  (PH : Profile (X × Modes (bm k)) (fun j => A j × Fin (bm k j)) L)
  (Pg : Profile (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)

theorem stay_stage {_inst : DecidableEq (Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)}
    (hMinit : ∀ j, honest j → Minit j = enc k fun _ => true)
    (hH : ∀ j, honest j → ∀ h s, PH j h s = (rows safe ps).paired j s)
    (hG : ∀ j, honest j → ∀ h s, Pg j h s = ps j s)
    (hD : ∀ j, ¬ honest j → ∀ h s,
      Pg j h s = PH j (reconAux honest Minit none h) (s.1, modesOf honest Minit h.getLast?))
    (n : ℕ) (ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)
    (hg : FMS.Sec8.Traj.Good (Distr.dirac (((Gs G safe).start, none) : Node _ _ _))
      ((Gs G safe).stageD Pg) n ω) :
    ((Gs G safe).stageD Pg n (Preorder.frestrictLe n ω)).image
        (fun z => traceMap honest Minit (Function.update ω (n + 1) z) (n + 1)) =
      (H G).stageD PH n (Preorder.frestrictLe n (traceMap honest Minit ω)) := by
  obtain ⟨h0, hs⟩ := gs_good G safe hg
  obtain ⟨hrec, hmod⟩ := recon_pastOf honest Minit n (fun t ht => (hs t ht).1)
  rw [(Gs G safe).stageD_frestrictLe, (H G).stageD_frestrictLe, ← hrec]
  have hx : (traceMap honest Minit ω n).1 = ((ω n).1.1, modesAt honest Minit ω n) := rfl
  rw [hx]
  simp only [next]
  rw [Distr.image_mix]
  have hinner : ∀ a : (j : Fin k) → A j × Fin (bm k j),
      ((((Gs G safe).trans (ω n).1 a).image fun (l, y) => (y, some (a, l))).image
        fun z => traceMap honest Minit (Function.update ω (n + 1) z) (n + 1)) =
      (((H G).trans ((ω n).1.1, modesAt honest Minit ω n) (hfix honest (ω n).1.2 a)).image
        fun (l, y) => (y, some (hfix honest (ω n).1.2 a, l))) := by
    intro a
    simp only [withSurvival, withPublicModes, modeGame, Distr.image_image]
    congr 1
    funext ly
    simp only [Function.comp_apply, traceMap_update]
  simp_rw [hinner]
  refine Eq.trans (Distr.mix_image _ (hfix honest (ω n).1.2) (fun u =>
    ((H G).trans ((ω n).1.1, modesAt honest Minit ω n) u).image
      fun (l, y) => (y, some (u, l)))).symm ?_
  congr 1
  refine (independent_image (fun j => Pg j (pastOf n ω) (ω n).1) (fun j (c : A j × Fin (bm k j)) =>
      (c.1, if honest j then enc k (ω n).1.2 else c.2))).trans ?_
  congr 1
  funext j
  by_cases hj : honest j
  · simp only [hj, ↓reduceIte, hG j hj, hH j hj, PublicRows.paired, rows,
      flags_recompute G safe honest Minit hMinit h0 hs j hj]
    rw [Distr.mix_image, ← Distr.mix_dirac_right]
    congr 1
    funext c
    simp only [Function.comp_apply]
    convert Distr.image_dirac ((enc k) (ω n).1.2) (fun x => (c.1, x)) |>.symm
  · simp only [hj, ↓reduceIte, hD j hj, hmod]
    exact image_id' _

theorem traceMap_dep : ∀ t (ω ω' : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L),
    (∀ i ≤ t, ω i = ω' i) → traceMap honest Minit ω t = traceMap honest Minit ω' t := by
  intro t ω ω' h
  simp only [traceMap, modesAt, h t le_rfl, h (t - 1) (Nat.sub_le t 1)]

theorem playLaw_stay
    (hMinit : ∀ j, honest j → Minit j = enc k fun _ => true)
    (hH : ∀ j, honest j → ∀ h s, PH j h s = (rows safe ps).paired j s)
    (hG : ∀ j, honest j → ∀ h s, Pg j h s = ps j s)
    (hD : ∀ j, ¬ honest j → ∀ h s,
      Pg j h s = PH j (reconAux honest Minit none h) (s.1, modesOf honest Minit h.getLast?)) :
    ((Gs G safe).playLaw Pg (Gs G safe).start).map (traceMap honest Minit) =
      (H G).playLaw PH (G.start, Minit) := by
  rw [playLaw_eq, playLaw_eq]
  refine FMS.Sec8.Traj.map_trajMeasure_of_adapted _ ((Gs G safe).stageD Pg) _
    ((Gs G safe).historyKernel_eq Pg) _ ((H G).stageD PH) _ ((H G).historyKernel_eq _) _
    (traceMap_dep honest Minit) (fun y => ?_) (fun n ω hg y => ?_)
  · rw [Finset.sum_eq_single (((Gs G safe).start, none))]
    · have : traceMap honest Minit (fun _ => (((Gs G safe).start, none) :
          Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)) 0 =
          ((G.start, Minit), none) := by
        simp [traceMap, modesAt]
        rfl
      simp [this, Distr.dirac, eq_comm]
    · intro b _ hb; simp [Distr.dirac, hb]
    · simp
  · rw [← stay_stage G safe honest Minit ps PH Pg hMinit hH hG hD n ω hg, Distr.image_apply]

/-- Flags are running survival indicators. -/
theorem flags_iff {ω : Trace (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L}
    (h0 : ω 0 = ((Gs G safe).start, none))
    (hs : ∀ t, (ω (t + 1)).1.2 = survivalUpdate safe (ω t).1.2 (ω (t + 1)).1.1)
    (i : Fin k) (t : ℕ) : (ω t).1.2 i = true ↔ ∀ s ≤ t, (ω s).1.1 ∈ safe i := by
  induction t with
  | zero =>
    simp only [Nat.le_zero, forall_eq]
    rw [h0]
    simp [survivalUpdate, withSurvival, modeGame]
  | succ t ih =>
    rw [hs t]
    simp only [survivalUpdate, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ s hst
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hst) with h | h
      · exact h1 s (by omega)
      · exact h ▸ h2
    · intro h
      exact ⟨fun s hs => h s (by omega), h (t + 1) le_rfl⟩

theorem ae_safety (i : Fin k) :
    ∀ᵐ ω ∂((Gs G safe).playLaw Pg (Gs G safe).start),
      safetyObjective {y : X × Modes (bm k) | y.1 ∈ safe i} (traceMap honest Minit ω) =
        safetyObjective {y : X × (Fin k → Bool) | y.2 i = true} ω := by
  have hg : ∀ᵐ ω ∂((Gs G safe).playLaw Pg (Gs G safe).start), ∀ n,
      FMS.Sec8.Traj.Good (Distr.dirac (((Gs G safe).start, none) :
        Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)) ((Gs G safe).stageD Pg) n ω := by
    rw [playLaw_eq]
    convert FMS.Sec8.Traj.ae_good (Distr.dirac (((Gs G safe).start, none) :
      Node (X × (Fin k → Bool)) (fun j => A j × Fin (bm k j)) L)) ((Gs G safe).stageD Pg) _
      ((Gs G safe).historyKernel_eq Pg)
  filter_upwards [hg] with ω hω
  have h0 := (gs_good G safe (hω 0)).1
  have hs : ∀ t, (ω (t + 1)).1.2 = survivalUpdate safe (ω t).1.2 (ω (t + 1)).1.1 :=
    fun t => ((gs_good G safe (hω (t + 1))).2 t t.lt_succ_self).2
  unfold safetyObjective
  have : (∀ t, (traceMap honest Minit ω t).1 ∈ {y : X × Modes (bm k) | y.1 ∈ safe i}) ↔
      ∀ t, (ω t).1 ∈ {y : X × (Fin k → Bool) | y.2 i = true} := by
    simp only [Set.mem_setOf_eq, traceMap, flags_iff G safe h0 hs i]
    exact ⟨fun h t s _ => h s, fun h t => h t t le_rfl⟩
  simp only [this]

theorem expected_stay (i : Fin k)
    (hMinit : ∀ j, honest j → Minit j = enc k fun _ => true)
    (hH : ∀ j, honest j → ∀ h s, PH j h s = (rows safe ps).paired j s)
    (hG : ∀ j, honest j → ∀ h s, Pg j h s = ps j s)
    (hD : ∀ j, ¬ honest j → ∀ h s,
      Pg j h s = PH j (reconAux honest Minit none h) (s.1, modesOf honest Minit h.getLast?)) :
    (H G).expected PH (G.start, Minit) (safetyObjective {y | y.1 ∈ safe i}) =
      (Gs G safe).expected Pg (Gs G safe).start (safetyObjective {y | y.2 i = true}) := by
  unfold expected
  rw [← playLaw_stay G safe honest Minit ps PH Pg hMinit hH hG hD,
    integral_map (FMS.Sec8.Traj.measurable_of_adapted _ (((Gs G safe).start, none))
      (traceMap_dep honest Minit)).aemeasurable
      (measurable_safetyObjective _).aestronglyMeasurable]
  exact integral_congr_ae (ae_safety G safe honest Minit Pg i)

theorem gs_persistent : (Gs G safe).HasPersistentExits fun i => {y | y.2 i = true} := by
  intro i x a l y hx hy
  simp only [withSurvival] at hy
  obtain ⟨ly, hly, -⟩ := pos_image hy
  simp only [Prod.mk.injEq] at hly
  obtain ⟨-, rfl⟩ := hly
  simp only [Set.mem_setOf_eq, survivalUpdate, Bool.and_eq_true, not_and] at hx ⊢
  exact fun h => absurd h hx

end FMS.Sec8.Stay

namespace FMS.Sec8

open FMS.Statements

open FMS.ObservedGame FMS.Sec8.Stay in
theorem corollary_8_3_exists : corollary_8_3_exists_stmt := by
  intro hPSE k hk X L A _ _ _ _ G safe
  haveI : ∀ j, Nonempty (Fin (bm k j)) := fun _ => ⟨⟨0, by positivity⟩⟩
  obtain ⟨ps, hps⟩ := hPSE.exists_stationary k (X × (Fin k → Bool)) L (fun j => A j × Fin (bm k j)) (Gs G safe)
    (fun i => {y | y.2 i = true}) (by omega) (gs_persistent G safe)
  refine ⟨fun _ => enc k fun _ => true, rows safe ps, ?_⟩
  intro i m _ q _
  set init : Modes (bm k) := fun _ => enc k fun _ => true
  set Minit := Function.update init i m
  set PH := Function.update (stationaryProfile (L := L) (rows safe ps).paired) i q
  set dev := devPolicy (fun j => j ≠ i) Minit i q
  have hdev := expected_stay G safe (fun j => j ≠ i) Minit ps PH
    (Function.update (stationaryProfile (L := L) ps) i dev) i
    (fun j hj => by simp [Minit, Function.update_of_ne hj, init])
    (fun j hj h s => by simp [PH, Function.update_of_ne hj, stationaryProfile])
    (fun j hj h s => by simp [Function.update_of_ne hj, stationaryProfile])
    (fun j hj h s => by
      obtain rfl : j = i := not_not.1 hj
      simp [PH, dev, devPolicy])
  have hbase := expected_stay G safe (fun _ => True) init ps
    (stationaryProfile (L := L) (rows safe ps).paired) (stationaryProfile (L := L) ps) i
    (fun j _ => rfl) (fun j _ h s => rfl) (fun j _ h s => rfl) (fun j hj => absurd trivial hj)
  have hN := hps i dev
  simp only [add_zero] at hN ⊢
  exact (hdev.trans_le hN).trans_eq hbase.symm

end FMS.Sec8

end
