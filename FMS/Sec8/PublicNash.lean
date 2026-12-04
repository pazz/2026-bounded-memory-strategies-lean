module

public import FMS.Sec8.PublicBridge
public import FMS.Sec8.Public

/-!
# §8 public memory: equilibria of the expansion family

For the expansions `G.publicInput b m` (represented by `g m`), a one-mode profile `σ` with
initial modes `m` is an `ε`-equilibrium *of the family* (`PubNash`: every player `i`, every
own initial mode `m'` and every one-mode deviation `τ` evaluated in `g (update m i m')`) iff
its decoded public rows form an ordinary `ε`-NE in `PBSB(b)` (`pubNash_iff`, from the
payoff bridge `payoff_public`, the factoring of joint rows `exists_publicRows`, the lifting of
public rows `liftStrat`, and Lemma 8.1).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.PublicNash

open FMS.ObservedGame FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec8.PublicBridge

/-! ### Factoring joint rows -/

section Factor

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Marginal of a joint distribution. -/
noncomputable def marg (D : Distr (X × Y)) : Distr X := D.image Prod.fst

theorem marg_apply (D : Distr (X × Y)) (a : X) : marg D a = ∑ y : Y, D (a, y) := by
  classical
  rw [marg, Distr.image_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp

theorem le_marg (D : Distr (X × Y)) (a : X) (y : Y) : D (a, y) ≤ marg D a := by
  rw [marg_apply]
  exact Finset.single_le_sum (f := fun y => D (a, y)) (fun _ _ => D.nonneg _) (Finset.mem_univ y)

/-- Conditional of a joint distribution (an arbitrary row `d` off the support). -/
noncomputable def cond (D : Distr (X × Y)) (d : Y) (a : X) : Distr Y :=
  if h : 0 < marg D a then
    ⟨fun y => D (a, y) / marg D a, fun y => div_nonneg (D.nonneg _) h.le, by
      rw [← Finset.sum_div, ← marg_apply, div_self h.ne']⟩
  else Distr.dirac d

theorem mix_cond (D : Distr (X × Y)) (d : Y) :
    (marg D).mix (fun a => (cond D d a).image (a, ·)) = D := by
  classical
  ext ⟨a, y⟩
  rw [Distr.mix_apply, Finset.sum_eq_single a]
  · rw [image_apply_of_injective _ (f := fun y' : Y => (a, y')) (fun _ _ h => (Prod.mk.inj h).2)]
    by_cases h : 0 < marg D a
    · simp only [cond, dif_pos h]
      field_simp
    · have h0 : marg D a = 0 := le_antisymm (not_lt.mp h) (Distr.nonneg _ _)
      have : D (a, y) = 0 := le_antisymm (h0 ▸ le_marg D a y) (D.nonneg _)
      rw [h0, this, zero_mul]
  · intro a' _ ha'
    refine mul_eq_zero_of_right _ ?_
    rw [Distr.image_apply]
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [if_neg]
    intro h
    exact ha' (Prod.mk.inj h).1
  · simp

end Factor

/-- Every joint stationary row on public observations factors as public rows. -/
theorem exists_publicRows {k : ℕ} {X : Type*} {A : Fin k → Type*} [Fintype X]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {b : Fin k → ℕ}
    (P : Stationary (X × Modes b) (fun i => A i × Fin (b i))) :
    ∃ q : PublicRows X A b, q.paired = P := by
  refine ⟨⟨fun i x mm => marg (P i (x, mm)),
    fun i x mm => cond (P i (x, mm)) ⟨0, Nat.zero_lt_of_lt (mm i).isLt⟩⟩, ?_⟩
  funext i y
  obtain ⟨x, mm⟩ := y
  exact mix_cond _ _

/-! ### Lifting public rows to the expansion -/

section Lift

variable {k states actions signals : ℕ} {b : Fin k → ℕ}

theorem le_publicModeBound (i : Fin k) : b i ≤ publicModeBound b :=
  Finset.le_sup (f := b) (Finset.mem_univ i)

/-- Embedding of a joint public action into the expanded actions. -/
def embAct (i : Fin k) (p : Fin actions × Fin (b i)) : Fin (publicActions actions b) :=
  publicAction b (p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (le_publicModeBound i)⟩)

theorem decAct_embAct (mm : Modes b) (i : Fin k) (p : Fin actions × Fin (b i)) :
    decAct mm i (embAct (actions := actions) i p) = p := by
  simp [decAct, embAct, publicClamp]

/-- The one-mode strategy of the expansion that plays a public row. -/
noncomputable def liftStrat (i : Fin k)
    (R : (Fin states × (Fin k → Fin signals)) × Modes b → Distr (Fin actions × Fin (b i))) :
    FMStrategy (Fin (publicActions actions b)) (Fin (publicStates k states signals b)) where
  Mem := Unit
  m₀ := ()
  act _ c := (R (decode c)).image (embAct i)
  up _ _ _ := Distr.dirac ()

theorem liftStrat_mem (i : Fin k)
    (R : (Fin states × (Fin k → Fin signals)) × Modes b → Distr (Fin actions × Fin (b i))) :
    liftStrat i R ∈ boundedStrategies 1 := by
  change Fintype.card Unit ≤ 1
  simp

theorem image_id_eq {Z : Type*} [Fintype Z] (p : Distr Z) : p.image (fun z : Z => z) = p := by
  classical
  ext z
  rw [Distr.image_apply, Finset.sum_ite_eq']
  simp

theorem publicStationary_update_self
    (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b)))
    (i : Fin k)
    (R : (Fin states × (Fin k → Fin signals)) × Modes b → Distr (Fin actions × Fin (b i))) :
    publicStationary b (Function.update σ i (liftStrat i R)) i = R := by
  funext y
  simp only [publicStationary]
  have e : Function.update σ i (liftStrat i R) i = liftStrat i R := Function.update_self _ _ _
  rw [e]
  show ((R (decode (publicIndex b (y.1.1, y.1.2, y.2)))).image (embAct (actions := actions) i)).image
      (fun c => (((publicAction b).symm c).1, publicClamp y.2 i ((publicAction b).symm c).2)) = R y
  rw [decode_publicIndex, Distr.image_image]
  have : (fun c => (((publicAction b).symm c).1, publicClamp y.2 i ((publicAction b).symm c).2)) ∘
      embAct (actions := actions) i = fun p => p := funext fun p => decAct_embAct y.2 i p
  rw [this, image_id_eq]

theorem stationaryProfile_publicStationary_update {L : Type*}
    (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b)))
    (i : Fin k) (τ : FMStrategy (Fin (publicActions actions b)) (Fin (publicStates k states signals b))) :
    (stationaryProfile (L := L) (publicStationary (states := states) (signals := signals) b
      (Function.update σ i τ))) =
      Function.update (stationaryProfile (L := L) (publicStationary b σ)) i
        (fun _ => publicStationary b (Function.update σ i τ) i) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne hj]
    funext h y
    have e : Function.update σ i τ j = σ j := Function.update_of_ne hj _ _
    simp only [stationaryProfile, publicStationary]
    rw [e]

end Lift

/-! ### Equilibria of the expansion family -/

section Family

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {g : Modes b → Game k (Fin (publicStates k states signals b)) (Fin (publicActions actions b))
    (Fin (publicStates k states signals b))}

/-- An `ε`-equilibrium of the expansion family with initial modes `m`: no player gains more
than `ε` with a one-mode deviation and its own initial mode. -/
def PubNash (g : Modes b → Game k (Fin (publicStates k states signals b))
      (Fin (publicActions actions b)) (Fin (publicStates k states signals b)))
    (m : Modes b)
    (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b)))
    (ε : ℝ) : Prop :=
  ∀ (i : Fin k) (m' : Fin (b i))
    (τ : FMStrategy (Fin (publicActions actions b)) (Fin (publicStates k states signals b))),
    τ ∈ boundedStrategies 1 →
      (g (Function.update m i m')).payoff (Function.update σ i τ) i ≤ (g m).payoff σ i + ε

theorem exists_games (hv : G.Valid) :
    ∃ g : Modes b → Game k (Fin (publicStates k states signals b)) (Fin (publicActions actions b))
      (Fin (publicStates k states signals b)), ∀ m, (G.publicInput b m).Represents (g m) :=
  ⟨fun m => (exists_represents _ (valid_publicInput G b m hv)).choose,
    fun m => (exists_represents _ (valid_publicInput G b m hv)).choose_spec⟩

theorem update_mem_one
    {σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hσ : σ ∈ boundedProfiles (fun _ => 1)) (i : Fin k)
    {τ : FMStrategy (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hτ : τ ∈ boundedStrategies 1) : Function.update σ i τ ∈ boundedProfiles (fun _ => 1) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hτ
  · rw [Function.update_of_ne hj]; exact hσ j

/-- The deviation payoff in the public model is the payoff of the deviated expansion. -/
theorem expected_update_eq (hRep : G.Represents game)
    (hg : ∀ m, (G.publicInput b m).Represents (g m)) (m : Modes b)
    {σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hσ : σ ∈ boundedProfiles (fun _ => 1)) (i : Fin k) (m' : Fin (b i))
    {τ : FMStrategy (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hτ : τ ∈ boundedStrategies 1) :
    (game.asObserved.withPublicModes b m).expected
      (Function.update (stationaryProfile (publicStationary b σ)) i
        (fun _ => publicStationary b (Function.update σ i τ) i))
      (game.asObserved.start, Function.update m i m')
      (meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ)) =
      (g (Function.update m i m')).payoff (Function.update σ i τ) i := by
  rw [← stationaryProfile_publicStationary_update]
  exact (payoff_public hRep (hg _) _ (update_mem_one hσ i hτ) m i).symm

theorem expected_eq (hRep : G.Represents game)
    (hg : ∀ m, (G.publicInput b m).Represents (g m)) (m : Modes b)
    {σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hσ : σ ∈ boundedProfiles (fun _ => 1)) (i : Fin k) :
    (game.asObserved.withPublicModes b m).expected (stationaryProfile (publicStationary b σ))
      (game.asObserved.withPublicModes b m).start
      (meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ)) =
      (g m).payoff σ i :=
  (payoff_public hRep (hg m) σ hσ m i).symm

/-- Decoded rows are public rows. -/
theorem exists_paired_decode
    (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))) :
    ∃ q : PublicRows (Fin states × (Fin k → Fin signals)) (fun _ : Fin k => Fin actions) b,
      q.paired = publicStationary b σ :=
  exists_publicRows _

/-- **Equilibria of the family are ordinary public equilibria** (and conversely). -/
theorem pubNash_iff (hP : Hypotheses.FiniteAverageMDP) (hRep : G.Represents game)
    (hg : ∀ m, (G.publicInput b m).Represents (g m)) (m : Modes b)
    {σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))}
    (hσ : σ ∈ boundedProfiles (fun _ => 1)) (ε : ℝ) :
    PubNash g m σ ε ↔
      game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
        (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ)) ε
        (publicStationary b σ) := by
  constructor
  · intro hN
    obtain ⟨q, hq⟩ := exists_paired_decode (states := states) (signals := signals) σ
    rw [← hq]
    refine (FMS.Sec8.lemma_8_1 hP game.asObserved
      (fun i (r : Fin k → game.rewards) => ((r i : ℚ) : ℝ)) b m q ε).mpr ?_
    rw [hq]
    rintro i m' - q' ⟨p, rfl⟩
    have h := hN i m' (liftStrat i (p.paired i)) (liftStrat_mem i _)
    rw [← expected_update_eq hRep hg m hσ i m' (liftStrat_mem i _),
      ← expected_eq hRep hg m hσ i, publicStationary_update_self] at h
    exact h
  · intro hN i m' τ hτ
    have h := hN i m' (Set.mem_univ _) (fun _ => publicStationary b (Function.update σ i τ) i)
      (Set.mem_univ _)
    rw [expected_update_eq hRep hg m hσ i m' hτ, expected_eq hRep hg m hσ i] at h
    exact h

end Family

end FMS.Sec8.PublicNash

end
