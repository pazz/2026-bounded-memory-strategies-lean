module

public import FMS.Sec6.ChainTransport
public import FMS.Defs.Induced
public import FMS.Defs.ExFORStrategy

/-!
# Payoffs of simulated profiles

If every implementation of a profile `σ` embeds into the corresponding implementation of `σ'`
(same initial mode, same action rows, same update rows on the image), the induced chain of
`σ` is a closed subchain of that of `σ'`, so all payoffs agree (`payoff_eq_of_simulation`).
Padding a bounded implementation to `Fin b` modes (Lemma 6.1, `encodePadded`) is such an
embedding (`decodeStrategy_encodePadded_*`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR.ExFOR

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- An embedding of implementations that preserves the initial mode, the action rows and the
update rows on the image. -/
structure Simulation (τ τ' : FMStrategy A Sig) where
  f : τ.Mem → τ'.Mem
  inj : Function.Injective f
  init : f τ.m₀ = τ'.m₀
  act : ∀ m s a, τ'.act (f m) s a = τ.act m s a
  up : ∀ m s a m', τ'.up (f m) s a (f m') = τ.up m s a m'

/-- The identity simulation. -/
def Simulation.refl (τ : FMStrategy A Sig) : Simulation τ τ :=
  ⟨id, Function.injective_id, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem payoff_eq_of_simulation (G : Game k S A Sig) {σ σ' : FMProfile k A Sig}
    (e : ∀ j, Simulation (σ j) (σ' j)) (i : Fin k) : G.payoff σ' i = G.payoff σ i := by
  let F : G.InducedState σ → G.InducedState σ' := fun X => (X.1, fun j => (e j).f (X.2.1 j), X.2.2)
  have hF : Function.Injective F := by
    intro X Y h
    have h1 : X.1 = Y.1 := congrArg (fun Z : G.InducedState σ' => Z.1) h
    have h2 (j : Fin k) : (e j).f (X.2.1 j) = (e j).f (Y.2.1 j) :=
      congrFun (congrArg (fun Z : G.InducedState σ' => Z.2.1) h) j
    have h3 : X.2.2 = Y.2.2 := congrArg (fun Z : G.InducedState σ' => Z.2.2) h
    exact Prod.ext h1 (Prod.ext (funext fun j => (e j).inj (h2 j)) h3)
  have hJ (X Y : G.InducedState σ) (a : Fin k → A) :
      Game.jointProb σ' (F X).2.1 (F X).2.2 a (F Y).2.1 = Game.jointProb σ X.2.1 X.2.2 a Y.2.1 := by
    unfold Game.jointProb
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [F, (e j).act, (e j).up]
  have hP (X Y : G.InducedState σ) : G.inducedProb σ' (F X) (F Y) = G.inducedProb σ X Y := by
    unfold Game.inducedProb
    simp only [hJ]; rfl
  have hM (X Y : G.InducedState σ) :
      G.inducedRewardMass σ' i (F X) (F Y) = G.inducedRewardMass σ i X Y := by
    unfold Game.inducedRewardMass
    simp only [hJ]; rfl
  have hinit : F (G.initState σ) = G.initState σ' := by
    exact Prod.ext rfl (Prod.ext (funext fun j => (e j).init) rfl)
  unfold Game.payoff
  rw [← hinit]
  refine expectedMPR_map (G.inducedChain σ i) (G.inducedChain σ' i) F hF hP (fun X Y => ?_)
    (fun X Y => ?_) _
  · change G.inducedRewardMass σ' i (F X) (F Y) / G.inducedProb σ' (F X) (F Y) =
      G.inducedRewardMass σ i X Y / G.inducedProb σ X Y
    rw [hM, hP]
  · change (if 0 < G.inducedProb σ' (F X) (F Y) then (1 : ℝ) else 0) =
      if 0 < G.inducedProb σ X Y then 1 else 0
    rw [hP]

/-! ### Padding -/

section Padding

variable {s b a : ℕ}

theorem encodeStrategy_action (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) (sg : Fin s) (m : Fin b) (x : Fin a) :
    encodeStrategy act up (actionIndex sg m x) = act m sg x := by
  simp [encodeStrategy, actionIndex]

theorem encodeStrategy_update (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) (sg : Fin s) (m : Fin b) (x : Fin a)
    (m' : Fin b) : encodeStrategy act up (updateIndex sg m x m') = up m sg x m' := by
  simp [encodeStrategy, updateIndex]

theorem decodeStrategy_congr {x x' : Fin (stratWidth s b a) → ℝ} (hxx : x = x')
    (h : (strat s b a).realize x) (h' : (strat s b a).realize x') :
    decodeStrategy x h = decodeStrategy x' h' := by subst hxx; rfl

theorem padSource (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b) (u : τ.Mem) :
    (if h : ∃ v, label.embed v = label.embed u then h.choose else τ.m₀) = u := by
  rw [dif_pos ⟨u, rfl⟩]
  exact label.embed.injective (Exists.choose_spec (⟨u, rfl⟩ : ∃ v, label.embed v = label.embed u))

/-- Decoding a padded encoding simulates the original implementation. -/
noncomputable def simulationPadded (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (h : (strat s b a).realize (encodePadded τ label)) :
    Simulation τ (decodeStrategy (encodePadded τ label) h) where
  f := label.embed
  inj := label.embed.injective
  init := Fin.ext label.initial
  act m sg x := by
    change encodePadded τ label (actionIndex sg (label.embed m) x) = _
    refine (encodeStrategy_action (b := b) (padStrategy τ label).act (padStrategy τ label).up sg
      (label.embed m) x).trans ?_
    simp only [padStrategy]
    rw [padSource]
  up m sg x m' := by
    change encodePadded τ label (updateIndex sg (label.embed m) x (label.embed m')) = _
    refine (encodeStrategy_update (b := b) (padStrategy τ label).act (padStrategy τ label).up sg
      (label.embed m) x (label.embed m')).trans ?_
    simp only [padStrategy, padUpdate]
    rw [padSource]
    change ∑ u, (if label.embed u = label.embed m' then τ.up m sg x u else 0) = _
    simp only [label.embed.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Padding

end FMS.Sec6

end
