module

public import FMS.Defs.SimpleReachability
public import FMS.Defs.ReachabilityMeanPayoff

@[expose] public section

namespace FMS.ReachabilityGame

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [Fintype Sig] [DecidableEq Sig]

omit [DecidableEq Sig] in
open Classical in
private theorem rewardTransition (G : ReachabilityGame k S A Sig)
    (obj : Fin k → ReachabilityObjective S) (s : S) (a : Fin k → A)
    (o : (Fin k → reachabilityRewards) × (Fin k → Sig) × S) :
    (G.toMeanPayoff obj).trans s a o =
      if o.1 = (fun j => (obj j).stateReward o.2.2) then G.trans s a o.2 else 0 := rfl

/-- Adding signed target indicators to the outcomes preserves the simple-arena conditions.
The added reward vector is a function of the successor alone. -/
theorem IsSimpleArena.toMeanPayoff {G : ReachabilityGame k S A Sig} (hG : G.IsSimpleArena)
    (obj : Fin k → ReachabilityObjective S) : (G.toMeanPayoff obj).IsSimpleArena := by
  classical
  rcases hG with ⟨hk, hturn, hcycles, ⟨U, i, sig, hcard, hstart⟩, hdet⟩
  have project {s s' : S} (h : (G.toMeanPayoff obj).SimpleSupportEdge s s') :
      G.SimpleSupportEdge s s' := by
    obtain ⟨a, ⟨r, o⟩, hp, he⟩ := h
    refine ⟨a, o, ?_, he⟩
    change (Fin k → reachabilityRewards) at r
    erw [rewardTransition G obj s a (r, o)] at hp
    split_ifs at hp <;> linarith
  refine ⟨hk, ?_, ?_, ⟨U, i, fun s j => (obj j).stateReward s, sig, hcard, ?_⟩, ?_⟩
  · intro s
    obtain ⟨j, hj⟩ := hturn s
    refine ⟨j, fun a a' he => Distr.ext fun o => ?_⟩
    have hh := hj a a' he
    change (Fin k → reachabilityRewards) × (Fin k → Sig) × S at o
    exact (rewardTransition G obj s a o).trans (by rw [hh]; exact
      (rewardTransition G obj s a' o).symm)
  · intro s hc a o hp
    obtain ⟨a', x, hx, he⟩ := project (s := s) (s' := o.2.2) ⟨a, o, hp, rfl⟩
    exact he.symm.trans (hcycles s (Relation.TransGen.mono (fun _ _ => project) s s hc) a' x hx)
  · intro a ⟨r, sig', s⟩
    change (Fin k → reachabilityRewards) at r
    erw [rewardTransition G obj G.s₀ a (r, sig', s)]
    change (if r = (fun j => (obj j).stateReward s) then G.trans G.s₀ a (sig', s) else 0) =
      if s ∈ U ∧ r = (fun j => (obj j).stateReward s) ∧ sig' = sig s then
        1 / (U.card : ℝ) else 0
    rw [hstart]
    by_cases hr : r = (fun j => (obj j).stateReward s)
    all_goals simp [hr]
  · intro s hs a
    obtain ⟨o, ho⟩ := hdet s hs a
    refine ⟨((fun j => (obj j).stateReward o.2), o), ?_⟩
    erw [rewardTransition G obj s a ((fun j => (obj j).stateReward o.2), o)]
    rw [if_pos rfl]
    exact ho


/-- Absorbing a target which already stays put and emits the initial signals leaves its
arena unchanged. -/
theorem absorbTarget_eq_of_dirac (G : ReachabilityGame k S A Sig) (T : Finset S)
    (hT : ∀ s ∈ T, ∀ a, G.trans s a = Distr.dirac (G.sig₀, s)) :
    G.absorbTarget T = G := by
  cases G with
  | mk trans s₀ sig₀ =>
    unfold absorbTarget
    congr 1
    funext s a
    split_ifs with hs <;> try rfl
    have he : trans s a = Distr.dirac (sig₀, s) := hT s hs a
    refine Eq.trans ?_ he.symm
    exact congrArg (fun d => @Distr.dirac _ _ d (sig₀, s)) (Subsingleton.elim _ _)

end FMS.ReachabilityGame

end
