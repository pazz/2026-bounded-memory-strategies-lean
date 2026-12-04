module

public import FMS.Defs.Solution
public import FMS.Defs.Elimination

/-!
# Sanity examples for the tier-A definitions

Small terms showing that the definitions are inhabited as intended. No paper results are
proved here.

* `runningExample`: the chain `M` of Example 5.1 (Figure 2a). Its value `𝔼^M_1[MPR] = 5/3` is the test of the executable elimination.
* `coordGame`: a two-player, two-state game with a single signal, and one-mode (memoryless,
  pure) strategies forming a profile in `𝓑(1,1)`.
-/

@[expose] public section

namespace FMS.Examples

/-- The running example (Example 5.1). States `0,1,2` stand for the paper's
`1,2,3`. Edges, labelled `(P, r)`, all with duration `1`: `1 → 2` with `(1,0)`, a self-loop
at `2` with `(1/2,4)`, `2 → 3` with `(1/2,0)`, and `3 → 2` with `(1,1)`. -/
noncomputable def runningExample : MarkovChain (Fin 3) where
  P := !![0, 1, 0; 0, 1/2, 1/2; 0, 1, 0]
  r := fun i j => !![0, 0, 0; 0, 4, 0; 0, 1, 0] i j
  d := fun _ _ => 1
  P_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  P_row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  d_pos := fun _ _ _ => one_pos

/-- In the running example, `{1, 2}` (the paper's `{2,3}`) is a BSCC. -/
example : runningExample.IsBSCC {1, 2} := by
  refine ⟨⟨1, by simp⟩, ?_, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with rfl | rfl <;> fin_cases j <;>
      simp_all [MarkovChain.Edge, runningExample]
  · intro i hi j hj
    have e12 : runningExample.Edge 1 2 := by
      simp [MarkovChain.Edge, runningExample]
    have e21 : runningExample.Edge 2 1 := by
      simp [MarkovChain.Edge, runningExample]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single e12
    · exact Relation.ReflTransGen.single e21
    · exact Relation.ReflTransGen.refl

/-- The edge from paper state `2` to `3` after removing the loop at `2`
(Figure 2b). -/
example :
    let M' := runningExample.eliminateLoop 1
      (by norm_num [runningExample]) (by norm_num [runningExample])
    (M'.P 1 2, M'.r 1 2, M'.d 1 2) = (1, 4, 2) := by
  norm_num [MarkovChain.eliminateLoop, MarkovChain.loopElimRow, MarkovChain.loopElimLabel,
    MarkovChain.exitProb_eq, Distr.prob, runningExample]

/-- The new self-loop at paper state `2` after directly eliminating `3`
(Figure 2d). -/
example :
    let s : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    let M' := runningExample.eliminateState 2 (by norm_num [runningExample])
    (M'.P s s, M'.r s s, M'.d s s) = (1, 5 / 2, 3 / 2) := by
  norm_num [MarkovChain.eliminateState, MarkovChain.stateElimRow, MarkovChain.stateElimLabel,
    MarkovChain.stateElimProb, Distr.prob, runningExample]

/-- Removing the loop at paper state `2` and then eliminating state `3`
gives the other absorbing label from the figure (Figure 2c). -/
example :
    let s : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    let M' := runningExample.eliminateLoop 1
      (by norm_num [runningExample]) (by norm_num [runningExample])
    let M'' := M'.eliminateState 2 (by norm_num [M', MarkovChain.eliminateLoop, MarkovChain.row,
      runningExample])
    (M''.P s s, M''.r s s, M''.d s s) = (1, 5, 3) := by
  norm_num [MarkovChain.eliminateState, MarkovChain.stateElimRow, MarkovChain.stateElimLabel,
    MarkovChain.stateElimProb, MarkovChain.eliminateLoop, MarkovChain.loopElimRow,
    MarkovChain.loopElimLabel, MarkovChain.exitProb_eq, MarkovChain.row, Distr.prob, runningExample]

/-- A two-player game on states `Fin 2` with actions `Fin 2` and a single signal: the next
state is `0` if the players' actions agree and `1` otherwise, and both players get reward `1`
for a step taken in state `1` and `0` otherwise. -/
noncomputable def coordGame : Game 2 (Fin 2) (Fin 2) Unit where
  rewards := {0, 1}
  trans s a := Distr.dirac
    (fun _ => if s = 1 then ⟨1, by simp⟩ else ⟨0, by simp⟩, fun _ => (), if a 0 = a 1 then 0 else 1)
  s₀ := 0
  sig₀ := fun _ => ()

/-- The one-mode strategy that always plays `x`. -/
noncomputable def constStrategy (x : Fin 2) : FMStrategy (Fin 2) Unit where
  Mem := Unit
  m₀ := ()
  act _ _ := Distr.dirac x
  up _ _ _ := Distr.dirac ()

example (x : Fin 2) : (constStrategy x).IsMemoryless := rfl

example (x : Fin 2) : (constStrategy x).IsDiscrete :=
  ⟨fun _ _ => ⟨x, by simp [constStrategy, Distr.dirac]⟩,
    fun _ _ _ => ⟨(), by simp [constStrategy, Distr.dirac]⟩⟩

/-- The profile in which player 1 plays `0` and player 2 plays `1`, in `𝓑(1,1)`. -/
example : (![constStrategy 0, constStrategy 1] : FMProfile 2 (Fin 2) Unit) ∈
    boundedProfiles (fun _ => 1) := by
  intro i; fin_cases i <;> simp [boundedStrategies, constStrategy]

/-- With a singleton admissible set there are no deviations, so its profile is an `ε`-NE for
every `ε ≥ 0`: the definition is satisfiable. -/
example (ε : ℝ) (hε : 0 ≤ ε) (σ : FMProfile 2 (Fin 2) Unit) :
    coordGame.IsEpsNashWrt {σ} ε σ := by
  refine ⟨rfl, fun σ' hσ' j _ => ?_⟩
  rw [Set.mem_singleton_iff.1 hσ']
  linarith

/-! ### Solution concepts with real deviations

Payoff values of `coordGame` (e.g. that the profile playing `0, 1` has payoff `1` for both
players) need the measure theory of the mean-payoff semantics, so they cannot be checked here. In the variant
`zeroGame` all rewards are `0`; then every payoff is `0` by a direct computation, and the
solution concepts can be instantiated with the admissible set `𝓑(1,1)`, which contains genuine
deviations (each player has the two one-mode strategies `constStrategy 0` and
`constStrategy 1`). -/

/-- `coordGame` with all rewards `0`. -/
noncomputable def zeroGame : Game 2 (Fin 2) (Fin 2) Unit where
  rewards := {0}
  trans _ a := Distr.dirac (fun _ => ⟨0, by simp⟩, fun _ => (), if a 0 = a 1 then 0 else 1)
  s₀ := 0
  sig₀ := fun _ => ()

/-- In `zeroGame` every profile has payoff `0` for every player. -/
theorem zeroGame_payoff (σ : FMProfile 2 (Fin 2) Unit) (j : Fin 2) :
    zeroGame.payoff σ j = 0 := by
  have hr : ∀ X Y, (zeroGame.inducedChain σ j).r X Y = 0 := by
    intro X Y
    change zeroGame.inducedRewardMass σ j X Y / zeroGame.inducedProb σ X Y = 0
    rw [Game.inducedRewardMass, Finset.sum_eq_zero, zero_div]
    intro a _
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : ((c j : ℚ)) = 0 := Finset.mem_singleton.1 (c j).2
    simp [hc]
  have hM : (zeroGame.inducedChain σ j).MPR = fun _ => 0 := by
    funext ω
    simp [MarkovChain.MPR, MarkovChain.cumReward, hr]
  simp [Game.payoff, MarkovChain.expectedMPR, hM]

/-- A `0`-Nash equilibrium with respect to `𝓑(1,1)`; the deviations range over a non-singleton
set (e.g. player 1 may switch from `constStrategy 0` to `constStrategy 1`). -/
example : zeroGame.IsEpsNashWrt (boundedProfiles (fun _ => 1)) 0
    ![constStrategy 0, constStrategy 1] := by
  refine ⟨?_, fun σ' _ j _ => by simp [zeroGame_payoff]⟩
  intro i; fin_cases i <;> simp [boundedStrategies, constStrategy]

/-- A deviation that is admissible: player 1 switches to `constStrategy 1`. -/
example : Function.update (![constStrategy 0, constStrategy 1] : FMProfile 2 (Fin 2) Unit) 0
    (constStrategy 1) ∈ boundedProfiles (fun _ => 1) := by
  intro i; fin_cases i <;> simp [boundedStrategies, constStrategy]

/-- `constStrategy 0` `0`-achieves `0` with respect to `𝓑(1,1)` in `zeroGame`. -/
example : zeroGame.EpsAchievesWrt (boundedProfiles (fun _ => 1)) 0 0 (constStrategy 0) := by
  refine ⟨⟨constStrategy 0, ?_⟩, fun π _ => by simp [zeroGame_payoff]⟩
  intro i; fin_cases i <;> simp [boundedStrategies, constStrategy]

end FMS.Examples

end
