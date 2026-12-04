module

public import FMS.Defs.ReachabilitySolution

/-!
# Reachability sanity examples

A one-player game reaches its target with probability 1/2 under every strategy. Its first
transition is a fair draw between two absorbing states. A separate pair of strategies over
the same alphabet exhibits a deterministic and a genuinely randomised member of the one-mode
class.
A one-round matching pennies game has lower and upper values of 1/2 in the randomised
memoryless classes, witnessed by the fair action strategy on either side.
-/

@[expose] public section

namespace FMS.Examples

/-- The initial fair draw, with an uninformative signal. -/
noncomputable def fairOutcome : Distr ((Fin 1 → Unit) × Fin 3) where
  prob o := if o.2 = 0 then 0 else 1 / 2
  nonneg o := by split_ifs <;> norm_num
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three]
    norm_num

/-- From state 0, move to states 1 and 2 with equal probability. Both states are absorbing. -/
noncomputable def fairReachGame : ReachabilityGame 1 (Fin 3) (Fin 2) Unit where
  trans s _ := if s = 0 then fairOutcome else Distr.dirac (fun _ => (), s)
  s₀ := 0
  sig₀ _ := ()

theorem fairReachGame_absorbed : fairReachGame.IsAbsorbedWithin 1 := by
  intro a o ho a' o' ho'
  have h : o.2 ≠ 0 := by
    intro he
    simp [fairReachGame, fairOutcome, he] at ho
  change 0 < (if o.2 = 0 then fairOutcome else Distr.dirac (fun _ => (), o.2)) o' at ho'
  simp only [h, ite_false] at ho'
  by_cases he : o' = ((fun _ => ()), o.2)
  · exact congrArg Prod.snd he
  · simp [Distr.dirac, he] at ho'

theorem fairReachGame_reachProb (σ : HistoryProfile 1 (Fin 2) Unit) :
    fairReachGame.reachProb {1} 1 σ = 1 / 2 := by
  have hsum : ∑ o : (Fin 1 → Unit) × Fin 3,
      fairOutcome o * (if o.2 ∈ ({1} : Finset (Fin 3)) then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Fintype.sum_prod_type]
    norm_num [fairOutcome, Distr.prob, Fin.sum_univ_three]
  simp only [ReachabilityGame.reachProb, ReachabilityGame.reachFrom]
  have hzero : fairReachGame.s₀ ∉ ({1} : Finset (Fin 3)) := by decide
  simp only [hzero, ite_false]
  change ∑ a, ReachabilityGame.jointAction σ (fun _ => []) fairReachGame.sig₀ a *
    (∑ o, fairOutcome o * (if o.2 ∈ ({1} : Finset (Fin 3)) then (1 : ℝ) else 0)) = 1 / 2
  simp_rw [hsum]
  rw [← Finset.sum_mul, Distr.sum_eq_one, one_mul]

/-- Always choose action 0. -/
noncomputable def alwaysZero : HistoryStrategy (Fin 2) Unit :=
  HistoryStrategy.ofAction (fun _ => 0)

theorem alwaysZero_md : alwaysZero ∈ HistoryStrategy.md :=
  HistoryStrategy.ofAction_mem_md _

/-- Ignore the history and toss a fair coin over the two actions. -/
noncomputable def fairAction : HistoryStrategy (Fin 2) Unit :=
  HistoryStrategy.ofSignal fun _ =>
    { prob := fun _ => 1 / 2
      nonneg := by intro a; norm_num
      sum_eq_one := by norm_num [Fin.sum_univ_two] }

theorem fairAction_bounded_one : fairAction ∈ HistoryStrategy.bounded 1 := by
  rw [HistoryStrategy.bounded_one_eq_memoryless]
  exact ⟨_, rfl⟩

theorem fairAction_not_discrete : fairAction ∉ HistoryStrategy.discrete := by
  intro hd
  obtain ⟨a, ha⟩ := hd [] ()
  change (1 : ℝ) / 2 = 1 at ha
  norm_num at ha

/-- From state 0, reach target 1 if the actions match and state 2 otherwise.
States 1 and 2 are absorbing. -/
noncomputable def matchingPennies : ReachabilityGame 2 (Fin 3) (Fin 2) Unit where
  trans s a := Distr.dirac (fun _ => (), if s = 0 then (if a 0 = a 1 then 1 else 2) else s)
  s₀ := 0
  sig₀ _ := ()

theorem matchingPennies_absorbed : matchingPennies.IsAbsorbedWithin 1 := by
  intro a o ho
  have ho' : o = ((fun _ => ()), if a 0 = a 1 then 1 else 2) := by
    by_contra h
    simp [matchingPennies, Distr.dirac, h] at ho
  have hs : o.2 ≠ 0 := by
    rw [ho']
    split_ifs <;> decide
  intro b p hp
  have hp' : p = ((fun _ => ()), o.2) := by
    by_contra h
    simp [matchingPennies, Distr.dirac, hs, h] at hp
  exact congrArg Prod.snd hp'

theorem matchingPennies_reachProb (σ π : HistoryStrategy (Fin 2) Unit) :
    matchingPennies.reachProb {1} 1 ![σ, π] =
      σ [] () 0 * π [] () 0 + σ [] () 1 * π [] () 1 := by
  classical
  have step (a : Fin 2 → Fin 2) :
      ∑ o : (Fin 2 → Unit) × Fin 3, matchingPennies.trans 0 a o *
        (if o.2 ∈ ({1} : Finset (Fin 3)) then (1 : ℝ) else 0) =
        if a 0 = a 1 then 1 else 0 := by
    let o₀ : (Fin 2 → Unit) × Fin 3 := (fun _ => (), if a 0 = a 1 then 1 else 2)
    have ht : matchingPennies.trans 0 a = Distr.dirac o₀ := by simp [matchingPennies, o₀]
    rw [ht, Finset.sum_eq_single o₀]
    · by_cases ha : a 0 = a 1 <;> norm_num [Distr.dirac, o₀, ha]
    · intro o _ ho
      simp [Distr.dirac, ho]
    · simp
  simp only [ReachabilityGame.reachProb, ReachabilityGame.reachFrom]
  have hzero : matchingPennies.s₀ ∉ ({1} : Finset (Fin 3)) := by decide
  simp only [hzero, ite_false]
  change (∑ a, ReachabilityGame.jointAction ![σ, π] (fun _ => []) (fun _ => ()) a *
    ∑ o, matchingPennies.trans 0 a o * (if o.2 ∈ ({1} : Finset (Fin 3)) then 1 else 0)) = _
  simp_rw [step]
  simp only [ReachabilityGame.jointAction, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    (fun a => σ [] () (a 0) * π [] () (a 1) * if a 0 = a 1 then 1 else 0)
    (fun p => σ [] () p.1 * π [] () p.2 * if p.1 = p.2 then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]

/-- A fair action on either side forces target probability 1/2 against every opponent. -/
theorem matchingPennies_fair (τ : HistoryStrategy (Fin 2) Unit) :
    matchingPennies.reachProb {1} 1 ![fairAction, τ] = 1 / 2 ∧
      matchingPennies.reachProb {1} 1 ![τ, fairAction] = 1 / 2 := by
  have h := (τ [] ()).sum_eq_one
  rw [Fin.sum_univ_two] at h
  simp only [matchingPennies_reachProb]
  change (1 / 2 : ℝ) * τ [] () 0 + (1 / 2) * τ [] () 1 = 1 / 2 ∧
    τ [] () 0 * (1 / 2) + τ [] () 1 * (1 / 2) = 1 / 2
  rw [← mul_add, ← add_mul, h, mul_one, one_mul]
  exact ⟨rfl, rfl⟩

theorem matchingPennies_memoryless_values :
    matchingPennies.lowerValue {1} 1 HistoryStrategy.memoryless HistoryStrategy.memoryless =
      1 / 2 ∧
    matchingPennies.upperValue {1} 1 HistoryStrategy.memoryless HistoryStrategy.memoryless =
      1 / 2 := by
  let C : Set (HistoryStrategy (Fin 2) Unit) := HistoryStrategy.memoryless
  have hf : fairAction ∈ C := by
    rw [show C = HistoryStrategy.bounded 1 from HistoryStrategy.bounded_one_eq_memoryless.symm]
    exact fairAction_bounded_one
  let payoff := fun σ π => matchingPennies.reachProb {1} 1 ![σ, π]
  have hleft : sInf (payoff fairAction '' C) = 1 / 2 := by
    apply IsLeast.csInf_eq
    exact ⟨⟨fairAction, hf, (matchingPennies_fair _).1⟩,
      fun _ ⟨π, _, h⟩ => h ▸ (matchingPennies_fair π).1.ge⟩
  have hright : sSup ((fun σ => payoff σ fairAction) '' C) = 1 / 2 := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨fairAction, hf, (matchingPennies_fair _).2⟩,
      fun _ ⟨σ, _, h⟩ => h ▸ (matchingPennies_fair σ).2.le⟩
  change sSup ((fun σ => sInf (payoff σ '' C)) '' C) = 1 / 2 ∧
    sInf ((fun π => sSup ((fun σ => payoff σ π) '' C)) '' C) = 1 / 2
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨fairAction, hf, hleft⟩, ?_⟩
    rintro _ ⟨σ, _, rfl⟩
    exact csInf_le (matchingPennies.reachProb_image_bddBelow {1} 1 (fun π => ![σ, π]) C)
      ⟨fairAction, hf, (matchingPennies_fair σ).2⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨fairAction, hf, hright⟩, ?_⟩
    rintro _ ⟨π, _, rfl⟩
    exact le_csSup (matchingPennies.reachProb_image_bddAbove {1} 1 (fun σ => ![σ, π]) C)
      ⟨fairAction, hf, (matchingPennies_fair π).1⟩

end FMS.Examples

end
