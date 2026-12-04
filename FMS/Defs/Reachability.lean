module

public import FMS.Defs.HistoryStrategy

/-!
# Bounded-horizon reachability

The reward-free game kernel retains the signals and successor state from the partial-information
model in Section 2. Reachability needs no reward alphabet. A target is a
`Finset S` passed as an objective, so the same game can be used with different players'
targets or with the negative of player 1's objective in a two-player zero-sum game.

The horizon is a property `IsAbsorbedWithin n` of the support graph from the initial state.
This keeps the bound out of the game data and lets reductions choose a convenient witness.
Absorption fixes the state under every action vector and permits any subsequent signals.
The recursion counts transitions, so a bound of zero still tests the current state. The
recursion returns 1 as soon as a target is hit, even for a nonabsorbing target. At a valid
bound it is stable under adding rounds.

At each prefix, the players' conditional action masses multiply and are then multiplied by
the transition mass. The recursive sum therefore computes the expected indicator of hitting
the target using only finite sums over actions and outcomes. The only part of the prefix
needed for continuing the recursion is the current game state and each player's personal
history. Only histories of length less than the bound affect choices from the initial state.
Probabilities are real to share `Distr` and the strategy API from the mean-payoff development.
-/

@[expose] public section

namespace FMS

/-- A partial-information reachability arena with a reward-free signal/state kernel. -/
structure ReachabilityGame (k : ℕ) (S A Sig : Type*) [Fintype S] [Fintype A] [Fintype Sig] where
  /-- The distribution of the next signal vector and state given the current state and actions. -/
  trans : S → (Fin k → A) → Distr ((Fin k → Sig) × S)
  s₀ : S
  sig₀ : Fin k → Sig

namespace ReachabilityGame

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]

/-- Every positive-probability transition under any joint action stays at this state. -/
def IsAbsorbing (G : ReachabilityGame k S A Sig) (s : S) : Prop :=
  ∀ a o, 0 < G.trans s a o → o.2 = s

/-- Every positive-support path of length `n` from `s` ends in an absorbing state. -/
def AbsorbedFrom (G : ReachabilityGame k S A Sig) : ℕ → S → Prop
  | 0, s => G.IsAbsorbing s
  | n + 1, s => ∀ a o, 0 < G.trans s a o → G.AbsorbedFrom n o.2

/-- Every play starting at the initial state is absorbed within `n` transitions. -/
def IsAbsorbedWithin (G : ReachabilityGame k S A Sig) (n : ℕ) : Prop :=
  G.AbsorbedFrom n G.s₀

/-- Joint action distribution at the current personal histories. -/
noncomputable def jointAction (σ : HistoryProfile k A Sig)
    (h : Fin k → PersonalPast A Sig) (t : Fin k → Sig) : Distr (Fin k → A) where
  prob a := ∏ j, σ j (h j) (t j) (a j)
  nonneg a := Finset.prod_nonneg fun j _ => (σ j (h j) (t j)).nonneg (a j)
  sum_eq_one := by
    classical
    have hpi : (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset A)) = Finset.univ := by
      ext a
      simp
    rw [← hpi, Finset.sum_prod_piFinset]
    simp only [Distr.sum_eq_one, Finset.prod_const_one]

variable (G : ReachabilityGame k S A Sig) (T : Finset S) (σ : HistoryProfile k A Sig)

/-- Probability of hitting `T` by the given number of remaining transitions, including
the current state. Each player's past is extended by their current signal and own action. -/
noncomputable def reachFrom [DecidableEq S] :
    ℕ → S → (Fin k → PersonalPast A Sig) → (Fin k → Sig) → ℝ
  | 0, s, _, _ => if s ∈ T then 1 else 0
  | n + 1, s, h, t =>
    if s ∈ T then 1 else
      ∑ a, jointAction σ h t a * ∑ o, G.trans s a o *
        reachFrom n o.2 (fun j => h j ++ [(t j, a j)]) o.1

/-- Probability of reaching the target from the initial state through round `n`. For a
bounded-horizon reachability objective use any `n` satisfying `G.IsAbsorbedWithin n`. -/
noncomputable def reachProb [DecidableEq S] (n : ℕ) (profile : HistoryProfile k A Sig) : ℝ :=
  G.reachFrom T profile n G.s₀ (fun _ => []) G.sig₀

variable [DecidableEq S]

theorem reachFrom_mem_Icc (n : ℕ) (s : S) (h : Fin k → PersonalPast A Sig)
    (t : Fin k → Sig) : G.reachFrom T σ n s h t ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing s h t with
  | zero => simp only [reachFrom]; split_ifs <;> simp
  | succ n ih =>
    rw [reachFrom]
    split_ifs with hs
    · simp
    · constructor
      · exact Finset.sum_nonneg fun a _ =>
          mul_nonneg ((jointAction σ h t).nonneg a) (Finset.sum_nonneg fun o _ =>
            mul_nonneg ((G.trans s a).nonneg o) (ih _ _ _).1)
      · calc
          _ ≤ ∑ a, jointAction σ h t a := by
            refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right
              ((jointAction σ h t).nonneg a) ?_
            rw [← (G.trans s a).sum_eq_one]
            exact Finset.sum_le_sum fun o _ =>
              mul_le_of_le_one_right ((G.trans s a).nonneg o) (ih _ _ _).2
          _ = 1 := (jointAction σ h t).sum_eq_one

theorem reachProb_mem_Icc (n : ℕ) : G.reachProb T n σ ∈ Set.Icc (0 : ℝ) 1 :=
  G.reachFrom_mem_Icc T σ n _ _ _

theorem reachFrom_congr (σ' : HistoryProfile k A Sig) (bound : ℕ)
    (agree : ∀ j h t, h.length < bound → σ j h t = σ' j h t)
    (n : ℕ) (s : S) (h : Fin k → PersonalPast A Sig) (t : Fin k → Sig)
    (hlen : ∀ j, (h j).length + n ≤ bound) :
    G.reachFrom T σ n s h t = G.reachFrom T σ' n s h t := by
  induction n generalizing s h t with
  | zero => rfl
  | succ n ih =>
    simp only [reachFrom]
    split_ifs <;> try rfl
    apply Finset.sum_congr rfl
    intro a _
    have haction : jointAction σ h t a = jointAction σ' h t a := by
      change (∏ j, σ j (h j) (t j) (a j)) = ∏ j, σ' j (h j) (t j) (a j)
      apply Finset.prod_congr rfl
      intro j _
      rw [agree j _ _ (by have := hlen j; omega)]
    rw [haction]
    congr 1
    apply Finset.sum_congr rfl
    intro o _
    rw [ih o.2 _ o.1]
    intro j
    have := hlen j
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Only the finite table of decisions with fewer than `n` completed rounds affects play. -/
theorem reachProb_congr (n : ℕ) (σ' : HistoryProfile k A Sig)
    (agree : ∀ j h t, h.length < n → σ j h t = σ' j h t) :
    G.reachProb T n σ = G.reachProb T n σ' :=
  G.reachFrom_congr T σ σ' n agree n _ _ _ (by simp)

theorem reachFrom_eq_of_absorbing (s : S) (hs : G.IsAbsorbing s) (n : ℕ)
    (h : Fin k → PersonalPast A Sig) (t : Fin k → Sig) :
    G.reachFrom T σ n s h t = if s ∈ T then 1 else 0 := by
  induction n generalizing h t with
  | zero => rfl
  | succ n ih =>
    rw [reachFrom]
    by_cases ht : s ∈ T
    · simp [ht]
    · simp only [ht, ite_false]
      apply Finset.sum_eq_zero
      intro a _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro o _
      by_cases hp : 0 < G.trans s a o
      · simp [hs a o hp, ih, ht]
      · rw [le_antisymm (le_of_not_gt hp) ((G.trans s a).nonneg o), zero_mul]

theorem reachFrom_stable (n extra : ℕ) (s : S) (hs : G.AbsorbedFrom n s)
    (h : Fin k → PersonalPast A Sig) (t : Fin k → Sig) :
    G.reachFrom T σ (n + extra) s h t = G.reachFrom T σ n s h t := by
  induction n generalizing s h t with
  | zero => rw [G.reachFrom_eq_of_absorbing T σ s hs]; rfl
  | succ n ih =>
    simp only [Nat.succ_add, reachFrom]
    by_cases ht : s ∈ T
    · simp [ht]
    · simp only [ht, ite_false]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      by_cases hp : 0 < G.trans s a o
      · rw [ih _ (hs a o hp)]
      · simp [le_antisymm (le_of_not_gt hp) ((G.trans s a).nonneg o)]

/-- Adding rounds past an absorption bound preserves the reachability probability. -/
theorem reachProb_stable (n extra : ℕ) (hn : G.IsAbsorbedWithin n) :
    G.reachProb T (n + extra) σ = G.reachProb T n σ :=
  G.reachFrom_stable T σ n extra _ hn _ _

end ReachabilityGame

end FMS

end
