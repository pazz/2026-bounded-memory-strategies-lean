module

public import FMS.Sec8.Memoryless

/-!
# Corollary 8.7(1): the Shapley block of the memoryless-optimality sentence

The value conjunct of `GameInput.memorylessOptimalSentence` states Shapley's equations at weight
`λ` over the encoded states (`GameInput.shapleyConstraints`). This file reads them semantically.

* `stateGame game`: the state game of `game` (states `Fin states`, the signals forgotten), an
  `ObservedGame` with the reward vector as label.
* `realize_shapleyConstraints`: with the constants of `𝒞`, the block says that `p x`, `q x` are
  distributions and that the pure-action inequalities of Shapley's matrix
  `stateGame.discountedMatrix` hold (`ShapleyAt`).
* `exists_shapleyAt_iff`: `∃ p q, ShapleyAt λ v p q` iff `v` is a discounted fixed point of the
  state game (`IsDiscountFixedPoint`, mixed rows against mixed rows).
* `fixedPoint_value`: every such fixed point takes the value `valD game λ` (the lower
  `λ`-discounted value of the public game) at the initial state. The fixed point lifts to the
  public game `game.asObserved` (whose transitions do not read the signal component), where it is
  unique (`Hypotheses.ShapleyDiscounted`) and is the value of an optimal stationary saddle.
* `exists_fixedPoint`: a fixed point exists (`Hypotheses.ShapleyDiscounted` for the state game).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.MemorylessExact

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec8.ZeroSum

variable {states actions signals rewards entries : ℕ}

section StateGame

variable (game : Game 2 (Fin states) (Fin actions) (Fin signals))

/-- The state game: the transitions of `game` with the signal component forgotten. -/
noncomputable def stateGame :
    ObservedGame 2 (Fin states) (fun _ => Fin actions) (Fin 2 → game.rewards) where
  start := game.s₀
  trans s a := (game.trans s a).image fun w => (w.1, w.2.2)

theorem stateGame_matrix (lam : ℝ) (v : Fin states → ℝ) (s : Fin states)
    (a : Fin 2 → Fin actions) :
    (stateGame game).discountedMatrix lam (r0 game) v s a =
      ∑ w, game.trans s a w * (lam * r0 game w.1 + (1 - lam) * v w.2.2) := by
  unfold discountedMatrix stateGame
  exact MDP.sum_image_mul _ _ (fun z : (Fin 2 → game.rewards) × Fin states =>
    lam * r0 game z.1 + (1 - lam) * v z.2)

theorem asObserved_matrix (lam : ℝ) (v : Fin states → ℝ) (x : Fin states × (Fin 2 → Fin signals))
    (a : Fin 2 → Fin actions) :
    game.asObserved.discountedMatrix lam (r0 game) (fun y => v y.1) x a =
      (stateGame game).discountedMatrix lam (r0 game) v x.1 a := by
  rw [stateGame_matrix]
  unfold discountedMatrix Game.asObserved
  exact MDP.sum_image_mul _ _
    (fun z : (Fin 2 → game.rewards) × (Fin states × (Fin 2 → Fin signals)) =>
      lam * r0 game z.1 + (1 - lam) * v z.2.1)

/-- A fixed point of the state game lifts to the public game. -/
theorem fixedPoint_lift {lam : ℝ} {v : Fin states → ℝ}
    (h : (stateGame game).IsDiscountFixedPoint lam (r0 game) v) :
    game.asObserved.IsDiscountFixedPoint lam (r0 game) (fun y => v y.1) := by
  intro x
  obtain ⟨p, q, hp, hq⟩ := h x.1
  refine ⟨p, q, fun q' => ?_, fun p' => ?_⟩
  · have e : game.asObserved.discountedMatrix lam (r0 game) (fun y => v y.1) x =
        (stateGame game).discountedMatrix lam (r0 game) v x.1 :=
      funext fun a => asObserved_matrix game lam v x a
    rw [e]; exact hp q'
  · have e : game.asObserved.discountedMatrix lam (r0 game) (fun y => v y.1) x =
        (stateGame game).discountedMatrix lam (r0 game) v x.1 :=
      funext fun a => asObserved_matrix game lam v x a
    rw [e]; exact hq p'

/-- **Value of a fixed point.** At the initial state a fixed point of the state game is the lower
`λ`-discounted value of the public game. -/
theorem fixedPoint_value (hSh : Hypotheses.ShapleyDiscounted) (hact : 0 < actions) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) {v : Fin states → ℝ}
    (h : (stateGame game).IsDiscountFixedPoint lam (r0 game) v) :
    v game.s₀ = valD game lam := by
  classical
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  obtain ⟨w, -, huniq, P, hP⟩ := hSh.value_and_stationary (Fin states × (Fin 2 → Fin signals))
    (Fin actions) (Fin 2 → game.rewards) game.asObserved (r0 game) lam h0 h1
  have hw : (fun y => v y.1) = w := huniq _ (fixedPoint_lift game h)
  have hval : valD game lam = w game.asObserved.start :=
    lowerValue_eq_of_saddle _ _ _ _ _ (hP _) _ (abs_discountedObjective_le h0 h1 (r0 game))
  rw [hval, ← hw]
  rfl

/-- **Existence of a fixed point** (Shapley, for the state game). -/
theorem exists_fixedPoint (hSh : Hypotheses.ShapleyDiscounted) (hact : 0 < actions) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ v : Fin states → ℝ, (stateGame game).IsDiscountFixedPoint lam (r0 game) v := by
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  obtain ⟨v, hv, -⟩ := hSh.value_and_stationary (Fin states) (Fin actions)
    (Fin 2 → game.rewards) (stateGame game) (r0 game) lam h0 h1
  exact ⟨v, hv⟩

end StateGame

section Pure

variable (game : Game 2 (Fin states) (Fin actions) (Fin signals))

/-- Shapley's equations at weight `λ` read with pure opponent actions: `p x`, `q x` are
distributions, `p x` secures `v x` against every action of player 2, and `q x` holds player 1 to
`v x` against every action of player 1. -/
def ShapleyAt (lam : ℝ) (v : Fin states → ℝ) (p q : Fin states → Fin actions → ℝ) : Prop :=
  ∀ x, ((∀ a, 0 ≤ p x a) ∧ ∑ a, p x a = 1) ∧ ((∀ a, 0 ≤ q x a) ∧ ∑ a, q x a = 1) ∧
    (∀ a₁, v x ≤ ∑ a₀, p x a₀ * (stateGame game).discountedMatrix lam (r0 game) v x ![a₀, a₁]) ∧
    (∀ a₀, ∑ a₁, q x a₁ * (stateGame game).discountedMatrix lam (r0 game) v x ![a₀, a₁] ≤ v x)

theorem sum_fin_two_fun {U : Type*} [Fintype U] (f : (Fin 2 → U) → ℝ) :
    ∑ a, f a = ∑ a₀, ∑ a₁, f ![a₀, a₁] := by
  rw [← (piFinTwoEquiv fun _ => U).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem mixedMatrix_eq {U : Type*} [Fintype U] (M : (Fin 2 → U) → ℝ) (p q : Distr U) :
    mixedMatrix M p q = ∑ a₁, q a₁ * ∑ a₀, p a₀ * M ![a₀, a₁] := by
  unfold mixedMatrix
  rw [sum_fin_two_fun, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem mixedMatrix_eq' {U : Type*} [Fintype U] (M : (Fin 2 → U) → ℝ) (p q : Distr U) :
    mixedMatrix M p q = ∑ a₀, p a₀ * ∑ a₁, q a₁ * M ![a₀, a₁] := by
  unfold mixedMatrix
  rw [sum_fin_two_fun]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem sum_dirac_mul {U : Type*} [Fintype U] [DecidableEq U] (a : U) (f : U → ℝ) :
    ∑ b, Distr.dirac a b * f b = f a := by
  simp [Distr.dirac]

theorem le_sum_distr {U : Type*} [Fintype U] (q : Distr U) (f : U → ℝ) (c : ℝ)
    (h : ∀ a, c ≤ f a) : c ≤ ∑ a, q a * f a := by
  have : ∑ a, q a * c ≤ ∑ a, q a * f a :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (q.nonneg a)
  rw [← Finset.sum_mul, q.sum_eq_one, one_mul] at this
  exact this

theorem sum_distr_le {U : Type*} [Fintype U] (q : Distr U) (f : U → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : ∑ a, q a * f a ≤ c := by
  have : ∑ a, q a * f a ≤ ∑ a, q a * c :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (q.nonneg a)
  rw [← Finset.sum_mul, q.sum_eq_one, one_mul] at this
  exact this

/-- Pure and mixed readings of Shapley's equations agree. -/
theorem exists_shapleyAt_iff (lam : ℝ) (v : Fin states → ℝ) :
    (∃ p q, ShapleyAt game lam v p q) ↔
      (stateGame game).IsDiscountFixedPoint lam (r0 game) v := by
  classical
  set M := (stateGame game).discountedMatrix lam (r0 game) v
  constructor
  · rintro ⟨p, q, h⟩ x
    obtain ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, hP, hQ⟩ := h x
    refine ⟨⟨p x, hp0, hp1⟩, ⟨q x, hq0, hq1⟩, fun q' => ?_, fun p' => ?_⟩
    · rw [mixedMatrix_eq]
      exact le_sum_distr q' _ _ hP
    · rw [mixedMatrix_eq']
      exact sum_distr_le p' _ _ hQ
  · intro h
    choose P Q hP hQ using h
    refine ⟨fun x a => P x a, fun x a => Q x a, fun x => ⟨⟨(P x).nonneg, (P x).sum_eq_one⟩,
      ⟨(Q x).nonneg, (Q x).sum_eq_one⟩, fun a₁ => ?_, fun a₀ => ?_⟩⟩
    · have := hP x (Distr.dirac a₁)
      rw [mixedMatrix_eq] at this
      simpa [sum_dirac_mul] using this
    · have := hQ x (Distr.dirac a₀)
      rw [mixedMatrix_eq'] at this
      simpa [sum_dirac_mul] using this

end Pure

section Table

variable {G : GameInput 2 states actions signals rewards entries}
  {game : Game 2 (Fin states) (Fin actions) (Fin signals)}

/-- A row sum of `game.trans` as a sum over the table entries. -/
theorem sum_trans_table (hRep : G.Represents game) (s : Fin states) (a : Fin 2 → Fin actions)
    (F : (Fin 2 → game.rewards) × (Fin 2 → Fin signals) × Fin states → ℝ) :
    ∑ w, game.trans s a w * F w = ∑ t, if (G.entry t).source = s ∧ (G.entry t).action = a then
      (G.probability t : ℝ) * F (Sec6.entryRewards hRep t, (G.entry t).signal, (G.entry t).target)
      else 0 := by
  classical
  have e1 : ∀ w, game.trans s a w * F w = ∑ t, (if ((G.entry t).source = s ∧
      (G.entry t).action = a) ∧ (Sec6.entryRewards hRep t, (G.entry t).signal,
        (G.entry t).target) = w then (G.probability t : ℝ) * F w else 0) := by
    rintro ⟨c, s', v'⟩
    rw [Sec6.trans_eq_table hRep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ite_mul, zero_mul]
    congr 1
    simp only [Prod.mk.injEq]
    apply propext; tauto
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq_and']

end Table

section Formula

open FMS.Sec6 (realize_conj realize_eq realize_constant' realize_allOf' realize_le realize_var'
  realize_lt realize_imp)

variable {G : GameInput 2 states actions signals rewards entries}
  {game : Game 2 (Fin states) (Fin actions) (Fin signals)}

theorem realize_flatMap {n : ℕ} {α : Type*} (l : List α) (f : α → List (ℚ × List (Fin n)))
    (V : Fin n → ℝ) :
    (⟨l.flatMap f⟩ : SparsePoly n).realize V =
      (l.map fun a => (⟨f a⟩ : SparsePoly n).realize V).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Sec6.realize_mk] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

theorem realize_finRange {n m : ℕ} (f : Fin m → List (ℚ × List (Fin n))) (V : Fin n → ℝ) :
    (⟨(List.finRange m).flatMap f⟩ : SparsePoly n).realize V =
      ∑ i, (⟨f i⟩ : SparsePoly n).realize V := by
  rw [realize_flatMap, Fin.sum_univ_def]

/-- The terms of one row: the coefficient times Shapley's matrix entry. -/
theorem realize_rowTerms (hRep : G.Represents game) {n : ℕ} (prob rew : Fin entries → Fin n)
    (lam coef : Fin n) (vlam : Fin states → Fin n) (V : Fin n → ℝ)
    (hcV : ∀ t, V (prob t) = G.probability t)
    (hrV : ∀ t, V (rew t) = (G.reward ((G.entry t).reward 0)).value)
    (x : Fin states) (a : Fin 2 → Fin actions) :
    (⟨(G.row x a).flatMap fun t => [(1, [coef, prob t, lam, rew t]),
        (1, [coef, prob t, vlam (G.entry t).target]),
        (-1, [coef, prob t, lam, vlam (G.entry t).target])]⟩ : SparsePoly n).realize V =
      V coef * (stateGame game).discountedMatrix (V lam) (r0 game) (fun y => V (vlam y)) x a := by
  rw [realize_flatMap, stateGame_matrix, sum_trans_table hRep, Finset.mul_sum, GameInput.row,
    Sec6.sum_filter_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [decide_eq_true_eq]
  split_ifs
  · simp only [Sec6.realize_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, hcV, hrV, r0, Sec6.entryRewards]
    push_cast
    ring
  · simp

theorem realize_stochasticRow_iff {n d : ℕ} (x : Fin d → Fin n) (V : Fin n → ℝ) :
    (stochasticRow true x).realize V ↔ (∀ j, 0 ≤ V (x j)) ∧ ∑ j, V (x j) = 1 := by
  refine ⟨realize_stochasticRow true x V, fun ⟨h0, h1⟩ => ?_⟩
  simp only [stochasticRow, realize_conj, realize_eq, realize_rowSum, realize_constant',
    Rat.cast_one, realize_allOf', List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    ite_true, realize_le, realize_var', Rat.cast_zero]
  refine ⟨h1, fun j => ⟨h0 j, ?_⟩⟩
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => V (x j)) (fun j _ => h0 j) (Finset.mem_univ j)

/-- **The Shapley block**, read semantically (constants of `𝒞` in place). -/
theorem realize_shapleyConstraints (hRep : G.Represents game) {n extra : ℕ}
    (numbers : Fin extra → InputNumber) (c : Fin (G.constantWidth numbers) → Fin n)
    (lam : Fin n) (vlam : Fin states → Fin n) (p q : Fin states → Fin actions → Fin n)
    (V : Fin n → ℝ) (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (c (G.rewardIndex numbers r)) = (G.reward r).value) :
    (G.shapleyConstraints numbers c lam vlam p q).realize V ↔
      ShapleyAt game (V lam) (fun x => V (vlam x)) (fun x a => V (p x a))
        (fun x a => V (q x a)) := by
  have hrow := fun coef x a => realize_rowTerms (game := game) hRep
    (fun t => c (G.probIndex numbers t)) (fun t => c (G.rewardIndex numbers ((G.entry t).reward 0)))
    lam coef vlam V hcV (fun t => hrV _) x a
  simp only [shapleyConstraints, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, realize_stochasticRow_iff, realize_le, realize_var', realize_finRange, hrow]
  rfl

end Formula

section Limit

open Filter Topology

variable (game : Game 2 (Fin states) (Fin actions) (Fin signals))

theorem valD_tendsto (hML : Hypotheses.MeanDiscountLimit) (hPI : game.IsPerfectInformation)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) :
    Tendsto (valD game) (𝓝[Set.Ioo 0 1] 0) (𝓝 (value game)) := by
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  rw [value_eq_valM game hPI hSR hact]
  exact (hML.value_and_limit (Fin states × (Fin 2 → Fin signals)) (Fin actions)
    (Fin 2 → game.rewards) game.asObserved (r0 game) game.asObserved.start).2

/-- The `ε`-`δ` form of the limit clause, from the value. -/
theorem limit_of_value (hML : Hypotheses.MeanDiscountLimit) (hPI : game.IsPerfectInformation)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ lam, 0 < lam → lam < δ → lam < 1 → |valD game lam - value game| < η := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 (valD_tendsto game hML hPI hSR hact) η hη
  refine ⟨δ, hδ, fun lam h0 hl h1 => ?_⟩
  have := h (x := lam) ⟨h0, h1⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hl)
  rwa [Real.dist_eq] at this

/-- The limit clause determines the value. -/
theorem eq_value_of_limit (hML : Hypotheses.MeanDiscountLimit) (hPI : game.IsPerfectInformation)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) {v : ℝ}
    (h : ∀ η, 0 < η → ∃ δ > 0, ∀ lam, 0 < lam → lam < δ → lam < 1 → |valD game lam - v| < η) :
    v = value game := by
  have : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot one_pos
  have ht : Tendsto (valD game) (𝓝[Set.Ioo 0 1] 0) (𝓝 v) := by
    refine Metric.tendsto_nhdsWithin_nhds.2 fun η hη => ?_
    obtain ⟨δ, hδ, hv⟩ := h η hη
    refine ⟨δ, hδ, fun {x} hx hd => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1] at hd
    rw [Real.dist_eq]
    exact hv x hx.1 hd hx.2
  exact tendsto_nhds_unique ht (valD_tendsto game hML hPI hSR hact)

end Limit

end FMS.Sec8.MemorylessExact

end
