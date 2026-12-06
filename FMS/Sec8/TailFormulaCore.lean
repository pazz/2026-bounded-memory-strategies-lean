module

public import FMS.Sec8.TailFormula
public import FMS.Defs.Applications.WeightedELSentence

@[expose] public section

namespace FMS.Sec8.TailFormula

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries extra n : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {b : Fin k → ℕ}

local notation "Idx" => Fin (GameInput.stateCount (states := states) (signals := signals) b)

/-- The labelled transitions and reachability flags shared by every tail payoff encoding. -/
theorem realize_tail_support (c : Ctx G game b) (numbers : Fin extra → InputNumber)
    (xI : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (cI : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n)
    (hv : G.Valid) (hRep : G.Represents game)
    (hxV : ∀ i j, V (xI i j) = c.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t) :
    ((G.labelConstraints numbers b c.hb c.player xI cI tw).realize V ∧
      (closureConstraints tw).realize V ∧ (componentConstraints tw).realize V) ↔
      (∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ) ∧
      (∀ s u v, V (tw.reach s u v) = flag (c.Rnd s.val u v)) ∧
      (∀ u, V (tw.bottom u) = flag (c.Bot u)) ∧
      (∀ u ρ, V (tw.out u ρ) = flag (c.Out u ρ)) ∧
      (∀ u ρ, V (tw.occ u ρ) = flag (c.Occ u ρ)) := by
  rw [realize_labelConstraints numbers c xI cI V tw hxV hcV]
  constructor
  · rintro ⟨hl, hr, hc⟩
    have hr' := (realize_closure c V tw hv hRep hl).mp hr
    exact ⟨hl, hr', (realize_component c V tw hl hr').mp hc⟩
  · rintro ⟨hl, hr, hc⟩
    exact ⟨hl, (realize_closure c V tw hv hRep hl).mpr hr,
      (realize_component c V tw hl hr).mpr hc⟩

/-- Any correct bottom-state constraint gives the same first-step system on transient states. -/
theorem realize_valueConstraintsWith (c : Ctx G game b) (hRep : G.Represents game)
    (V : Fin n → ℝ) (tw : TailWitness (GameInput.stateCount (states := states)
      (signals := signals) b) rewards n)
    (cvM : Idx → QFMatrix n) (cv : Idx → ℝ) (yI : Fin n)
    (hlab : ∀ u v ρ, V (tw.lab u v ρ) = c.Lab u v ρ)
    (hbot : ∀ u, V (tw.bottom u) = flag (c.Bot u))
    (hc : ∀ u, c.Bot u → ((cvM u).realize V ↔ V (tw.value u) = cv u)) :
    (valueConstraintsWith cvM (G.stateCount_pos b c.hb) tw yI).realize V ↔
      V yI = V (tw.value ⟨0, G.stateCount_pos b c.hb⟩) ∧
      ∀ u, (c.Bot u → V (tw.value u) = cv u) ∧
        (¬ c.Bot u → V (tw.value u) = ∑ z, c.P u z * V (tw.value z)) := by
  have hsum : ∀ u, (sum (List.ofFn fun z => sum (List.ofFn fun ρ =>
      monomial 1 [tw.lab u z ρ, tw.value z]))).realize V = ∑ z, c.P u z * V (tw.value z) := by
    intro u
    simp only [elim_realize_sum, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      elim_realize_monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Rat.cast_one, one_mul, hlab]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, c.sum_lab hRep]
  simp only [valueConstraintsWith, realize_conj, realize_eq, realize_var', realize_allOf',
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_casesOn, realize_isOne,
    hbot, flag_eq_one, hsum]
  refine and_congr Iff.rfl (forall_congr' fun u => ?_)
  by_cases h : c.Bot u
  · simp [h, hc u h]
  · simp [h]

/-- The first-step system has exactly the intended tail value at every state. -/
theorem tailValue_iff (c : Ctx G game b) (cv : Finset (Fin k → game.rewards) → ℝ)
    (v : Idx → ℝ) :
    ((∀ u, c.Bot u → v u = cv (game.componentLabels c.σ (c.compSet u))) ∧
      (∀ u, ¬ c.Bot u → v u = ∑ z, c.P u z * v z)) ↔
      ∀ u, v u = game.tailValue c.σ c.player cv (c.idx u) := by
  have hbottom u (h : c.Bot u) :
      game.tailValue c.σ c.player cv (c.idx u) = cv (game.componentLabels c.σ (c.compSet u)) := by
    obtain ⟨C, hC, huC⟩ := h
    rw [game.tailValue_of_mem c.σ c.player cv hC huC, c.compSet_eq hC huC]
  constructor
  · rintro ⟨hb, ht⟩
    have heq : (fun X => v (c.idx.symm X)) = game.tailValue c.σ c.player cv := by
      refine MarkovChainFacts.eq_of_firstStep c.J (fun X hX => ?_) (fun X hX => ?_)
        (fun X hX => game.tailValue_firstStep c.σ c.player cv hX)
      · have h : c.Bot (c.idx.symm X) := by simpa [Ctx.Bot] using hX
        simpa using (hb _ h).trans (hbottom _ h).symm
      · have h : ¬ c.Bot (c.idx.symm X) := by simpa [Ctx.Bot] using hX
        rw [ht _ h]
        simpa only [Equiv.symm_apply_apply] using c.sum_reindex X (fun Y => v (c.idx.symm Y))
    intro u
    simpa only [Equiv.symm_apply_apply] using congrFun heq (c.idx u)
  · intro h
    refine ⟨fun u hu => (h u).trans (hbottom u hu), fun u hu => ?_⟩
    simp only [h]
    have hr := c.sum_reindex (c.idx u) (game.tailValue c.σ c.player cv)
    rw [Equiv.symm_apply_apply] at hr
    rw [hr]
    exact game.tailValue_firstStep c.σ c.player cv hu

end FMS.Sec8.TailFormula

end
