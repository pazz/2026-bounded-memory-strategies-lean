module

public import FMS.Sec8.TailFormulaCore
public import FMS.Sec8.BlockFormula
public import FMS.Statements.Sec8.WeightedEL

@[expose] public section

namespace FMS.Sec8

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6 TailFormula

namespace WeightedELFormula

variable {k states actions signals rewards entries n extra : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {b : Fin k → ℕ}

variable (ctx : Ctx G game b)

private noncomputable def labels (u : Fin (GameInput.stateCount (states := states) (signals := signals) b)) : Finset ℚ :=
  game.infLabels ctx.player (game.componentLabels ctx.σ (ctx.compSet u))

private theorem realize_atom (hv : G.Valid) (hRep : G.Represents game) (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n) (V : Fin n → ℝ)
    (u : Fin (GameInput.stateCount (states := states) (signals := signals) b)) (hocc : ∀ ρ, V (tw.occ u ρ) = flag (ctx.Occ u ρ)) (q : ℚ) :
    (G.welAtom tw u q).realize V ↔ q ∈ labels ctx u := by
  simp only [GameInput.welAtom, realize_anyOf, List.mem_map, List.mem_filter, List.mem_ofFn,
    id_eq, decide_eq_true_eq, labels, Game.infLabels,
    Finset.mem_image]
  have hflag (ρ : Fin rewards) : (isOne (tw.occ u ρ)).realize V ↔ ctx.Occ u ρ := by
    rw [realize_isOne, hocc, flag_eq_one]
  obtain ⟨hf, hb⟩ := ctx.occ_labels (u := u) hv hRep
  constructor
  · rintro ⟨_, ⟨ρ, ⟨_, hq⟩, rfl⟩, ho⟩
    obtain ⟨r, hr, he⟩ := hf ρ ((hflag ρ).mp ho)
    exact ⟨r, hr, he.trans hq⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨ρ, ho, he⟩ := hb r hr
    exact ⟨_, ⟨ρ, ⟨⟨ρ, rfl⟩, he.symm⟩, rfl⟩, (hflag ρ).mpr ho⟩

variable {ℓ : ℕ} (C : WELCondition)
  (ww : WELWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards ℓ n) (V : Fin n → ℝ)

private theorem realize_sat (hv : G.Valid) (hRep : G.Represents game) (hocc : ∀ u ρ, V (ww.tail.occ u ρ) = flag (ctx.Occ u ρ)) :
    (G.welSatConstraints C ww).realize V ↔
      ∀ u i, V (ww.sat u i) = flag ((C.termAt i).2.holds (labels ctx u) = true) := by
  have h (u : Fin (GameInput.stateCount (states := states) (signals := signals) b)) (i : Fin ℓ) :
      (labelMatrix (G.welAtom ww.tail u) (C.termAt i).2).realize V ↔
        (C.termAt i).2.holds (labels ctx u) = true :=
    realize_labelMatrix V _ _ (fun q => by
      simpa using realize_atom ctx hv hRep ww.tail V u (hocc u) q) _
  simp only [GameInput.welSatConstraints, realize_allOf', List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_boolFlag, h, flag_iff]

private theorem realize_welValue (hℓ : C.length ≤ ℓ) (u : Fin (GameInput.stateCount (states := states) (signals := signals) b))
    (hsat : ∀ i, V (ww.sat u i) = flag ((C.termAt i).2.holds (labels ctx u) = true)) :
    (welComponentValue C ww u).realize V ↔ V (ww.tail.value u) = C.value (labels ctx u) := by
  simp only [welComponentValue, realize_eq, realize_var', elim_realize_sum, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, elim_realize_monomial, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, hsat, WELCondition.value, C.valueQ_eq_sum_termAt hℓ,
    Rat.cast_sum]
  have hterm (i : Fin ℓ) : ((C.termAt i).1 : ℝ) *
      flag ((C.termAt i).2.holds (labels ctx u) = true) =
        ((if (C.termAt i).2.holds (labels ctx u) then (C.termAt i).1 else 0 : ℚ) : ℝ) := by
    by_cases h : (C.termAt i).2.holds (labels ctx u) = true <;> simp [flag, h]
  simp only [hterm]

private theorem realize_constraints (hv : G.Valid) (hRep : G.Represents game) (numbers : Fin extra → InputNumber)
    (cond : Fin k → WELCondition)
    (xI : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (yI : Fin n) (wI : Fin (welWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b) rewards (welTermCount cond)) → Fin n)
    (cI : Fin (G.constantWidth numbers) → Fin n) (V : Fin n → ℝ)
    (hxV : ∀ i j, V (xI i j) = ctx.xv (profileIndex b ⟨i, j⟩))
    (hcV : ∀ t, V (cI (G.probIndex numbers t)) = G.probability t) :
    let ww := welWitnessAt wI
    let C := cond ctx.player
    let cv := fun l => (game.welValue ctx.player C l : ℝ)
    (G.welPayoffConstraints cond numbers b ctx.hb ctx.player xI yI wI cI).realize V ↔
      (∀ u v ρ, V (ww.tail.lab u v ρ) = ctx.Lab u v ρ) ∧
      (∀ s u v, V (ww.tail.reach s u v) = flag (ctx.Rnd s.val u v)) ∧
      (∀ u, V (ww.tail.bottom u) = flag (ctx.Bot u)) ∧
      (∀ u ρ, V (ww.tail.out u ρ) = flag (ctx.Out u ρ)) ∧
      (∀ u ρ, V (ww.tail.occ u ρ) = flag (ctx.Occ u ρ)) ∧
      (∀ u i, V (ww.sat u i) = flag ((C.termAt i).2.holds (labels ctx u) = true)) ∧
      V yI = game.welPayoff ctx.σ ctx.player C ∧
      (∀ u, V (ww.tail.value u) = game.tailValue ctx.σ ctx.player cv (ctx.idx u)) := by
  dsimp only
  let ww := welWitnessAt wI
  let C := cond ctx.player
  let cv := fun l => (game.welValue ctx.player C l : ℝ)
  have hs := realize_tail_support ctx numbers xI cI V ww.tail hv hRep hxV hcV
  have hvalue
      (hl : ∀ u v ρ, V (ww.tail.lab u v ρ) = ctx.Lab u v ρ)
      (hb : ∀ u, V (ww.tail.bottom u) = flag (ctx.Bot u))
      (hf : ∀ u i, V (ww.sat u i) = flag ((C.termAt i).2.holds (labels ctx u) = true)) :
      (valueConstraintsWith (welComponentValue C ww) (G.stateCount_pos b ctx.hb)
        ww.tail yI).realize V ↔
        V yI = game.welPayoff ctx.σ ctx.player C ∧
        ∀ u, V (ww.tail.value u) = game.tailValue ctx.σ ctx.player cv (ctx.idx u) := by
    rw [realize_valueConstraintsWith ctx hRep V ww.tail _ (fun u =>
      cv (game.componentLabels ctx.σ (ctx.compSet u))) yI hl hb
      (fun u _ => realize_welValue ctx C ww V (length_le_welTermCount cond _) u (hf u)),
      forall_and, tailValue_iff ctx cv]
    refine ⟨fun ⟨hy, h⟩ => ⟨?_, h⟩, fun ⟨hy, h⟩ => ⟨?_, h⟩⟩
    · rw [hy, h, ctx.idx_zero hRep, Game.welPayoff, Game.tailPayoff_eq_tailValue]
    · rw [h, ctx.idx_zero hRep, hy, Game.welPayoff, Game.tailPayoff_eq_tailValue]
  simp only [GameInput.welPayoffConstraints, realize_allOf', List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hl, hr, hb, hf, hval⟩
    obtain ⟨hl', hr', hb', ho', hocc⟩ := hs.mp ⟨hl, hr, hb⟩
    have hf' := (realize_sat ctx C ww V hv hRep hocc).mp hf
    exact ⟨hl', hr', hb', ho', hocc, hf', (hvalue hl' hb' hf').mp hval⟩
  · rintro ⟨hl, hr, hb, ho, hocc, hf, hval⟩
    obtain ⟨hl', hr', hb'⟩ := hs.mpr ⟨hl, hr, hb, ho, hocc⟩
    exact ⟨hl', hr', hb', (realize_sat ctx C ww V hv hRep hocc).mpr hf,
      (hvalue hl hb hf).mpr hval⟩

end WeightedELFormula

open WeightedELFormula in
/-- The weighted payoff block is correct in any layout. -/
theorem welBlock_correct {k states actions signals rewards entries : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game) (cond : Fin k → WELCondition)
    (b : Fin k → ℕ) :
    BlockCorrect G b (G.welBlock cond b) (fun σ j => game.welPayoff σ j (cond j)) where
  sound := by
    intro n extra numbers hb i xI yI wI cI V x hx hxV hc h
    obtain ⟨hp, -, -, -⟩ := (exFO_constants _ _ _ _ _ _ _ G numbers hv).2.1 _ hc
    exact ((realize_constraints ⟨hb, x, hx, i⟩ hv hRep numbers cond xI yI wI cI V
      hxV hp).mp h).2.2.2.2.2.2.1
  complete := by
    intro n extra numbers hb i xI yI wI cI x hx
    let ctx : Ctx G game b := ⟨hb, x, hx, i⟩
    let cv := fun l => (game.welValue i (cond i) l : ℝ)
    let tail := witnessVec ctx.Lab (fun s u v => flag (ctx.Rnd s.val u v))
      (fun u => flag (ctx.Bot u)) (fun u ρ => flag (ctx.Out u ρ))
      (fun u ρ => flag (ctx.Occ u ρ)) (fun u => game.tailValue ctx.σ i cv (ctx.idx u))
    let sat := fun (p : Fin (_ * welTermCount cond)) => flag (((cond i).termAt (finProdFinEquiv.symm p).2).2.holds
      (labels ctx (finProdFinEquiv.symm p).1) = true)
    refine ⟨Fin.append tail sat, fun V hw hxV hc hy => ?_⟩
    obtain ⟨hp, -, -, -⟩ := (exFO_constants _ _ _ _ _ _ _ G numbers hv).2.1 _ hc
    have ht (j) : V (wI (Fin.castAdd _ j)) = tail j := by
      exact (hw (Fin.castAdd _ j)).trans (Fin.append_left _ _ _)
    refine (realize_constraints ctx hv hRep numbers cond xI yI wI cI V hxV hp).mpr
      ⟨witnessVec_lab ht, witnessVec_reach ht, witnessVec_bottom ht, witnessVec_out ht,
        witnessVec_occ ht, ?_, hy, witnessVec_value ht⟩
    intro u t
    exact (hw (Fin.natAdd _ (finProdFinEquiv (u, t)))).trans (by
      simp only [Fin.append_right, sat, Equiv.symm_apply_apply, ctx])

/-- The weighted payoff formula in its standalone and existential layouts. -/
theorem wel_payoff_formula : Statements.wel_payoff_formula_stmt := by
  intro k states actions signals rewards entries extra G game numbers cond hv hRep b hb i x hx y
  have hB := welBlock_correct hv hRep cond b
  exact ⟨hB.payoffMatrixWith_iff numbers hb i x hx y,
    hB.valueFormulaWith_iff numbers hv hb i x hx y⟩

end FMS.Sec8

end
