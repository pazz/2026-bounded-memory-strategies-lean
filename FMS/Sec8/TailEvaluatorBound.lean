module

public import FMS.Sec7.Final
public import FMS.Defs.Applications.WeightedELSearch

@[expose] public section

namespace FMS.Sec8

open FMS FMS.FOR.ExFOR FMS.Sec7 PositiveExpr

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- Rounded induced rows exist at the precisions for any admissible value bound. -/
theorem buildsC_exists (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k) {C τ : ℚ} (hC : 1 ≤ C) (hτ : 0 < τ) :
    ∃ I : ApproxInput (InducedApprox.outputPrecision (Fintype.card (game.InducedState σ))
        C τ) (game.InducedState σ),
      InducedApprox.BuildsC (game := game) G enc j C τ
        (InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem))
        (InducedApprox.intervalPrecision (Fintype.card (game.InducedState σ))
          (InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem))
          (InducedApprox.outputPrecision (Fintype.card (game.InducedState σ))
            C τ) C τ) I := by
  set N := Fintype.card (game.InducedState σ) with hN
  set B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem) with hBdef
  set U := InducedApprox.outputPrecision N C τ with hUdef
  set V := InducedApprox.intervalPrecision N B U C τ with hVdef
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.2 ⟨game.initState σ⟩
  have hB1 : 1 ≤ B := by simp only [hBdef, InducedApprox.treeBound]; omega
  have hprec := precisions_spec hN1 hB1 hC hτ
  obtain ⟨hU, hUV, -, -, hγ3, -⟩ := hprec
  have hV : 2 ≤ V := hU.trans hUV
  have hsize : ∀ x y p r, InducedApprox.edge (game := game) G enc j x y = some (p, r) →
      p.size ≤ B ∧ r.size ≤ B := fun x y p r h => edge_size hv enc j x y p r h
  -- one row
  have hrow : ∀ x, ∃ bounds : game.InducedState σ → Interval V × ℚ,
      ∃ coeff : game.InducedState σ → UFloat U,
      (∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run) ∧
      ((∃! y, ((bounds y).1.lo).isZero = false) → ∀ y, coeff y ∈
        ((FloatArithmetic.relational U).literal (if ((bounds y).1.lo).isZero then 0 else 1)).run) ∧
      (¬ (∃! y, ((bounds y).1.lo).isZero = false) →
        ∃ order : List (game.InducedState σ), order.Nodup ∧ (∀ y, y ∈ order) ∧
          ∃ total : UFloat V,
            UFloat.RoundedSum UFloat.RoundsUp (order.map fun y => (bounds y).1.hi) total ∧
            0 < total.toReal ∧ ∀ y, UFloat.RoundsDown ((bounds y).1.lo.toReal / total.toReal)
              (coeff y)) := by
    intro x
    have hne : ∀ y, (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run.Nonempty := by
      intro y
      cases he : InducedApprox.edge (game := game) G enc j x y with
      | none => exact setM_run_pure_nonempty _
      | some pr =>
        obtain ⟨p, r⟩ := pr
        obtain ⟨hpg, hrg, -⟩ := (edge_spec hv hRep enc j x y).2 p r he
        exact setM_run_bind_nonempty (evaluate_spec hV p hpg).1 fun _ _ =>
          setM_run_bind_nonempty (evaluate_spec hV r hrg).1 fun _ _ => setM_run_pure_nonempty _
    choose bounds hb using hne
    refine ⟨bounds, ?_⟩
    by_cases hs : ∃! y, ((bounds y).1.lo).isZero = false
    · have hex : ∀ y, ∃ a : UFloat U, a ∈ ((FloatArithmetic.relational U).literal
          (if ((bounds y).1.lo).isZero then 0 else 1)).run := fun y =>
        roundsDown_exists (by omega) (by split_ifs <;> norm_num)
      choose coeff hcoeff using hex
      exact ⟨coeff, hb, fun _ => hcoeff, fun h => absurd hs h⟩
    · set order := (Finset.univ : Finset (game.InducedState σ)).toList with horder
      have hnd : order.Nodup := Finset.nodup_toList _
      have hcomp : ∀ y, y ∈ order := fun y => Finset.mem_toList.2 (Finset.mem_univ y)
      obtain ⟨total, htot⟩ := exists_roundedSum_up (u := V) (by omega)
        (order.map fun y => (bounds y).1.hi)
      have hhi : ∀ y, game.inducedProb σ x y ≤ ((bounds y).1.hi).toReal := fun y => by
        have hspec := edgeInterval_spec hv hRep enc j x y hV (hsize x y) (hb y)
        rcases (game.inducedProb_nonneg σ x y).eq_or_lt with h | h
        · rw [← h]; exact UFloat.toReal_nonneg _
        · exact (hspec.2 h).2.1
      have hpos : 0 < total.toReal := by
        obtain ⟨t1, -⟩ := roundedSumUp_bounds hV htot
        rw [List.map_map] at t1
        rw [list_sum_map_eq_sum hcomp hnd] at t1
        have : (1 : ℝ) ≤ ∑ y, (UFloat.toReal ∘ fun y => (bounds y).1.hi) y := by
          rw [← game.inducedProb_row_sum σ x]
          exact Finset.sum_le_sum fun y _ => hhi y
        linarith
      have hex : ∀ y, ∃ a : UFloat U, UFloat.RoundsDown
          (((bounds y).1.lo).toReal / total.toReal) a := fun y =>
        roundsDown_exists (by omega) (div_nonneg (UFloat.toReal_nonneg _) hpos.le)
      choose coeff hcoeff using hex
      exact ⟨coeff, hb, fun h => absurd h hs, fun _ => ⟨order, hnd, hcomp, total, htot, hpos,
        hcoeff⟩⟩
  choose bounds coeff hb hsingle hmulti using hrow
  have hrs := fun x => row_spec hv hRep enc j x hU hUV hγ3 (hsize x) (bounds x) (hb x) (coeff x)
    (hsingle x) (hmulti x)
  refine ⟨⟨fun x => ⟨coeff x, (hrs x).1, (hrs x).2.1⟩, fun x y => (bounds x y).2⟩,
    precisions_spec hN1 hB1 hC hτ, hsize, fun x => ⟨bounds x, fun y => ⟨hb x y, rfl⟩,
      hsingle x, hmulti x⟩⟩

theorem tailChain_r_bounds_of_abs (j : Fin k) {value : Finset (Fin k → game.rewards) → ℚ}
    {Cv : ℚ} (hCv : 0 ≤ Cv) (hval : ∀ l, |value l| ≤ Cv) (x y : game.InducedState σ) :
    -((Cv : ℚ) : ℝ) ≤ (game.tailChain σ j fun l => (value l : ℝ)).r x y ∧
      (game.tailChain σ j fun l => (value l : ℝ)).r x y ≤
        ((Cv : ℚ) : ℝ) := by
  rw [Game.tailChain_r_eq_tailReward]
  unfold Game.tailReward
  dsimp only
  split_ifs with hh
  · have h := abs_le.mp (hval (game.componentLabels σ (Classical.choose hh.2)))
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · have : (0 : ℝ) ≤ ((Cv : ℚ) : ℝ) := by exact_mod_cast hCv
    constructor <;> push_cast <;> linarith

/-- **Value of the rounded tail chain.** The rows of a chain built by Lemma 7.14 with the exact
auxiliary rewards give the tail payoff within `τ`. -/
theorem tail_buildsC_correct (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k)
    {value : Finset (Fin k → game.rewards) → ℚ} {Cv : ℚ} (hCv : 0 ≤ Cv) (hval : ∀ l, |value l| ≤ Cv)
    {τ : ℚ} {B V U : ℕ} (I : ApproxInput U (game.InducedState σ))
    (hB : InducedApprox.BuildsC (game := game) G enc j (2 * Cv + 1) τ B V I)
    (out : ApproxInput U (game.InducedState σ)) (hrow : out.row = I.row)
    (hrew : ∀ x y, out.reward x y = game.tailReward σ j value x y) :
    |out.toReal.expectedMPR (game.initState σ) -
      game.tailPayoff σ j (fun l => (value l : ℝ))| < τ := by
  obtain ⟨hprec, hsize, hrows⟩ := hB
  obtain ⟨hU, hUV, hγ1, hγ2, hγ3, hγ4⟩ := hprec
  set N := Fintype.card (game.InducedState σ) with hN
  set c : ℝ := ((Cv + 1 : ℚ) : ℝ) with hc
  set C : ℝ := ((2 * Cv + 1 : ℚ) : ℝ) with hCdef
  have hCv' : (0 : ℝ) ≤ Cv := by exact_mod_cast hCv
  have hcC : c = Cv + 1 ∧ C = 2 * Cv + 1 := by rw [hc, hCdef]; push_cast; exact ⟨rfl, rfl⟩
  have hV : 2 ≤ V := hU.trans hUV
  -- rows are close to the exact induced rows
  have hcl : ∀ x y, UClose U 2 (game.inducedProb σ x y) (I.toReal.P x y) := by
    intro x
    obtain ⟨bounds, hbnd, hsingle, hmulti⟩ := hrows x
    have hb : ∀ y, bounds y ∈ (InducedApprox.edgeInterval V τ (InducedApprox.maxReward G + 1)
        (InducedApprox.edge (game := game) G enc j x y)).run := fun y => (hbnd y).1
    exact (row_spec hv hRep enc j x hU hUV hγ3 (fun y => hsize x y) bounds hb
      (I.row x).coeff hsingle hmulti).2.2.1
  set T := game.tailChain σ j (fun l => (value l : ℝ)) with hT
  have hTP : ∀ x y, T.P x y = game.inducedProb σ x y := fun _ _ => rfl
  have hTd : ∀ x y, 0 < T.P x y → T.d x y = 1 := fun x y h =>
    game.inducedChain_d_of_pos σ j h
  set E := shiftChain T c with hE
  set M2 := shiftChain out.toReal c with hM2
  have hM2P : ∀ x y, M2.P x y = I.toReal.P x y := by
    intro x y
    change (out.row x).toDistr y = (I.row x).toDistr y
    rw [hrow]
  have hrb := fun x y => tailChain_r_bounds_of_abs (σ := σ) j hCv hval x y
  have hEr : ∀ x y, 0 < E.P x y → E.r x y = T.r x y + c := fun x y h => by
    change T.r x y + c * T.d x y = _; rw [hTd x y h, mul_one]
  have hlab : ∀ x y, 0 < E.P x y → UClose U 0 (E.r x y) (M2.r x y) ∧
      UClose U 0 (E.d x y) (M2.d x y) := fun x y h => by
    have hM2r : M2.r x y = T.r x y + c := by
      change (out.reward x y : ℝ) + c * 1 = _
      rw [hrew, hT, Game.tailChain_r_eq_tailReward, mul_one]
    have hEd : E.d x y = 1 := hTd x y h
    rw [hEr x y h, hM2r, hEd]
    refine ⟨uclose_refl hU ?_, uclose_refl hU zero_le_one⟩
    have := (hrb x y).1; linarith [hcC.1]
  have hErpos : ∀ x y, 0 < E.P x y → 0 < E.r x y := fun x y h => by
    rw [hEr x y h]; have := (hrb x y).1; linarith [hcC.1]
  have hEC : ∀ x y, 0 < E.P x y → E.r x y / E.d x y ≤ 2 * C := fun x y h => by
    have hEd : E.d x y = 1 := hTd x y h
    rw [hEr x y h, hEd, div_one]; have := (hrb x y).2; linarith [hcC.1, hcC.2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.2 ⟨game.initState σ⟩
  have hη : 4 * (Fintype.card (game.InducedState σ) : ℝ) * gamma U 2 ≤ 1 :=
    calc 4 * (Fintype.card (game.InducedState σ) : ℝ) * gamma U 2
        ≤ 4 * (Fintype.card (game.InducedState σ) : ℝ) * (4 * (N : ℝ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h1 := abs_expectedMPR_sub_le_of_uclose E M2 (t := 2) (t' := 0) (C := 2 * C)
    (fun x y => by rw [hM2P]; exact hcl x y) hlab hErpos hEC hη (game.initState σ)
  have hg0 : gamma U (2 * 0) = 0 := by rw [gamma_eq]; simp
  rw [hg0, add_zero] at h1
  have hv2 : M2.expectedMPR (game.initState σ) = out.toReal.expectedMPR (game.initState σ) + c :=
    expectedMPR_shiftChain _ _ _
  have hvE : E.expectedMPR (game.initState σ) = game.tailPayoff σ j (fun l => (value l : ℝ)) + c :=
    expectedMPR_shiftChain _ _ _
  have hγ2' : 4 * (N : ℝ) * C * gamma U 2 < τ / 2 := hγ2
  rw [hv2, hvE] at h1
  have : |out.toReal.expectedMPR (game.initState σ) -
      game.tailPayoff σ j (fun l => (value l : ℝ))| ≤ 4 * N * gamma U 2 * (2 * C) := by
    rw [abs_sub_comm]
    convert h1 using 2; ring
  nlinarith

/-- The tail evaluator produces a value (Lemma 7.14's construction, then Lemma 7.13). -/
theorem tail_evaluatorC_exists (hv : G.Valid) (hRep : G.Represents game)
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) {Cv : ℚ} (hCv : 0 ≤ Cv) (u u' : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (j : Fin k)
    (henc : ∀ i, ∃ e : EncodedStrategy (σ i), e.Fits (max u u')) :
    ∃ w, TailSearch.UpperPayoffC G game value Cv ε (max u u') σ j w := by
  classical
  choose enc hfit using henc
  obtain ⟨I, hI⟩ := buildsC_exists hv hRep enc j (C := 2 * Cv + 1) (τ := ε / 12) (by linarith) (by positivity)
  let out : ApproxInput _ (game.InducedState σ) := ⟨I.row, game.tailReward σ j (value j)⟩
  obtain ⟨c13, e13, h13⟩ := lemma_7_13
  let order : List (game.InducedState σ) := Finset.univ.toList
  have complete : ∀ x, x ∈ order := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  obtain ⟨-, ⟨a, ha⟩, -⟩ := h13 (game.InducedState σ) _ out (game.initState σ) order complete
    (ε / 6) (Finset.nodup_toList _) (by positivity) (by linarith)
  exact ⟨a.value + ε / 12, enc, out, order, complete, a, hfit, ⟨I, hI, rfl, fun _ _ => rfl⟩,
    ha, rfl⟩

/-- Every value of the tail evaluator lies in `[w, w + ε/3)` for the tail payoff `w`. -/
theorem tail_evaluatorC_sound (hv : G.Valid) (hRep : G.Represents game)
    {value : Fin k → Finset (Fin k → game.rewards) → ℚ} (j : Fin k)
    {Cv : ℚ} (hCv : 0 ≤ Cv) (hval : ∀ l, |value j l| ≤ Cv) {ε : ℚ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {bits : ℕ} {w : ℚ}
    (hw : TailSearch.UpperPayoffC G game value Cv ε bits σ j w) :
    game.tailPayoff σ j (fun l => (value j l : ℝ)) ≤ (w : ℝ) ∧
      (w : ℝ) < game.tailPayoff σ j (fun l => (value j l : ℝ)) + (ε : ℝ) / 3 := by
  classical
  obtain ⟨enc, chain, order, complete, a, -, ⟨I, hI, hrow, hrew⟩, ha, rfl⟩ := hw
  have habs := tail_buildsC_correct hv hRep enc j hCv hval I hI chain hrow hrew
  obtain ⟨c13, e13, h13⟩ := lemma_7_13
  obtain ⟨-, -, h13'⟩ := h13 (game.InducedState σ) _ chain (game.initState σ) order complete
    (ε / 6) ha.1 (by positivity) (by linarith)
  obtain ⟨hlo, hhi, -⟩ := h13' a ha
  rw [abs_lt] at habs
  push_cast at hlo hhi habs ⊢
  constructor <;> linarith

/-- An implementing tail evaluator exists. -/
theorem tail_exists_implementsC (hv : G.Valid) (hRep : G.Represents game)
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) {Cv : ℚ} (hCv : 0 ≤ Cv) (b : Fin k → ℕ) (u u' : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ eval, TailSearch.ImplementsC G game value Cv b u u' ε eval := by
  classical
  have hex : ∀ (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k),
      (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
      ∃ w, TailSearch.UpperPayoffC G game value Cv ε (max u u') σ j w := by
    intro σ j hσ
    refine tail_evaluatorC_exists hv hRep value hCv u u' hε hε2 j fun i => ?_
    rcases hσ i with h | h
    · exact exists_encoding_fits h (le_max_left _ _)
    · exact exists_encoding_fits h (le_max_right _ _)
  refine ⟨fun σ j => if h : ∀ i, (σ i).IsUBitRepresented u (b i) ∨
      (σ i).IsUBitRepresented u' (b i) then (hex σ j h).choose else 0, ?_⟩
  intro σ j h
  simp only [dite_eq_left h]
  exact Exists.choose_spec _

/-- An implementing tail evaluator is within `[w, w + ε/3)` on the search profiles. -/
theorem tail_implementsC_bounds (hv : G.Valid) (hRep : G.Represents game)
    {value : Fin k → Finset (Fin k → game.rewards) → ℚ} {b : Fin k → ℕ} {u u' : ℕ} {ε : ℚ}
    {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    {Cv : ℚ} (hCv : 0 ≤ Cv)
    (heval : TailSearch.ImplementsC G game value Cv b u u' ε eval)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (j : Fin k) (hval : ∀ l, |value j l| ≤ Cv)
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    game.tailPayoff σ j (fun l => (value j l : ℝ)) ≤ (eval σ j : ℝ) ∧
      (eval σ j : ℝ) < game.tailPayoff σ j (fun l => (value j l : ℝ)) + (ε : ℝ) / 3 :=
  tail_evaluatorC_sound hv hRep j hCv hval hε hε2 (heval σ j hσ)

end FMS.Sec8

end
