module

public import FMS.Sec7.Final
public import FMS.Defs.Applications.TailSearch

/-!
# The tail-chain evaluator

Paper: the proofs of Theorem 3.3 for parity objectives and Corollary 8.8. The evaluator
`TailSearch.UpperPayoff` is the §7.4 evaluator with the rewards of the represented chain replaced
by the exact auxiliary-chain rewards `Game.tailReward`.

* **Exact support** (the proof obligation recorded in `TailSearch.Builds`). The rounded rows of
  Lemma 7.14 are `UClose U 2` to the exact induced rows (`InducedApprox.row_spec`), so they have
  exactly the support of `game.inducedChain σ j`. The auxiliary rewards are therefore the rewards
  of `game.tailChain`, read on the same BSCCs.
* **Value** (`tail_builds_correct`). The rounded chain with the exact auxiliary rewards is compared
  with `game.tailChain` by the perturbation bound used in Lemma 7.14
  (`abs_expectedMPR_sub_le_of_uclose`), after shifting all rewards by `maxReward + 1`. The rewards
  agree exactly, so only the row error `4 N γ_U(2) C'` remains, with `C' = 2(2 maxReward + 1)`;
  the precision of Lemma 7.14 makes it smaller than `τ`. The component values must lie in
  `[-maxReward, maxReward + 1]` (true for parity values divided by `s ≥ 1` and for liminf and
  limsup values).
* **Evaluator** (`tail_evaluator_exists`, `tail_evaluator_sound`, `tail_exists_implements`,
  `tail_implements_bounds`): as `approx_evaluator_exists_of`/`approx_evaluator_sound_of`, the
  estimate lies in `[w, w + ε/3)` for `w = game.tailPayoff σ j value`.
-/

@[expose] public section

namespace FMS.Sec8

open FMS FMS.FOR.ExFOR FMS.Sec7

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}
  {σ : FMProfile k (Fin actions) (Fin signals)}

/-- Component values within `[-maxReward, maxReward + 1]`. -/
def ValueBounded (G : GameInput k states actions signals rewards entries)
    (value : Finset (Fin k → game.rewards) → ℚ) : Prop :=
  ∀ l, -InducedApprox.maxReward G ≤ value l ∧ value l ≤ InducedApprox.maxReward G + 1

theorem tailChain_r_bounds (j : Fin k) {value : Finset (Fin k → game.rewards) → ℚ}
    (hval : ValueBounded G value) (x y : game.InducedState σ) :
    -((InducedApprox.maxReward G : ℚ) : ℝ) ≤ (game.tailChain σ j fun l => (value l : ℝ)).r x y ∧
      (game.tailChain σ j fun l => (value l : ℝ)).r x y ≤
        ((InducedApprox.maxReward G : ℚ) : ℝ) + 1 := by
  rw [Game.tailChain_r_eq_tailReward]
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  unfold Game.tailReward
  dsimp only
  split_ifs with hh
  · have h := hval (game.componentLabels σ (Classical.choose hh.2))
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · have : (0 : ℝ) ≤ ((InducedApprox.maxReward G : ℚ) : ℝ) := by exact_mod_cast hR0
    constructor <;> push_cast <;> linarith

/-- **Value of the rounded tail chain.** The rows of a chain built by Lemma 7.14 with the exact
auxiliary rewards give the tail payoff within `τ`. -/
theorem tail_builds_correct (hv : G.Valid) (hRep : G.Represents game)
    (enc : ∀ j, EncodedStrategy (σ j)) (j : Fin k)
    {value : Finset (Fin k → game.rewards) → ℚ} (hval : ValueBounded G value)
    {τ : ℚ} {B V U : ℕ} (I : ApproxInput U (game.InducedState σ))
    (hB : InducedApprox.Builds (game := game) G enc j τ B V I)
    (out : ApproxInput U (game.InducedState σ)) (hrow : out.row = I.row)
    (hrew : ∀ x y, out.reward x y = game.tailReward σ j value x y) :
    |out.toReal.expectedMPR (game.initState σ) -
      game.tailPayoff σ j (fun l => (value l : ℝ))| < τ := by
  obtain ⟨hprec, hsize, hrows⟩ := hB
  obtain ⟨hU, hUV, hγ1, hγ2, hγ3, hγ4⟩ := hprec
  set N := Fintype.card (game.InducedState σ) with hN
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  set R := InducedApprox.maxReward G with hRdef
  set c : ℝ := ((R + 1 : ℚ) : ℝ) with hc
  set C : ℝ := ((2 * R + 1 : ℚ) : ℝ) with hCdef
  have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
  have hcC : c = R + 1 ∧ C = 2 * R + 1 := by rw [hc, hCdef]; push_cast; exact ⟨rfl, rfl⟩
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
  have hrb := fun x y => tailChain_r_bounds (σ := σ) j hval x y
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
theorem tail_evaluator_exists (hv : G.Valid) (hRep : G.Represents game)
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) (u u' : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (j : Fin k)
    (henc : ∀ i, ∃ e : EncodedStrategy (σ i), e.Fits (max u u')) :
    ∃ w, TailSearch.UpperPayoff G game value ε (max u u') σ j w := by
  classical
  choose enc hfit using henc
  obtain ⟨I, hI⟩ := builds_exists hv hRep enc j (τ := ε / 12) (by positivity)
  let out : ApproxInput _ (game.InducedState σ) := ⟨I.row, game.tailReward σ j (value j)⟩
  obtain ⟨c13, e13, h13⟩ := lemma_7_13
  let order : List (game.InducedState σ) := Finset.univ.toList
  have complete : ∀ x, x ∈ order := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  obtain ⟨-, ⟨a, ha⟩, -⟩ := h13 (game.InducedState σ) _ out (game.initState σ) order complete
    (ε / 6) (Finset.nodup_toList _) (by positivity) (by linarith)
  exact ⟨a.value + ε / 12, enc, out, order, complete, a, hfit, ⟨I, hI, rfl, fun _ _ => rfl⟩,
    ha, rfl⟩

/-- Every value of the tail evaluator lies in `[w, w + ε/3)` for the tail payoff `w`. -/
theorem tail_evaluator_sound (hv : G.Valid) (hRep : G.Represents game)
    {value : Fin k → Finset (Fin k → game.rewards) → ℚ} (j : Fin k)
    (hval : ValueBounded G (value j)) {ε : ℚ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {bits : ℕ} {w : ℚ}
    (hw : TailSearch.UpperPayoff G game value ε bits σ j w) :
    game.tailPayoff σ j (fun l => (value j l : ℝ)) ≤ (w : ℝ) ∧
      (w : ℝ) < game.tailPayoff σ j (fun l => (value j l : ℝ)) + (ε : ℝ) / 3 := by
  classical
  obtain ⟨enc, chain, order, complete, a, -, ⟨I, hI, hrow, hrew⟩, ha, rfl⟩ := hw
  have habs := tail_builds_correct hv hRep enc j hval I hI chain hrow hrew
  obtain ⟨c13, e13, h13⟩ := lemma_7_13
  obtain ⟨-, -, h13'⟩ := h13 (game.InducedState σ) _ chain (game.initState σ) order complete
    (ε / 6) ha.1 (by positivity) (by linarith)
  obtain ⟨hlo, hhi, -⟩ := h13' a ha
  rw [abs_lt] at habs
  push_cast at hlo hhi habs ⊢
  constructor <;> linarith

/-- An implementing tail evaluator exists. -/
theorem tail_exists_implements (hv : G.Valid) (hRep : G.Represents game)
    (value : Fin k → Finset (Fin k → game.rewards) → ℚ) (b : Fin k → ℕ) (u u' : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ eval, TailSearch.Implements G game value b u u' ε eval := by
  classical
  have hex : ∀ (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k),
      (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
      ∃ w, TailSearch.UpperPayoff G game value ε (max u u') σ j w := by
    intro σ j hσ
    refine tail_evaluator_exists hv hRep value u u' hε hε2 j fun i => ?_
    rcases hσ i with h | h
    · exact exists_encoding_fits h (le_max_left _ _)
    · exact exists_encoding_fits h (le_max_right _ _)
  refine ⟨fun σ j => if h : ∀ i, (σ i).IsUBitRepresented u (b i) ∨
      (σ i).IsUBitRepresented u' (b i) then (hex σ j h).choose else 0, ?_⟩
  intro σ j h
  simp only [dif_pos h]
  exact Exists.choose_spec _

/-- An implementing tail evaluator is within `[w, w + ε/3)` on the search profiles. -/
theorem tail_implements_bounds (hv : G.Valid) (hRep : G.Represents game)
    {value : Fin k → Finset (Fin k → game.rewards) → ℚ} {b : Fin k → ℕ} {u u' : ℕ} {ε : ℚ}
    {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    (heval : TailSearch.Implements G game value b u u' ε eval)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (j : Fin k) (hval : ValueBounded G (value j))
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    game.tailPayoff σ j (fun l => (value j l : ℝ)) ≤ (eval σ j : ℝ) ∧
      (eval σ j : ℝ) < game.tailPayoff σ j (fun l => (value j l : ℝ)) + (ε : ℝ) / 3 :=
  tail_evaluator_sound hv hRep j hval hε hε2 (heval σ j hσ)

end FMS.Sec8

end
