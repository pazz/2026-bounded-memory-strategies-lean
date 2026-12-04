module

public import FMS.Sec7.Solan
public import FMS.Sec2.Decompose
public import FMS.Sec6.Padding
public import FMS.Defs.Applications.Tail

/-!
# Lemma 7.3 for tail payoffs

Paper: the proof of Theorem 3.3 for parity objectives ("Rounding … preserves which labelled edges have positive
probability, so it preserves the BSCCs and which of them are good. Consider the auxiliary
mean-payoff chain … This reward assignment is the same before and after rounding … This proves
the analogue of Lemma 7.3 with `C = 1`") and the proof of Corollary 8.8 (liminf, limsup).

Route. Let `E` be the induced-state correspondence of `lemma_7_3_of_original`. If
`rdist(σ,σ') < (4N)⁻¹`, the joint action probabilities are multiplicatively close, so the induced
transition probabilities and the labelled masses have the same support under `E`
(`labelledMass_mul_bounds`). Hence `E` maps edges to edges, reachability to reachability and
BSCCs to BSCCs (`reachable_equiv_iff`, `isBSCC_equiv_iff`), and the component labels of
corresponding BSCCs agree. The auxiliary rewards of `σ'`, pulled back along `E`, are therefore
exactly those of `σ` (`tailChain_r_equiv`). Only the transitions change, and Lemma 7.9 on the
shifted chains gives `8 n δ Cv` (step A of `lemma_7_3_of_original`), where `Cv` bounds the
component values.
-/

@[expose] public section

namespace FMS.Sec8

open FMS FMS.Sec7 MeasureTheory Finset

/-! ### Reachability and BSCCs along a closed embedding -/

section Embed

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {M : MarkovChain S} {M' : MarkovChain T} {F : S → T}

/-- `F` maps the edges of `M` exactly onto the edges of `M'` between image states, and no edge
of `M'` leaves the image. -/
structure ClosedEmbedding (M : MarkovChain S) (M' : MarkovChain T) (F : S → T) : Prop where
  inj : Function.Injective F
  edge : ∀ x y, M.Edge x y ↔ M'.Edge (F x) (F y)
  closed : ∀ x t, M'.Edge (F x) t → ∃ y, t = F y

theorem ClosedEmbedding.reachable_image (hF : ClosedEmbedding M M' F) {x : S} {t : T}
    (h : M'.Reachable (F x) t) : ∃ y, t = F y ∧ M.Reachable x y := by
  induction h with
  | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨y, rfl, hxy⟩ := ih
    obtain ⟨z, rfl⟩ := hF.closed y _ hst
    exact ⟨z, rfl, hxy.tail ((hF.edge y z).2 hst)⟩

theorem ClosedEmbedding.reachable_iff (hF : ClosedEmbedding M M' F) (x y : S) :
    M.Reachable x y ↔ M'.Reachable (F x) (F y) := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih => exact ih.tail ((hF.edge _ _).1 hyz)
  · intro h
    obtain ⟨z, hz, hxz⟩ := hF.reachable_image h
    rw [hF.inj hz]; exact hxz

theorem ClosedEmbedding.isBSCC_preimage (hF : ClosedEmbedding M M' F) {C' : Set T}
    (hC' : M'.IsBSCC C') {x : S} (hx : F x ∈ C') : M.IsBSCC (F ⁻¹' C') :=
  ⟨⟨x, hx⟩, fun a ha b hab => hC'.2.1 _ ha _ ((hF.edge a b).1 hab),
    fun a ha b hb => (hF.reachable_iff a b).2 (hC'.2.2 _ ha _ hb)⟩

theorem ClosedEmbedding.isBSCC_image (hF : ClosedEmbedding M M' F) {C : Set S}
    (hC : M.IsBSCC C) : M'.IsBSCC (F '' C) := by
  refine ⟨hC.1.image F, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ t hat
    obtain ⟨b, rfl⟩ := hF.closed a t hat
    exact ⟨b, hC.2.1 a ha b ((hF.edge a b).2 hat), rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hF.reachable_iff a b).1 (hC.2.2 a ha b hb)

theorem ClosedEmbedding.mem_range_of_isBSCC (hF : ClosedEmbedding M M' F) {C' : Set T}
    (hC' : M'.IsBSCC C') {x : S} (hx : F x ∈ C') {t : T} (ht : t ∈ C') : ∃ y, t = F y := by
  obtain ⟨y, hy, -⟩ := hF.reachable_image (hC'.2.2 _ hx _ ht)
  exact ⟨y, hy⟩

theorem ClosedEmbedding.of_equiv (E : S ≃ T) (h : ∀ x y, M.Edge x y ↔ M'.Edge (E x) (E y)) :
    ClosedEmbedding M M' E :=
  ⟨E.injective, h, fun _ t _ => ⟨E.symm t, by simp⟩⟩

end Embed

/-! ### Labelled masses under a close profile -/

section Game

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig] (G : Game k S A Sig)

omit [DecidableEq S] [DecidableEq Sig] in
theorem labelledMass_mul_bounds (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem)
    {η : ℝ} (hη : 0 ≤ η) (hδ : profileRdist σ σ' e ≤ ENNReal.ofReal η)
    (X Y : G.InducedState σ) (r : Fin k → G.rewards) :
    G.labelledMass σ' (inducedEquiv G σ σ' e X) (inducedEquiv G σ σ' e Y) r ≤
        (1 + η) * G.labelledMass σ X Y r ∧
      G.labelledMass σ X Y r ≤
        (1 + η) * G.labelledMass σ' (inducedEquiv G σ σ' e X) (inducedEquiv G σ σ' e Y) r := by
  have hJ : ∀ a, Game.jointProb σ' (fun j => e j (X.2.1 j)) X.2.2 a (fun j => e j (Y.2.1 j)) ≤
        (1 + η) * Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ∧
      Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ≤
        (1 + η) * Game.jointProb σ' (fun j => e j (X.2.1 j)) X.2.2 a (fun j => e j (Y.2.1 j)) := by
    intro a
    refine mul_bounds_of_rdist_le (Game.jointProb_nonneg _ _ _ _ _)
      (Game.jointProb_nonneg _ _ _ _ _) hη (le_trans ?_ hδ)
    unfold profileRdist
    exact le_iSup_of_le X.2.1 <| le_iSup_of_le X.2.2 <| le_iSup_of_le a <|
      le_iSup_of_le Y.2.1 le_rfl
  have hT : ∀ a, 0 ≤ G.trans X.1 a (r, Y.2.2, Y.1) := fun a => (G.trans _ _).nonneg _
  unfold Game.labelledMass
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ a).1 (hT a)
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ a).2 (hT a)

omit [DecidableEq S] [DecidableEq Sig] in
theorem labelledMass_nonneg' (σ : FMProfile k A Sig) (X Y : G.InducedState σ)
    (r : Fin k → G.rewards) : 0 ≤ G.labelledMass σ X Y r :=
  sum_nonneg fun a _ => mul_nonneg (Game.jointProb_nonneg _ _ _ _ _) ((G.trans _ _).nonneg _)

theorem pos_iff_of_mul_bounds {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (h1 : y ≤ (1 + η) * x) (h2 : x ≤ (1 + η) * y) : 0 < x ↔ 0 < y := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

/-- **Auxiliary rewards along a closed embedding** of induced chains that preserves the support
of the labelled masses: the auxiliary rewards of `σ'` at image states are those of `σ`. -/
theorem tailChain_r_map (σ σ' : FMProfile k A Sig) (F : G.InducedState σ → G.InducedState σ')
    (i : Fin k) (hF : ClosedEmbedding (G.inducedChain σ i) (G.inducedChain σ' i) F)
    (hlab : ∀ x y r, 0 < G.labelledMass σ x y r ↔ 0 < G.labelledMass σ' (F x) (F y) r)
    (value : Finset (Fin k → G.rewards) → ℝ) (X Y : G.InducedState σ) :
    (G.tailChain σ' i value).r (F X) (F Y) = (G.tailChain σ i value).r X Y := by
  classical
  set M := G.inducedChain σ i with hM
  set M' := G.inducedChain σ' i with hM'
  have hbscc : ∀ x y, (∃ C, M.IsBSCC C ∧ x ∈ C ∧ y ∈ C) ↔
      (∃ C', M'.IsBSCC C' ∧ F x ∈ C' ∧ F y ∈ C') := by
    intro x y
    constructor
    · rintro ⟨C, hC, hx, hy⟩
      exact ⟨F '' C, hF.isBSCC_image hC, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    · rintro ⟨C', hC', hx, hy⟩
      exact ⟨F ⁻¹' C', hF.isBSCC_preimage hC' hx, hx, hy⟩
  unfold Game.tailChain
  dsimp only
  by_cases h : M.Edge X Y ∧ ∃ C, M.IsBSCC C ∧ X ∈ C ∧ Y ∈ C
  · have h' : M'.Edge (F X) (F Y) ∧ ∃ C', M'.IsBSCC C' ∧ F X ∈ C' ∧ F Y ∈ C' :=
      ⟨(hF.edge X Y).1 h.1, (hbscc X Y).1 h.2⟩
    rw [dif_pos h, dif_pos h']
    congr 1
    obtain ⟨hC, hXC, -⟩ := Classical.choose_spec h.2
    obtain ⟨hC', hXC', -⟩ := Classical.choose_spec h'.2
    set C := Classical.choose h.2
    set C' := Classical.choose h'.2
    have hpre : F ⁻¹' C' = C :=
      M.eq_of_isBSCC_of_mem (hF.isBSCC_preimage hC' hXC') hC hXC' hXC
    unfold Game.componentLabels
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x', hx', y', hy', hpos⟩
      obtain ⟨x, rfl⟩ := hF.mem_range_of_isBSCC hC' hXC' hx'
      obtain ⟨y, rfl⟩ := hF.mem_range_of_isBSCC hC' hXC' hy'
      refine ⟨x, ?_, y, ?_, (hlab x y r).2 hpos⟩
      · rw [← hpre]; exact hx'
      · rw [← hpre]; exact hy'
    · rintro ⟨x, hx, y, hy, hpos⟩
      refine ⟨F x, ?_, F y, ?_, (hlab x y r).1 hpos⟩
      · rw [← hpre] at hx; exact hx
      · rw [← hpre] at hy; exact hy
  · have h' : ¬ (M'.Edge (F X) (F Y) ∧ ∃ C', M'.IsBSCC C' ∧ F X ∈ C' ∧ F Y ∈ C') := by
      rintro ⟨h1, h2⟩; exact h ⟨(hF.edge X Y).2 h1, (hbscc X Y).2 h2⟩
    rw [dif_neg h, dif_neg h']

/-- Under a close profile, the pulled-back auxiliary rewards are those of the original profile. -/
theorem tailChain_r_equiv (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem)
    {η : ℝ} (hη : 0 ≤ η) (hδ : profileRdist σ σ' e ≤ ENNReal.ofReal η) (i : Fin k)
    (value : Finset (Fin k → G.rewards) → ℝ) (X Y : G.InducedState σ) :
    (G.tailChain σ' i value).r (inducedEquiv G σ σ' e X) (inducedEquiv G σ σ' e Y) =
      (G.tailChain σ i value).r X Y := by
  set E := inducedEquiv G σ σ' e with hE
  have hedge : ∀ x y, (G.inducedChain σ i).Edge x y ↔ (G.inducedChain σ' i).Edge (E x) (E y) :=
    fun x y => pos_iff_of_mul_bounds (G.inducedProb_nonneg σ x y)
      (G.inducedProb_nonneg σ' (E x) (E y)) hη
      (inducedProb_mul_bounds G σ σ' e hη hδ x y).1 (inducedProb_mul_bounds G σ σ' e hη hδ x y).2
  have hlab : ∀ x y r, 0 < G.labelledMass σ x y r ↔ 0 < G.labelledMass σ' (E x) (E y) r :=
    fun x y r => pos_iff_of_mul_bounds (labelledMass_nonneg' G σ x y r)
      (labelledMass_nonneg' G σ' _ _ r) hη (labelledMass_mul_bounds G σ σ' e hη hδ x y r).1
      (labelledMass_mul_bounds G σ σ' e hη hδ x y r).2
  exact tailChain_r_map G σ σ' E i (ClosedEmbedding.of_equiv E hedge) hlab value X Y

theorem abs_tailChain_r_le (σ : FMProfile k A Sig) (i : Fin k)
    {value : Finset (Fin k → G.rewards) → ℝ} {Cv : ℝ} (hC : 0 ≤ Cv)
    (hval : ∀ l, |value l| ≤ Cv) (X Y : G.InducedState σ) :
    |(G.tailChain σ i value).r X Y| ≤ Cv := by
  classical
  unfold Game.tailChain
  dsimp only
  split_ifs
  · exact hval _
  · simpa using hC

end Game

/-- **Tail payoffs are invariant under simulations** (as `payoff_eq_of_simulation`). -/
theorem tailPayoff_eq_of_simulation {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype Sig] [DecidableEq Sig] (G : Game k S A Sig) {σ σ' : FMProfile k A Sig}
    (e : ∀ j, FMS.Sec6.Simulation (σ j) (σ' j)) (i : Fin k)
    (value : Finset (Fin k → G.rewards) → ℝ) :
    G.tailPayoff σ' i value = G.tailPayoff σ i value := by
  classical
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
  have hlabm (X Y : G.InducedState σ) (r : Fin k → G.rewards) :
      G.labelledMass σ' (F X) (F Y) r = G.labelledMass σ X Y r := by
    unfold Game.labelledMass
    simp only [hJ]; rfl
  have hclosed : ClosedEmbedding (G.inducedChain σ i) (G.inducedChain σ' i) F := by
    refine ⟨hF, fun x y => ?_, fun x t ht => ?_⟩
    · change 0 < G.inducedProb σ x y ↔ 0 < G.inducedProb σ' (F x) (F y)
      rw [hP]
    · by_contra hn
      push Not at hn
      have := FMS.Sec6.P_eq_zero_of_not_mem_range (G.inducedChain σ i) (G.inducedChain σ' i) F hF
        hP x (s := t) (by rintro ⟨y, rfl⟩; exact hn y rfl)
      have ht' : 0 < (G.inducedChain σ' i).P (F x) t := ht
      rw [this] at ht'
      exact lt_irrefl _ ht'
  have hinit : F (G.initState σ) = G.initState σ' :=
    Prod.ext rfl (Prod.ext (funext fun j => (e j).init) rfl)
  unfold Game.tailPayoff
  rw [← hinit]
  refine FMS.Sec6.expectedMPR_map (G.tailChain σ i value) (G.tailChain σ' i value) F hF hP
    (fun X Y => tailChain_r_map G σ σ' F i hclosed (fun x y r => by rw [hlabm]) value X Y)
    (fun X Y => ?_) _
  change (if 0 < G.inducedProb σ' (F X) (F Y) then (1 : ℝ) else 0) =
    if 0 < G.inducedProb σ X Y then 1 else 0
  rw [hP]

/-- **Lemma 7.3 for tail payoffs**: the tail payoff with component values bounded by `Cv`
changes by at most `9 N δ Cv` under a profile perturbation `δ < (4N)⁻¹`. -/
theorem tail_solan {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] [DecidableEq Sig] (G : Game k S A Sig) (b : Fin k → ℕ)
    (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem)
    (value : Finset (Fin k → G.rewards) → ℝ) {Cv : ℝ} (hC : 0 ≤ Cv)
    (hval : ∀ l, |value l| ≤ Cv) (hb : σ ∈ boundedProfiles b)
    (he0 : ∀ j, e j (σ j).m₀ = (σ' j).m₀)
    (hlt : profileRdist σ σ' e <
      ((4 * (Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j) : ℕ) : ENNReal)⁻¹) (i : Fin k) :
    |G.tailPayoff σ' i value - G.tailPayoff σ i value| ≤
      9 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
        (profileRdist σ σ' e).toReal * Cv := by
  set N := Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j with hN
  have htop : profileRdist σ σ' e ≠ ⊤ := hlt.ne_top
  obtain ⟨η, hη0, hδη⟩ : ∃ η : ℝ, 0 ≤ η ∧ profileRdist σ σ' e = ENNReal.ofReal η :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  rw [hδη, ENNReal.toReal_ofReal hη0]
  set E := inducedEquiv G σ σ' e with hE
  have hbnd := inducedProb_mul_bounds G σ σ' e hη0 hδη.le
  have hsupp : ∀ X Y, 0 < G.inducedProb σ X Y ↔ 0 < G.inducedProb σ' (E X) (E Y) := fun X Y =>
    pos_iff_of_mul_bounds (G.inducedProb_nonneg σ X Y) (G.inducedProb_nonneg σ' (E X) (E Y)) hη0
      (hbnd X Y).1 (hbnd X Y).2
  let M1 := G.tailChain σ i value
  let M2 := pullChain (G.tailChain σ' i value) E
  have hd1 : ∀ X Y, 0 < M1.P X Y → M1.d X Y = 1 := fun X Y h => G.inducedChain_d_of_pos σ i h
  have hd2 : ∀ X Y, 0 < M1.P X Y → M2.d X Y = 1 := fun X Y h =>
    G.inducedChain_d_of_pos σ' i ((hsupp X Y).1 h)
  have hr12 : ∀ X Y, M2.r X Y = M1.r X Y := fun X Y => tailChain_r_equiv G σ σ' e hη0 hδη.le i
    value X Y
  have hr1 : ∀ X Y, |M1.r X Y| ≤ Cv := fun X Y => abs_tailChain_r_le G σ i hC hval X Y
  set n := Fintype.card (G.InducedState σ) with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨G.initState σ⟩
  have hnN : n ≤ N := by
    change Fintype.card (S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig)) ≤
      Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
    have : ∏ j, Fintype.card (σ j).Mem ≤ ∏ j, b j := Finset.prod_le_prod fun j _ => hb j
    calc Fintype.card S * ((∏ j, Fintype.card (σ j).Mem) * Fintype.card Sig ^ k)
        = Fintype.card S * Fintype.card Sig ^ k * ∏ j, Fintype.card (σ j).Mem := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have hηN : η < ((4 * N : ℕ) : ℝ)⁻¹ := by
    have h4 : ((4 * N : ℕ) : ENNReal)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega : 4 * N ≠ 0))
    have := ENNReal.toReal_strict_mono h4 hlt
    rwa [hδη, ENNReal.toReal_ofReal hη0, ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
  have hηn : η ≤ ((4 * n : ℕ) : ℝ)⁻¹ :=
    hηN.le.trans (inv_anti₀ (by exact_mod_cast (by omega : 0 < 4 * n))
      (by exact_mod_cast (by omega : 4 * n ≤ 4 * N)))
  set s := G.initState σ
  have hA : ∀ c : ℝ, Cv < c →
      |M2.expectedMPR s - M1.expectedMPR s| ≤ 4 * n * η * (Cv + c) := by
    intro c hc
    have h := lemma_7_9 (G.InducedState σ) (shiftChain M1 c) (shiftChain M2 c)
      η.toNNReal (Cv + c) (fun X Y => hsupp X Y) ?_ ?_ ?_ ?_ s
    · rw [expectedMPR_shiftChain, expectedMPR_shiftChain, Real.coe_toNNReal _ hη0] at h
      convert h using 2; ring
    · intro X Y hXY
      refine ⟨?_, ?_, ?_⟩
      · show M1.r X Y + c * M1.d X Y = M2.r X Y + c * M2.d X Y
        rw [hr12, hd1 X Y hXY, hd2 X Y hXY]
      · show M1.d X Y = M2.d X Y
        rw [hd1 X Y hXY, hd2 X Y hXY]
      · show 0 < M1.r X Y + c * M1.d X Y
        rw [hd1 X Y hXY]
        have := hr1 X Y
        rw [abs_le] at this
        linarith
    · intro X Y _
      exact rdist_le_of_mul_bounds (G.inducedProb_nonneg σ X Y)
        (G.inducedProb_nonneg σ' (E X) (E Y)) hη0 (hbnd X Y).1 (hbnd X Y).2
    · rw [Real.coe_toNNReal _ hη0]; exact hηn
    · intro X Y hXY
      show (M1.r X Y + c * M1.d X Y) / M1.d X Y ≤ Cv + c
      rw [hd1 X Y hXY, div_one]
      have := hr1 X Y
      rw [abs_le] at this
      linarith
  have hA' : |M2.expectedMPR s - M1.expectedMPR s| ≤ 8 * n * η * Cv := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK : 0 ≤ 4 * (n : ℝ) * η := by positivity
    set t := ε / (4 * n * η + 1) with ht
    have ht0 : 0 < t := by positivity
    have hKt : 4 * n * η * t ≤ ε := by
      rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have := hA (Cv + t) (by linarith)
    have e1 : 4 * (n : ℝ) * η * (Cv + (Cv + t)) = 8 * n * η * Cv + 4 * n * η * t := by ring
    linarith
  have hE0 : E s = G.initState σ' := Prod.ext rfl (Prod.ext (funext fun j => he0 j) rfl)
  have hpay' : G.tailPayoff σ' i value = M2.expectedMPR s := by
    unfold Game.tailPayoff
    rw [← hE0]
    exact FMS.Sec6.expectedMPR_map M2 (G.tailChain σ' i value) E E.injective (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) s
  have hpay : G.tailPayoff σ i value = M1.expectedMPR s := rfl
  rw [hpay', hpay]
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hX : 0 ≤ η * Cv := mul_nonneg hη0 hC
  refine hA'.trans ?_
  push_cast
  nlinarith [mul_nonneg hX (sub_nonneg.2 hnN'), mul_nonneg hX (show (0:ℝ) ≤ N by positivity)]

end FMS.Sec8

end
