module

public import FMS.Sec8.BlockSentence

@[expose] public section

namespace FMS.Sec8

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

namespace GNash

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} {θ ε : InputNumber}
  {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}

/-- A bounded equilibrium supplies the existential witnesses of the Nash sentence. -/
theorem nash_complete (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) (hb : ∀ i, 0 < b i)
    {σ : FMProfile k (Fin actions) (Fin signals)}
    (hNE : IsEpsNashWrtPayoff pay (boundedProfiles b)
      (ε.value : ℝ) σ) :
    Sentence.realize (G.nashSentenceWith b P θ ε) := by
  classical
  obtain ⟨hσ, hdevs⟩ := hNE
  have hC := exFO_constants k states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨-, -, -, hext⟩ := hC.2.1 cc hcc
  let xv := encodeBoundedProfile σ hσ
  obtain ⟨hx, -⟩ := (lemma_6_1_profile k signals actions b).2.2 σ hσ
  have hstrat (i : Fin k) : (strat signals (b i) actions).realize
      (fun j => xv (profileIndex b ⟨i, j⟩)) :=
    (NashLayout.block_encodeBoundedProfile hσ i) ▸ realize_encodePadded _ _
  let σd := decodeProfileAssignment xv hx
  have hsimd (i : Fin k) : Simulation (σ i) (σd i) :=
    (simulationPadded (σ i) _ (realize_encodePadded _ _)).congrRight
      (decodeProfileAssignment_apply xv hx i (NashLayout.block_encodeBoundedProfile hσ i) _).symm
  have hpayd (i : Fin k) : pay σd i = pay σ i := hsim σ σd hsimd i
  have hcomp := fun i => hB.complete (decisionNumbers θ ε) hb i xI (yI i) (wI i) cI xv hx
  choose wv hwv using hcomp
  let exv : Fin (Ew G b P θ ε) → ℝ := Fin.append cc (Fin.append xv (fun q =>
    (Fin.append (fun _ : Fin 1 => pay σd (finProdFinEquiv.symm q).1)
      (wv (finProdFinEquiv.symm q).1)) (finProdFinEquiv.symm q).2))
  have hslot (i : Fin k) (r) : exv (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (i, r)))) =
      Fin.append (fun _ : Fin 1 => pay σd i) (wv i) r := by
    simp only [exv, Fin.append_right, Equiv.symm_apply_apply]
  rw [nashSentenceWith_eq G b P θ ε hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix hb _).mpr ⟨?_, fun a => ⟨?_, ?_, ?_⟩⟩⟩
  · convert hcc using 1; funext j; simp [exv]
  · convert hstrat a using 1; funext j; simp [exv, xv]
  · refine hwv a _ (fun r => by simp only [wI, V_slot, hslot, Fin.append_right])
      (fun i l => by simp [exv, xv])
      (by convert hcc using 1; funext j; simp [exv])
      (by simp only [yI, V_slot, hslot, Fin.append_left]; rfl)
  · rintro ⟨hu, hpay'⟩
    let V := Fin.append exv unv
    let blk : (l : Fin k) → Fin (stratWidth signals (b l) actions) → ℝ :=
      Function.update (fun l r => xv (profileIndex b ⟨l, r⟩)) a (V ∘ uI a)
    have hblk (l : Fin k) : (strat signals (b l) actions).realize (blk l) := by
      by_cases hl : l = a
      · subst hl; simpa [blk] using hu
      · simpa [blk, hl] using hstrat l
    have hxd : (stratProfile signals actions b).realize (ofBlocks blk) := realize_ofBlocks blk hblk
    have hy := hB.sound (decisionNumbers θ ε) hb a
      (Function.update xI a (uI a)) (uyI a) (uwI a) cI V (ofBlocks blk) hxd
      (fun l r => by
        by_cases hl : l = a
        · subst hl
          rw [Function.update_self]
          rw [ofBlocks_apply]
          simp [blk, V]
        · rw [Function.update_of_ne hl]
          rw [ofBlocks_apply]
          simp [blk, hl, V, exv, xv])
      (by convert hcc using 1; funext j; simp [V, exv]) hpay'
    let τ := decodeStrategy (V ∘ uI a) hu
    let σ' := Function.update σ a τ
    have hσ' : σ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = a
      · subst hl
        change Fintype.card (Function.update σ l τ l).Mem ≤ b l
        rw [Function.update_self]
        change Fintype.card (Fin (b l)) ≤ b l
        simp
      · simpa [σ', Function.update_of_ne hl] using hσ l
    have hNEa := hdevs σ' hσ' a (fun l hl => Function.update_of_ne hl _ _)
    have hsim' (l : Fin k) : Nonempty (Simulation (σ' l)
        (decodeProfileAssignment (ofBlocks blk) hxd l)) := by
      by_cases hl : l = a
      · subst hl
        refine ⟨Simulation.ofEq ?_⟩
        show Function.update σ l τ l = _
        rw [Function.update_self]
        exact (decodeProfileAssignment_apply _ hxd l
          (funext fun r => by simp [ofBlocks_apply, blk]; rfl) hu).symm
      · refine ⟨Simulation.congrLeft (Function.update_of_ne hl _ _)
          ((hsimd l).congrRight ?_)⟩
        exact (decodeProfileAssignment_apply xv hx l rfl (hstrat l)).trans
          (decodeProfileAssignment_apply _ hxd l
            (funext fun r => by simp [ofBlocks_apply, blk, hl]) (hstrat l)).symm
    have hpay : pay (decodeProfileAssignment (ofBlocks blk) hxd) a =
        pay σ' a := hsim σ' _ (fun l => (hsim' l).some) a
    have h2 : V (yI a) = pay σ a := by
      rw [← hpayd a]; simp only [V, yI, V_slot, hslot, Fin.append_left]
    have h3 : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (uyI a) ≤ V (yI a) + V (cI (G.extraIndex (decisionNumbers θ ε) 1))
    rw [hy, hpay, h2, h3]
    exact hNEa

/-- The Nash sentence for any correct, simulation-invariant payoff block. -/
theorem blockNash_iff (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) :
    Sentence.realize (G.nashSentenceWith b P θ ε) ↔
      ∃ σ, IsEpsNashWrtPayoff pay (boundedProfiles b) (ε.value : ℝ) σ := by
  by_cases hb : ∀ i, 0 < b i
  · rw [nashSentenceWith_eq G b P θ ε hb, realize_existsForall]
    constructor
    · rintro ⟨exv, hexv⟩
      obtain ⟨σ, hσ, -⟩ := nash_sound_small_with hv hB hsim hb exv hexv
      exact ⟨σ, hσ⟩
    · rintro ⟨σ, hσ⟩
      have h := nash_complete hv hB hsim hb hσ (θ := θ)
      rwa [nashSentenceWith_eq G b P θ ε hb, realize_existsForall] at h
  · rw [GameInput.nashSentenceWith, dite_eq_right hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨σ, h⟩ => absurd h.1 (not_bounded_of_zero hb σ)⟩

end GNash

namespace GThr

open ThrLayout (blocks2 realize_blocks2 decode_blocks2_zero decode_blocks2_one pair_bounded)

variable {states actions signals rewards entries : ℕ}
  {G : GameInput 2 states actions signals rewards entries} {b : Fin 2 → ℕ}
  {P : G.PayoffBlock b} {θ ε : InputNumber}
  {pay : FMProfile 2 (Fin actions) (Fin signals) → Fin 2 → ℝ}

/-- A bounded achieving strategy supplies the existential witnesses of the threshold sentence. -/
theorem thr_complete (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) (hb : ∀ i, 0 < b i)
    {τ : FMStrategy (Fin actions) (Fin signals)}
    (hach : EpsAchievesWrtPayoff pay (boundedProfiles b)
      (ε.value : ℝ) (θ.value : ℝ) τ) :
    Sentence.realize (G.thresholdSentenceWith b P θ ε) := by
  classical
  obtain ⟨⟨π₀, hπ₀⟩, hall⟩ := hach
  have hτ : τ ∈ boundedStrategies (b 0) := hπ₀ 0
  have hC := exFO_constants 2 states actions signals rewards entries 2 G (decisionNumbers θ ε) hv
  obtain ⟨cc, hcc, -⟩ := hC.1
  obtain ⟨-, -, -, hext⟩ := hC.2.1 cc hcc
  let label := initialLabelOfBound τ hτ
  let enc := encodePadded τ label
  have henc : (strat signals (b 0) actions).realize enc := realize_encodePadded _ _
  let exv : Fin (Ew G b θ ε) → ℝ := Fin.append cc enc
  rw [thresholdSentenceWith_eq G b P θ ε hb, realize_existsForall]
  refine ⟨exv, fun unv => (realize_matrix hb _).mpr ⟨?_, ?_, ?_⟩⟩
  · convert hcc using 1; funext j; simp [exv]
  · convert henc using 1; funext j; simp [exv]
  · rintro ⟨hu, hpay'⟩
    let V := Fin.append exv unv
    have hV0 : (V ∘ x₀) = enc := by funext j; simp [V, exv]
    have hu₀ : (strat signals (b 0) actions).realize (V ∘ x₀) := hV0 ▸ henc
    have hxd := realize_blocks2 hu₀ hu
    have hy := hB.sound (decisionNumbers θ ε) hb 0 xI yI wI cI V _ hxd
      (V_xI V) (by convert hcc using 1; funext j; simp [V, exv]) hpay'
    let π := decodeStrategy (V ∘ x₁) hu
    have hπ : π ∈ boundedStrategies (b 1) := by change Fintype.card (Fin (b 1)) ≤ b 1; simp
    have hle := hall π (pair_bounded hτ hπ)
    have hsim' (l : Fin 2) : Nonempty (Simulation (![τ, π] l)
        (decodeProfileAssignment _ hxd l)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) l
      · refine ⟨(simulationPadded τ label henc).congrRight ?_⟩
        rw [decode_blocks2_zero hu₀ hxd]
        exact decodeStrategy_congr hV0.symm _ _
      · exact ⟨Simulation.ofEq (decode_blocks2_one hu hxd).symm⟩
    have hpay := hsim ![τ, π] _ (fun l => (hsim' l).some) 0
    have hθ : V (cI (G.extraIndex (decisionNumbers θ ε) 0)) = (θ.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 0
    have hε : V (cI (G.extraIndex (decisionNumbers θ ε) 1)) = (ε.value : ℝ) := by
      simp only [V, V_cI]; simp [exv]; exact hext 1
    change V (cI _) - V (cI _) ≤ V yI
    rw [hθ, hε, hy, hpay]
    exact hle

/-- The threshold sentence for any correct, simulation-invariant payoff block. -/
theorem blockThr_iff (hv : G.Valid) (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) :
    Sentence.realize (G.thresholdSentenceWith b P θ ε) ↔
      ∃ τ, EpsAchievesWrtPayoff pay (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ := by
  by_cases hb : ∀ i, 0 < b i
  · rw [thresholdSentenceWith_eq G b P θ ε hb, realize_existsForall]
    constructor
    · rintro ⟨exv, hexv⟩
      obtain ⟨τ, hτ, -⟩ := thr_sound_small_with hv hB hsim hb exv hexv
      exact ⟨τ, hτ⟩
    · rintro ⟨τ, hτ⟩
      have h := thr_complete hv hB hsim hb hτ
      rwa [thresholdSentenceWith_eq G b P θ ε hb, realize_existsForall] at h
  · rw [GameInput.thresholdSentenceWith, dite_eq_right hb]
    exact ⟨fun h => absurd h realize_existsForall_falsity,
      fun ⟨τ, ⟨π, h⟩, _⟩ => absurd h (not_bounded_of_zero hb _)⟩

end GThr

end FMS.Sec8

end
