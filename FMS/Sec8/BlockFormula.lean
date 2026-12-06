module

public import FMS.Sec8.BlockSentence

@[expose] public section

namespace FMS.Sec8

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

theorem BlockCorrect.payoffMatrixWith_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {b : Fin k → ℕ} {P : G.PayoffBlock b}
    {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}
    (hB : BlockCorrect G b P pay)
    (numbers : Fin extra → InputNumber) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ)
    (c : Fin (G.constantWidth numbers) → ℝ) (hc : (G.constantMatrix numbers).realize c) :
    (∃ w, (G.payoffMatrixWith numbers b P hb i).realize
        (G.payoffAssignmentWith numbers b P x y w c)) ↔
      y = pay (decodeProfileAssignment x hx) i := by
  let Wd := G.payoffWidthWith numbers b P
  let TW := P.width
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin Wd :=
    Fin.castAdd _ (profileIndex b ⟨j, l⟩)
  let yI : Fin Wd := Fin.natAdd (profileWidth signals actions b) (Fin.castAdd _ (0 : Fin 1))
  let wI (j : Fin TW) : Fin Wd :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.castAdd _ j))
  let cI (j : Fin (G.constantWidth numbers)) : Fin Wd :=
    Fin.natAdd (profileWidth signals actions b) (Fin.natAdd 1 (Fin.natAdd _ j))
  have hV (w : Fin TW → ℝ) :
      let V := G.payoffAssignmentWith numbers b P x y w c
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧ (∀ j, V (wI j) = w j) ∧
        (∀ j, V (cI j) = c j) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [GameInput.payoffAssignmentWith, xI, yI, wI, cI, Fin.append_left, Fin.append_right]
  change (∃ w, (P.constraints numbers hb i xI yI wI cI).realize
    (G.payoffAssignmentWith numbers b P x y w c)) ↔ _
  have hc' (w : Fin TW → ℝ) :
      (G.constantMatrix numbers).realize (G.payoffAssignmentWith numbers b P x y w c ∘ cI) := by
    rwa [show G.payoffAssignmentWith numbers b P x y w c ∘ cI = c from funext (hV w).2.2.2]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hx', hy, -, -⟩ := hV w
    rw [← hy]
    exact hB.sound numbers hb i xI yI wI cI _ x hx hx' (hc' w) hw
  · intro hy
    obtain ⟨wv, hwv⟩ := hB.complete numbers hb i xI yI wI cI x hx
    obtain ⟨hx', hy', hw', -⟩ := hV wv
    exact ⟨wv, hwv _ hw' hx' (hc' wv) (hy'.trans hy)⟩

/-- The value formula `∃ c⃗ w⃗, 𝒞_G(c⃗) ∧ Ψᵢ(x⃗, y, w⃗; c⃗)`. -/
theorem BlockCorrect.valueFormulaWith_iff {k states actions signals rewards entries extra : ℕ}
    {G : GameInput k states actions signals rewards entries}
    {b : Fin k → ℕ} {P : G.PayoffBlock b}
    {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}
    (hB : BlockCorrect G b P pay)
    (numbers : Fin extra → InputNumber) (hv : G.Valid) (hb : ∀ j, 0 < b j) (i : Fin k)
    (x : Fin (profileWidth signals actions b) → ℝ)
    (hx : (stratProfile signals actions b).realize x) (y : ℝ) :
    (G.valueFormulaWith numbers b P hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
      y = pay (decodeProfileAssignment x hx) i := by
  have hC := exFO_constants k states actions signals rewards entries extra G numbers hv
  let XC := profileWidth signals actions b
  let WC := P.width
  let CC := G.constantWidth numbers
  let xI (j : Fin k) (l : Fin (stratWidth signals (b j) actions)) : Fin ((XC + 1) + (CC + WC)) :=
    Fin.castAdd _ (Fin.castAdd 1 (profileIndex b ⟨j, l⟩))
  let yI : Fin ((XC + 1) + (CC + WC)) := Fin.castAdd _ (Fin.natAdd XC (0 : Fin 1))
  let cI (j : Fin CC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.castAdd WC j)
  let wI (j : Fin WC) : Fin ((XC + 1) + (CC + WC)) := Fin.natAdd (XC + 1) (Fin.natAdd CC j)
  have hV (cw : Fin (CC + WC) → ℝ) :
      let V := Fin.append (Fin.append x (fun _ : Fin 1 => y)) cw
      (∀ j l, V (xI j l) = x (profileIndex b ⟨j, l⟩)) ∧ V yI = y ∧
        (∀ j, V (wI j) = cw (Fin.natAdd CC j)) ∧ (∀ j, V (cI j) = cw (Fin.castAdd WC j)) := by
    refine ⟨fun j l => ?_, ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp [xI, yI, wI, cI, Fin.append_left] <;> erw [Fin.append_right]
  change (∃ cw : Fin (CC + WC) → ℝ,
    ((G.constantMatrix numbers).relabel cI).realize (Fin.append (Fin.append x (fun _ => y)) cw) ∧
    (P.constraints numbers hb i xI yI wI cI).realize
      (Fin.append (Fin.append x (fun _ => y)) cw)) ↔ _
  constructor
  · rintro ⟨cw, hcm, hw⟩
    obtain ⟨hx', hy, -, -⟩ := hV cw
    rw [QFMatrix.realize_relabel] at hcm
    rw [← hy]
    exact hB.sound numbers hb i xI yI wI cI _ x hx hx' hcm hw
  · intro hy
    obtain ⟨cc, hcc, -⟩ := hC.1
    obtain ⟨wv, hwv⟩ := hB.complete numbers hb i xI yI wI cI x hx
    have hc : (G.constantMatrix numbers).realize
        (Fin.append (Fin.append x (fun _ => y)) (Fin.append cc wv) ∘ cI) := by
      convert hcc using 1
      funext j
      simp only [Function.comp_apply, cI]
      erw [Fin.append_right, Fin.append_left]
    refine ⟨Fin.append cc wv, (QFMatrix.realize_relabel _ _ _).2 hc, ?_⟩
    obtain ⟨hx', hy', hw', -⟩ := hV (Fin.append cc wv)
    exact hwv _ (fun j => by rw [hw', Fin.append_right]) hx' hc (hy'.trans hy)

end FMS.Sec8

end
