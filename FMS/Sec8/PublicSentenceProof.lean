module

public import FMS.Sec8.StartFamily
public import FMS.Sec8.PublicNash
public import FMS.Defs.Applications.PublicSentence

/-!
# Correctness of the public Nash sentence (Corollary 8.2(1))

`GameInput.publicNashSentence G b ε` holds iff some initial mode vector `m` and some one-mode
profile `σ` of the public expansion form an equilibrium of the expansion family
(`PublicNash.PubNash`): the adaptation of Lemma 6.4 (`FMS/Sec6/NashSentence.lean`) to the
selectors `z_m` and to the deviator's own initial mode. Combined with `pubNash_iff` this is the
correctness part of Corollary 8.2(1).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.PublicSentence

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6 FMS.Sec8.PublicNash

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {hb : ∀ i, 0 < b i} {ε : InputNumber}


local notation "S" => publicStates k states signals b
local notation "A" => publicActions actions b
local notation "E" => G.publicNashExWidth b hb ε
local notation "U" => publicNashUnivWidth k states actions signals b

/-- The public expansion is a shared-table family. -/
theorem public_matrix_eq :
    G.publicNashMatrix b hb ε =
      StartFamily.familyMatrix (G.publicBase b hb) b hb ε
        (fun m => G.publicStart m) (fun m _ => G.publicStart m) := rfl

theorem decode_companion_matrix
    (v : Fin (0 + E) → ℝ) (h : (G.publicNashCompanion b hb ε).realize v) :
    ∀ u : Fin U → ℝ, (G.publicNashMatrix b hb ε).realize
      (Fin.append (v ∘ G.publicCompanionCoord b hb ε) u) := by
  intro u
  have hh := h u
  simp only [Formula.realize, QFMatrix.realize_relabel] at hh
  convert hh using 1
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Function.comp_apply, Fin.append_left,
      show (Fin.cast (by simp only [Nat.zero_add]) (Fin.castAdd U l) : Fin (0 + E + U)) =
        Fin.castAdd U (G.publicCompanionCoord b hb ε l) from Fin.ext rfl,
      Fin.append_left, Function.comp_apply]
  · rw [Function.comp_apply, Fin.append_right,
      show (Fin.cast (by simp only [Nat.zero_add]) (Fin.natAdd E l) : Fin (0 + E + U)) =
        Fin.natAdd (0 + E) l from Fin.ext (by simp), Fin.append_right]


/-- A satisfying existential valuation gives the chosen modes and the decoded
one-mode Nash profile. -/
theorem decode_matrix
    {g : Modes b → Game k (Fin S) (Fin A) (Fin S)} (hv : G.Valid)
    (hg : ∀ m, (G.publicInput b m).Represents (g m)) (x : Fin E → ℝ)
    (H : ∀ u : Fin U → ℝ, (G.publicNashMatrix b hb ε).realize (Fin.append x u)) :
    ∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin S)),
      σ ∈ boundedProfiles (fun _ => 1) ∧ x (G.publicSelectorCoord b hb ε m) = 1 ∧
      (∀ i s a, (σ i).act (σ i).m₀ s a = x (G.publicProfileCoord b hb ε i (actionIndex s 0 a))) ∧
      PubNash (states := states) (actions := actions) (signals := signals) (b := b) g m σ (ε.value : ℝ) := by
  rw [public_matrix_eq] at H
  exact StartFamily.decode_matrix (G := G.publicBase b hb) (b := b) (hb := hb) (ε := ε)
    (xs := fun m => G.publicStart m) (ss := fun m _ => G.publicStart m)
    (valid_publicInput G b _ hv) hg x H

/-- Sentence realization is equivalent to the existence of a one-mode expansion-family
equilibrium. -/
theorem realize_iff_family {g : Modes b → Game k (Fin S) (Fin A) (Fin S)}
    (hb : ∀ i, 0 < b i) (hv : G.Valid)
    (hg : ∀ m, (G.publicInput b m).Represents (g m)) :
    Sentence.realize (G.publicNashSentence b ε) ↔
      ∃ (m : Modes b) (σ : FMProfile k (Fin A) (Fin S)),
        σ ∈ boundedProfiles (fun _ => 1) ∧
          PubNash (states := states) (actions := actions) (signals := signals) (b := b) g m σ (ε.value : ℝ) := by
  rw [publicNashSentence, dite_eq_left hb, realize_existsForall]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, σ, hσ, -, -, hN⟩ := decode_matrix hv hg x hx
    exact ⟨m, σ, hσ, hN⟩
  · rintro ⟨m, σ, hσ, hN⟩
    rw [public_matrix_eq]
    exact StartFamily.encode_matrix (G := G.publicBase b hb) (b := b) (hb := hb) (ε := ε)
      (xs := fun m => G.publicStart m) (ss := fun m _ => G.publicStart m)
      (valid_publicInput G b _ hv) hg m σ hσ hN

end FMS.Sec8.PublicSentence

end
