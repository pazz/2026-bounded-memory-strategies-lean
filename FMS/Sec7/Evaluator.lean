module

public import FMS.Statements.Sec7.ApproxSearch
public import FMS.Statements.Sec7.ApproxMC

/-!
# The induced-chain evaluator of §7.4

Paper: the unlabelled paragraph "Evaluating an induced chain" in Section 7.4.

The evaluator `ApproxSearch.UpperPayoff` composes Lemma 7.14 (`lemma_7_14_stmt`)
at `τ = ε/12` and Lemma 7.13 (`lemma_7_13_stmt`) at error `ε/6`, and adds `ε/12`. Both
lemmas are taken as premises (they are proved in `FMS/Sec7/ApproxMC.lean` and `FMS/Sec7/InducedInput.lean`), so the two theorems here are
intermediate: `approx_evaluator_exists_of`, `approx_evaluator_sound_of`.

* Existence: every `u`- or `u'`-bit represented strategy has an encoding fitting `max u u'`
  (`exists_encoding_fits`); Lemma 7.14 builds a chain, and Lemma 7.13 approximates its value
  for the duplicate-free enumeration `Finset.univ.toList`.
* Soundness: with `w_τ` the value of the built chain, `|w_τ - w| < ε/12` (Lemma 7.14) and
  `a ∈ [w_τ, w_τ + ε/6)` (Lemma 7.13), so `a + ε/12 ∈ (w, w + ε/3)`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS FMS.FOR.ExFOR

/-- Exponent widths are monotone in the bound. -/
theorem UFloat.hasExponentBits_mono {u : ℕ} {x : UFloat u} {a b : ℕ} (hab : a ≤ b)
    (h : x.HasExponentBits a) : x.HasExponentBits b := by
  cases x with
  | zero => trivial
  | positive m e hl hu =>
    simp only [UFloat.HasExponentBits] at h ⊢
    omega

/-- A `u`-bit represented strategy has an encoding that fits every `bits ≥ u`. -/
theorem exists_encoding_fits {A Sig : Type} [Fintype A] {τ : FMStrategy A Sig} {u b bits : ℕ}
    (h : τ.IsUBitRepresented u b) (hu : u ≤ bits) :
    ∃ enc : EncodedStrategy τ, enc.Fits bits := by
  classical
  choose fa ha using h.2.1
  choose fu hu' using h.2.2
  refine ⟨⟨fun m s => ⟨u, fa m s, (ha m s).1⟩, fun m s a => ⟨u, fu m s a, (hu' m s a).1⟩⟩, ?_, ?_⟩
  · intro m s
    exact ⟨hu, fun a => UFloat.hasExponentBits_mono hu ((ha m s).2 a)⟩
  · intro m s a
    exact ⟨hu, fun n => UFloat.hasExponentBits_mono hu ((hu' m s a).2 n)⟩

/-- The evaluator produces a value (from Lemmas 7.13 and 7.14). -/
theorem approx_evaluator_exists_of (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.approx_evaluator_exists_stmt := by
  classical
  intro k states actions signals rewards entries G game b u u' ε σ j hv hanr hRep hrew hε hε2 hσ
  have henc : ∀ i, ∃ e : EncodedStrategy (σ i), e.Fits (max u u') := by
    intro i
    rcases hσ i with h | h
    · exact exists_encoding_fits h (le_max_left _ _)
    · exact exists_encoding_fits h (le_max_right _ _)
  choose enc hfit using henc
  obtain ⟨c14, e14, h14⟩ := h714 k
  obtain ⟨-, -, ⟨chain, hchain⟩, -⟩ := h14 states actions signals rewards entries G game σ enc j
    (ε / 12) hv hanr hRep hrew (by positivity) (by linarith)
  obtain ⟨c13, e13, h13⟩ := h713
  let order : List (game.InducedState σ) := Finset.univ.toList
  have complete : ∀ x, x ∈ order := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  obtain ⟨-, ⟨a, ha⟩, -⟩ := h13 (game.InducedState σ) _ chain (game.initState σ) order complete
    (ε / 6) (Finset.nodup_toList _) (by positivity) (by linarith)
  exact ⟨a.value + ε / 12, enc, chain, order, complete, a, hfit, hchain, ha, rfl⟩

/-- Every value of the evaluator lies in `[w, w + ε/3)` (from Lemmas 7.13 and 7.14). -/
theorem approx_evaluator_sound_of (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.approx_evaluator_sound_stmt := by
  classical
  intro k states actions signals rewards entries G game ε bits σ j w hv hanr hRep hrew hε hε2 hw
  obtain ⟨enc, chain, order, complete, a, -, hchain, ha, rfl⟩ := hw
  obtain ⟨c14, e14, h14⟩ := h714 k
  obtain ⟨-, -, -, h14'⟩ := h14 states actions signals rewards entries G game σ enc j
    (ε / 12) hv hanr hRep hrew (by positivity) (by linarith)
  obtain ⟨-, habs, -⟩ := h14' chain hchain
  obtain ⟨c13, e13, h13⟩ := h713
  obtain ⟨-, -, h13'⟩ := h13 (game.InducedState σ) _ chain (game.initState σ) order complete
    (ε / 6) ha.1 (by positivity) (by linarith)
  obtain ⟨hlo, hhi, -⟩ := h13' a ha
  rw [abs_lt] at habs
  push_cast at hlo hhi habs ⊢
  constructor <;> linarith

end FMS.Sec7

end
