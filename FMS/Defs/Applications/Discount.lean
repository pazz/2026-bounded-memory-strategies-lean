module

public import FMS.Defs.Applications.Observed

/-! # Discounted games, the Shapley equations and geometric absorption -/

@[expose] public section

open Filter

namespace FMS.ObservedGame

variable {k : ℕ} {X U L : Type*} [Fintype X] [Fintype U] [Fintype L]

/-- View a fully observed game as a game with one shared state signal. Used to
evaluate stationary profiles with the §6/§7 infrastructure. -/
noncomputable def asStateSignalGame (G : ObservedGame k X (fun _ => U) L)
    (C : Finset ℚ) (r : X → L → X → Fin k → C) : Game k X U X where
  rewards := C
  s₀ := G.start
  sig₀ := fun _ => G.start
  trans x a := (G.trans x a).image fun (l, y) => (r x l y, fun _ => y, y)

/-- Geometric absorption with hazard d/(1+d). Keep the sampled label in the
absorbing state. Labels are suppressed on continuation edges. -/
noncomputable def absorbingDiscount {A : Fin k → Type*} [∀ i, Fintype (A i)]
    (G : ObservedGame k X A L) (d : ℝ) (hd : 0 ≤ d) :
    ObservedGame k (X ⊕ L) A (Option L) where
  start := Sum.inl G.start
  trans x a := by
    classical
    let hazard := d / (1 + d)
    have hdenom : 0 < 1 + d := by linarith
    have h₀ : 0 ≤ hazard := div_nonneg hd hdenom.le
    have h₁ : hazard ≤ 1 := (div_le_one hdenom).mpr (by linarith)
    let stop : Distr Bool :=
      ⟨fun b => if b then hazard else 1 - hazard,
        fun b => by cases b <;> simp [h₀, sub_nonneg.mpr h₁],
        by rw [Fintype.sum_bool]; simp⟩
    exact match x with
    | .inl s => (G.trans s a).mix fun (l, y) =>
      stop.image fun b => if b then (some l, .inr l) else (none, .inl y)
    | .inr l => Distr.dirac (some l, .inr l)

/-- Keep the last observed label in the state. For Secchi the label supplies the
state reward. For an encoded reduction, distinct edge tags also keep coefficients
separate when an objective ignores part of the original outcome. -/
noncomputable def rememberLabel {A : Fin k → Type*} [∀ i, Fintype (A i)]
    (G : ObservedGame k X A L) : ObservedGame k (X × Option L) A L where
  start := (G.start, none)
  trans x a := (G.trans x.1 a).image fun (l, y) => (l, (y, some l))

/-- Swap the players of a two-player game. The scalar payoff is transformed separately. -/
def swapPlayers (G : ObservedGame 2 X (fun _ => U) L) :
    ObservedGame 2 X (fun _ => U) L where
  start := G.start
  trans x a := G.trans x (fun i => a i.rev)

variable (G : ObservedGame 2 X (fun _ => U) L)

/-- Expected one-step reward plus discounted continuation, as in Shapley's matrix. -/
noncomputable def discountedMatrix (discount : ℝ) (r : L → ℝ) (v : X → ℝ)
    (x : X) (a : Fin 2 → U) : ℝ :=
  ∑ z : L × X, G.trans x a z * (discount * r z.1 + (1 - discount) * v z.2)

noncomputable def mixedMatrix (matrix : (Fin 2 → U) → ℝ) (p q : Distr U) : ℝ :=
  ∑ a : Fin 2 → U, p (a 0) * q (a 1) * matrix a

/-- At each state the matrix has value v(x), witnessed by a saddle pair of mixed rows. -/
def IsDiscountFixedPoint (discount : ℝ) (r : L → ℝ) (v : X → ℝ) : Prop :=
  ∀ x, ∃ p q : Distr U,
    (∀ q', v x ≤ mixedMatrix (G.discountedMatrix discount r v x) p q') ∧
    (∀ p', mixedMatrix (G.discountedMatrix discount r v x) p' q ≤ v x)

/-- The expanded rational game has small state marginals and expected stage rewards.
These are the data of the Gillette game in HKMT's bound. -/
def HasExpandedBits (r : L → ℝ) (bits : ℕ) : Prop :=
  let small (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits
  ∀ x a, (∀ y, small (∑ l, G.trans x a (l, y))) ∧
    small (∑ z : L × X, G.trans x a z * r z.1)

end FMS.ObservedGame

end
