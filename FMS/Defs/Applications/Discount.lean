module

public import FMS.Defs.Applications.Observed

/-! # Discounted games, the Shapley equations and geometric absorption -/

@[expose] public section

open Filter

namespace FMS.ObservedGame

variable {k : ℕ} {X U L : Type*} [Fintype X] [Fintype U] [Fintype L]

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
