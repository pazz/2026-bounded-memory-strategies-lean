module

public import FMS.Defs.ApproxInduced
public import FMS.Defs.Solution

/-!
# The two searches of §7.4

A fixed numerical evaluator supplies rational payoffs for the two rejection
languages. Its implementation relation composes induced-chain preprocessing
at epsilon/12, chain approximation at epsilon/6 and correction by epsilon/12.
An accepting branch is a bounded represented candidate for which the rejection
language answers negatively. Existence of such a branch is the search decision.
-/

@[expose] public section

namespace FMS.ApproxSearch

open FOR.ExFOR

variable {k states actions signals rewards entries : ℕ}

/-- The §7.4 evaluator relation, with independently encoded strategy rows. -/
def UpperPayoff (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (ε : ℚ) (bits : ℕ) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) (w : ℚ) : Prop :=
  let N := Fintype.card (game.InducedState σ)
  let B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem)
  let C := 2 * InducedApprox.maxReward G + 1
  let U := InducedApprox.outputPrecision N C (ε/12)
  let V := InducedApprox.intervalPrecision N B U C (ε/12)
  ∃ (enc : ∀ i, EncodedStrategy (σ i)) (chain : ApproxInput U (game.InducedState σ))
    (order : List (game.InducedState σ)) (complete : ∀ x, x ∈ order)
    (a : ApproxDyadic),
    (∀ i, (enc i).Fits bits) ∧
    InducedApprox.Builds (game := game) G enc j (ε/12) B V chain ∧
    chain.Approximates (game.initState σ) order complete (ε/6) a ∧
    w = a.value + ε/12

/-- Rational outputs of a fixed evaluator for the given input tolerance. -/
abbrev Evaluator (k : ℕ) (A Sig : Type) [Fintype A] :=
  FMProfile k A Sig → Fin k → ℚ

/-- Connection to the numerical evaluator on the mixed-precision profiles
used by the searches. Both precisions are supplied from the reviewed bounds. -/
def Implements (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (b : Fin k → ℕ) (u u' : ℕ) (ε : ℚ) (eval : Evaluator k (Fin actions) (Fin signals)) : Prop :=
  ∀ σ j, (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
    UpperPayoff G game ε (max u u') σ j (eval σ j)

section Nash

variable {A Sig : Type} [Fintype A]
variable (eval : Evaluator k A Sig) (b : Fin k → ℕ) (ε : ℚ)

/-- The deviation oracle's yes-language for the Nash search. -/
def NashRejects (u' : ℕ) (σ : FMProfile k A Sig) : Prop :=
  ∃ (i : Fin k) (τ : FMStrategy A Sig), τ.IsUBitRepresented u' (b i) ∧
    (7/3 : ℚ) * ε < eval (Function.update σ i τ) i - eval σ i

/-- The output relation for the Nash search. -/
def NashAccepts (u u' : ℕ) (σ : FMProfile k A Sig) : Prop :=
  FMProfile.IsUBitRepresented σ u b ∧ ¬ NashRejects eval b ε u' σ

/-- Whether the Nash search has an accepting guess. -/
def NashSucceeds (u u' : ℕ) : Prop := ∃ σ, NashAccepts eval b ε u u' σ

end Nash

section Achieve

variable {A Sig : Type} [Fintype A]
variable (eval : Evaluator 2 A Sig) (b : Fin 2 → ℕ) (θ ε : ℚ)

/-- The deviation oracle's yes-language for threshold achievement. Player
one has index zero and player two has index one. -/
def AchieveRejects (u' : ℕ) (σ : FMStrategy A Sig) : Prop :=
  ∃ τ : FMStrategy A Sig, τ.IsUBitRepresented u' (b 1) ∧
    (7/3 : ℚ) * ε < θ - eval ![σ, τ] 0

/-- The output relation for the threshold search. The opponent class must
be inhabited, as required by `Game.EpsAchievesWrt`. This check repairs the
paper's acceptance test when the opponent's memory bound is zero (paper, Theorem 3.3). -/
def AchieveAccepts (u u' : ℕ) (σ : FMStrategy A Sig) : Prop :=
  σ.IsUBitRepresented u (b 0) ∧
    (∃ τ : FMStrategy A Sig, τ ∈ boundedStrategies (b 1)) ∧
    ¬ AchieveRejects eval b θ ε u' σ

/-- Whether the threshold search has an accepting guess. -/
def AchieveSucceeds (u u' : ℕ) : Prop := ∃ σ, AchieveAccepts eval b θ ε u u' σ

end Achieve

/-- Bound for an encoded strategy, using numbered memory modes, its initial mode,
and dense action and update rows. As in `EncodedStrategy.bitSize`, each row
has its own unary precision field, charged at up to `1 + u` bits. Each
coefficient costs at most `2 + 2*u` bits under `EncodedStrategy.Fits u`. -/
def strategyBits (actions signals b u : ℕ) : ℕ :=
  2 * (1 + b.size) + b * signals * ((1 + actions) * (1 + u) +
    (actions + actions*b) * (2 + 2*u))

private theorem row_bitSize_le {X : Type} [Fintype X] {p : Distr X}
    (row : EncodedDistr p) {u : ℕ} (hp : row.precision ≤ u)
    (he : ∀ j, (row.row.coeff j).HasExponentBits u) :
    row.bitSize ≤ 1 + u + Fintype.card X * (2 + 2*u) := by
  unfold EncodedDistr.bitSize
  refine Nat.add_le_add (Nat.add_le_add_left hp 1) ?_
  calc
    ∑ j, (row.row.coeff j).payloadBits ≤ ∑ _ : X, (2 + 2*u) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := he j
      cases h : row.row.coeff j with
      | zero => simp only [UFloat.payloadBits]; omega
      | positive m e hl hu =>
        simp only [h, UFloat.HasExponentBits] at hj
        simp only [UFloat.payloadBits]
        omega
    _ = _ := by simp

/-- The budget covers every encoding with the given memory and precision bounds. -/
theorem bitSize_le_strategyBits {A Sig : Type} [Fintype A] [Fintype Sig]
    {σ : FMStrategy A Sig} (enc : EncodedStrategy σ) {b u : ℕ}
    (hb : Fintype.card σ.Mem ≤ b) (hu : enc.Fits u) :
    enc.bitSize ≤ strategyBits (Fintype.card A) (Fintype.card Sig) b u := by
  let a := Fintype.card A
  let s := Fintype.card Sig
  let m := Fintype.card σ.Mem
  have hrow : ∀ mode signal, (enc.act mode signal).bitSize +
      ∑ act, (enc.up mode signal act).bitSize ≤
      1 + u + a * (2 + 2*u) + a * (1 + u + b * (2 + 2*u)) := by
    intro mode signal
    refine Nat.add_le_add (row_bitSize_le _ (hu.1 mode signal).1 (hu.1 mode signal).2) ?_
    calc
      ∑ act, (enc.up mode signal act).bitSize ≤ ∑ _ : A, (1 + u + b * (2 + 2*u)) := by
        refine Finset.sum_le_sum fun act _ => ?_
        have h := hu.2 mode signal act
        exact (row_bitSize_le _ h.1 h.2).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
      _ = _ := by simp [a]
  calc
    enc.bitSize ≤ 2 * (1 + m.size) +
        m * s * (1 + u + a * (2 + 2*u) + a * (1 + u + b * (2 + 2*u))) := by
      unfold EncodedStrategy.bitSize
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ : σ.Mem, ∑ _ : Sig,
            (1 + u + a * (2 + 2*u) + a * (1 + u + b * (2 + 2*u))) :=
          Finset.sum_le_sum fun mode _ => Finset.sum_le_sum fun signal _ => hrow mode signal
        _ = _ := by simp [m, s, Nat.mul_assoc]
    _ ≤ 2 * (1 + b.size) +
        b * s * (1 + u + a * (2 + 2*u) + a * (1 + u + b * (2 + 2*u))) := by
      gcongr
      exact Nat.size_le_size hb
    _ = _ := by unfold strategyBits; ring

/-- Bound for the nondeterministically guessed Nash profile. -/
def profileBits (actions signals : ℕ) (b : Fin k → ℕ) (u : ℕ) : ℕ :=
  1 + u + ∑ i, strategyBits actions signals (b i) u

/-- Bound for the player index and strategy in a Nash rejection certificate. -/
def deviationBits (actions signals : ℕ) (b : Fin k → ℕ) (u' : ℕ) : ℕ :=
  2 + k.size + u' + ∑ i, strategyBits actions signals (b i) u'

/-- One action, signal and memory mode, with precision two and zero exponents. -/
example : ∃ (σ : FMStrategy (Fin 1) (Fin 1)) (enc : EncodedStrategy σ),
    Fintype.card σ.Mem = 1 ∧ enc.Fits 2 ∧
    enc.bitSize = 18 ∧ enc.bitSize ≤ strategyBits 1 1 1 2 := by
  let coeff : UFloat 2 := .positive 2 0 (by decide) (by decide)
  let row : ANR 2 (Fin 1) :=
    { coeff := fun _ => coeff
      sum_pos := by norm_num [UFloat.coeffSum, coeff, UFloat.toReal]
      sum_close := by
        norm_num [UFloat.coeffSum, coeff, UFloat.toReal, UClose, rdist, gamma] }
  let σ : FMStrategy (Fin 1) (Fin 1) :=
    { Mem := Fin 1
      m₀ := 0
      act := fun _ _ => row.toDistr
      up := fun _ _ _ => row.toDistr }
  let enc : EncodedStrategy σ :=
    { act := fun _ _ => ⟨2, row, rfl⟩
      up := fun _ _ _ => ⟨2, row, rfl⟩ }
  have hsize : enc.bitSize = 18 := by
    simp [EncodedStrategy.bitSize, EncodedDistr.bitSize, enc, σ, row, coeff, UFloat.payloadBits]
  refine ⟨σ, enc, Fintype.card_fin 1, ?_, hsize, ?_⟩
  · simp [EncodedStrategy.Fits, enc, row, coeff, UFloat.HasExponentBits]
  · rw [hsize]
    decide

end FMS.ApproxSearch

end
