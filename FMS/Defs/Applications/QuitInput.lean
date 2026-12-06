module

public import FMS.Defs.Applications.Quitting
public import FMS.Defs.ExFORConstants
public import FMS.Defs.Applications.RewardInput

/-!
# The encoded quitting game of Corollary 8.5

Paper, proof of Corollary 8.5: "each player chooses Continue or Stop at the sole non-absorbing
state. The first nonempty set `S` of players choosing Stop determines the absorbing payoff
vector `r_S`. Continuing forever has payoff zero. […] We can now apply Corollary 8.2 with unary
bound `B`."

Corollary 8.2 takes an encoded mean-payoff game, so the search of Corollary 8.5 runs on
`quitInput r`, the mean-payoff encoding of `QuitRewards.game` with the rational payoffs `r`:

* *States* `Fin (2^k)`: the stop set as its indicator vector (`finFunctionFinEquiv`); the empty
  set is the live state, every other set is absorbing.
* *Actions* `Fin 2`: `0` is Continue, `1` is Stop (`true` in `QuitRewards.game`).
* *Signals* `Fin (2^k)`: every player observes the new state. At the live state this reveals the
  action vector (the new state is the set of stoppers, or the live state if nobody stops), as
  the public-observation model `QuitRewards.game` assumes; in absorbing states actions have no
  effect.
* *Rewards*: the literals are the distinct values of `{0} ∪ {r_S^i}`, numbered by
  `Finset.equivFin` (so `GameInput.Valid`'s injectivity holds). Every edge from the live state
  has reward vector `0`; the self-loops of the absorbing state `S` have reward vector `r_S`.
  The mean payoff of a play is therefore `r_S` for the first nonempty stop set `S` and `0` if
  the play never stops, i.e. `QuitRewards.objective r` (a proof obligation of the §8 proofs).
* *Entries*: exactly one per state and action vector, with coefficient one at precision two
  (mantissa `2`, exponent `1`), so every row is an exact one-element ANR. Precision two is the
  least precision at which `UClose` (hence `GameInput.HasANR`) is defined; `valid_quitInput`
  and `hasANR_quitInput` are proved below.
-/

@[expose] public section

namespace FMS.FOR.ExFOR

namespace QuitInput

variable {k : ℕ}

/-- The reward values `{0} ∪ {r_S^i}`. -/
def values (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) : Finset ℚ :=
  insert 0 (Finset.univ.image fun p : {s : Finset (Fin k) // s.Nonempty} × Fin k => r p.1 p.2)

/-- Number of distinct reward literals. -/
abbrev rewardCount (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) : ℕ := (values r).card

/-- The literal index of a reward value. -/
noncomputable def rewardIndex (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (q : ℚ)
    (h : q ∈ values r) : Fin (rewardCount r) :=
  (values r).equivFin ⟨q, h⟩

/-- The stop set coded by a state number. -/
def stopSet (x : Fin (2 ^ k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => finFunctionFinEquiv.symm x i = 1

/-- The state number of an indicator vector. -/
def code (v : Fin k → Fin 2) : Fin (2 ^ k) := finFunctionFinEquiv v

/-- Entry numbering: source state and action vector. -/
def entryIndex : Fin (2 ^ k) × (Fin k → Fin 2) ≃ Fin (2 ^ k * 2 ^ k) :=
  ((Equiv.refl _).prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end QuitInput

open QuitInput in
/-- The encoded quitting game (module docstring). -/
noncomputable def quitInput {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) :
    GameInput k (2 ^ k) 2 (2 ^ k) (rewardCount r) (2 ^ k * 2 ^ k) where
  precision := 2
  initial := code fun _ => 0
  initialSignal := fun _ => code fun _ => 0
  reward := fun j => .binary ((values r).equivFin.symm j)
  entry j :=
    let x := (entryIndex (k := k)).symm j
    let zero : Fin (rewardCount r) := rewardIndex r 0 (Finset.mem_insert_self _ _)
    if h : (stopSet x.1).Nonempty then
      { source := x.1
        action := x.2
        reward := fun i => rewardIndex r (r ⟨stopSet x.1, h⟩ i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
            (fun p : {s : Finset (Fin k) // s.Nonempty} × Fin k => r p.1 p.2)
            (Finset.mem_univ (⟨stopSet x.1, h⟩, i))))
        signal := fun _ => x.1
        target := x.1
        coeff := .positive 2 1 }
    else
      { source := x.1
        action := x.2
        reward := fun _ => zero
        signal := fun _ => code x.2
        target := code x.2
        coeff := .positive 2 1 }

namespace QuitInput

variable {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ)

theorem entry_source (j : Fin (2 ^ k * 2 ^ k)) :
    ((quitInput r).entry j).source = ((entryIndex (k := k)).symm j).1 := by
  simp only [quitInput]; split <;> rfl

theorem entry_action (j : Fin (2 ^ k * 2 ^ k)) :
    ((quitInput r).entry j).action = ((entryIndex (k := k)).symm j).2 := by
  simp only [quitInput]; split <;> rfl

theorem entry_coeff (j : Fin (2 ^ k * 2 ^ k)) :
    ((quitInput r).entry j).coeff = .positive 2 1 := by
  simp only [quitInput]; split <;> rfl

/-- Every row of the quitting game has mass one. -/
theorem rowMass_quitInput (v : Fin (2 ^ k)) (a : Fin k → Fin 2) :
    (quitInput r).rowMass v a = 1 := by
  rw [GameInput.rowMass_eq_sum_ite, ← (entryIndex (k := k)).sum_comp]
  simp only [entry_source, entry_action, entry_coeff, Equiv.symm_apply_apply,
    ANRCoeff.number, InputNumber.value]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single v, Finset.sum_eq_single a]
  · norm_num
  · intro b _ hb; simp [hb]
  · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun b _ => ?_; simp [hx]
  · simp

end QuitInput

open QuitInput in
theorem valid_quitInput {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) :
    (quitInput r).Valid := by
  refine ⟨fun j => ?_, fun v a => ?_, fun j j' h => ?_, fun i j h => ?_⟩
  · rw [entry_coeff]
    exact ⟨by norm_num, show Nat.size 2 = 2 by decide⟩
  · rw [rowMass_quitInput]; exact one_pos
  · simp only [Prod.mk.injEq] at h
    have h1 := h.1
    have h2 := h.2.1
    rw [entry_source, entry_source] at h1
    rw [entry_action, entry_action] at h2
    exact (entryIndex (k := k)).symm.injective (Prod.ext h1 h2)
  · have : ((values r).equivFin.symm i : ℚ) = (values r).equivFin.symm j := h
    exact (values r).equivFin.symm.injective (Subtype.ext this)

namespace QuitInput

theorem rewardCount_le {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) :
    rewardCount r ≤ 1 + 2 ^ k * k := by
  unfold rewardCount values
  have hc : Fintype.card {s : Finset (Fin k) // s.Nonempty} ≤ 2 ^ k :=
    (Fintype.card_subtype_le _).trans (by simp)
  calc _ ≤ (Finset.univ.image fun p : {s : Finset (Fin k) // s.Nonempty} × Fin k =>
          r p.1 p.2).card + 1 := Finset.card_insert_le _ _
    _ ≤ Fintype.card ({s : Finset (Fin k) // s.Nonempty} × Fin k) + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 ^ k * k + 1 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        gcongr
    _ = 1 + 2 ^ k * k := by ring

/-- Bound on the size of every reward literal of `quitInput r`. -/
theorem reward_bitSize_le {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ)
    (j : Fin (rewardCount r)) :
    ((quitInput r).reward j).bitSize ≤ 3 + ∑ s, ∑ i, QuitRewards.unaryRatSize (r s i) := by
  change InputNumber.bitSize (.binary ((values r).equivFin.symm j)) ≤ _
  have hmem := ((values r).equivFin.symm j).2
  generalize ((values r).equivFin.symm j : ℚ) = q at hmem ⊢
  simp only [InputNumber.bitSize]
  rcases Finset.mem_insert.mp hmem with rfl | hq
  · simp
  · obtain ⟨⟨s, i⟩, -, rfl⟩ := Finset.mem_image.mp hq
    dsimp only
    have h1 := GameInput.size_le_self' (r s i).num.natAbs
    have h2 := GameInput.size_le_self' (r s i).den
    have h3 : QuitRewards.unaryRatSize (r s i) ≤ ∑ s, ∑ i, QuitRewards.unaryRatSize (r s i) :=
      (Finset.single_le_sum (f := fun i => QuitRewards.unaryRatSize (r s i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun s => ∑ i, QuitRewards.unaryRatSize (r s i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    have h4 : QuitRewards.unaryRatSize (r s i) = (r s i).num.natAbs + (r s i).den + 1 := rfl
    omega

end QuitInput

open QuitInput in
/-- Explicit size bound for the quitting game: polynomial in `2^k` and the unary sizes of the
payoffs (`rewardCount_le` bounds the number of literals by `1 + 2^k k`). -/
theorem gameSize_quitInput_le {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) :
    (quitInput r).gameSize ≤ (k + 3) * (1 + rewardCount r + 2 ^ k * 2 ^ k) *
      (4 + 2 ^ k + 2 + 2 ^ k + rewardCount r + 2 ^ k * 2 ^ k + 2 +
        (3 + ∑ s, ∑ i, QuitRewards.unaryRatSize (r s i)) + 5) :=
  (quitInput r).gameSize_le _ 5 (reward_bitSize_le r) (fun j => by
    rw [entry_coeff]; decide)

open QuitInput in
theorem hasANR_quitInput {k : ℕ} (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) :
    (quitInput r).HasANR := by
  intro v a
  rw [rowMass_quitInput]
  exact_mod_cast UClose.refl_one (le_refl 2)

end FMS.FOR.ExFOR

end
