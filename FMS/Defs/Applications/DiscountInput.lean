module

public import FMS.Defs.Applications.RewardInput
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The encoded absorbing-discount game of Corollary 8.6

Paper, proof of Corollary 8.6. For `d = 2^(-2^Q)` the proof replaces the input game `G` by an
absorbing mean-payoff game `H` whose payoff under every profile is the normalised
`λ`-discounted payoff of `G` for `λ = d/(1+d)`:

> For each original transition edge `e=(v,a,v')` of probability `p_e=a_e/S` in its ANR row,
> give the continuation edge to `v'` reward `0` and coefficient `a_e`, and the edge to an
> absorbing state with constant reward `r_e` the coefficient `d a_e`. […] Multiplication of
> `a_e` by `d` preserves its `u`-bit mantissa and adds `2^Q` to its binary exponent.

`GameInput.discountInputFresh G Q` is the encoding used in Corollary 8.6. It adds a fresh
initial signal to the underlying `GameInput.discountInput G Q` table.

* **States.** `Fin (states + entries)`: the original states first (`Fin.castAdd`), then one
  absorbing state per table entry (`Fin.natAdd states t`). The absorbing state of entry `t`
  carries the reward vector of `t`. (The paper's "an absorbing state with constant reward
  `r_e`" leaves the indexing open; one per entry keeps the count linear in the input.)
* **Entries.** `Fin (entries + (entries + entries * actions ^ k))`, in this order:
  the continuation copy of every entry, its absorption copy (target the absorbing state of the
  entry, coefficient with exponent increased by `2^Q`), and for every entry `t` and joint action
  `a` (numbered by `finFunctionFinEquiv`) the self-loop of the absorbing state of `t`, with the
  reward and signal of `t` and coefficient one at the input precision. There are
  `entries * actions ^ k` loop entries: polynomial only for fixed `k` (the corollary has `k = 2`).
* **Deviation: continuation rewards.** The continuation copy keeps the original reward
  instead of reward `0`. Under every profile the absorbing state is reached almost surely
  (hazard `λ > 0` at every stage, independent of actions), so the mean payoff of a play is
  the reward of its absorbing loop and finitely many earlier rewards do not matter. Keeping the
  reward keeps every continuation key equal to an original key, so `GameInput.Valid` needs no
  new reward literal `0` (which might collide with an existing literal) and no appeal to
  perfect information. The value of `H` is unchanged: it is the `λ`-discounted value of `G`.
* **Signals.** Continuation and absorption copies keep the original entry's signals, and loops
  repeat them. In `discountInputFresh` those signals are embedded into `Fin (signals + 1)` and
  the last code is reserved for stage 0. Memoryless rows can therefore choose the initial action
  separately, even if an original initial signal also occurred on a transition. Perfect
  information decodes the state from each continuation signal, so stationary actions in the
  live game can be implemented by memoryless signal rows. An original history strategy knows
  the stage and the fixed initial signal, so it can translate between the two live histories.
  Absorbed play has a fixed payoff regardless of subsequent actions.
  `discountInput` uses the original alphabet and initial signal for the nested search in the
  frozen Corollary 8.7, which assumes `SignalRevealsPublicObservation` on the original game.
* **Precision.** Unchanged. The loop coefficient `2^(u-1) · 2^(-(u-1)) = 1` has a `u`-bit
  mantissa, as `GameInput.Valid` requires. The paper's claim that `H` meets the ANR input
  convention of Theorem 3.3 (`GameInput.HasANR` for `H`, given `G.HasANR` and
  `d ≤ 2^(-u+1)`) is a proof obligation.

**Sizes.** `H` has `states + entries` states, so its induced chain is larger than that of `G` by
the absorbing states (one per entry, times the memory and signal components); this is still
polynomial. The exponent field grows by `2^Q`, which costs `Q + 1` bits.

Proved here: `valid_discountInput` (`G.Valid → H.Valid`); `hasANR_discountInput`
(`G.HasANR → H.HasANR` under `u ≤ 2^Q + 1`, i.e. the paper's `d ≤ 2^(-u+1)`, and a nonempty
table; the closeness index gains `rewards^k · signals^k · entries ≥ 1` from the absorbing
states, which pays for the factor `1 + d`); the row masses
`rowMass_discountInput_live` (`(1+d)` times the original row mass, so every live row absorbs
with probability `d/(1+d)`) and `rowMass_discountInput_absorb` (`1`), and
`discountInput_absorb_value` (the absorption coefficient is `d` times the original one).

The search parameters of Corollary 8.6 are `zeroSumDelta ε = min ε 1 / 8` and the binary
output `valueOutput δ w`, the round-down of the evaluator's estimate `w` to `⌈log₂(1/δ)⌉`
fractional bits ("round to a binary rational `z` within `δ`. This takes
`O(log(1/δ)+log(1+max_e|r_e|))` bits").
-/

@[expose] public section

namespace FMS.FOR.ExFOR

/-- Multiply a coefficient by `2^(-n)`: the mantissa is unchanged, the exponent grows by `n`. -/
def ANRCoeff.shiftExponent (n : ℕ) : ANRCoeff → ANRCoeff
  | .zero => .zero
  | .positive f e => .positive f (e + n)

theorem ANRCoeff.value_shiftExponent (n : ℕ) (c : ANRCoeff) :
    (c.shiftExponent n).number.value = c.number.value * (2 : ℚ) ^ (-(n : ℤ)) := by
  cases c with
  | zero => simp [shiftExponent, number, InputNumber.value]
  | positive f e =>
    simp only [shiftExponent, number, InputNumber.value, neg_add, zpow_add₀ (two_ne_zero' ℚ),
      mul_assoc]

/-- The coefficient one with a `u`-bit mantissa: `2^(u-1) · 2^(-(u-1))`. -/
def ANRCoeff.one (u : ℕ) : ANRCoeff := .positive (2 ^ (u - 1)) ((u - 1 : ℕ) : ℤ)

theorem ANRCoeff.value_one (u : ℕ) : (ANRCoeff.one u).number.value = 1 := by
  simp [one, number, InputNumber.value, zpow_neg, zpow_natCast]

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- Number of entries of the absorbing-discount game. -/
abbrev discountEntries (k actions entries : ℕ) : ℕ := entries + (entries + entries * actions ^ k)

/-- Original state `v` in the absorbing-discount game. -/
abbrev liveState (v : Fin states) : Fin (states + entries) := Fin.castAdd entries v

/-- The absorbing state of entry `t`. -/
abbrev absorbState (t : Fin entries) : Fin (states + entries) := Fin.natAdd states t

/-- Continuation copy of entry `t`. -/
abbrev continueIndex (t : Fin entries) : Fin (discountEntries k actions entries) :=
  Fin.castAdd _ t

/-- Absorption copy of entry `t`. -/
abbrev absorbIndex (t : Fin entries) : Fin (discountEntries k actions entries) :=
  Fin.natAdd entries (Fin.castAdd _ t)

/-- Self-loop of the absorbing state of `t` under the joint action `a`. -/
abbrev loopIndex (t : Fin entries) (a : Fin k → Fin actions) :
    Fin (discountEntries k actions entries) :=
  Fin.natAdd entries (Fin.natAdd entries (finProdFinEquiv (t, finFunctionFinEquiv a)))

/-- The entries of the absorbing-discount game, by the three blocks of the index. -/
def discountEntry (Q : ℕ) (j : Fin (discountEntries k actions entries)) :
    OutcomeEntry k (states + entries) actions signals rewards :=
  Fin.addCases
    (fun t =>
      let o := G.entry t
      { o with source := liveState o.source, target := liveState o.target })
    (Fin.addCases
      (fun t =>
        let o := G.entry t
        { o with source := liveState o.source, target := absorbState t,
                 coeff := o.coeff.shiftExponent (2 ^ Q) })
      (fun j =>
        let (t, a) := finProdFinEquiv.symm j
        let o := G.entry t
        { source := absorbState t, action := finFunctionFinEquiv.symm a, reward := o.reward,
          signal := o.signal, target := absorbState t, coeff := ANRCoeff.one G.precision }))
    j

/-- The absorbing table for `d = 2^(-2^Q)`, with the original initial signals. -/
def discountInput (Q : ℕ) :
    GameInput k (states + entries) actions signals rewards (discountEntries k actions entries) where
  precision := G.precision
  initial := liveState G.initial
  initialSignal := G.initialSignal
  reward := G.reward
  entry := G.discountEntry Q

/-- The absorbing game of Corollary 8.6. Its last signal code is reserved for stage 0. -/
def discountInputFresh (Q : ℕ) :
    GameInput k (states + entries) actions (signals + 1) rewards
      (discountEntries k actions entries) where
  precision := G.precision
  initial := liveState G.initial
  initialSignal := fun _ => Fin.last signals
  reward := G.reward
  entry j :=
    let o := (G.discountInput Q).entry j
    { o with signal := fun i => (o.signal i).castSucc }

/-- The fresh initial signal is never emitted by an entry in the absorbing table. -/
theorem discountInputFresh_entry_signal_ne_initial (Q : ℕ)
    (j : Fin (discountEntries k actions entries)) (i : Fin k) :
    ((G.discountInputFresh Q).entry j).signal i ≠ (G.discountInputFresh Q).initialSignal i :=
  Fin.castSucc_ne_last _

/-- The discount parameter `d = 2^(-2^Q)`. -/
def discountWeight (Q : ℕ) : ℚ := (2 : ℚ) ^ (-((2 ^ Q : ℕ) : ℤ))

/-- The absorption hazard `λ = d/(1+d)`. -/
def discountHazard (Q : ℕ) : ℚ := discountWeight Q / (1 + discountWeight Q)

@[simp] theorem discountInput_entry_continue (Q : ℕ) (t : Fin entries) :
    (G.discountInput Q).entry (continueIndex t) =
      { G.entry t with source := liveState (G.entry t).source,
                       target := liveState (G.entry t).target } := by
  simp [discountInput, discountEntry]

@[simp] theorem discountInput_entry_absorb (Q : ℕ) (t : Fin entries) :
    (G.discountInput Q).entry (absorbIndex t) =
      { G.entry t with source := liveState (G.entry t).source, target := absorbState t,
                       coeff := (G.entry t).coeff.shiftExponent (2 ^ Q) } := by
  simp [discountInput, discountEntry]

@[simp] theorem discountInput_entry_loop (Q : ℕ) (t : Fin entries) (a : Fin k → Fin actions) :
    (G.discountInput Q).entry (loopIndex t a) =
      { source := absorbState t, action := a, reward := (G.entry t).reward,
        signal := (G.entry t).signal, target := absorbState t,
        coeff := ANRCoeff.one G.precision } := by
  simp only [discountInput, discountEntry, loopIndex, Fin.addCases_right, Equiv.symm_apply_apply]

/-- The absorption copy has the original coefficient times `d`. -/
theorem discountInput_absorb_value (Q : ℕ) (t : Fin entries) :
    ((G.discountInput Q).entry (absorbIndex t)).coeff.number.value =
      discountWeight Q * (G.entry t).coeff.number.value := by
  rw [discountInput_entry_absorb, ANRCoeff.value_shiftExponent, discountWeight, mul_comm]

/-- Search tolerance parameter of Corollary 8.6: `δ = min ε 1 / 8`. -/
def zeroSumDelta (ε : ℚ) : ℚ := min ε 1 / 8

/-- Fractional bits of the rounded value: `⌈log₂(1/δ)⌉`, so that `2^(-bits) ≤ δ`. -/
def valueOutputBits (δ : ℚ) : ℕ := ApproxPrecision.ceilLog₂ (1 / δ)

/-- The binary output of Corollary 8.6: round the estimate `w` down to `valueOutputBits δ`
fractional bits. -/
def valueOutput (δ w : ℚ) : ApproxDyadic := ApproxDyadic.floorTo (valueOutputBits δ) w

/-! ### Input-class facts -/

theorem rowMass_discountInput_live (Q : ℕ) (v : Fin states) (a : Fin k → Fin actions) :
    (G.discountInput Q).rowMass (liveState v) a = (1 + discountWeight Q) * G.rowMass v a := by
  rw [rowMass_eq_sum_ite, rowMass_eq_sum_ite, Fin.sum_univ_add, Fin.sum_univ_add]
  have h3 : ∀ j : Fin (entries * actions ^ k),
      (if ((G.discountInput Q).entry (Fin.natAdd entries (Fin.natAdd entries j))).source =
          liveState v ∧ ((G.discountInput Q).entry
            (Fin.natAdd entries (Fin.natAdd entries j))).action = a then
        ((G.discountInput Q).entry (Fin.natAdd entries (Fin.natAdd entries j))).coeff.number.value
       else 0) = 0 := by
    intro j
    obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective b
    have := G.discountInput_entry_loop Q t b
    simp only [loopIndex] at this
    rw [this]
    split_ifs with h
    · exact absurd (congrArg Fin.val h.1) (by simp; omega)
    · rfl
  simp only [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_const_zero, add_zero]
  have h1 := G.discountInput_entry_continue Q
  have h2 := G.discountInput_entry_absorb Q
  simp only [continueIndex, absorbIndex] at h1 h2
  simp only [h1, h2, ANRCoeff.value_shiftExponent]
  simp only [Fin.castAdd_inj, add_mul, one_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [discountWeight, mul_comm]

theorem rowMass_discountInput_absorb (Q : ℕ) (t : Fin entries) (a : Fin k → Fin actions) :
    (G.discountInput Q).rowMass (absorbState t) a = 1 := by
  rw [rowMass_eq_sum_ite, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 := G.discountInput_entry_continue Q
  have h2 := G.discountInput_entry_absorb Q
  have h3 := G.discountInput_entry_loop Q
  simp only [continueIndex, absorbIndex, loopIndex] at h1 h2 h3
  have hne : ∀ v : Fin states, liveState (entries := entries) v ≠ absorbState t := by
    intro v h
    exact absurd (congrArg Fin.val h) (by simp; omega)
  simp only [h1, h2, hne, false_and, ite_false, Finset.sum_const_zero, zero_add]
  rw [← (finProdFinEquiv.trans (Equiv.refl _)).sum_comp]
  simp only [Equiv.trans_apply, Equiv.refl_apply]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x _ =>
    (finFunctionFinEquiv.sum_comp (fun y => _)).symm).trans ?_
  simp only [fun t' b => h3 t' b, ANRCoeff.value_one]
  rw [Finset.sum_eq_single t, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun b _ => ?_
    have : absorbState (states := states) t' ≠ absorbState t := by
      intro h; exact ht' (Fin.ext (by simpa using congrArg Fin.val h))
    simp [this]
  · simp

omit G in
theorem discount_index_cases (j : Fin (discountEntries k actions entries)) :
    (∃ t, j = continueIndex t) ∨ (∃ t, j = absorbIndex t) ∨
      ∃ (t : Fin entries) (b : Fin k → Fin actions), j = loopIndex t b := by
  refine Fin.addCases (fun t => ?_) (Fin.addCases (fun t => ?_) (fun i => ?_)) j
  · exact .inl ⟨t, rfl⟩
  · exact .inr (.inl ⟨t, rfl⟩)
  · obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective b
    exact .inr (.inr ⟨t, b, rfl⟩)

theorem live_ne_absorb (v : Fin states) (t : Fin entries) :
    liveState (entries := entries) v ≠ absorbState t := by
  intro h
  exact absurd (congrArg Fin.val h) (by simp; omega)

/-- A valid table has positive precision as soon as some row exists. -/
theorem precision_pos (h : G.Valid) (a : Fin k → Fin actions) : 0 < G.precision := by
  have hm := h.2.1 G.initial a
  rw [rowMass_eq_sum_ite] at hm
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
  have hc := h.1 t
  revert ht hc
  cases (G.entry t).coeff with
  | zero => simp [ANRCoeff.number, InputNumber.value]
  | positive f e =>
    intro _ hc
    rw [← hc.2]
    exact Nat.size_pos.mpr hc.1

/-- The absorbing-discount game is in the input class whenever `G` is. -/
theorem valid_discountInput (Q : ℕ) (h : G.Valid) : (G.discountInput Q).Valid := by
  refine ⟨fun j => ?_, fun v a => ?_, fun j j' hj => ?_, h.2.2.2⟩
  · rcases discount_index_cases j with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, b, rfl⟩
    · rw [discountInput_entry_continue]
      exact h.1 t
    · rw [discountInput_entry_absorb]
      have := h.1 t
      revert this
      cases (G.entry t).coeff <;> simp [ANRCoeff.shiftExponent, discountInput]
    · rw [discountInput_entry_loop]
      have hp := G.precision_pos h b
      refine ⟨by positivity, ?_⟩
      change (2 ^ (G.precision - 1)).size = G.precision
      rw [Nat.size_pow]
      omega
  · refine Fin.addCases (fun v => ?_) (fun t => ?_) v
    · change 0 < (G.discountInput Q).rowMass (liveState v) a
      rw [rowMass_discountInput_live]
      have : 0 < discountWeight Q := by unfold discountWeight; positivity
      have := h.2.1 v a
      positivity
    · change 0 < (G.discountInput Q).rowMass (absorbState t) a
      rw [rowMass_discountInput_absorb]
      exact one_pos
  · have hinj := h.2.2.1
    rcases discount_index_cases j with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, b, rfl⟩ <;>
    rcases discount_index_cases j' with ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨t', b', rfl⟩ <;>
    simp only [discountInput_entry_continue, discountInput_entry_absorb,
      discountInput_entry_loop, Prod.mk.injEq] at hj
    · have : t = t' := hinj (by
        simp only [Prod.mk.injEq]
        exact ⟨Fin.castAdd_injective _ _ hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
          Fin.castAdd_injective _ _ hj.2.2.2.2⟩)
      rw [this]
    · exact absurd hj.2.2.2.2 (live_ne_absorb _ _)
    · exact absurd hj.1 (live_ne_absorb _ _)
    · exact absurd hj.2.2.2.2.symm (live_ne_absorb _ _)
    · have : t = t' := Fin.natAdd_injective _ _ hj.2.2.2.2
      rw [this]
    · exact absurd hj.1 (live_ne_absorb _ _)
    · exact absurd hj.1.symm (live_ne_absorb _ _)
    · exact absurd hj.1.symm (live_ne_absorb _ _)
    · have : t = t' := Fin.natAdd_injective _ _ hj.1
      subst this
      rw [hj.2.1]

/-- `1 + d ≤ 1/(1 - 2^(1-u))` when `d = 2^(-2^Q) ≤ 2^(1-u)`, i.e. `u ≤ 2^Q + 1`. -/
theorem one_add_discountWeight_le {u Q : ℕ} (hu : 2 ≤ u) (hQ : u ≤ 2 ^ Q + 1) :
    ((1 + discountWeight Q : ℚ) : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ))) := by
  set p : ℝ := (2 : ℝ) ^ (1 - (u : ℤ))
  have hQ' : (u : ℤ) ≤ ((2 ^ Q : ℕ) : ℤ) + 1 := by exact_mod_cast hQ
  have hd : ((discountWeight Q : ℚ) : ℝ) ≤ p := by
    rw [discountWeight, Rat.cast_zpow, Rat.cast_ofNat]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  rw [le_div_iff₀ (by linarith)]
  push_cast
  nlinarith

/-- `H` meets the ANR input convention whenever `G` does, provided the discount is small
enough for the precision (`u ≤ 2^Q + 1`, i.e. `d ≤ 2^(-u+1)`, the paper's requirement) and the
table is nonempty. The live rows have mass `(1+d)S`: scaling by `1 + d ≤ 1/(1-2^(1-u))` costs one
unit of the closeness index, and the index grows by `rewards^k · signals^k · entries ≥ 1`
(the absorbing states). The absorbing rows have mass exactly one. -/
theorem hasANR_discountInput (Q : ℕ) (h : G.HasANR) (hQ : G.precision ≤ 2 ^ Q + 1)
    (he : 0 < entries) : (G.discountInput Q).HasANR := by
  have t₀ : Fin entries := ⟨0, he⟩
  have hidx : rewards ^ k * signals ^ k * states + 1 ≤
      rewards ^ k * signals ^ k * (states + entries) := by
    have hr : 0 < rewards ^ k := by
      rcases k with _ | k
      · simp
      · exact pow_pos (Nat.zero_lt_of_lt ((G.entry t₀).reward 0).isLt) _
    have hs : 0 < signals ^ k := by
      rcases k with _ | k
      · simp
      · exact pow_pos (Nat.zero_lt_of_lt ((G.entry t₀).signal 0).isLt) _
    have : 0 < rewards ^ k * signals ^ k * entries := Nat.mul_pos (Nat.mul_pos hr hs) he
    rw [Nat.mul_add]
    omega
  intro y a
  refine Fin.addCases (fun v => ?_) (fun t => ?_) y
  · change UClose G.precision _ (((G.discountInput Q).rowMass (liveState v) a : ℚ) : ℝ) 1
    rw [rowMass_discountInput_live, Rat.cast_mul]
    have hd : (0 : ℝ) ≤ ((discountWeight Q : ℚ) : ℝ) := by unfold discountWeight; positivity
    refine ((h v a).mul_left ?_ (one_add_discountWeight_le (h v a).1 hQ)).mono_index hidx
    push_cast
    linarith
  · change UClose G.precision _ (((G.discountInput Q).rowMass (absorbState t) a : ℚ) : ℝ) 1
    rw [rowMass_discountInput_absorb, Rat.cast_one]
    exact UClose.refl_one (h (G.entry t).source a).1

theorem bitSize_shiftExponent_le (c : ANRCoeff) (n : ℕ) :
    (c.shiftExponent n).bitSize ≤ c.bitSize + n.size := by
  cases c with
  | zero => simp [ANRCoeff.shiftExponent, ANRCoeff.bitSize]
  | positive f e =>
    simp only [ANRCoeff.shiftExponent, ANRCoeff.bitSize]
    have h1 : (e + (n : ℤ)).natAbs ≤ e.natAbs + n := by
      have := Int.natAbs_add_le e n
      simpa using this
    have := (Nat.size_le_size h1).trans (size_add_le e.natAbs n)
    omega

/-- The enlarged alphabet and new initial signal leave the table's row masses unchanged. -/
theorem rowMass_discountInputFresh (Q : ℕ) (v : Fin (states + entries))
    (a : Fin k → Fin actions) :
    (G.discountInputFresh Q).rowMass v a = (G.discountInput Q).rowMass v a := rfl

/-- The absorbing table with a fresh initial signal is valid whenever the original is. -/
theorem valid_discountInputFresh (Q : ℕ) (h : G.Valid) : (G.discountInputFresh Q).Valid := by
  have hH := G.valid_discountInput Q h
  refine ⟨hH.1, hH.2.1, fun j j' hj => hH.2.2.1 ?_, hH.2.2.2⟩
  simp only [Prod.mk.injEq] at hj ⊢
  exact ⟨hj.1, hj.2.1, hj.2.2.1,
    funext fun i => Fin.castSucc_injective _ (congrFun hj.2.2.2.1 i), hj.2.2.2.2⟩

/-- The fresh signal only increases the ANR closeness index. -/
theorem hasANR_discountInputFresh (Q : ℕ) (h : G.HasANR) (hQ : G.precision ≤ 2 ^ Q + 1)
    (he : 0 < entries) : (G.discountInputFresh Q).HasANR := by
  intro v a
  rw [rowMass_discountInputFresh]
  refine (G.hasANR_discountInput Q h hQ he v a).mono_index ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ signals) _))

private theorem coeff_bitSize_discountInput_le (Q : ℕ)
    (j : Fin (discountEntries k actions entries)) :
    ((G.discountInput Q).entry j).coeff.bitSize ≤ 2 * G.gameSize + Q + 3 := by
  have hp := (G.dims_le_gameSize).2.2.2.2.2.1
  rcases discount_index_cases j with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, b, rfl⟩
  · rw [discountInput_entry_continue]
    have := G.coeff_bitSize_le_gameSize t
    change (G.entry t).coeff.bitSize ≤ _
    omega
  · rw [discountInput_entry_absorb]
    change ((G.entry t).coeff.shiftExponent (2 ^ Q)).bitSize ≤ _
    have h1 := bitSize_shiftExponent_le (G.entry t).coeff (2 ^ Q)
    have h2 := G.coeff_bitSize_le_gameSize t
    rw [Nat.size_pow] at h1
    omega
  · rw [discountInput_entry_loop]
    change (ANRCoeff.one G.precision).bitSize ≤ _
    simp only [ANRCoeff.one, ANRCoeff.bitSize, Int.natAbs_natCast]
    have h1 := size_le_self' (2 ^ (G.precision - 1))
    have h3 : (2 ^ (G.precision - 1)).size ≤ G.precision + 1 := by
      rw [Nat.size_pow]; omega
    have h4 := size_le_self' (G.precision - 1)
    omega

/-- Explicit size bound for the absorbing table: coefficients grow by at most `Q + 1` bits
(the exponent shift `2^Q`), and the loop coefficients cost at most `3 + 2u` bits. -/
theorem gameSize_discountInput_le (Q : ℕ) :
    (G.discountInput Q).gameSize ≤ (k + 3) * (1 + rewards + discountEntries k actions entries) *
      (4 + (states + entries) + actions + signals + rewards + discountEntries k actions entries +
        G.precision + G.gameSize + (2 * G.gameSize + Q + 3)) :=
  (G.discountInput Q).gameSize_le G.gameSize (2 * G.gameSize + Q + 3)
    G.reward_bitSize_le_gameSize (G.coeff_bitSize_discountInput_le Q)

/-- The same size estimate with the extra initial signal included in the alphabet. -/
theorem gameSize_discountInputFresh_le (Q : ℕ) :
    (G.discountInputFresh Q).gameSize ≤
      (k + 3) * (1 + rewards + discountEntries k actions entries) *
      (4 + (states + entries) + actions + (signals + 1) + rewards +
        discountEntries k actions entries + G.precision + G.gameSize + (2 * G.gameSize + Q + 3)) :=
  (G.discountInputFresh Q).gameSize_le G.gameSize (2 * G.gameSize + Q + 3)
    G.reward_bitSize_le_gameSize (G.coeff_bitSize_discountInput_le Q)

end GameInput

end FMS.FOR.ExFOR

end
