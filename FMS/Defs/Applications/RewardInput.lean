module

public import FMS.Defs.ApproxInduced

/-!
# Encoded reward transforms for §8

Corollaries 8.7(2) and 8.8 (their proofs)
first rescale the rewards of the encoded input, and Theorem 3.3 does the same
(`FMS.Statements.main2ScaledInput`, Section 7.4). This file gives the general
encoded transform `GameInput.mapRewards f`, which replaces every reward literal `q` by the
binary literal `f q` and changes nothing else, and the two instances used by §8.

* `GameInput.memorylessInput G ε`: divide by `4 * max 1 ε` (8.7(2), TeX
  "dividing rewards by `4max{1,ε}`").
* `GameInput.liminfInput G ε`: `x ↦ (x - r_min)/c` with
  `c = max (r_max - r_min) (4ε)` (8.8, TeX "rescale rewards and `θ` by `x ↦ (x-r_min)/c` and
  `ε` by `1/c`"). The same map is applied to `θ` by `GameInput.liminfThreshold`.

`main2ScaledInput G s` of Theorem 3.3 is definitionally `G.mapRewards (· / s)`.

**Conventions.**
* `r_min` and `r_max` range over the reward alphabet `Fin rewards` of the encoding, which by
  `GameInput.Represents` is the semantic reward set `C` of the game. With an empty alphabet both
  are `0`. Rewards not on any positive-probability outcome still count; the paper's `r_min` and
  `r_max` range over the rewards of the game, which is the same set `C`.
* If `r_max = r_min` and `ε ≤ 0` then `c = 0` and the transform is not meaningful; the §8
  statements assume `0 < ε`, so `0 < c`.
* The transformed literals are ordinary binary rationals (`InputNumber.binary`), as in
  `main2ScaledInput`. For binary input literals and binary `ε` the new literals have encoding
  length polynomial in the input length; that estimate is left to the proofs.

The semantic counterpart is that the represented game of `G.mapRewards f` has payoffs
`f`-transformed for affine increasing `f` (payoff linearity of the induced chain). That is a
proof obligation of the §8 proofs; this file proves only the input-class facts.
-/

@[expose] public section

namespace FMS.FOR.ExFOR.GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- Replace every reward literal `q` by the binary literal `f q`. -/
def mapRewards (f : ℚ → ℚ) : GameInput k states actions signals rewards entries :=
  { G with reward := fun r => InputNumber.binary (f (G.reward r).value) }

@[simp] theorem mapRewards_reward_value (f : ℚ → ℚ) (r : Fin rewards) :
    ((G.mapRewards f).reward r).value = f (G.reward r).value := rfl

/-- The reward map does not touch the outcome table. -/
@[simp] theorem mapRewards_entry (f : ℚ → ℚ) : (G.mapRewards f).entry = G.entry := rfl

@[simp] theorem mapRewards_rowMass (f : ℚ → ℚ) : (G.mapRewards f).rowMass = G.rowMass := rfl

@[simp] theorem mapRewards_probability (f : ℚ → ℚ) :
    (G.mapRewards f).probability = G.probability := rfl

/-- Every literal of a reward-mapped input is binary (the convention of §7 and §8). -/
theorem mapRewards_binary (f : ℚ → ℚ) (r : Fin rewards) :
    ∃ q, (G.mapRewards f).reward r = InputNumber.binary q := ⟨_, rfl⟩

/-- The input class is preserved by an injective reward map. -/
theorem valid_mapRewards {f : ℚ → ℚ} (hf : Function.Injective f) (h : G.Valid) :
    (G.mapRewards f).Valid := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun r r' hr => h.2.2.2 (hf ?_)⟩
  simpa using hr

/-- The ANR condition reads only the coefficients. -/
theorem hasANR_mapRewards (f : ℚ → ℚ) : (G.mapRewards f).HasANR ↔ G.HasANR := Iff.rfl

/-- Smallest reward literal value; `0` for an empty alphabet. -/
def minRewardValue : ℚ :=
  if h : 0 < rewards then
    (List.finRange rewards).foldl (fun m r => min m (G.reward r).value)
      (G.reward ⟨0, h⟩).value
  else 0

/-- Largest reward literal value; `0` for an empty alphabet. -/
def maxRewardValue : ℚ :=
  if h : 0 < rewards then
    (List.finRange rewards).foldl (fun m r => max m (G.reward r).value)
      (G.reward ⟨0, h⟩).value
  else 0

/-- Scale of Corollary 8.7(2): `4 * max 1 ε`. -/
def memorylessScale (ε : ℚ) : ℚ := 4 * max 1 ε

/-- Corollary 8.7(2): all rewards divided by `4 * max 1 ε`. -/
def memorylessInput (ε : ℚ) : GameInput k states actions signals rewards entries :=
  G.mapRewards fun q => q / memorylessScale ε

/-- Scale of Corollary 8.8: `c = max (r_max - r_min) (4ε)`. -/
def liminfScale (ε : ℚ) : ℚ := max (G.maxRewardValue - G.minRewardValue) (4 * ε)

/-- The affine map `x ↦ (x - r_min)/c` of Corollary 8.8. -/
def liminfMap (ε : ℚ) (x : ℚ) : ℚ := (x - G.minRewardValue) / G.liminfScale ε

/-- Corollary 8.8: rewards rescaled into `[0,1]`. -/
def liminfInput (ε : ℚ) : GameInput k states actions signals rewards entries :=
  G.mapRewards (G.liminfMap ε)

/-- Corollary 8.8: the threshold under the same map. -/
def liminfThreshold (θ ε : ℚ) : ℚ := G.liminfMap ε θ

/-- Corollary 8.8: the error under the same scaling, `ε / c`. -/
def liminfError (ε : ℚ) : ℚ := ε / G.liminfScale ε

theorem memorylessScale_pos (ε : ℚ) : 0 < memorylessScale ε := by
  unfold memorylessScale
  have : (1 : ℚ) ≤ max 1 ε := le_max_left _ _
  linarith

theorem liminfScale_pos {ε : ℚ} (hε : 0 < ε) : 0 < G.liminfScale ε :=
  lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem liminfMap_injective {ε : ℚ} (hε : 0 < ε) : Function.Injective (G.liminfMap ε) := by
  intro x y h
  have hc := (G.liminfScale_pos hε).ne'
  unfold liminfMap at h
  rw [div_left_inj₀ hc] at h
  linarith

theorem valid_memorylessInput (ε : ℚ) (h : G.Valid) : (G.memorylessInput ε).Valid :=
  G.valid_mapRewards (fun x y hxy => by
    have := (memorylessScale_pos ε).ne'
    simpa [div_left_inj₀ this] using hxy) h

theorem valid_liminfInput {ε : ℚ} (hε : 0 < ε) (h : G.Valid) : (G.liminfInput ε).Valid :=
  G.valid_mapRewards (G.liminfMap_injective hε) h

/-! ### Row masses and the ANR closeness index -/

theorem list_sum_filter_map_eq_ite {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℚ)
    (l : List (Fin n)) :
    ((l.filter fun t => decide (p t)).map f).sum = (l.map fun t => if p t then f t else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem rowMass_eq_sum_ite (v : Fin states) (a : Fin k → Fin actions) :
    G.rowMass v a = ∑ t, if (G.entry t).source = v ∧ (G.entry t).action = a then
      (G.entry t).coeff.number.value else 0 := by
  unfold rowMass row
  rw [List.ofFn_id, list_sum_filter_map_eq_ite, Fin.sum_univ_def]

/-! ### Size of an encoded input -/


theorem sum_ofFn_le_mul {n : ℕ} (f : Fin n → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) :
    (List.ofFn f).sum ≤ n * c := by
  rw [List.sum_ofFn]
  calc ∑ i, f i ≤ ∑ _ : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = n * c := by simp

theorem le_sum_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ (List.ofFn f).sum := by
  rw [List.sum_ofFn]
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem size_le_self' (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The basic dimensions are charged by `gameSize`. -/
theorem dims_le_gameSize :
    states ≤ G.gameSize ∧ actions ≤ G.gameSize ∧ signals ≤ G.gameSize ∧
      rewards ≤ G.gameSize ∧ entries ≤ G.gameSize ∧ G.precision ≤ G.gameSize ∧ k ≤ G.gameSize := by
  unfold gameSize; omega

theorem coeff_bitSize_le_gameSize (t : Fin entries) : (G.entry t).coeff.bitSize ≤ G.gameSize := by
  unfold gameSize
  have := le_sum_ofFn (fun t => 1 + 2 * (1 + states.size) +
        k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize) t
  omega

theorem reward_bitSize_le_gameSize (r : Fin rewards) : (G.reward r).bitSize ≤ G.gameSize := by
  unfold gameSize
  have := le_sum_ofFn (fun r => (G.reward r).bitSize) r
  omega

/-- A generic explicit bound on `gameSize` from the dimensions, a bound `ρ` on reward literal
sizes and a bound `κ` on coefficient sizes. -/
theorem gameSize_le (ρ κ : ℕ) (hρ : ∀ r, (G.reward r).bitSize ≤ ρ)
    (hκ : ∀ t, (G.entry t).coeff.bitSize ≤ κ) :
    G.gameSize ≤ (k + 3) * (1 + rewards + entries) *
      (4 + states + actions + signals + rewards + entries + G.precision + ρ + κ) := by
  unfold gameSize
  have h1 := sum_ofFn_le_mul (fun r => (G.reward r).bitSize) ρ hρ
  have h2 := sum_ofFn_le_mul (fun t => 1 + 2 * (1 + states.size) +
      k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize)
    (1 + 2 * (1 + states) + k * (3 + actions + signals + rewards) + κ) (fun t => by
      have := hκ t
      have := size_le_self' states
      have := size_le_self' actions
      have := size_le_self' signals
      have := size_le_self' rewards
      gcongr)
  have hs := size_le_self' states
  have hsg := size_le_self' signals
  generalize hM : 4 + states + actions + signals + rewards + entries + G.precision + ρ + κ = M
  have hk : k * (2 + signals.size) ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have hr : rewards * ρ ≤ rewards * M := Nat.mul_le_mul_left _ (by omega)
  have hr' : rewards * M ≤ (k + 3) * (rewards * M) := Nat.le_mul_of_pos_left _ (by omega)
  have hk3 : (k + 3) * M = k * M + 3 * M := by ring
  have he : entries * (1 + 2 * (1 + states) + k * (3 + actions + signals + rewards) + κ) ≤
      entries * ((k + 3) * M) := by
    apply Nat.mul_le_mul_left
    have : k * (3 + actions + signals + rewards) ≤ k * M := Nat.mul_le_mul_left _ (by omega)
    omega
  have hexp : (k + 3) * (1 + rewards + entries) * M =
      (k + 3) * M + (k + 3) * (rewards * M) + entries * ((k + 3) * M) := by ring
  have hk2 : k * (2 + signals.size) = k + k * (1 + signals.size) := by ring
  rw [hexp]
  omega

theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  apply Nat.size_le.mpr
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  rcases Nat.eq_zero_or_pos x.size with h | h
  · rw [h] at hx ⊢; simp at hx; subst hx; simpa using hy
  rcases Nat.eq_zero_or_pos y.size with h' | h'
  · rw [h'] at hy ⊢; simp at hy; subst hy; simpa using hx
  have : 2 ^ x.size + 2 ^ y.size ≤ 2 ^ (x.size + y.size) := by
    rw [pow_add]
    have h1 : 2 ≤ 2 ^ x.size := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ x.size := Nat.pow_le_pow_right (by norm_num) h
    have h2 : 2 ≤ 2 ^ y.size := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ y.size := Nat.pow_le_pow_right (by norm_num) h'
    nlinarith
  omega

end FMS.FOR.ExFOR.GameInput

namespace FMS

/-- The error budget `Γᵤ(t)` grows with the index `t` (at `2 ≤ u`, where its base is `≥ 1`). -/
theorem gamma_mono {u t t' : ℕ} (hu : 2 ≤ u) (h : t ≤ t') : gamma u t ≤ gamma u t' := by
  unfold gamma
  have hp : (2 : ℝ) ^ (1 - (u : ℤ)) ≤ 1 / 2 := by
    have : (1 - (u : ℤ)) ≤ -1 := by omega
    calc (2 : ℝ) ^ (1 - (u : ℤ)) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hpos : (0 : ℝ) < 2 ^ (1 - (u : ℤ)) := by positivity
  have hb : 1 ≤ 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ))) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith [pow_le_pow_right₀ hb h]

/-- Closeness is preserved when the index grows. -/
theorem UClose.mono_index {u t t' : ℕ} {x y : ℝ} (h : UClose u t x y) (ht : t ≤ t') :
    UClose u t' x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (ENNReal.ofReal_le_ofReal (gamma_mono h.1 ht))⟩

/-- Every number is close to itself at every precision `u ≥ 2`. -/
theorem UClose.refl_one {u t : ℕ} (hu : 2 ≤ u) : UClose u t 1 1 := by
  refine ⟨hu, zero_le_one, zero_le_one, ?_⟩
  simp [rdist]


theorem ratio_mul_le {x c : ℝ} (hx : 0 < x) (hc : 1 ≤ c) :
    max (c * x) 1 / min (c * x) 1 ≤ c * (max x 1 / min x 1) := by
  have hcx : 0 < c * x := by positivity
  rcases le_or_gt 1 x with h | h
  · have h' : 1 ≤ c * x := by nlinarith
    rw [max_eq_left h', min_eq_right h', max_eq_left h, min_eq_right h]
    simp
  · rw [max_eq_right h.le, min_eq_left h.le]
    rcases le_or_gt 1 (c * x) with h' | h'
    · rw [max_eq_left h', min_eq_right h', div_one, mul_one_div, le_div_iff₀ hx]
      nlinarith
    · rw [max_eq_right h'.le, min_eq_left h'.le, mul_one_div, div_le_div_iff₀ hcx hx]
      nlinarith

/-- Scaling a close number by a factor in `[1, β]`, `β = 1/(1 - 2^(1-u))`, costs one unit of
the closeness index. -/
theorem UClose.mul_left {u t : ℕ} {x c : ℝ} (h : UClose u t x 1) (hc : 1 ≤ c)
    (hcβ : c ≤ 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ)))) : UClose u (t + 1) (c * x) 1 := by
  obtain ⟨hu, hx0, -, hd⟩ := h
  set β := 1 / (1 - (2 : ℝ) ^ (1 - (u : ℤ))) with hβ
  have hβ1 : 1 ≤ β := hc.trans hcβ
  have hx : 0 < x := by
    rcases hx0.lt_or_eq with hx | hx
    · exact hx
    · subst hx; simp [rdist] at hd
  have hratio : max x 1 / min x 1 ≤ β ^ t := by
    have hmin : min x 1 ≠ 0 := (lt_min hx one_pos).ne'
    simp only [rdist, hmin, ite_false] at hd
    have hg : 0 ≤ gamma u t := by unfold gamma; linarith [one_le_pow₀ (n := t) hβ1]
    have := (ENNReal.ofReal_le_ofReal_iff hg).mp hd
    unfold gamma at this
    linarith
  refine ⟨hu, by positivity, zero_le_one, ?_⟩
  have hcx : 0 < c * x := by positivity
  have hmin : min (c * x) 1 ≠ 0 := (lt_min hcx one_pos).ne'
  simp only [rdist, hmin, ite_false]
  apply ENNReal.ofReal_le_ofReal
  unfold gamma
  rw [← hβ, pow_succ]
  have := ratio_mul_le hx hc
  have hpos : 0 ≤ max x 1 / min x 1 := by positivity
  nlinarith [mul_le_mul hcβ hratio hpos (by linarith : (0:ℝ) ≤ β)]

end FMS

end
