module

public import FMS.Sec8.HistoryObserved
public import FMS.Sec6.ElimInit
public import FMS.Defs.Applications.RewardInput

/-!
# Expanded bit size of the public game (Corollary 8.6)

The Gillette rate (`Hypotheses.GilletteDiscountRate`, HKMT2012 Prop. 22) needs a bound `τ` on
the numerator and denominator bits of the expanded transition probabilities and expected
one-step rewards of the public game (`ObservedGame.HasExpandedBits`). For an ANR table of size
`g` every exponent has magnitude below `E = 2^g`; scaling a row by `2^E` makes every
coefficient an integer below `2^(g + 2E)`, and the product of the reward denominators is below
`2^g`. So `τ = 2^(g+3)` suffices (`hasExpandedBits`; the paper: "ANR exponents have magnitude
at most `2^ℓ`; expanding and normalising rows therefore gives `τ ≤ 2^P(ℓ)`").
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-- Player 1's reward on a label of the public game. -/
noncomputable def r0 {states actions signals : ℕ}
    (game : Game 2 (Fin states) (Fin actions) (Fin signals)) :
    (Fin 2 → game.rewards) → ℝ := fun l => ((l 0 : ℚ) : ℝ)

/-- Expanded bit bound for the Gillette data of the public game. -/
def zsTau (g : ℕ) : ℕ := 2 ^ (g + 3)

/-- `n / d` has numerator and denominator below `2^τ` when `|n|` and `d` are. -/
theorem small_of_div {q : ℚ} (n : ℤ) (d : ℕ) (hd : 0 < d) (hq : q = n / d) {τ : ℕ}
    (hn : n.natAbs < 2 ^ τ) (hd' : d < 2 ^ τ) : q.num.natAbs < 2 ^ τ ∧ q.den < 2 ^ τ := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq' : q = Rat.divInt n d := by rw [hq, Rat.divInt_eq_div]; push_cast; rfl
  have hnum : q.num.natAbs ≤ n.natAbs := by
    by_cases hn0 : n = 0
    · subst hn0; simp [hq']
    · rw [hq']
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn0)
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd0))
  have hden : q.den ≤ d := by
    rw [hq']
    refine Nat.le_of_dvd hd ?_
    have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)
    simpa using this
  exact ⟨lt_of_le_of_lt hnum hn, lt_of_le_of_lt hden hd'⟩

/-- A coefficient scaled by `2^E`, as a natural number (for exponents of magnitude `≤ E`). -/
def wt (E : ℕ) : ANRCoeff → ℕ
  | .zero => 0
  | .positive f e => f * 2 ^ ((E : ℤ) - e).toNat

theorem value_eq_wt (E : ℕ) (c : ANRCoeff)
    (hc : ∀ f e, c = .positive f e → e.natAbs ≤ E) :
    c.number.value = (wt E c : ℚ) / 2 ^ E := by
  cases c with
  | zero => simp [ANRCoeff.number, InputNumber.value, wt]
  | positive f e =>
    have he := hc f e rfl
    have hnn : 0 ≤ (E : ℤ) - e := by omega
    simp only [ANRCoeff.number, InputNumber.value, wt]
    push_cast
    rw [mul_div_assoc]
    congr 1
    rw [← zpow_natCast (2 : ℚ) ((E : ℤ) - e).toNat, Int.toNat_of_nonneg hnn,
      ← zpow_natCast (2 : ℚ) E, ← zpow_sub₀ (by norm_num)]
    congr 1; ring

theorem wt_lt (E g : ℕ) (c : ANRCoeff)
    (hc : ∀ f e, c = .positive f e → f < 2 ^ g ∧ e.natAbs ≤ E) : wt E c < 2 ^ (g + 2 * E) := by
  cases c with
  | zero => simp [wt]
  | positive f e =>
    obtain ⟨hf, he⟩ := hc f e rfl
    simp only [wt]
    rw [pow_add]
    refine Nat.mul_lt_mul_of_lt_of_le hf (Nat.pow_le_pow_right (by norm_num) (by omega))
      (by positivity)

theorem sum_ite_eq_and {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Prop) [Decidable P]
    (f : ι) (x : ℝ) : ∑ c : ι, (if P ∧ f = c then x else 0) = if P then x else 0 := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

theorem sum_ite_eq_and' {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Prop) [Decidable P]
    (f : ι) (x : ι → ℝ) : ∑ c : ι, (if P ∧ f = c then x c else 0) = if P then x f else 0 := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

variable {states actions signals rewards entries : ℕ}

/-- **Expanded bits.** The public game of a represented ANR table with binary rewards has
expanded bit size `zsTau G.gameSize`. -/
theorem hasExpandedBits (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (G : GameInput 2 states actions signals rewards entries) (hv : G.Valid)
    (hRep : G.Represents game) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    game.asObserved.HasExpandedBits (r0 game) (zsTau G.gameSize) := by
  classical
  set g := G.gameSize with hg
  set E := 2 ^ g with hE
  have hcb : ∀ t, ∀ f e, (G.entry t).coeff = .positive f e → f < 2 ^ g ∧ e.natAbs ≤ E := by
    intro t f e h
    have := G.coeff_bitSize_le_gameSize t
    rw [h] at this
    simp only [ANRCoeff.bitSize] at this
    refine ⟨(Nat.lt_size_self f).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
      ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le⟩
  have hcoeff : ∀ t, (G.entry t).coeff.number.value = (wt E (G.entry t).coeff : ℚ) / 2 ^ E :=
    fun t => value_eq_wt E _ fun f e h => (hcb t f e h).2
  have hwt : ∀ t, wt E (G.entry t).coeff < 2 ^ (g + 2 * E) :=
    fun t => wt_lt E g _ (hcb t)
  obtain ⟨hs, ha, hsg, hr, he, hp, -⟩ := G.dims_le_gameSize
  have hgE : g < E := Nat.lt_two_pow_self
  have hτ : 4 * g + 2 * E + 2 ≤ zsTau g := by
    unfold zsTau; rw [pow_add, ← hE]; omega
  -- reward denominators
  set Dr : ℕ := ∏ r : Fin rewards, ((G.reward r).value).den with hDr
  have hDrpos : 0 < Dr := Finset.prod_pos fun r _ => Rat.den_pos _
  have hDrlt : Dr < 2 ^ (g + 1) := by
    have h1 : Dr ≤ ∏ r : Fin rewards, 2 ^ ((G.reward r).value).den.size :=
      Finset.prod_le_prod fun r _ => (Nat.lt_size_self _).le
    rw [Finset.prod_pow_eq_pow_sum] at h1
    have h2 : ∑ r : Fin rewards, ((G.reward r).value).den.size ≤ g := by
      have : ∑ r : Fin rewards, ((G.reward r).value).den.size ≤
          (List.ofFn fun r => (G.reward r).bitSize).sum := by
        rw [List.sum_ofFn]
        refine Finset.sum_le_sum fun r _ => ?_
        obtain ⟨q, hq⟩ := hrew r
        rw [hq]
        change q.den.size ≤ 2 + q.num.natAbs.size + q.den.size
        omega
      have h3 : (List.ofFn fun r => (G.reward r).bitSize).sum ≤ g := by
        rw [hg]; unfold GameInput.gameSize; omega
      omega
    calc Dr ≤ 2 ^ g := h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
      _ < 2 ^ (g + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the reward of an entry times `Dr`
  set nr : Fin rewards → ℤ := fun r =>
    ((G.reward r).value).num * ((Dr / ((G.reward r).value).den : ℕ) : ℤ) with hnr
  have hnr_eq : ∀ r, (G.reward r).value = (nr r : ℚ) / Dr := by
    intro r
    have hdvd : ((G.reward r).value).den ∣ Dr := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hd0 : (((G.reward r).value).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
    have hDr0 : (Dr : ℚ) ≠ 0 := by exact_mod_cast hDrpos.ne'
    simp only [hnr]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hd0]
    field_simp
    exact Rat.mul_den_eq_num _
  have hnr_lt : ∀ r, (nr r).natAbs < 2 ^ (2 * g + 1) := by
    intro r
    have h1 : ((G.reward r).value).num.natAbs < 2 ^ g := by
      obtain ⟨q, hq⟩ := hrew r
      have hb := G.reward_bitSize_le_gameSize r
      rw [hq] at hb
      change 2 + q.num.natAbs.size + q.den.size ≤ g at hb
      have hv' : (G.reward r).value = q := by rw [hq]; rfl
      rw [hv']
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [hnr, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : Dr / ((G.reward r).value).den ≤ 2 ^ (g + 1) :=
      (Nat.div_le_self _ _).trans hDrlt.le
    calc _ < 2 ^ g * 2 ^ (g + 1) := Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
  -- one row
  intro x a
  obtain ⟨s, sig⟩ := x
  set P : Fin entries → Prop := fun t => (G.entry t).source = s ∧ (G.entry t).action = a with hP
  have hsum_lt : ∀ (Q : Fin entries → Prop) [DecidablePred Q],
      ∑ t, (if Q t then wt E (G.entry t).coeff else 0) < 2 ^ (2 * g + 2 * E) := by
    intro Q _
    have h1 : ∑ t, (if Q t then wt E (G.entry t).coeff else 0) ≤ ∑ _t : Fin entries, 2 ^ (g + 2 * E) :=
      Finset.sum_le_sum fun t _ => by split_ifs; exacts [(hwt t).le, Nat.zero_le _]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    calc _ ≤ entries * 2 ^ (g + 2 * E) := h1
      _ < 2 ^ g * 2 ^ (g + 2 * E) :=
        Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt he hgE |>.trans_le (le_refl _) |>.trans_le
          (by rw [hE])) le_rfl (by positivity)
      _ = 2 ^ (2 * g + 2 * E) := by rw [← pow_add]; ring_nf
  set D₁ : ℕ := ∑ t, if P t then wt E (G.entry t).coeff else 0 with hD₁
  have hmass : G.rowMass s a = (D₁ : ℚ) / 2 ^ E := by
    rw [rowMass_eq_sum_ite, hD₁]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · exact hcoeff t
    · simp
  have hD₁pos : 0 < D₁ := by
    have h := hv.2.1 s a
    rw [hmass] at h
    have : (0 : ℚ) < D₁ := (div_pos_iff_of_pos_right (by positivity)).mp h
    exact_mod_cast this
  have hD₁lt : D₁ < 2 ^ (2 * g + 2 * E) := hsum_lt P
  have hprob : ∀ t, P t → (G.probability t : ℝ) = (wt E (G.entry t).coeff : ℝ) / D₁ := by
    intro t ht
    simp only [GameInput.probability, ht.1, ht.2]
    rw [hmass, hcoeff t]
    have hE0 : (2 : ℚ) ^ E ≠ 0 := by positivity
    have hD0 : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD₁pos.ne'
    push_cast
    field_simp
  have hτpow : ∀ n, n ≤ zsTau g → 2 ^ n ≤ 2 ^ zsTau g := fun n hn =>
    Nat.pow_le_pow_right (by norm_num) hn
  constructor
  · rintro ⟨s', t'⟩
    set Q : Fin entries → Prop := fun t => P t ∧ (G.entry t).signal = t' ∧ (G.entry t).target = s'
    set N₁ : ℕ := ∑ t, if Q t then wt E (G.entry t).coeff else 0 with hN₁
    have heq : ∑ l, game.asObserved.trans (s, sig) a (l, (s', t')) = ((N₁ : ℚ) / D₁ : ℚ) := by
      simp only [Game.asObserved_trans_apply, Sec6.trans_eq_table hRep]
      rw [Finset.sum_comm]
      push_cast
      rw [hN₁, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : ∀ l : Fin 2 → game.rewards,
          ((G.entry t).source = s ∧ (G.entry t).action = a ∧ (G.entry t).signal = t' ∧
            (G.entry t).target = s' ∧ Sec6.entryRewards hRep t = l) ↔
          (Q t ∧ Sec6.entryRewards hRep t = l) := fun l => by
        simp only [Q, hP]; tauto
      simp only [e]
      rw [sum_ite_eq_and]
      split_ifs with hq
      · rw [hprob t hq.1]
      · simp
    refine ⟨(N₁ : ℚ) / D₁, heq.symm, small_of_div (N₁ : ℤ) D₁ hD₁pos (by push_cast; rfl) ?_ ?_⟩
    · have : N₁ < 2 ^ (2 * g + 2 * E) := hsum_lt Q
      simp only [Int.natAbs_natCast]
      exact this.trans_le (hτpow _ (by omega))
    · exact hD₁lt.trans_le (hτpow _ (by omega))
  · set N₂ : ℤ := ∑ t, if P t then (wt E (G.entry t).coeff : ℤ) *
        nr ((G.entry t).reward 0) else 0 with hN₂
    have heq : ∑ z, game.asObserved.trans (s, sig) a z * r0 game z.1 =
        ((N₂ : ℚ) / ((D₁ * Dr : ℕ) : ℚ) : ℚ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Game.asObserved_trans_apply, Sec6.trans_eq_table hRep, Finset.sum_mul]
      have hswap : ∀ (F : (Fin 2 → game.rewards) → Fin states → (Fin 2 → Fin signals) →
          Fin entries → ℝ), ∑ l, ∑ s', ∑ t', ∑ t, F l s' t' t = ∑ t, ∑ l, ∑ s', ∑ t', F l s' t' t := by
        intro F
        calc ∑ l, ∑ s', ∑ t', ∑ t, F l s' t' t = ∑ l, ∑ s', ∑ t, ∑ t', F l s' t' t :=
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
          _ = ∑ l, ∑ t, ∑ s', ∑ t', F l s' t' t :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have hterm : ∀ t, ∑ l, ∑ s', ∑ t', (if (G.entry t).source = s ∧ (G.entry t).action = a ∧
          (G.entry t).signal = t' ∧ (G.entry t).target = s' ∧ Sec6.entryRewards hRep t = l then
            (G.probability t : ℝ) else 0) * r0 game l =
          if P t then (G.probability t : ℝ) * r0 game (Sec6.entryRewards hRep t) else 0 := by
        intro t
        have e : ∀ l s' t', ((G.entry t).source = s ∧ (G.entry t).action = a ∧
            (G.entry t).signal = t' ∧ (G.entry t).target = s' ∧ Sec6.entryRewards hRep t = l) ↔
            (((P t ∧ Sec6.entryRewards hRep t = l) ∧ (G.entry t).target = s') ∧
              (G.entry t).signal = t') := by
          intro l s' t'; simp only [hP]; tauto
        simp only [e, ite_mul, zero_mul]
        simp only [sum_ite_eq_and, sum_ite_eq_and']
      simp only [hterm]
      rw [hN₂]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rw [hprob t ht]
        have : r0 game (Sec6.entryRewards hRep t) =
            ((nr ((G.entry t).reward 0) : ℚ) : ℝ) / Dr := by
          simp only [r0, Sec6.entryRewards]
          rw [hnr_eq]; push_cast; rfl
        rw [this]
        have hD0 : (D₁ : ℝ) ≠ 0 := by exact_mod_cast hD₁pos.ne'
        have hDr0 : (Dr : ℝ) ≠ 0 := by exact_mod_cast hDrpos.ne'
        field_simp
        push_cast; ring
      · simp
    refine ⟨(N₂ : ℚ) / ((D₁ * Dr : ℕ) : ℚ), heq.symm,
      small_of_div N₂ (D₁ * Dr) (Nat.mul_pos hD₁pos hDrpos) rfl ?_ ?_⟩
    · have h1 : N₂.natAbs ≤ ∑ t, (if P t then ((wt E (G.entry t).coeff : ℤ) *
          nr ((G.entry t).reward 0)).natAbs else 0) := by
        refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        split_ifs <;> simp
      have h2 : ∀ t, (if P t then ((wt E (G.entry t).coeff : ℤ) *
          nr ((G.entry t).reward 0)).natAbs else 0) ≤ 2 ^ (g + 2 * E) * 2 ^ (2 * g + 1) := by
        intro t
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul (hwt t).le (hnr_lt _).le
        · exact Nat.zero_le _
      have h3 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h2 t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
      calc N₂.natAbs ≤ entries * (2 ^ (g + 2 * E) * 2 ^ (2 * g + 1)) := h1.trans h3
        _ < 2 ^ g * (2 ^ (g + 2 * E) * 2 ^ (2 * g + 1)) :=
          Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt he hgE |>.trans_le (by rw [hE])) le_rfl
            (by positivity)
        _ = 2 ^ (4 * g + 2 * E + 1) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ zsTau g := hτpow _ (by omega)
    · calc D₁ * Dr < 2 ^ (2 * g + 2 * E) * 2 ^ (g + 1) :=
            Nat.mul_lt_mul_of_lt_of_le hD₁lt hDrlt.le (by positivity)
        _ = 2 ^ (3 * g + 2 * E + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ zsTau g := hτpow _ (by omega)

end FMS.Sec8.ZeroSum

end
