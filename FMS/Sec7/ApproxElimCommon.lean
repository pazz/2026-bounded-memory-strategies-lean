module

public import FMS.Defs.ApproxChain
public import FMS.Defs.ApproxValue
public import FMS.Sec7.Floats
public import FMS.Sec7.SolanOriginal

/-!
# Shared lemmas for the rounded eliminations

Tools for Lemmas 7.10 and 7.11, used again by Lemma 7.13.

* **The relational arithmetic.** Membership in the `SetM` runs of `bind`, `pure`, `List.mapM`,
  `FloatArithmetic.tabulate` (`mem_run_tabulate`, `run_tabulate_nonempty`) and
  `FloatArithmetic.sum` (`mem_run_sum`, which is `UFloat.RoundedSum UFloat.RoundsDown`).
* **Existence of rounding** (`roundsDown_exists`): every nonnegative real has a greatest float
  below it, so every gate of the relational arithmetic has a result on nonnegative inputs
  (division needs a positive divisor).
* **Closeness calculus** beyond Proposition 7.7: reflexivity, equal supports
  (`uclose_pos_iff`), finite sums, normalisation (`uclose_normalize`), and the bound
  `Γ_u(k) ≤ 4k 2^{-u}` for `4k ≤ 2^u` (`gamma_le`).
* **Rounded normalisation.** A row divided by any positive divisor with downward rounding has
  decoded probabilities `(u,2)`-close to the exact normalisation
  (`uclose_normalize_rounded`); dividing by the rounded row sum gives an ANR
  (`anr_of_rounded`, as in Lemma 7.8(ii)).
* **Label perturbation** (`abs_expectedMPR_sub_le_of_labels`): with the
  same transitions, labels within a factor `L` change the value by at most `(L²-1)C`. The proof
  reuses the BSCC decomposition and the tree-weighted cycle ratios of `FMS/Sec7/SolanOriginal.lean`.
* **Value comparison** (`abs_expectedMPR_sub_le_of_uclose`): Lemma 7.9 for transitions
  `(u,t)`-close, then the label perturbation for labels `(u,t')`-close, gives
  `|v - v'| ≤ (4NΓ_u(t) + Γ_u(2t'))C`.
* **Rates** (`rate_le_of_uclose`): labels `(u,t)`-close to those of a chain with rate bound `C`
  have rate bound `(1 + Γ_u(t))² C`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS MarkovChain Finset

/-! ### The relational arithmetic -/

/-- Membership in a run of `bind`. -/
theorem setM_mem_run_bind {α β : Type} (s : SetM α) (f : α → SetM β) (x : β) :
    x ∈ SetM.run (s >>= f) ↔ ∃ a ∈ SetM.run s, x ∈ SetM.run (f a) := by
  have : SetM.run (s >>= f) = ⋃ i ∈ SetM.run s, SetM.run (f i) := rfl
  rw [this, Set.mem_iUnion₂]
  simp only [exists_prop]

/-- Membership in a run of `pure`. -/
theorem setM_mem_run_pure {α : Type} (a x : α) :
    x ∈ SetM.run (pure a : SetM α) ↔ x = a := Iff.rfl

/-- A `bind` has a result when its first step has one and every continuation has one. -/
theorem setM_run_bind_nonempty {α β : Type} {s : SetM α} {f : α → SetM β}
    (hs : (SetM.run s).Nonempty) (hf : ∀ a ∈ SetM.run s, (SetM.run (f a)).Nonempty) :
    (SetM.run (s >>= f)).Nonempty := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, (setM_mem_run_bind s f b).2 ⟨a, ha, hb⟩⟩

/-- `pure` has a result. -/
theorem setM_run_pure_nonempty {α : Type} (a : α) : (SetM.run (pure a : SetM α)).Nonempty :=
  ⟨a, rfl⟩

/-- The results of `List.mapM` are the lists of pointwise results. -/
theorem setM_mem_run_mapM {α β : Type} (g : α → SetM β) :
    ∀ (l : List α) (out : List β),
      out ∈ SetM.run (l.mapM g) ↔ List.Forall₂ (fun a b => b ∈ SetM.run (g a)) l out
  | [], out => by
    simp only [List.mapM_nil, setM_mem_run_pure, List.forall₂_nil_left_iff]
  | a :: l, out => by
    simp only [List.mapM_cons, setM_mem_run_bind, setM_mem_run_pure, setM_mem_run_mapM g l]
    constructor
    · rintro ⟨b, hb, bs, hbs, rfl⟩
      exact List.Forall₂.cons hb hbs
    · intro h
      cases h with
      | cons hb hbs => exact ⟨_, hb, _, hbs, rfl⟩

section Tabulate

variable {X α : Type} [DecidableEq X]

omit [DecidableEq X] in
private theorem entries_spec {build : X → SetM α} :
    ∀ {order : List X} {entries : List (X × α)},
      List.Forall₂ (fun i e => e ∈ SetM.run (do return (i, ← build i) : SetM (X × α)))
        order entries →
      entries.map Prod.fst = order ∧ ∀ e ∈ entries, e.2 ∈ SetM.run (build e.1)
  | _, _, .nil => by simp
  | _, _, .cons (a := i) (b := e) h hs => by
    obtain ⟨v, hv, rfl⟩ := (setM_mem_run_bind _ _ _).1 h
    obtain ⟨ih1, ih2⟩ := entries_spec hs
    refine ⟨by simp [ih1], ?_⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hv
    · exact ih2 e' he'

/-- Every value of a tabulation agrees with a result of `build` on the listed entries and
with the fallback elsewhere. -/
theorem mem_run_tabulate {order : List X} {fallback : α} {build : X → SetM α} {f : X → α}
    (hf : f ∈ SetM.run (FloatArithmetic.tabulate order fallback build)) :
    (∀ i ∈ order, f i ∈ SetM.run (build i)) ∧ (∀ i, i ∉ order → f i = fallback) := by
  unfold FloatArithmetic.tabulate at hf
  obtain ⟨entries, he, rfl⟩ := (setM_mem_run_bind _ _ _).1 hf
  obtain ⟨h1, h2⟩ := entries_spec ((setM_mem_run_mapM _ _ _).1 he)
  constructor
  · intro i hi
    rw [← h1] at hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    cases hfind : entries.find? (fun entry => decide (entry.1 = e.1)) with
    | none =>
      exact absurd (List.find?_eq_none.1 hfind e he) (by simp)
    | some e' =>
      have hk : e'.1 = e.1 := by simpa using List.find?_some hfind
      show (Option.map Prod.snd (entries.find? fun entry => decide (entry.1 = e.1))).getD
        fallback ∈ _
      rw [hfind, Option.map_some, Option.getD_some, ← hk]
      exact h2 e' (List.mem_of_find?_eq_some hfind)
  · intro i hi
    have : entries.find? (fun entry => decide (entry.1 = i)) = none := by
      rw [List.find?_eq_none]
      intro e he
      have : e.1 ∈ order := h1 ▸ List.mem_map_of_mem he
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hi this
    simp [this]

/-- A tabulation has a result when each listed entry has one. -/
theorem run_tabulate_nonempty {order : List X} {fallback : α} {build : X → SetM α}
    (h : ∀ i ∈ order, (SetM.run (build i)).Nonempty) :
    (SetM.run (FloatArithmetic.tabulate order fallback build)).Nonempty := by
  unfold FloatArithmetic.tabulate
  refine setM_run_bind_nonempty ?_ fun _ _ => setM_run_pure_nonempty _
  induction order with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine setM_run_bind_nonempty ?_ fun _ _ =>
      setM_run_bind_nonempty (ih fun i hi => h i (List.mem_cons_of_mem a hi))
        fun _ _ => setM_run_pure_nonempty _
    exact setM_run_bind_nonempty (h a List.mem_cons_self) fun _ _ => setM_run_pure_nonempty _

end Tabulate

/-- The relational rounded sum is `UFloat.RoundedSum UFloat.RoundsDown`. -/
theorem mem_run_sum {u : ℕ} : ∀ (xs : List (UFloat u)) (s : UFloat u),
    s ∈ SetM.run (FloatArithmetic.sum (FloatArithmetic.relational u).add xs) ↔
      UFloat.RoundedSum UFloat.RoundsDown xs s
  | [], s => by
    simp only [FloatArithmetic.sum, setM_mem_run_pure]
    constructor
    · rintro rfl; exact .nil
    · rintro ⟨⟩; rfl
  | a :: xs, s => by
    simp only [FloatArithmetic.sum, setM_mem_run_bind, mem_run_sum xs]
    constructor
    · rintro ⟨b, hb, hs⟩; exact .cons hb hs
    · rintro (_ | ⟨hb, hs⟩); exact ⟨_, hb, hs⟩

/-! ### Existence of downward rounding -/

/-- A positive float lies in the binade fixed by its exponent. -/
theorem UFloat_toReal_binade {u : ℕ} (m : ℕ) (e : ℤ) (h1 : 2 ^ (u - 1) ≤ m) (h2 : m < 2 ^ u)
    (hu : 1 ≤ u) :
    (2 : ℝ) ^ ((u : ℤ) - 1 - e) ≤ (UFloat.positive m e h1 h2 : UFloat u).toReal ∧
      (UFloat.positive m e h1 h2 : UFloat u).toReal < (2 : ℝ) ^ ((u : ℤ) - e) := by
  simp only [UFloat.toReal]
  have hc1 : (2 : ℝ) ^ ((u : ℤ) - 1) ≤ m := by
    have : ((2 ^ (u - 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at this
    rwa [show ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 by omega] at this
  have hc2 : (m : ℝ) < (2 : ℝ) ^ (u : ℤ) := by
    have : (m : ℝ) < ((2 ^ u : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at this
  have hp : (0 : ℝ) < 2 ^ (-e) := by positivity
  constructor
  · rw [show (u : ℤ) - 1 - e = ((u : ℤ) - 1) + -e by ring, zpow_add₀ two_ne_zero]
    exact mul_le_mul_of_nonneg_right hc1 hp.le
  · rw [show (u : ℤ) - e = (u : ℤ) + -e by ring, zpow_add₀ two_ne_zero]
    exact mul_lt_mul_of_pos_right hc2 hp

/-- **Existence of downward rounding** for nonnegative reals. -/
theorem roundsDown_exists {u : ℕ} (hu : 1 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    ∃ a : UFloat u, UFloat.RoundsDown x a := by
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨.zero, by simp [UFloat.toReal], fun b hb => ?_⟩
    simpa [UFloat.toReal] using hb
  set n := Int.log 2 x
  have h1 : (2 : ℝ) ^ n ≤ x := Int.zpow_log_le_self one_lt_two hpos
  have h2 : x < (2 : ℝ) ^ (n + 1) := Int.lt_zpow_succ_log_self one_lt_two x
  set e : ℤ := (u : ℤ) - 1 - n
  have hpe : 0 < (2 : ℝ) ^ e := by positivity
  set y := x * 2 ^ e
  have hy0 : 0 ≤ y := by positivity
  have hxy : x = y * 2 ^ (-e) := by
    simp only [y, zpow_neg]; field_simp
  have hy1 : (2 : ℝ) ^ ((u : ℤ) - 1) ≤ y := by
    have : (2 : ℝ) ^ ((u : ℤ) - 1) = 2 ^ n * 2 ^ e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [this]; exact mul_le_mul_of_nonneg_right h1 hpe.le
  have hy2 : y < (2 : ℝ) ^ (u : ℤ) := by
    have : (2 : ℝ) ^ (u : ℤ) = 2 ^ (n + 1) * 2 ^ e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [this]; exact mul_lt_mul_of_pos_right h2 hpe
  have hcast1 : ((2 ^ (u - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((u : ℤ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; congr 1; omega
  set m := ⌊y⌋₊
  have hm1 : 2 ^ (u - 1) ≤ m := Nat.le_floor (by rw [hcast1]; exact hy1)
  have hm2 : m < 2 ^ u := (Nat.floor_lt hy0).2 (by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; exact hy2)
  have hmle : (m : ℝ) ≤ y := Nat.floor_le hy0
  refine ⟨UFloat.positive m e hm1 hm2, ?_, ?_⟩
  · simp only [UFloat.toReal]
    rw [hxy]; exact mul_le_mul_of_nonneg_right hmle (by positivity)
  · intro b hb
    cases b with
    | zero => exact UFloat.toReal_nonneg _
    | positive m' e' l' u' =>
      obtain ⟨hb1, hb2⟩ := UFloat_toReal_binade m' e' l' u' hu
      obtain ⟨ha1, -⟩ := UFloat_toReal_binade m e hm1 hm2 hu
      rcases lt_trichotomy e' e with hlt | heq | hgt
      · exfalso
        have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ ((u : ℤ) - 1 - e') :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      · subst heq
        simp only [UFloat.toReal] at hb ⊢
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (m' : ℝ) ≤ y := by
          simp only [y]
          have h3 : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by
            rw [← zpow_add₀ two_ne_zero]; simp
          calc (m' : ℝ) = m' * 2 ^ (-e) * 2 ^ e := by rw [mul_assoc, h3, mul_one]
            _ ≤ x * 2 ^ e := mul_le_mul_of_nonneg_right hb hpe.le
        exact_mod_cast Nat.le_floor this
      · have : (2 : ℝ) ^ ((u : ℤ) - e') ≤ 2 ^ ((u : ℤ) - 1 - e) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith

/-! ### Every gate has a result -/

section Gates

variable {u : ℕ}

/-- The relational gates are the rounding relations of `FMS/Defs/Floats.lean`. -/
theorem mem_run_add {a b c : UFloat u} :
    c ∈ SetM.run ((FloatArithmetic.relational u).add a b) ↔ UFloat.RoundedAdd a b c := Iff.rfl

theorem mem_run_mul {a b c : UFloat u} :
    c ∈ SetM.run ((FloatArithmetic.relational u).mul a b) ↔ UFloat.RoundedMul a b c := Iff.rfl

theorem mem_run_div {a b c : UFloat u} :
    c ∈ SetM.run ((FloatArithmetic.relational u).div a b) ↔ UFloat.RoundedDiv a b c := Iff.rfl

/-- Every rounded addition has a result. -/
theorem exists_mem_run_add (hu : 1 ≤ u) (a b : UFloat u) :
    ∃ c, c ∈ SetM.run ((FloatArithmetic.relational u).add a b) :=
  roundsDown_exists hu (add_nonneg a.toReal_nonneg b.toReal_nonneg)

/-- Every rounded multiplication has a result. -/
theorem exists_mem_run_mul (hu : 1 ≤ u) (a b : UFloat u) :
    ∃ c, c ∈ SetM.run ((FloatArithmetic.relational u).mul a b) :=
  roundsDown_exists hu (mul_nonneg a.toReal_nonneg b.toReal_nonneg)

/-- Every rounded division by a positive divisor has a result. -/
theorem exists_mem_run_div (hu : 1 ≤ u) (a : UFloat u) {b : UFloat u} (hb : 0 < b.toReal) :
    ∃ c, c ∈ SetM.run ((FloatArithmetic.relational u).div a b) := by
  obtain ⟨c, hc⟩ := roundsDown_exists hu (div_nonneg a.toReal_nonneg hb.le)
  exact ⟨c, hb, hc⟩

/-- Every rounded sum has a result. -/
theorem exists_mem_run_sum (hu : 1 ≤ u) :
    ∀ xs : List (UFloat u),
      ∃ s, s ∈ SetM.run (FloatArithmetic.sum (FloatArithmetic.relational u).add xs)
  | [] => ⟨.zero, rfl⟩
  | a :: xs => by
    obtain ⟨b, hb⟩ := exists_mem_run_sum hu xs
    obtain ⟨c, hc⟩ := exists_mem_run_add hu a b
    exact ⟨c, (mem_run_sum _ _).2 (.cons ((mem_run_sum _ _).1 hb) hc)⟩

end Gates

/-! ### Closeness calculus -/

/-- Every nonnegative real is close to itself at every index. -/
theorem uclose_refl {u t : ℕ} (hu : 2 ≤ u) {x : ℝ} (hx : 0 ≤ x) : UClose u t x x := by
  have := one_le_G_pow hu t
  exact uclose_iff.2 ⟨hu, hx, hx, by nlinarith, by nlinarith⟩

/-- Close numbers have the same support. -/
theorem uclose_pos_iff {u t : ℕ} {x y : ℝ} (h : UClose u t x y) : 0 < x ↔ 0 < y := by
  obtain ⟨hu, hx, hy, h1, h2⟩ := uclose_iff.1 h
  have hG := one_le_G_pow hu t
  constructor
  · intro hx'
    by_contra hy'
    have : y = 0 := le_antisymm (not_lt.1 hy') hy
    rw [this, mul_zero] at h1
    linarith
  · intro hy'
    by_contra hx'
    have : x = 0 := le_antisymm (not_lt.1 hx') hx
    rw [this, mul_zero] at h2
    linarith

/-- Exact finite sums keep the closeness index. -/
theorem uclose_sum {ι : Type*} (s : Finset ι) {u t : ℕ} (hu : 2 ≤ u) {f g : ι → ℝ}
    (h : ∀ i ∈ s, UClose u t (f i) (g i)) : UClose u t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine uclose_iff.2 ⟨hu, Finset.sum_nonneg fun i hi => (h i hi).2.1,
    Finset.sum_nonneg fun i hi => (h i hi).2.2.1, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (uclose_iff.1 (h i hi)).2.2.2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (uclose_iff.1 (h i hi)).2.2.2.2

/-- Normalising two entrywise close nonnegative vectors doubles the index. -/
theorem uclose_normalize {ι : Type*} [Fintype ι] {u t : ℕ} (hu : 2 ≤ u) {w q : ι → ℝ}
    (h : ∀ j, UClose u t (w j) (q j)) (hw : 0 < ∑ j, w j) :
    0 < ∑ j, q j ∧ ∀ j, UClose u (2 * t) (w j / ∑ k, w k) (q j / ∑ k, q k) := by
  have hs := uclose_sum Finset.univ hu fun j _ => h j
  have hq := (uclose_pos_iff hs).1 hw
  refine ⟨hq, fun j => ?_⟩
  rw [two_mul]
  exact uclose_div (h j) hs hw hq

/-- `Γ_u(t) ≥ 0`. -/
theorem gamma_nonneg {u : ℕ} (hu : 2 ≤ u) (t : ℕ) : 0 ≤ gamma u t := by
  rw [gamma_eq]; linarith [one_le_G_pow hu t]

/-- `Γ_u(k) ≤ 4k 2^{-u}` once `4k ≤ 2^u`. -/
theorem gamma_le {u k : ℕ} (hu : 2 ≤ u) (hk : 4 * k ≤ 2 ^ u) :
    gamma u k ≤ 4 * k / 2 ^ u := by
  set ε : ℝ := (2 : ℝ) ^ (1 - (u : ℤ)) with hε
  have hε2 : ε = 2 / 2 ^ u := by
    rw [hε, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  have hpu : (0 : ℝ) < 2 ^ u := by positivity
  have hk' : (k : ℝ) * ε ≤ 1 / 2 := by
    rw [hε2, mul_div_assoc', div_le_iff₀ hpu]
    have : ((4 * k : ℕ) : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    linarith
  have hε0 : 0 < ε := two_zpow_pos u
  have hε1 : ε ≤ 1 / 2 := two_zpow_le_half hu
  have hbern : 1 - k * ε ≤ (1 - ε) ^ k := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) k
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpos : 0 < 1 - (k : ℝ) * ε := by linarith
  have hGk : G u ^ k = 1 / (1 - ε) ^ k := by rw [G, div_pow, one_pow]
  rw [gamma_eq, hGk]
  have h1 : 1 / (1 - ε) ^ k ≤ 1 / (1 - k * ε) := one_div_le_one_div_of_le hpos hbern
  have h2 : 1 / (1 - (k : ℝ) * ε) - 1 ≤ 2 * k * ε := by
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hε0.le]
  have h3 : 2 * (k : ℝ) * ε = 4 * k / 2 ^ u := by rw [hε2]; ring
  linarith

/-! ### Label perturbation with fixed transitions -/

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Cycle ratios with the same transitions and labels within a factor `L` change by at most
`L²`. -/
theorem cycleRatio_le_of_labels {M M' : MarkovChain S} (hP : ∀ i j, M'.P i j = M.P i j)
    {L : ℝ} (hL : 1 ≤ L) (hr0 : ∀ i j, 0 < M.P i j → 0 ≤ M.r i j)
    (hr : ∀ i j, 0 < M.P i j → M'.r i j ≤ L * M.r i j)
    (hd : ∀ i j, 0 < M.P i j → M.d i j ≤ L * M'.d i j)
    {B : Set S} [DecidablePred (· ∈ B)] (hB : M.IsBSCC B) {c : S} (hc : c ∈ B) :
    0 ≤ M.cycleRatio c ∧ M'.cycleRatio c ≤ L ^ 2 * M.cycleRatio c := by
  have hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j := fun i j => by rw [hP]
  have hB' : M'.IsBSCC B := (isBSCC_iff_of_supp hsupp B).2 hB
  have hPm : M'.P = M.P := by ext i j; exact hP i j
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hD, e⟩ := cycleRatio_mul_treeEdgeSum M hB hc
  obtain ⟨hD', e'⟩ := cycleRatio_mul_treeEdgeSum M' hB' hc
  rw [hPm] at hD' e'
  have hA : ∀ i : {x // x ∈ B}, 0 ≤ treeWeight M.P (· ∈ B) i := fun i =>
    det_killedMatrix_nonneg _ M.P_nonneg fun k _ => M.P_row_sum k
  have hz : ∀ i j, ¬ 0 < M.P i j → M.P i j = 0 := fun i j h =>
    le_antisymm (not_lt.1 h) (M.P_nonneg i j)
  have sr0 : ∀ i, 0 ≤ M.stepMean M.r i := fun i => Finset.sum_nonneg fun j _ => by
    by_cases h : 0 < M.P i j
    · exact mul_nonneg (M.P_nonneg i j) (hr0 i j h)
    · rw [hz i j h, zero_mul]
  have sr : ∀ i, M'.stepMean M'.r i ≤ L * M.stepMean M.r i := fun i => by
    unfold stepMean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hP]
    by_cases h : 0 < M.P i j
    · calc M.P i j * M'.r i j ≤ M.P i j * (L * M.r i j) :=
            mul_le_mul_of_nonneg_left (hr i j h) (M.P_nonneg i j)
        _ = L * (M.P i j * M.r i j) := by ring
    · rw [hz i j h]; simp
  have sd : ∀ i, M.stepMean M.d i ≤ L * M'.stepMean M'.d i := fun i => by
    unfold stepMean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hP]
    by_cases h : 0 < M.P i j
    · calc M.P i j * M.d i j ≤ M.P i j * (L * M'.d i j) :=
            mul_le_mul_of_nonneg_left (hd i j h) (M.P_nonneg i j)
        _ = L * (M.P i j * M'.d i j) := by ring
    · rw [hz i j h]; simp
  have hN0 : 0 ≤ ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (sr0 i)
  have hcr : 0 ≤ M.cycleRatio c := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hD
    linarith
  refine ⟨hcr, ?_⟩
  have hN : ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M'.stepMean M'.r i ≤
      L * ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc treeWeight M.P (· ∈ B) i * M'.stepMean M'.r i
        ≤ treeWeight M.P (· ∈ B) i * (L * M.stepMean M.r i) :=
          mul_le_mul_of_nonneg_left (sr i) (hA i)
      _ = _ := by ring
  have hDD : ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M.stepMean M.d i ≤
      L * ∑ i : {x // x ∈ B}, treeWeight M.P (· ∈ B) i * M'.stepMean M'.d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc treeWeight M.P (· ∈ B) i * M.stepMean M.d i
        ≤ treeWeight M.P (· ∈ B) i * (L * M'.stepMean M'.d i) :=
          mul_le_mul_of_nonneg_left (sd i) (hA i)
      _ = _ := by ring
  calc M'.cycleRatio c ≤ L * L * M.cycleRatio c := le_of_mul_eq hD' hcr hL0 e' e hN hDD
    _ = _ := by ring

/-- Values with the same transitions and labels within a factor `L` change by at most `L²`. -/
theorem expectedMPR_le_of_labels {M M' : MarkovChain S} (hP : ∀ i j, M'.P i j = M.P i j)
    {L : ℝ} (hL : 1 ≤ L) (hr0 : ∀ i j, 0 < M.P i j → 0 ≤ M.r i j)
    (hr : ∀ i j, 0 < M.P i j → M'.r i j ≤ L * M.r i j)
    (hd : ∀ i j, 0 < M.P i j → M.d i j ≤ L * M'.d i j) (s : S) :
    M'.expectedMPR s ≤ L ^ 2 * M.expectedMPR s := by
  classical
  have hsupp : ∀ i j, 0 < M.P i j ↔ 0 < M'.P i j := fun i j => by rw [hP]
  let e : M.BSCC ≃ M'.BSCC := Equiv.subtypeEquivRight fun C => (isBSCC_iff_of_supp hsupp C).symm
  let rep : M.BSCC → S := fun C => C.2.1.some
  rw [M'.expectedMPR_eq_sum (rep ∘ e.symm) (fun C => (e.symm C).2.1.some_mem) s,
    M.expectedMPR_eq_sum rep (fun C => C.2.1.some_mem) s, Finset.mul_sum,
    ← e.sum_comp]
  refine Finset.sum_le_sum fun C _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change M'.reachProb s C.val * M'.cycleRatio (rep C) ≤ _
  have hc : rep C ∈ C.val := C.2.1.some_mem
  obtain ⟨hcr0, hcr⟩ := cycleRatio_le_of_labels hP hL hr0 hr hd C.2 hc
  have h1 : ∀ i j, M'.P i j ≤ 1 * M.P i j := fun i j => by rw [hP, one_mul]
  have h2 : ∀ i j, M.P i j ≤ 1 * M'.P i j := fun i j => by rw [hP, one_mul]
  have hreach : M'.reachProb s C.val = M.reachProb s C.val := by
    have a := reachProb_le_pow hsupp le_rfl h1 h2 (fun x => ¬ M.IsRecurrent x)
      (fun _ => Iff.rfl) C.2 s
    have hB' : M'.IsBSCC C.val := (isBSCC_iff_of_supp hsupp C.val).2 C.2
    have b := reachProb_le_pow (M := M') (M' := M) (fun i j => (hsupp i j).symm) le_rfl h2 h1
      (fun x => ¬ M'.IsRecurrent x) (fun _ => Iff.rfl) hB' s
    simp only [one_pow, one_mul] at a b
    exact le_antisymm a b
  have hr0' : 0 ≤ M.reachProb s C.val := ENNReal.toReal_nonneg
  rw [hreach]
  calc M.reachProb s C.val * M'.cycleRatio (rep C)
      ≤ M.reachProb s C.val * (L ^ 2 * M.cycleRatio (rep C)) :=
        mul_le_mul_of_nonneg_left hcr hr0'
    _ = _ := by ring

/-- **Label perturbation**: with the same transitions, nonnegative
rewards and labels within a factor `L ≥ 1` of each other on every edge, the values differ by
at most `(L² - 1) C`, where `C` bounds the edge rates of `M`. -/
theorem abs_expectedMPR_sub_le_of_labels {M M' : MarkovChain S}
    (hP : ∀ i j, M'.P i j = M.P i j) {L C : ℝ} (hL : 1 ≤ L)
    (hr0 : ∀ i j, 0 < M.P i j → 0 ≤ M.r i j)
    (hr : ∀ i j, 0 < M.P i j → M'.r i j ≤ L * M.r i j ∧ M.r i j ≤ L * M'.r i j)
    (hd : ∀ i j, 0 < M.P i j → M'.d i j ≤ L * M.d i j ∧ M.d i j ≤ L * M'.d i j)
    (hC : ∀ i j, 0 < M.P i j → M.r i j / M.d i j ≤ C) (s : S) :
    |M.expectedMPR s - M'.expectedMPR s| ≤ (L ^ 2 - 1) * C := by
  have hL0 : 0 < L := by linarith
  have hP' : ∀ i j, M.P i j = M'.P i j := fun i j => (hP i j).symm
  have hv1 := expectedMPR_le_of_labels hP hL hr0 (fun i j h => (hr i j h).1)
    (fun i j h => (hd i j h).2) s
  have hv2 := expectedMPR_le_of_labels (M := M') (M' := M) hP' hL
    (fun i j h => by
      have h' : 0 < M.P i j := by rwa [hP] at h
      have := (hr i j h').2
      have := hr0 i j h'
      by_contra hneg
      nlinarith)
    (fun i j h => (hr i j (by rwa [hP] at h)).2) (fun i j h => (hd i j (by rwa [hP] at h)).1) s
  have hv := M.expectedMPR_mem_Icc' s (a := 0) (b := C) fun i j h =>
    ⟨by simpa using hr0 i j h, (div_le_iff₀ (M.d_pos i j h)).1 (hC i j h)⟩
  set v := M.expectedMPR s
  set v' := M'.expectedMPR s
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hC0 : 0 ≤ C := hv.1.trans hv.2
  rw [abs_le]
  constructor
  · -- v' ≤ L² v
    have : v' - v ≤ (L ^ 2 - 1) * v := by linarith
    nlinarith [hv.1, hv.2]
  · -- v ≤ L² v'
    rcases le_or_gt (v - v') 0 with h | h
    · nlinarith
    · have k1 : v - v' ≤ L ^ 2 * (v - v') := le_mul_of_one_le_left h.le hL2
      have k2 : L ^ 2 * (v - v') ≤ (L ^ 2 - 1) * v := by nlinarith
      have k3 : (L ^ 2 - 1) * v ≤ (L ^ 2 - 1) * C :=
        mul_le_mul_of_nonneg_left hv.2 (by linarith)
      linarith

/-- **Value comparison from entrywise closeness**: Lemma 7.9 for the transitions, then the
label perturbation for the labels. -/
theorem abs_expectedMPR_sub_le_of_uclose {T : Type} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (E M₂ : MarkovChain T) {u t t' : ℕ}
    {C : ℝ} (hP : ∀ i j, UClose u t (E.P i j) (M₂.P i j))
    (hlab : ∀ i j, 0 < E.P i j →
      UClose u t' (E.r i j) (M₂.r i j) ∧ UClose u t' (E.d i j) (M₂.d i j))
    (hrpos : ∀ i j, 0 < E.P i j → 0 < E.r i j)
    (hC : ∀ i j, 0 < E.P i j → E.r i j / E.d i j ≤ C)
    (hη : 4 * (Fintype.card T : ℝ) * gamma u t ≤ 1) (s : T) :
    |E.expectedMPR s - M₂.expectedMPR s| ≤
      (4 * Fintype.card T * gamma u t + gamma u (2 * t')) * C := by
  have hu : 2 ≤ u := (hP s s).1
  have hsupp : ∀ i j, 0 < E.P i j ↔ 0 < M₂.P i j := fun i j => uclose_pos_iff (hP i j)
  let M₁ : MarkovChain T :=
    { P := M₂.P, r := E.r, d := E.d, P_nonneg := M₂.P_nonneg, P_row_sum := M₂.P_row_sum,
      d_pos := fun i j h => E.d_pos i j ((hsupp i j).2 h) }
  have hN : (1 : ℝ) ≤ Fintype.card T := by
    have : 0 < Fintype.card T := Fintype.card_pos_iff.2 ⟨s⟩
    exact_mod_cast this
  have hg0 := gamma_nonneg hu t
  have hη' : (((gamma u t).toNNReal : NNReal) : ℝ) ≤ ((4 * Fintype.card T : ℕ) : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hg0]
    push_cast
    rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 4 * Fintype.card T)]
    linarith
  have h1 := lemma_7_9 T E M₁ (gamma u t).toNNReal C hsupp
    (fun i j h => ⟨rfl, rfl, hrpos i j h⟩) (fun i j _ => (hP i j).2.2.2) hη' hC s
  rw [Real.coe_toNNReal _ hg0] at h1
  have h2 := abs_expectedMPR_sub_le_of_labels (M := M₁) (M' := M₂) (fun i j => rfl)
    (L := G u ^ t') (C := C) (one_le_G_pow hu t')
    (fun i j h => (hrpos i j ((hsupp i j).2 h)).le)
    (fun i j h => by
      obtain ⟨-, -, -, a, b⟩ := uclose_iff.1 (hlab i j ((hsupp i j).2 h)).1
      exact ⟨b, a⟩)
    (fun i j h => by
      obtain ⟨-, -, -, a, b⟩ := uclose_iff.1 (hlab i j ((hsupp i j).2 h)).2
      exact ⟨b, a⟩)
    (fun i j h => hC i j ((hsupp i j).2 h)) s
  have hg2 : (G u ^ t') ^ 2 - 1 = gamma u (2 * t') := by
    rw [gamma_eq, ← pow_mul, mul_comm]
  rw [hg2] at h2
  calc |E.expectedMPR s - M₂.expectedMPR s|
      ≤ |M₁.expectedMPR s - E.expectedMPR s| + |M₁.expectedMPR s - M₂.expectedMPR s| := by
        rw [abs_sub_comm (M₁.expectedMPR s)]
        exact abs_sub_le _ _ _
    _ ≤ 4 * Fintype.card T * gamma u t * C + gamma u (2 * t') * C := add_le_add h1 h2
    _ = _ := by ring

/-- **Rate bound after a label perturbation.** If the labels of `M₂` are `(u,t)`-close to those
of `E` on the edges of `E`, every edge of `M₂` is an edge of `E`, and the edge rates of `E` are at
most `C ≥ 0`, then the edge rates of `M₂` are at most `(1 + Γ_u(t))² C`. -/
theorem rate_le_of_uclose {T : Type} [Fintype T] [DecidableEq T] (E M₂ : MarkovChain T)
    {u t : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hsupp : ∀ i j, 0 < M₂.P i j → 0 < E.P i j)
    (hlab : ∀ i j, 0 < E.P i j →
      UClose u t (E.r i j) (M₂.r i j) ∧ UClose u t (E.d i j) (M₂.d i j))
    (hC : ∀ i j, 0 < E.P i j → E.r i j / E.d i j ≤ C) :
    ∀ i j, 0 < M₂.P i j → M₂.r i j / M₂.d i j ≤ (1 + gamma u t) ^ 2 * C := by
  intro i j h
  have hE := hsupp i j h
  obtain ⟨hu, -, -, -, hr⟩ := uclose_iff.1 (hlab i j hE).1
  obtain ⟨-, -, -, hd, -⟩ := uclose_iff.1 (hlab i j hE).2
  have hG : 1 + gamma u t = G u ^ t := by rw [gamma_eq]; ring
  have hGt := one_le_G_pow hu t
  have hEd := E.d_pos i j hE
  have hM₂d := M₂.d_pos i j h
  have h1 := (div_le_iff₀ hEd).1 (hC i j hE)
  rw [hG, div_le_iff₀ hM₂d]
  calc M₂.r i j ≤ G u ^ t * E.r i j := hr
    _ ≤ G u ^ t * (C * E.d i j) := by gcongr
    _ ≤ G u ^ t * (C * (G u ^ t * M₂.d i j)) := by gcongr
    _ = (G u ^ t) ^ 2 * C * M₂.d i j := by ring

/-! ### Rounded normalisation -/

/-- The encoding test for zero agrees with the value. -/
theorem UFloat_isZero_eq_false_iff {u : ℕ} (a : UFloat u) : a.isZero = false ↔ 0 < a.toReal := by
  cases a with
  | zero => simp [UFloat.isZero, UFloat.toReal]
  | positive m e h1 h2 =>
    simp only [UFloat.isZero, UFloat.toReal, true_iff]
    have : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) h1
    positivity

/-- The encoding test for zero agrees with the value. -/
theorem UFloat_isZero_eq_true_iff {u : ℕ} (a : UFloat u) : a.isZero = true ↔ a.toReal = 0 := by
  cases a with
  | zero => simp [UFloat.isZero, UFloat.toReal]
  | positive m e h1 h2 =>
    simp only [UFloat.isZero, Bool.false_eq_true, false_iff]
    exact ((UFloat_isZero_eq_false_iff (UFloat.positive m e h1 h2)).1 rfl).ne'

/-- Rounding zero down gives zero. -/
theorem roundsDown_zero_iff {u : ℕ} (c : UFloat u) : UFloat.RoundsDown 0 c ↔ c.toReal = 0 := by
  constructor
  · intro h; exact le_antisymm h.1 c.toReal_nonneg
  · intro h
    exact ⟨h.le, fun b hb => by rw [h]; exact hb⟩

/-- Rounding the entries of a row divided by any positive divisor and then normalising exactly
gives probabilities `(u,2)`-close to those of the exact normalisation. -/
theorem uclose_normalize_rounded {ι : Type*} [Fintype ι] {u : ℕ} (hu : 2 ≤ u) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j) {T : ℝ} (hT : 0 < T) {b : ι → UFloat u}
    (hb : ∀ j, UFloat.RoundsDown (a j / T) (b j)) :
    0 < ∑ j, (b j).toReal ∧
      ∀ j, UClose u 2 (a j / ∑ k, a k) ((b j).toReal / ∑ k, (b k).toReal) := by
  have hc : ∀ j, UClose u 1 (a j / T) (b j).toReal := fun j =>
    uclose_roundsDown hu (div_nonneg (ha j) hT.le) (hb j)
  have hw : 0 < ∑ j, a j / T := by rw [← Finset.sum_div]; positivity
  obtain ⟨hpos, hcl⟩ := uclose_normalize hu hc hw
  refine ⟨hpos, fun j => ?_⟩
  have := hcl j
  rwa [← Finset.sum_div, div_div_div_cancel_right₀ hT.ne'] at this

/-- A row divided by a rounded sum of its entries is an ANR (Lemma 7.8(ii)). -/
theorem anr_of_rounded {ι : Type*} [Fintype ι] {u : ℕ} (hu : 2 ≤ u) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j) {xs : List (UFloat u)} {T : UFloat u}
    (hxs : (xs.map UFloat.toReal).sum = ∑ j, a j)
    (hT : UFloat.RoundedSum UFloat.RoundsDown xs T)
    {b : ι → UFloat u} (hb : ∀ j, UFloat.RoundsDown (a j / T.toReal) (b j)) {N : ℕ}
    (hN : xs.length ≤ N) (hN1 : 1 ≤ N) :
    0 < T.toReal ∧ 0 < UFloat.coeffSum b ∧ UClose u N (UFloat.coeffSum b) 1 := by
  obtain ⟨hs1, hs2⟩ := roundedSum_bounds hu hT
  rw [hxs] at hs1 hs2
  have hG := one_le_G hu
  have hGl := one_le_G_pow hu xs.length
  have hTpos : 0 < T.toReal := by
    by_contra h
    have h0 : T.toReal = 0 := le_antisymm (not_lt.1 h) T.toReal_nonneg
    rw [h0, mul_zero] at hs2
    linarith
  have hbnd : ∀ j, (b j).toReal ≤ a j / T.toReal ∧ a j / T.toReal ≤ G u * (b j).toReal :=
    fun j => by
      obtain ⟨h1, h2, -⟩ := roundsDown_bounds hu (div_nonneg (ha j) hTpos.le) (hb j)
      exact ⟨h1, h2⟩
  set B := UFloat.coeffSum b with hB
  have hB1 : B ≤ (∑ j, a j) / T.toReal := by
    rw [hB, UFloat.coeffSum, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (hbnd j).1
  have hB2 : (∑ j, a j) / T.toReal ≤ G u * B := by
    rw [hB, UFloat.coeffSum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hbnd j).2
  have hq1 : 1 ≤ (∑ j, a j) / T.toReal := by rw [le_div_iff₀ hTpos]; linarith
  have hq2 : (∑ j, a j) / T.toReal ≤ G u ^ xs.length := by rw [div_le_iff₀ hTpos]; exact hs2
  have hBpos : 0 < B := by nlinarith
  have hGN : G u ^ xs.length ≤ G u ^ N := G_pow_mono hu hN
  have hG1N : G u ≤ G u ^ N := by simpa using G_pow_mono hu hN1
  refine ⟨hTpos, hBpos, uclose_iff.2 ⟨hu, hBpos.le, zero_le_one, by linarith, by nlinarith⟩⟩


/-! ### Decoded chains, rate bounds and the final polynomial -/

/-- The decoded chain of a valid working chain has positive rewards on its edges. -/
theorem toReal_r_pos {T : Type} [Fintype T] [DecidableEq T] {u : ℕ} (M : ApproxChain u T)
    (hM : M.Valid) : ∀ i j, 0 < (M.toReal hM).P i j → 0 < (M.toReal hM).r i j := by
  intro i j h
  have hc : 0 < (M.coeff i j).toReal := (div_pos_iff_of_pos_right (hM.sum_pos i)).1 h
  exact (hM.labels_pos i j ((UFloat_isZero_eq_false_iff _).2 hc)).1

/-- A rate bound on a chain with positive rewards is positive: every row has an edge. -/
theorem rate_bound_pos {T : Type} [Fintype T] [DecidableEq T] (M : MarkovChain T) {C : ℝ}
    (hr : ∀ i j, 0 < M.P i j → 0 < M.r i j)
    (hC : ∀ i j, 0 < M.P i j → M.r i j / M.d i j ≤ C) (s : T) : 0 < C := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < M.P s j := by
    by_contra h
    push Not at h
    have : ∑ j, M.P s j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    rw [M.P_row_sum] at this
    linarith
  exact (div_pos (hr s j hj) (M.d_pos s j hj)).trans_le (hC s j hj)

/-- The precision `u ≥ 1000 n²` makes `2^u` exceed `1000 n²`. -/
theorem precision_lt_two_pow {n u : ℕ} (hu : 1000 * n ^ 2 ≤ u) : 1000 * n ^ 2 < 2 ^ u :=
  hu.trans_lt Nat.lt_two_pow_self

/-- The paper's polynomial `64 C n² (4n+3)` is at most `256 (n+1)³ (C+1)³`. -/
theorem eliminationError_le (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    64 * C * (n : ℝ) ^ 2 * (4 * n + 3) ≤ 256 * ((n : ℝ) + 1) ^ 3 * (C + 1) ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) ^ 2 * (4 * n + 3) ≤ 4 * ((n : ℝ) + 1) ^ 3 := by nlinarith
  have h2 : C ≤ (C + 1) ^ 3 := by nlinarith [sq_nonneg C, sq_nonneg (C + 1)]
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ 3 := by positivity
  calc 64 * C * (n : ℝ) ^ 2 * (4 * n + 3) = 64 * C * ((n : ℝ) ^ 2 * (4 * n + 3)) := by ring
    _ ≤ 64 * C * (4 * ((n : ℝ) + 1) ^ 3) := by gcongr
    _ = 256 * ((n : ℝ) + 1) ^ 3 * C := by ring
    _ ≤ 256 * ((n : ℝ) + 1) ^ 3 * (C + 1) ^ 3 := by gcongr

/-- The paper's polynomial `ApproxPrecision.eliminationError n C = 64 C n² (4n+3)`
(`δ₁ = δ₂` of Lemmas 7.10 and 7.11), read in `ℝ`. -/
theorem eliminationError_cast (n : ℕ) (C : ℚ) :
    ((ApproxPrecision.eliminationError n C : ℚ) : ℝ) =
      64 * (C : ℝ) * (n : ℝ) ^ 2 * (4 * n + 3) := by
  simp only [ApproxPrecision.eliminationError]
  push_cast
  ring

end FMS.Sec7

end
