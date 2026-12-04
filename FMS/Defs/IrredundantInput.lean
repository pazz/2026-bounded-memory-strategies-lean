module

public import FMS.Defs.ReachabilityInput
public import FMS.Statements.Sec4.Irredundant

/-!
# The reduction game `G_φ` as an encoded input

Source: Section 4.2 and the proof of
Corollary 3.6 ("Hardness is Theorem 3.5; the games
`G_φ` meet the input convention of §3"):

> The construction has polynomial size because `b ≤ k ≤ n`. All its randomised transitions
> are uniform distributions, over `{1,…,m}` at the start and over `2m` successors at `g`. A
> uniform distribution over `r` outcomes has an exact `u`-bit ANR: take `r` equal coefficients
> `c ∈ ℚ(u)` that are `(u,1)`-close to `1/r` (Proposition 7.7(1)). Normalisation
> gives exactly `1/r`, and `rc` is `(u,1)`-close to `1`. Hence `G_φ` meets the input
> convention of §3.

The game `G_φ = irGame φ k` (on `IRState n m k`, actions `Bool`, signals `IRSig n m`) and its
target `irTarget` are paper definitions in the frozen Theorem 3.5 file
`FMS/Statements/Sec4/Irredundant.lean`, which this file imports (so this `Defs` file sits above
that statement file; it adds no statement).

## Encoding

* **Relabelling.** States and signals are numbered by `Fintype.equivFin` (`irStateEquiv`,
  `irSigEquiv`), actions by `finTwoEquiv.symm : Bool ≃ Fin 2`. `irGameFin φ k` is `G_φ`
  relabelled along these equivalences (`ReachabilityGame.relabel`) and `irTargetFin` is the
  image of `{⊤}`. The numbering is noncomputable (`Fintype.equivFin`); the size of the input
  depends only on the cardinalities, and the machine-model step (computing the map in
  polynomial time) is documented, not formalised.
* **Rows** (`irTable`). Row `(s, a)` lists the outcomes of `G_φ`: `m` outcomes (one per `β`)
  at `start`, `2m` outcomes (`⊤, ⊥_1, …, ⊥_{2m-1}`) at `g`, and the single Dirac outcome
  `irStep φ s a` elsewhere.
* **Exact uniform ANRs.** The paper takes an arbitrary `u` and coefficients `(u,1)`-close to
  `1/r`. Here `u = 2` (the least precision at which `(u,t)`-closeness is defined, `UClose`),
  and the uniform coefficient over `r ≥ 1` outcomes is the power of two
  `c_r = 2 · 2^(-size r) = 2^(1 - size r)` (`uniformCoeff r`, mantissa `2` with exactly two
  bits, exponent `size r`, the binary length of `r`). It is `(2,1)`-close to `1/r`
  (`1 ≤ r·c_r < 2`), normalisation gives exactly `1/r`, and `r·c_r` is `(2,1)`-close to `1`,
  hence `(2, |Sig|²·|S|)`-close (`irInput_hasANR`). Dirac rows use the exact coefficient
  `1 = 2·2^(-1)` (`oneCoeff 2`).
* **Thresholds.** `irLower m = p - η = 1/(2m) - 1/(m·2^(m+1))` and `irUpper m = p = 1/(2m)`
  as rationals, given in binary (`InputNumber.binary`) in `ReachabilityInput.inputSize`.

The definitional lemmas `irInput_valid`, `irInput_hasANR` and `irInput_represents` say that
`irInput φ k` is a valid ANR encoding of `irGameFin φ k`. That `irGameFin` has the same lower
values as `irGame` (relabelling invariance), and the polynomial bounds on
`Fintype.card (IRState n m k)`, `Fintype.card (IRSig n m)`, the number of entries
(`RowTable.card_index`), `gameSize` and the binary sizes of `irLower m`, `irUpper m`, are left
to statements.
-/

@[expose] public section

namespace FMS

open FOR.ExFOR Statements.IrredundantLB

/-! ## Generic facts -/

theorem RowTable.card_index {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A]
    (tab : RowTable k S A Sig) :
    Fintype.card tab.Index = ∑ s, ∑ a, tab.len s a := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp

namespace FOR.ExFOR

/-- The power-of-two coefficient `2 · 2^(-size r) = 2^(1 - size r)` of a uniform row over `r`
outcomes, at precision `2`. -/
def uniformCoeff (r : ℕ) : ANRCoeff := .positive 2 (r.size : ℤ)

theorem uniformCoeff_value (r : ℕ) :
    (uniformCoeff r).number.value = 2 * (2 : ℚ) ^ (-(r.size : ℤ)) := by
  simp [uniformCoeff, ANRCoeff.number, InputNumber.value]

theorem uniformCoeff_value_pos (r : ℕ) : 0 < (uniformCoeff r).number.value := by
  rw [uniformCoeff_value]
  positivity

/-- `1 ≤ r · c_r ≤ 2` for `r ≥ 1`. -/
theorem uniformCoeff_mass_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ (r : ℚ) * (uniformCoeff r).number.value ∧
      (r : ℚ) * (uniformCoeff r).number.value ≤ 2 := by
  have hsize : 0 < r.size := Nat.size_pos.mpr hr
  obtain ⟨j, hj⟩ : ∃ j, r.size = j + 1 := ⟨r.size - 1, by omega⟩
  have hlo : 2 ^ j ≤ r := Nat.lt_size.mp (by omega)
  have hhi : r < 2 ^ (j + 1) := hj ▸ Nat.lt_size_self r
  have hlo' : (2 : ℚ) ^ j ≤ r := by exact_mod_cast hlo
  have hhi' : (r : ℚ) ≤ 2 ^ (j + 1) := by exact_mod_cast hhi.le
  have hval : (uniformCoeff r).number.value = 1 / 2 ^ j := by
    rw [uniformCoeff_value, hj, zpow_neg, zpow_natCast, pow_succ]
    field_simp
  rw [hval]
  have hpos : (0 : ℚ) < 2 ^ j := by positivity
  constructor
  · rw [mul_one_div, le_div_iff₀ hpos]
    linarith
  · rw [mul_one_div, div_le_iff₀ hpos]
    rw [pow_succ] at hhi'
    linarith

end FOR.ExFOR

/-- `x ∈ [1, 2]` is `(2, t)`-close to `1` for `t ≥ 1`. -/
theorem uclose_two_of_mem_Icc {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    UClose 2 t x 1 := by
  refine ⟨le_rfl, by linarith, zero_le_one, ?_⟩
  have hmin : min x 1 = 1 := min_eq_right h1
  have hmax : max x 1 = x := max_eq_left h1
  unfold rdist
  rw [hmin, hmax, ite_eq_right one_ne_zero, div_one]
  apply ENNReal.ofReal_le_ofReal
  have hg : gamma 2 t = 2 ^ t - 1 := by
    unfold gamma
    norm_num
  rw [hg]
  have : (2 : ℝ) ≤ 2 ^ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  linarith

/-! ## The row table of `G_φ` -/

namespace IrredundantInput

variable {n m k : ℕ}

/-- Number of listed outcomes of row `s`: `m` at `start`, `2m` at `g`, one elsewhere. -/
def irLen : IRState n m k → ℕ
  | .start => m
  | .g => 2 * m
  | _ => 1

/-- The listed outcomes: `(⊤ or ⊥_r).emit` at `g`, `(initQ β false 0).emit` at `start`, the
Dirac outcome `(irStep φ s a).emit` elsewhere. -/
def irOut [NeZero m] (φ : DNF n m) :
    (s : IRState n m k) → (Fin 2 → Bool) → Fin (irLen s) → (Fin 2 → IRSig n m) × IRState n m k
  | .start, _, β => (IRState.initQ (n := n) (m := m) (k := k) β false 0).emit
  | .g, _, r => (gSucc (n := n) (k := k) (r : Fin (2 * m))).emit
  | .initQ β γ j, a, _ => (irStep φ (.initQ β γ j) a).emit
  | .evalQ β γ i j v V VS b, a, _ => (irStep φ (.evalQ β γ i j v V VS b) a).emit
  | .select β γ i v V VS b, a, _ => (irStep φ (.select β γ i v V VS b) a).emit
  | .top, a, _ => (irStep φ .top a).emit
  | .bot r, a, _ => (irStep φ (.bot r) a).emit

/-- The (constant) coefficient of row `s`: uniform at `start` and `g`, exact `1` elsewhere. -/
def irRowCoeff : IRState n m k → ANRCoeff
  | .start => uniformCoeff m
  | .g => uniformCoeff (2 * m)
  | _ => oneCoeff 2

/-- The explicit row table of `G_φ`. -/
abbrev irTable [NeZero m] (φ : DNF n m) (k : ℕ) : RowTable 2 (IRState n m k) Bool (IRSig n m) where
  len s _ := irLen s
  out := irOut φ
  coeff s _ _ := irRowCoeff s

/-- Numbering of the states of `G_φ`. -/
noncomputable def irStateEquiv (n m k : ℕ) : IRState n m k ≃ Fin (Fintype.card (IRState n m k)) :=
  Fintype.equivFin _

/-- Numbering of the signals of `G_φ`. -/
noncomputable def irSigEquiv (n m : ℕ) : IRSig n m ≃ Fin (Fintype.card (IRSig n m)) :=
  Fintype.equivFin _

/-- `G_φ` on numbered alphabets. -/
noncomputable def irGameFin [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityGame 2 (Fin (Fintype.card (IRState n m k))) (Fin 2)
      (Fin (Fintype.card (IRSig n m))) :=
  (irGame φ k).relabel (irStateEquiv n m k) finTwoEquiv.symm (irSigEquiv n m)

/-- The target `{⊤}` on numbered states. -/
noncomputable def irTargetFin (n m k : ℕ) : Finset (Fin (Fintype.card (IRState n m k))) :=
  (irTarget n m k).map (irStateEquiv n m k).toEmbedding

/-- The encoded input `G_φ`: precision `2`, initial state `start` with neutral signals, and
the rows of `irTable`. -/
noncomputable def irInput [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityInput 2 (Fintype.card (IRState n m k)) 2 (Fintype.card (IRSig n m))
      (Fintype.card (irTable φ k).Index) :=
  ReachabilityInput.ofTable (irStateEquiv n m k) finTwoEquiv.symm (irSigEquiv n m) 2 .start
    (fun _ => .neutral) (irTable φ k)

/-- The lower threshold `l = p - η = 1/(2m) - 1/(m·2^(m+1))` of the reduction. -/
def irLower (m : ℕ) : ℚ := 1 / (2 * m) - 1 / (m * 2 ^ (m + 1))

/-- The upper threshold `u = p = 1/(2m)` of the reduction. -/
def irUpper (m : ℕ) : ℚ := 1 / (2 * m)

/-- `l` as a real number, in the form of the frozen Theorem 3.5 statements. -/
theorem irLower_cast (m : ℕ) :
    ((irLower m : ℚ) : ℝ) = 1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) := by
  simp [irLower]

/-- `u` as a real number, in the form of the frozen Theorem 3.5 statements. -/
theorem irUpper_cast (m : ℕ) : ((irUpper m : ℚ) : ℝ) = 1 / (2 * m) := by
  simp [irUpper]

/-! ## The encoding is valid and represents `G_φ` -/

theorem irTable_rowMass [NeZero m] (φ : DNF n m) (s : IRState n m k) (a : Fin 2 → Bool) :
    (irTable φ k).rowMass s a = (irLen s : ℚ) * (irRowCoeff s).number.value := by
  change ∑ _j : Fin (irLen s), (irRowCoeff s).number.value = _
  simp

theorem irTable_rowMass_bounds [NeZero m] (φ : DNF n m) (s : IRState n m k) (a : Fin 2 → Bool) :
    1 ≤ (irTable φ k).rowMass s a ∧ (irTable φ k).rowMass s a ≤ 2 := by
  have hm := NeZero.pos m
  rw [irTable_rowMass]
  cases s with
  | start => exact uniformCoeff_mass_bounds hm
  | g =>
    have := uniformCoeff_mass_bounds (r := 2 * m) (by omega)
    simpa only [irLen, irRowCoeff] using this
  | _ => simp [irLen, irRowCoeff]

theorem irOut_injective [NeZero m] (φ : DNF n m) (s : IRState n m k) (a : Fin 2 → Bool) :
    Function.Injective (irOut φ s a) := by
  cases s with
  | start =>
    intro β₁ β₂ h
    simp only [irOut, IRState.emit, Prod.mk.injEq] at h
    exact (IRState.initQ.inj h.2).1
  | g =>
    intro r₁ r₂ h
    simp only [irOut, IRState.emit, Prod.mk.injEq] at h
    have h := h.2
    unfold gSucc at h
    apply Fin.ext
    split_ifs at h with h₁ h₂ h₂
    all_goals first
      | omega
      | (simp at h; omega)
  | _ =>
    intro j₁ j₂ _
    apply Fin.ext
    have h₁ := j₁.isLt
    have h₂ := j₂.isLt
    simp only [irLen] at h₁ h₂
    omega

/-- The uniform image of `f` is the normalised table of `r` equal coefficients. -/
theorem uniformImage_eq_normalised {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) (c : ℚ) (hc : 0 < c) (o : X) :
    uniformImage f o = (((∑ j with f j = o, c) / ∑ _j : Fin r, c : ℚ) : ℝ) := by
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  change (∑ i, if f i = o then (1 / r : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem irTable_normalises [NeZero m] (φ : DNF n m) (k : ℕ) :
    (irTable φ k).Normalises (irGame φ k) := by
  intro s a o
  cases s with
  | start =>
    change uniformImage _ o = _
    simp only [RowTable.rowMass, irTable, irRowCoeff]
    exact (uniformImage_eq_normalised (r := m)
      (fun β => (IRState.initQ (n := n) (m := m) (k := k) β false 0).emit) _
      (uniformCoeff_value_pos m) o).trans rfl
  | g =>
    change uniformImage _ o = _
    simp only [RowTable.rowMass, irTable, irRowCoeff]
    exact (uniformImage_eq_normalised (r := 2 * m)
      (fun r => (gSucc (n := n) (k := k) r).emit) _
      (uniformCoeff_value_pos (2 * m)) o).trans rfl
  | _ =>
    simp only [RowTable.rowMass, irTable, irRowCoeff, irLen, irOut, oneCoeff_value]
    simp only [irGame, Distr.dirac]
    split_ifs with h <;> simp [h, eq_comm]
    exact (Finset.card_pos.mpr ⟨⟨0, by simp⟩, Finset.mem_univ _⟩).ne

/-- `G_φ` is encoded by a valid table. -/
theorem irInput_valid [NeZero m] (φ : DNF n m) (k : ℕ) : (irInput φ k).Valid := by
  apply ReachabilityInput.ofTable_valid
  · intro s a j
    have h2 : Nat.size 2 = 2 := by simpa using @Nat.size_pow 1
    cases s <;> simp [irRowCoeff, uniformCoeff, oneCoeff, h2]
  · intro s a
    linarith [(irTable_rowMass_bounds φ s a).1]
  · exact irOut_injective φ

/-- The rows of the encoded `G_φ` are exact ANRs at precision `2`. -/
theorem irInput_hasANR [NeZero m] (φ : DNF n m) (k : ℕ) : (irInput φ k).HasANR := by
  apply ReachabilityInput.ofTable_hasANR
  intro s a
  have hS : 0 < Fintype.card (IRState n m k) := Fintype.card_pos_iff.mpr ⟨.start⟩
  have hSig : 0 < Fintype.card (IRSig n m) := Fintype.card_pos_iff.mpr ⟨.neutral⟩
  obtain ⟨h1, h2⟩ := irTable_rowMass_bounds φ s a
  exact uclose_two_of_mem_Icc (Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- The encoded input represents `G_φ` on numbered alphabets. -/
theorem irInput_represents [NeZero m] (φ : DNF n m) (k : ℕ) :
    (irInput φ k).Represents (irGameFin φ k) :=
  ReachabilityInput.ofTable_represents _ _ _ _ _ _ _ rfl rfl (irTable_normalises φ k)

end IrredundantInput

end FMS

end
