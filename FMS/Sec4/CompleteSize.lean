module

public import FMS.Statements.Sec4.CompleteSize
public import FMS.Sec4.Irredundant

/-!
# Corollary 3.6, instance size, and Theorem 3.5 on encoded inputs

Proofs of the three statements of `FMS/Statements/Sec4/CompleteSize.lean` (Corollary 3.6 and its proof,
Theorem 3.5, and the input convention of `G_φ` in Section 4).

* **Relabelling invariance** (proof helper, no TeX counterpart). `G.relabel eS eA eSig` with
  target `T.map eS` has the same absorption horizons, is acyclic except for absorbing
  self-loops when `G` is, and has the same lower value for strategy classes that correspond
  under `pullStrategy` (`lowerValue_relabel`), in particular for the memoryless classes
  (`pullStrategy_image_memoryless`). A strategy on the renamed alphabets is read on the
  original ones by renaming its personal history, signal and actions back (`pullStrategy`);
  `reachFrom` is invariant by induction on the horizon (`reachFrom_relabel`).
* **`theorem_3_5_encoded`.** The game is `irGameFin φ k`, which `irInput φ k`
  validly encodes (`irInput_valid`, `irInput_hasANR`, `irInput_represents`). Thresholds,
  acyclicity, absorption and the promise are transferred from the frozen and proved
  `theorem_3_5_thresholds`, `_acyclic` and `_2` through the relabelling lemmas and
  `irLower_cast`, `irUpper_cast`.
* **`corollary_3_6_size`** (`c = 100`, `e = 4`). With
  `I = R.inputSize T l u`, every alphabet size, the precision, the entry count, `|T|` and the
  binary lengths of `l, u` are at most `I`. The kept entries of the translation cost at most
  their cost in `R` plus a constant, the `|T|·actions²` Dirac entries cost `O(I)` each, and
  `(u - l)/2` has binary length at most `6 + 2(|u| + |l|)` (`bitSize_half_sub_le`). Validity
  of `R` is not used.
* **`theorem_3_5_encoded_size`** (`c = 40000`, `e = 9`, in `X = n + m + 1`).
  `card IRState ≤ 40 X^4` through an injection into a sum of products
  (`card_irState_le_poly`), `card IRSig ≤ X`, the number of entries is at most
  `8m · card IRState` (`card_irTable_index_le`), every coefficient has binary length at most
  `5 + 2m`, and `l`, `u` have binary lengths at most `5 + 3m` and `3 + 2m`.
-/

@[expose] public section

namespace FMS

namespace Sec4

open Statements FOR.ExFOR Statements.IrredundantLB IrredundantInput ReachabilityGame

/-! ## Relabelling invariance (proof helper, no TeX counterpart) -/

section Relabel

variable {k : ℕ} {S A Sig S' A' Sig' : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  [Fintype S'] [Fintype A'] [Fintype Sig']
  (G : ReachabilityGame k S A Sig) (eS : S ≃ S') (eA : A ≃ A') (eSig : Sig ≃ Sig')

/-- A distribution on `A'` read on `A` along `e`. -/
def pullDistr (e : A ≃ A') (d : Distr A') : Distr A where
  prob a := d (e a)
  nonneg a := d.nonneg _
  sum_eq_one := by
    rw [Equiv.sum_comp e (fun a' => d a')]
    exact d.sum_eq_one

/-- A personal history on `(A, Sig)` renamed to `(A', Sig')`. -/
def mapPast (eA : A ≃ A') (eSig : Sig ≃ Sig') (h : PersonalPast A Sig) : PersonalPast A' Sig' :=
  h.map (Prod.map eSig eA)

/-- A strategy on the relabelled alphabets read on the original alphabets. -/
def pullStrategy (eA : A ≃ A') (eSig : Sig ≃ Sig') (σ : HistoryStrategy A' Sig') :
    HistoryStrategy A Sig :=
  fun h s => pullDistr eA (σ (mapPast eA eSig h) (eSig s))

theorem relabel_trans (s : S') (a : Fin k → A') (o : (Fin k → Sig') × S') :
    (G.relabel eS eA eSig).trans s a o =
      G.trans (eS.symm s) (eA.symm ∘ a) (eSig.symm ∘ o.1, eS.symm o.2) := rfl

theorem relabel_trans' (s : S) (a : Fin k → A) (o : (Fin k → Sig) × S) :
    (G.relabel eS eA eSig).trans (eS s) (eA ∘ a) (eSig ∘ o.1, eS o.2) = G.trans s a o := by
  rw [relabel_trans]
  congr 1 <;> simp [Function.comp_def]

/-- Sums over action vectors on `A'` run over action vectors on `A`. -/
theorem sum_actions_relabel {M : Type*} [AddCommMonoid M] (f : (Fin k → A') → M) :
    ∑ a, f a = ∑ a : Fin k → A, f (eA ∘ a) :=
  (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl _) eA) f).symm

/-- Sums over outcomes on `(Sig', S')` run over outcomes on `(Sig, S)`. -/
theorem sum_outcomes_relabel {M : Type*} [AddCommMonoid M] (f : (Fin k → Sig') × S' → M) :
    ∑ o, f o = ∑ o : (Fin k → Sig) × S, f (eSig ∘ o.1, eS o.2) :=
  (Equiv.sum_comp ((Equiv.arrowCongr (Equiv.refl _) eSig).prodCongr eS) f).symm

theorem reachFrom_relabel [DecidableEq S] [DecidableEq S'] (T : Finset S)
    (σ : HistoryProfile k A' Sig') (n : ℕ) (s : S) (h : Fin k → PersonalPast A Sig)
    (t : Fin k → Sig) :
    (G.relabel eS eA eSig).reachFrom (T.map eS.toEmbedding) σ n (eS s)
        (fun j => mapPast eA eSig (h j)) (eSig ∘ t) =
      G.reachFrom T (fun j => pullStrategy eA eSig (σ j)) n s h t := by
  induction n generalizing s h t with
  | zero => simp [ReachabilityGame.reachFrom]
  | succ n ih =>
    simp only [ReachabilityGame.reachFrom, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    split_ifs with hs
    · rfl
    · rw [sum_actions_relabel eA]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_outcomes_relabel eS eSig]
      congr 1
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [relabel_trans']
      congr 1
      rw [← ih]
      congr 1
      funext j
      simp [mapPast]

theorem reachProb_relabel [DecidableEq S] [DecidableEq S'] (T : Finset S)
    (σ : HistoryProfile k A' Sig') (n : ℕ) :
    (G.relabel eS eA eSig).reachProb (T.map eS.toEmbedding) n σ =
      G.reachProb T n (fun j => pullStrategy eA eSig (σ j)) :=
  reachFrom_relabel G eS eA eSig T σ n G.s₀ (fun _ => []) G.sig₀

theorem lowerValue_relabel [DecidableEq S] [DecidableEq S'] (G : ReachabilityGame 2 S A Sig)
    (T : Finset S) (n : ℕ) (C₁ C₂ : Set (HistoryStrategy A Sig))
    (C₁' C₂' : Set (HistoryStrategy A' Sig'))
    (h₁ : pullStrategy eA eSig '' C₁' = C₁) (h₂ : pullStrategy eA eSig '' C₂' = C₂) :
    (G.relabel eS eA eSig).lowerValue (T.map eS.toEmbedding) n C₁' C₂' =
      G.lowerValue T n C₁ C₂ := by
  have hp : ∀ σ π : HistoryStrategy A' Sig',
      (G.relabel eS eA eSig).reachProb (T.map eS.toEmbedding) n ![σ, π] =
        G.reachProb T n ![pullStrategy eA eSig σ, pullStrategy eA eSig π] := by
    intro σ π
    rw [reachProb_relabel]
    congr 1
    funext j
    fin_cases j <;> rfl
  unfold ReachabilityGame.lowerValue
  simp only [hp]
  rw [← h₁, ← h₂, Set.image_image]
  congr 1
  refine Set.image_congr fun σ _ => ?_
  rw [Set.image_image]

omit [Fintype Sig] [Fintype Sig'] in
theorem pullStrategy_image_memoryless :
    pullStrategy eA eSig '' HistoryStrategy.memoryless =
      (HistoryStrategy.memoryless : Set (HistoryStrategy A Sig)) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨act, rfl⟩, rfl⟩
    exact ⟨fun s => pullDistr eA (act (eSig s)), rfl⟩
  · rintro ⟨act, rfl⟩
    refine ⟨HistoryStrategy.ofSignal fun s' => pullDistr eA.symm (act (eSig.symm s')),
      ⟨_, rfl⟩, ?_⟩
    funext h s
    ext a
    simp [pullStrategy, pullDistr, HistoryStrategy.ofSignal]

theorem isAbsorbing_relabel (s : S') :
    (G.relabel eS eA eSig).IsAbsorbing s ↔ G.IsAbsorbing (eS.symm s) := by
  obtain ⟨s, rfl⟩ := eS.surjective s
  rw [Equiv.symm_apply_apply]
  constructor
  · intro H a o ho
    have := H (eA ∘ a) (eSig ∘ o.1, eS o.2) (by rwa [relabel_trans'])
    simpa using congrArg eS.symm this
  · intro H a o ho
    have := H (eA.symm ∘ a) (eSig.symm ∘ o.1, eS.symm o.2)
      (by rwa [relabel_trans, Equiv.symm_apply_apply] at ho)
    simpa using congrArg eS this

theorem absorbedFrom_relabel (n : ℕ) (s : S') :
    (G.relabel eS eA eSig).AbsorbedFrom n s ↔ G.AbsorbedFrom n (eS.symm s) := by
  induction n generalizing s with
  | zero => exact isAbsorbing_relabel G eS eA eSig s
  | succ n ih =>
    obtain ⟨s, rfl⟩ := eS.surjective s
    simp only [ReachabilityGame.AbsorbedFrom, Equiv.symm_apply_apply]
    constructor
    · intro H a o ho
      have := H (eA ∘ a) (eSig ∘ o.1, eS o.2) (by rwa [relabel_trans'])
      simpa using (ih _).1 this
    · intro H a o ho
      exact (ih _).2 (H (eA.symm ∘ a) (eSig.symm ∘ o.1, eS.symm o.2)
        (by rwa [relabel_trans, Equiv.symm_apply_apply] at ho))

theorem isAbsorbedWithin_relabel (n : ℕ) :
    (G.relabel eS eA eSig).IsAbsorbedWithin n ↔ G.IsAbsorbedWithin n := by
  unfold ReachabilityGame.IsAbsorbedWithin
  rw [absorbedFrom_relabel]
  simp [ReachabilityGame.relabel]

theorem supportEdge_relabel {s t : S'} (h : SupportEdge (G.relabel eS eA eSig) s t) :
    SupportEdge G (eS.symm s) (eS.symm t) := by
  obtain ⟨a, o, ho, rfl⟩ := h
  exact ⟨eA.symm ∘ a, (eSig.symm ∘ o.1, eS.symm o.2), ho, rfl⟩

theorem isAcyclicExceptAbsorbing_relabel (hG : IsAcyclicExceptAbsorbing G) :
    IsAcyclicExceptAbsorbing (G.relabel eS eA eSig) := by
  intro s hs
  rw [isAbsorbing_relabel]
  exact hG _ (hs.lift eS.symm fun _ _ h => supportEdge_relabel G eS eA eSig h)

end Relabel

/-! ## Binary lengths -/

section Bits

theorem size_le_self' (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  rw [Nat.size_le]
  have hx : 2 ^ x.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy : 2 ^ y.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.lt_size_self x
  have := Nat.lt_size_self y
  rw [pow_succ]
  omega

/-- The binary length of a rational `Z / D` is at most that of the unreduced fraction. -/
theorem bitSize_binary_le_of_eq (q : ℚ) (Z : ℤ) (D : ℕ) (hD : 0 < D) (h : q = Z / D) :
    (InputNumber.binary q).bitSize ≤ 2 + Z.natAbs.size + D.size := by
  have hq : q = Rat.divInt Z D := by rw [h, Rat.divInt_eq_div]; push_cast; rfl
  have hden : q.den ≤ D := by
    have := Rat.den_dvd Z D
    rw [← hq] at this
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
  have hnum : q.num.natAbs ≤ Z.natAbs := by
    by_cases hZ : Z = 0
    · subst hZ
      simp at h
      simp [h]
    · have := Rat.num_dvd Z (b := D) (by exact_mod_cast hD.ne')
      rw [← hq] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hZ) (Int.natAbs_dvd_natAbs.mpr this)
  simp only [InputNumber.bitSize]
  have := Nat.size_le_size hden
  have := Nat.size_le_size hnum
  omega

/-- The binary length of `(u - l)/2` is linear in those of `u` and `l`. -/
theorem bitSize_half_sub_le (u l : ℚ) :
    (InputNumber.binary ((u - l) / 2)).bitSize ≤
      6 + 2 * ((InputNumber.binary u).bitSize + (InputNumber.binary l).bitSize) := by
  have hud := u.den_pos
  have hld := l.den_pos
  have h := bitSize_binary_le_of_eq ((u - l) / 2) (u.num * l.den - l.num * u.den)
    (2 * u.den * l.den) (by positivity) (by
      push_cast
      conv_lhs => rw [← Rat.num_div_den u, ← Rat.num_div_den l]
      field_simp)
  have hZ : (u.num * l.den - l.num * u.den).natAbs ≤
      u.num.natAbs * l.den + l.num.natAbs * u.den := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp [Int.natAbs_mul]
  have h1 := (Nat.size_le_size hZ).trans (size_add_le _ _)
  have h2 := size_mul_le u.num.natAbs l.den
  have h3 := size_mul_le l.num.natAbs u.den
  have h4 := (size_mul_le (2 * u.den) l.den).trans
    (Nat.add_le_add_right (size_mul_le 2 u.den) _)
  have h5 : Nat.size 2 ≤ 2 := size_le_self' 2
  simp only [InputNumber.bitSize] at h ⊢
  omega

end Bits

/-! ## Corollary 3.6: size of the membership search input -/

theorem corollary_3_6_size : corollary_3_6_size_stmt := by
  refine ⟨100, 4, fun states actions signals entries R T l u _ => ?_⟩
  simp only [GameInput.inputSize, GameInput.gameSize, List.sum_ofFn]
  rw [R.sum_toZeroSumMeanPayoffInput T (fun o => 1 + 2 * (1 + states.size) +
    2 * (3 + actions.size + signals.size + Nat.size 3) + o.coeff.bitSize)]
  simp [Fin.sum_univ_two, decisionNumbers, Fin.sum_univ_three, ReachabilityInput.reachRewardLiteral, ReachabilityInput.toZeroSumMeanPayoffInput]
  have key : R.inputSize T l u = 1 + 2 + states + actions + signals + entries + R.precision +
      (1 + states.size) + 2 * (1 + signals.size) +
      ∑ t, (1 + 2 * (1 + states.size) + 2 * (2 + actions.size + signals.size) +
        (R.entry t).coeff.bitSize) +
      (1 + T.card * (1 + states.size)) + (InputNumber.binary l).bitSize +
      (InputNumber.binary u).bitSize := by
    simp only [ReachabilityInput.inputSize, ReachabilityInput.gameSize,
      ReachabilityInput.targetSize, List.sum_ofFn]
  have h3 : Nat.size 3 ≤ 3 := size_le_self' 3
  have hsS := size_le_self' states
  have hsA := size_le_self' actions
  have hsSig := size_le_self' signals
  have hTc : T.card ≤ T.card * (1 + states.size) := Nat.le_mul_of_pos_right _ (by omega)
  -- the kept entries
  have hkept : ∑ t ∈ R.keptEntries T,
      (1 + 2 * (1 + states.size) + 2 * (3 + actions.size + signals.size + Nat.size 3) +
        (ReachabilityInput.liftEntry T (R.entry t)).coeff.bitSize) ≤
      ∑ t, (1 + 2 * (1 + states.size) + 2 * (2 + actions.size + signals.size) +
        (R.entry t).coeff.bitSize) + 8 * entries := by
    calc _ ≤ ∑ t, ((1 + 2 * (1 + states.size) + 2 * (2 + actions.size + signals.size) +
          (R.entry t).coeff.bitSize) + 8) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.zero_le _).trans (Finset.sum_le_sum fun t _ => ?_)
          simp only [ReachabilityInput.liftEntry]
          omega
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
  -- the Dirac entries of the target rows
  have hone : (oneCoeff R.precision).bitSize ≤ 3 + 2 * R.precision := by
    simp only [oneCoeff, ANRCoeff.bitSize, Nat.size_pow, Int.natAbs_natCast]
    have := size_le_self' (R.precision - 1)
    omega
  have habs : ∑ v ∈ T, ∑ a,
      (1 + 2 * (1 + states.size) + 2 * (3 + actions.size + signals.size + Nat.size 3) +
        (R.absorbEntry T v a).coeff.bitSize) ≤
      T.card * actions ^ 2 * (19 + 2 * states + 2 * actions + 2 * signals +
        2 * R.precision) := by
    simp only [ReachabilityInput.absorbEntry, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    omega
  have hE := R.meanPayoffEntries_le T
  have hhalf := bitSize_half_sub_le u l
  have hrew : (InputNumber.binary (-1)).bitSize + (InputNumber.binary 0).bitSize +
      (InputNumber.binary 1).bitSize ≤ 11 := by
    simp [InputNumber.bitSize]
  generalize R.inputSize T l u = I at key ⊢
  generalize T.card * (1 + states.size) = X at key hTc
  generalize ∑ t, (1 + 2 * (1 + states.size) + 2 * (2 + actions.size + signals.size) +
    (R.entry t).coeff.bitSize) = F at key hkept
  have hTI : T.card ≤ I := by omega
  have hAI : actions ≤ I := by omega
  have hQ : T.card * actions ^ 2 ≤ (I + 1) ^ 3 := by
    calc T.card * actions ^ 2 ≤ (I + 1) * (I + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ = (I + 1) ^ 3 := by ring
  have hc : 19 + 2 * states + 2 * actions + 2 * signals + 2 * R.precision ≤ 21 * (I + 1) := by
    omega
  have habs' := habs.trans (Nat.mul_le_mul hQ hc)
  have h4 : (I + 1) ^ 3 * (21 * (I + 1)) = 21 * (I + 1) ^ 4 := by ring
  rw [h4] at habs'
  have hY1 : I + 1 ≤ (I + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hY3 : (I + 1) ^ 3 ≤ (I + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize (I + 1) ^ 4 = Y4 at *
  generalize (I + 1) ^ 3 = Y3 at *
  generalize T.card * actions ^ 2 = Q at *
  omega

/-! ## Theorem 3.5: size of the encoded reduction -/

section EncodedSize

variable {n m k : ℕ}

/-- The code type of `IRState n m k`: a sum of products of finite types. -/
abbrev IRStateCode (n m k : ℕ) :=
  Unit ⊕ (Fin m × Bool × Fin m) ⊕
    (Fin m × Bool × Fin n × Fin m × Bool × Bool × Bool × Fin (k + 1)) ⊕
    (Fin m × Bool × Fin n × Bool × Bool × Bool × Fin (k + 1)) ⊕ Unit ⊕ Unit ⊕ Fin (2 * m - 1)

/-- The fields of a state of `G_φ`. -/
def irStateCode : IRState n m k → IRStateCode n m k
  | .start => .inl ()
  | .initQ β γ j => .inr (.inl (β, γ, j))
  | .evalQ β γ i j v V VS b => .inr (.inr (.inl (β, γ, i, j, v, V, VS, b)))
  | .select β γ i v V VS b => .inr (.inr (.inr (.inl (β, γ, i, v, V, VS, b))))
  | .g => .inr (.inr (.inr (.inr (.inl ()))))
  | .top => .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .bot r => .inr (.inr (.inr (.inr (.inr (.inr r)))))

theorem irStateCode_injective : Function.Injective (irStateCode (n := n) (m := m) (k := k)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [irStateCode]

theorem card_irState_le :
    Fintype.card (IRState n m k) ≤ Fintype.card (IRStateCode n m k) :=
  Fintype.card_le_of_injective _ irStateCode_injective

theorem card_irState_le_poly (hk : k ≤ n) :
    Fintype.card (IRState n m k) ≤ 40 * (n + m + 1) ^ 4 := by
  refine card_irState_le.trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_bool]
  generalize hX : n + m + 1 = X
  have hm : m ≤ X := by omega
  have hn : n ≤ X := by omega
  have hk1 : k + 1 ≤ X := by omega
  have hb : 2 * m - 1 ≤ 2 * X := by omega
  have h1 : 1 ≤ X := by omega
  calc _ ≤ 1 + (X * (2 * X) + (X * (2 * (X * (X * (2 * (2 * (2 * X)))))) +
        (X * (2 * (X * (2 * (2 * (2 * X))))) + (1 + (1 + 2 * X))))) := by gcongr
    _ ≤ 40 * X ^ 4 := by
      have := Nat.pow_le_pow_right h1 (show 0 ≤ 4 by norm_num)
      have := Nat.pow_le_pow_right h1 (show 1 ≤ 4 by norm_num)
      have := Nat.pow_le_pow_right h1 (show 2 ≤ 4 by norm_num)
      have := Nat.pow_le_pow_right h1 (show 3 ≤ 4 by norm_num)
      simp only [pow_zero, pow_one] at *
      nlinarith

/-- The code type of `IRSig n m`. -/
def irSigCode : IRSig n m → Unit ⊕ Fin m ⊕ Fin n
  | .neutral => .inl ()
  | .var j => .inr (.inl j)
  | .term i => .inr (.inr i)

theorem card_irSig_le : Fintype.card (IRSig n m) ≤ n + m + 1 := by
  have := Fintype.card_le_of_injective (irSigCode (n := n) (m := m)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [irSigCode])
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at this
  omega

theorem size_two : Nat.size 2 = 2 := by simpa using @Nat.size_pow 1

theorem irRowCoeff_bitSize_le (s : IRState n m k) : (irRowCoeff s).bitSize ≤ 5 + 2 * m := by
  have h1 := (size_le_self' _).trans (size_le_self' m)
  have h2 := (size_le_self' _).trans (size_le_self' (2 * m))
  cases s <;> simp [irRowCoeff, uniformCoeff, oneCoeff, ANRCoeff.bitSize, size_two] <;> omega

theorem card_irTable_index_le [NeZero m] (φ : DNF n m) :
    Fintype.card (irTable φ k).Index ≤ 8 * m * Fintype.card (IRState n m k) := by
  have hm := NeZero.pos m
  rw [RowTable.card_index]
  calc ∑ s, ∑ a, (irTable φ k).len s a ≤ ∑ _s : IRState n m k, ∑ _a : Fin 2 → Bool, 2 * m := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        cases s <;> simp [irLen] <;> omega
    _ = 8 * m * Fintype.card (IRState n m k) := by
        simp [Finset.sum_const]
        ring

theorem bitSize_irLower_le [NeZero m] : (InputNumber.binary (irLower m)).bitSize ≤ 5 + 3 * m := by
  have hm := NeZero.pos m
  have h := bitSize_binary_le_of_eq (irLower m) ((2 ^ m - 1 : ℕ) : ℤ) (m * 2 ^ (m + 1))
    (by positivity) (by
      have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [irLower]
      push_cast [Nat.cast_sub Nat.one_le_two_pow]
      field_simp
      ring)
  have h1 : (2 ^ m - 1).size ≤ m + 1 := (Nat.size_le_size (Nat.sub_le _ _)).trans
    Nat.size_pow.le
  have h2 := size_mul_le m (2 ^ (m + 1))
  rw [Nat.size_pow] at h2
  have h3 := size_le_self' m
  rw [Int.natAbs_natCast] at h
  omega

theorem bitSize_irUpper_le [NeZero m] : (InputNumber.binary (irUpper m)).bitSize ≤ 3 + 2 * m := by
  have hm := NeZero.pos m
  have h := bitSize_binary_le_of_eq (irUpper m) 1 (2 * m) (by positivity) (by simp [irUpper])
  have h3 := size_le_self' (2 * m)
  simp only [Int.natAbs_one, Nat.size_one] at h
  omega

end EncodedSize

theorem theorem_3_5_encoded_size : theorem_3_5_encoded_size_stmt := by
  refine ⟨40000, 9, fun n m k _ _ φ hk => ?_⟩
  simp only [ReachabilityInput.inputSize, ReachabilityInput.gameSize,
    ReachabilityInput.targetSize, List.sum_ofFn]
  have hT : (irTargetFin n m k).card = 1 := by simp [irTargetFin, irTarget]
  have hp : (irInput φ k).precision = 2 := rfl
  rw [hT, hp, size_two]
  have hsum := Finset.sum_le_card_nsmul Finset.univ
    (fun t => 1 + 2 * (1 + (Fintype.card (IRState n m k)).size) +
      2 * (2 + 2 + (Fintype.card (IRSig n m)).size) + ((irInput φ k).entry t).coeff.bitSize)
    (1 + 2 * (1 + Fintype.card (IRState n m k)) + 2 * (2 + 2 + Fintype.card (IRSig n m)) +
      (5 + 2 * m)) (fun t _ => by
        have := irRowCoeff_bitSize_le (n := n) (m := m) (k := k)
          ((Fintype.equivFin (irTable φ k).Index).symm t).1.1
        have := size_le_self' (Fintype.card (IRState n m k))
        have := size_le_self' (Fintype.card (IRSig n m))
        change _ + (irRowCoeff _).bitSize ≤ _
        omega)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hS := card_irState_le_poly (m := m) hk
  have hSig := card_irSig_le (n := n) (m := m)
  have hE := card_irTable_index_le (k := k) φ
  have hL := bitSize_irLower_le (m := m)
  have hU := bitSize_irUpper_le (m := m)
  have hsS := size_le_self' (Fintype.card (IRState n m k))
  have hsSig := size_le_self' (Fintype.card (IRSig n m))
  generalize ∑ t, (1 + 2 * (1 + (Fintype.card (IRState n m k)).size) +
    2 * (2 + 2 + (Fintype.card (IRSig n m)).size) + ((irInput φ k).entry t).coeff.bitSize) = F
    at hsum ⊢
  clear hT hp
  generalize hX : n + m + 1 = X at hS hSig
  have hm : m ≤ X := by omega
  have h1 : 1 ≤ X := by omega
  generalize Fintype.card (IRState n m k) = S at *
  generalize Fintype.card (IRSig n m) = Sg at *
  generalize Fintype.card (irTable φ k).Index = E at *
  have h4 := Nat.pow_le_pow_right h1 (show 1 ≤ 4 by norm_num)
  have h9 := Nat.pow_le_pow_right h1 (show 4 ≤ 9 by norm_num)
  have h59 := Nat.pow_le_pow_right h1 (show 5 ≤ 9 by norm_num)
  rw [pow_one] at h4
  have hE' : E ≤ 320 * X ^ 5 := by
    calc E ≤ 8 * m * S := hE
      _ ≤ 8 * X * (40 * X ^ 4) := by gcongr
      _ = 320 * X ^ 5 := by ring
  have hprod : E * (1 + 2 * (1 + S) + 2 * (2 + 2 + Sg) + (5 + 2 * m)) ≤
      320 * X ^ 5 * (100 * X ^ 4) := Nat.mul_le_mul hE' (by omega)
  have h9' : 320 * X ^ 5 * (100 * X ^ 4) = 32000 * X ^ 9 := by ring
  rw [h9'] at hprod
  generalize E * (1 + 2 * (1 + S) + 2 * (2 + 2 + Sg) + (5 + 2 * m)) = P at *
  generalize X ^ 9 = Y9 at *
  generalize X ^ 5 = Y5 at *
  generalize X ^ 4 = Y4 at *
  omega

/-! ## The encoded reduction -/

/-- The memoryless lower value of the numbered `G_φ` is that of `G_φ`. -/
theorem irGameFin_lowerValue {n m : ℕ} [NeZero m] (φ : DNF n m) (k N : ℕ) :
    (irGameFin φ k).lowerValue (irTargetFin n m k) N
        HistoryStrategy.memoryless HistoryStrategy.memoryless =
      (irGame φ k).lowerValue (irTarget n m k) N
        HistoryStrategy.memoryless HistoryStrategy.memoryless :=
  lowerValue_relabel _ _ _ _ _ _ _ _ _ _ (pullStrategy_image_memoryless _ _)
    (pullStrategy_image_memoryless _ _)

theorem theorem_3_5_encoded : theorem_3_5_encoded_stmt := by
  intro n m k _ _ φ hk
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨t0, t1, t2⟩ := theorem_3_5_thresholds m hm
  rw [← irLower_cast] at t0 t1
  rw [← irUpper_cast] at t1 t2
  obtain ⟨hac, N₀, hN₀⟩ := theorem_3_5_acyclic n m k φ hk
  refine ⟨irGameFin φ k, irInput_valid φ k, irInput_hasANR φ k, irInput_represents φ k,
    by exact_mod_cast t0, by exact_mod_cast t1, by exact_mod_cast t2,
    isAcyclicExceptAbsorbing_relabel _ _ _ _ hac,
    ⟨N₀, (isAbsorbedWithin_relabel _ _ _ _ N₀).2 hN₀⟩, fun N hN => ?_⟩
  have hN' := (isAbsorbedWithin_relabel _ _ _ _ N).1 hN
  obtain ⟨h1, h2⟩ := theorem_3_5_2 n m k φ hk N hN'
  simp only [irGameFin_lowerValue, irLower_cast, irUpper_cast]
  exact ⟨h1, h2⟩

end Sec4

end FMS

end
