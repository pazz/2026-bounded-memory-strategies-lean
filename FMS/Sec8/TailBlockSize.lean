module

public import FMS.Sec8.TailBlock
public import FMS.Sec6.SentenceSize

/-!
# Degree and shape of the tail payoff block

The response formula of Lemma 7.6 contains the payoff block twice, so its size needs a bound on
the block itself (the transfer statements bound only whole sentences). The tail block has degree
at most `max 3 (2k+2)` (`degree_tailPayoffConstraints`; the labelled masses are monomials of
degree `2k+1`, the first-step equations have degree `2`), and shape (`qshape`, size with every
variable charged one unit) at most `1000 M^5` for `M = N + R + E + k + 1`, with `N` chain states,
`R` reward literals and `E` table entries (`qshape_tailPayoffConstraints`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {n : ℕ}

/-! ### Generic shape steps -/

theorem qshape_allOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (allOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [qshape_allOf_cons, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem qshape_anyOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (anyOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp [anyOf, qshape]
  | cons p ps ih =>
    simp only [anyOf, List.foldr_cons, List.length_cons] at ih ⊢
    rw [qshape_disj]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

/-- One `allOf`/`anyOf` layer over at most `M` items multiplies a bound `c M^j` by `M`. -/
theorem layer_le {M d c j B : ℕ} (hM : 1 ≤ M) (hd : d ≤ M) (hB : B ≤ c * M ^ j) :
    1 + d * (1 + B) ≤ (c + 2) * M ^ (j + 1) := by
  have h1 : 1 ≤ M ^ (j + 1) := Nat.one_le_pow _ _ hM
  have h2 : M ≤ M ^ (j + 1) := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ (j + 1) := Nat.pow_le_pow_right hM (by omega)
  have h3 : d * (1 + B) ≤ M * (1 + c * M ^ j) := Nat.mul_le_mul hd (by omega)
  have h4 : M * (1 + c * M ^ j) = M + c * M ^ (j + 1) := by ring
  nlinarith

theorem allOf_ofFn_le {M d c j : ℕ} (hM : 1 ≤ M) (hd : d ≤ M) (f : Fin d → QFMatrix n)
    (h : ∀ i, qshape (f i) ≤ c * M ^ j) : qshape (allOf (List.ofFn f)) ≤ (c + 2) * M ^ (j + 1) :=
  (qshape_allOf_le _ _ (fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i)).trans
    (layer_le hM (by simpa using hd) le_rfl)

theorem anyOf_ofFn_le {M d c j : ℕ} (hM : 1 ≤ M) (hd : d ≤ M) (f : Fin d → QFMatrix n)
    (h : ∀ i, qshape (f i) ≤ c * M ^ j) : qshape (anyOf (List.ofFn f)) ≤ (c + 2) * M ^ (j + 1) :=
  (qshape_anyOf_le _ _ (fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i)).trans
    (layer_le hM (by simpa using hd) le_rfl)

theorem allOf_list_le {M c j : ℕ} (hM : 1 ≤ M) (ps : List (QFMatrix n)) (hd : ps.length ≤ M)
    (h : ∀ p ∈ ps, qshape p ≤ c * M ^ j) : qshape (allOf ps) ≤ (c + 2) * M ^ (j + 1) :=
  (qshape_allOf_le _ _ h).trans (layer_le hM hd le_rfl)

theorem anyOf_list_le {M c j : ℕ} (hM : 1 ≤ M) (ps : List (QFMatrix n)) (hd : ps.length ≤ M)
    (h : ∀ p ∈ ps, qshape p ≤ c * M ^ j) : qshape (anyOf ps) ≤ (c + 2) * M ^ (j + 1) :=
  (qshape_anyOf_le _ _ h).trans (layer_le hM hd le_rfl)

theorem pow_le_pow_of_le' {M i j : ℕ} (hM : 1 ≤ M) (h : i ≤ j) : M ^ i ≤ M ^ j :=
  Nat.pow_le_pow_right hM h

/-- Weaken `c M^i` to `c' M^j`. -/
theorem weaken {M c c' i j x : ℕ} (hM : 1 ≤ M) (hc : c ≤ c') (hij : i ≤ j) (hx : x ≤ c * M ^ i) :
    x ≤ c' * M ^ j :=
  hx.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right hM hij))

theorem qshape_casesOn_bound {g y z : QFMatrix n} {B : ℕ} (hg : qshape g ≤ B)
    (hy : qshape y ≤ 14) (hz : qshape z ≤ 14) : qshape (casesOn g y z) ≤ 32 + 2 * B := by
  rw [qshape_casesOn]; omega

@[simp] theorem qshape_isOne (i : Fin n) : qshape (isOne i) = 14 := by
  simp [isOne]

@[simp] theorem qshape_isZero (i : Fin n) : qshape (isZero i) = 13 := by
  simp [isZero]

theorem qshape_boolFlag (g : QFMatrix n) (i : Fin n) :
    qshape (boolFlag g i) = 31 + 2 * qshape g := by
  simp only [boolFlag, qshape_casesOn, qshape_isOne, qshape_isZero]
  ring

theorem qshape_boolFlag_le {M c j : ℕ} (hM : 1 ≤ M) (g : QFMatrix n) (i : Fin n)
    (h : qshape g ≤ c * M ^ j) : qshape (boolFlag g i) ≤ (2 * c + 31) * M ^ j := by
  rw [qshape_boolFlag]
  have := Nat.one_le_pow j M hM
  nlinarith

theorem qshape_present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R) :
    qshape (tw.present x y ρ) = 13 := by
  simp [TailWitness.present]

/-! ### The pieces of the block -/

section Pieces

variable {N R M : ℕ} (hM : 1 ≤ M) (hN : N ≤ M) (hR : R ≤ M) (tw : TailWitness N R n)
include hM hN hR

theorem closureRounds_le : closureRounds N ≤ M :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans hN

theorem qshape_closureConstraints : qshape (closureConstraints tw) ≤ 400 * M ^ 4 := by
  unfold closureConstraints
  rw [qshape_conj]
  have h1 : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      if x = y then isOne (tw.reach 0 x y)
      else boolFlag (anyOf (List.ofFn fun ρ => tw.present x y ρ)) (tw.reach 0 x y)))) ≤
      65 * M ^ 3 := by
    refine allOf_ofFn_le hM hN _ fun x => allOf_ofFn_le hM hN _ fun y => ?_
    split_ifs
    · rw [qshape_isOne]; have := Nat.one_le_pow 1 M hM; omega
    · refine qshape_boolFlag_le hM _ _ (anyOf_ofFn_le (c := 13) (j := 0) hM hR _ fun ρ => ?_)
      rw [qshape_present]; simp
  have h2 : qshape (allOf (List.ofFn fun s : Fin (closureRounds N) =>
      allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun z : Fin N =>
        boolFlag (anyOf (List.ofFn fun y : Fin N =>
            .conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))))
          (tw.reach s.succ x z))))) ≤ 99 * M ^ 4 := by
    refine allOf_ofFn_le hM (closureRounds_le hM hN hR) _ fun s =>
      allOf_ofFn_le hM hN _ fun x => allOf_ofFn_le hM hN _ fun z => ?_
    refine qshape_boolFlag_le hM _ _ (anyOf_ofFn_le (c := 29) (j := 0) hM hN _ fun y => ?_)
    simp
  have e : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by omega)
  have e1 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM
  omega

theorem qshape_componentConstraints : qshape (componentConstraints tw) ≤ 300 * M ^ 3 := by
  unfold componentConstraints
  simp only [qshape_allOf_cons, qshape_allOf_nil]
  have h1 : qshape (allOf (List.ofFn fun x : Fin N =>
      boolFlag (allOf (List.ofFn fun y : Fin N =>
          .imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))))
        (tw.bottom x))) ≤ 95 * M ^ 2 := by
    refine allOf_ofFn_le hM hN _ fun x => ?_
    refine qshape_boolFlag_le hM _ _ (allOf_ofFn_le (c := 29) (j := 0) hM hN _ fun y => ?_)
    simp
  have h2 : qshape (allOf (List.ofFn fun y : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun z => tw.present y z ρ)) (tw.out y ρ)))) ≤ 65 * M ^ 3 := by
    refine allOf_ofFn_le hM hN _ fun y => allOf_ofFn_le hM hR _ fun ρ => ?_
    refine qshape_boolFlag_le hM _ _ (anyOf_ofFn_le (c := 13) (j := 0) hM hN _ fun z => ?_)
    rw [qshape_present]; simp
  have h3 : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun y : Fin N =>
          .conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))))
        (tw.occ x ρ)))) ≤ 97 * M ^ 3 := by
    refine allOf_ofFn_le hM hN _ fun x => allOf_ofFn_le hM hR _ fun ρ => ?_
    refine qshape_boolFlag_le hM _ _ (anyOf_ofFn_le (c := 29) (j := 0) hM hN _ fun y => ?_)
    simp
  have e : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  have e1 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

theorem qshape_extremumValue (x : Fin N) (const : Fin R → Fin n)
    (bound : Fin n → Fin n → QFMatrix n) (hbound : ∀ a b, qshape (bound a b) ≤ 15) :
    qshape (extremumValue tw x const bound) ≤ 120 * M := by
  unfold extremumValue
  simp only [qshape_disj, qshape_conj, qshape_isZero]
  have h1 := allOf_ofFn_le (c := 13) (j := 0) hM hR (fun ρ => isZero (tw.occ x ρ))
    (fun ρ => by simp)
  have h2 := anyOf_ofFn_le (c := 30) (j := 0) hM hR
    (fun ρ => QFMatrix.conj (isOne (tw.occ x ρ)) (eq (var (tw.value x)) (var (const ρ))))
    (fun ρ => by simp)
  have h3 := allOf_ofFn_le (c := 30) (j := 0) hM hR
    (fun ρ => QFMatrix.imp (isOne (tw.occ x ρ)) (bound (tw.value x) (const ρ)))
    (fun ρ => by simp only [qshape_imp, qshape_isOne]; have := hbound (tw.value x) (const ρ); simp; omega)
  simp only [zero_add, pow_one] at h1 h2 h3
  omega

end Pieces

section Game

variable {k states actions signals rewards entries : ℕ}
  (G : GameInput k states actions signals rewards entries)

theorem qshape_componentValue {M : ℕ} (hM : 1 ≤ M) (hR : rewards ≤ M) {extra : ℕ}
    (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (hN : N ≤ M)
    (tw : TailWitness N rewards n) (x : Fin N) :
    qshape (G.componentValue kind numbers c tw x) ≤ 120 * M ^ 2 := by
  have e : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
  cases kind
  · simp only [GameInput.componentValue]
    have hl : ∀ (p : Fin rewards → Bool),
        ((List.ofFn (id : Fin rewards → Fin rewards)).filter p).length ≤ M := fun p =>
      (List.length_filter_le _ _).trans (by simpa using hR)
    refine le_trans (qshape_casesOn_bound (B := 35 * M ^ 2) ?_ (by simp) (by simp))
      (by have := Nat.one_le_pow 2 M hM; omega)
    refine anyOf_list_le (c := 33) (j := 1) hM _ (by rw [List.length_map]; exact hl _) ?_
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨ρ, -, rfl⟩ := hq
    rw [qshape_conj, qshape_isOne]
    have := allOf_list_le (c := 13) (j := 0) hM
      (((List.ofFn (id : Fin rewards → Fin rewards)).filter
        fun ρ' => decide (G.priority ρ < G.priority ρ')).map fun ρ' => isZero (tw.occ x ρ'))
      (by rw [List.length_map]; exact hl _)
      (fun q hq => by
        simp only [List.mem_map] at hq
        obtain ⟨ρ', -, rfl⟩ := hq
        simp)
    simp only [zero_add, pow_one] at this ⊢
    omega
  all_goals
    simp only [GameInput.componentValue]
    refine (qshape_extremumValue hM hN hR tw x _ _ (fun a b => by simp)).trans ?_
    rw [pow_one] at e
    exact Nat.mul_le_mul_left _ e

theorem qshape_valueConstraints {M : ℕ} (hM : 1 ≤ M) (hR : rewards ≤ M) {extra : ℕ}
    (kind : TailKind) (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) {N : ℕ} (hN0 : 0 < N) (hN : N ≤ M)
    (tw : TailWitness N rewards n) (y : Fin n) :
    qshape (G.valueConstraints kind numbers c hN0 tw y) ≤ 250 * M ^ 3 := by
  unfold GameInput.valueConstraints
  rw [qshape_conj, qshape_eq, pshape_var, pshape_var]
  have h := allOf_ofFn_le (c := 200) (j := 2) hM hN (fun x : Fin N =>
    ExFOR.casesOn (isOne (tw.bottom x)) (G.componentValue kind numbers c tw x)
      (eq (var (tw.value x)) (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
        monomial 1 [tw.lab x z ρ, tw.value z]))))) fun x => by
    show _ ≤ 200 * M ^ 2
    rw [qshape_casesOn, qshape_isOne, qshape_eq, pshape_var]
    have hc := qshape_componentValue G hM hR kind numbers c hN tw x
    have hin : ∀ z : Fin N, pshape (sum (List.ofFn fun ρ : Fin rewards =>
        (monomial 1 [tw.lab x z ρ, tw.value z] : SparsePoly n))) = 1 + 7 * rewards := by
      intro z
      have := pshape_sum (List.ofFn fun ρ : Fin rewards =>
        (monomial 1 [tw.lab x z ρ, tw.value z] : SparsePoly n))
      simp only [List.map_ofFn, Function.comp_def, pshape_monomial, List.length_ofFn,
        List.sum_ofFn, Rat.num_one, Int.natAbs_one, Nat.size_one, Rat.den_one, List.length_cons,
        List.length_nil, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at this
      omega
    have hout : pshape (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ : Fin rewards =>
        (monomial 1 [tw.lab x z ρ, tw.value z] : SparsePoly n)))) + N =
        1 + N * (1 + 7 * rewards) := by
      have := pshape_sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ : Fin rewards =>
        (monomial 1 [tw.lab x z ρ, tw.value z] : SparsePoly n)))
      rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at this
      simp only [Function.comp_apply, hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at this
      exact this
    have hNR : N * (1 + 7 * rewards) ≤ M * (1 + 7 * M) := Nat.mul_le_mul hN (by omega)
    have e : M * (1 + 7 * M) = M ^ 1 + 7 * M ^ 2 := by ring
    have e1 : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
    have e2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    omega
  simp only [Nat.reduceAdd] at h
  have e1 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

theorem qshape_labelConstraints {M : ℕ} (hM : 1 ≤ M) (hR : rewards ≤ M) (hE : entries ≤ M)
    (hk : k ≤ M) {extra : ℕ} (numbers : Fin extra → InputNumber) (b : Fin k → ℕ)
    (hb : ∀ i, 0 < b i) (player : Fin k)
    (hN : GameInput.stateCount (states := states) (signals := signals) b ≤ M)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n) :
    qshape (G.labelConstraints numbers b hb player x c tw) ≤ 30 * M ^ 5 := by
  unfold GameInput.labelConstraints
  refine allOf_ofFn_le (c := 28) (j := 4) hM hN _ fun src => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm src = t₁
  obtain ⟨v, m, s⟩ := t₁
  refine allOf_ofFn_le (c := 26) (j := 3) hM hN _ fun dst => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm dst = t₂
  obtain ⟨v', m', s'⟩ := t₂
  refine allOf_ofFn_le (c := 24) (j := 2) hM hR _ fun ρ => ?_
  rw [qshape_eq, pshape_var]
  have hL : (G.labelOutcomes player v v' s' ρ).length ≤ M :=
    (List.length_filter_le _ _).trans (by simpa using hE)
  refine le_trans (Nat.add_le_add_left (pshape_outcomes (G.labelOutcomes player v v' s' ρ) _
    (fun _ => 1) (1 + 2 * k) (fun _ => rfl) ?_) _) ?_
  · intro t
    simp only [List.length_cons, length_flatten_pairs]
    omega
  · have h2 : (G.labelOutcomes player v v' s' ρ).length * (5 + (1 + 2 * k)) ≤ M * (6 + 2 * M) :=
      Nat.mul_le_mul hL (by omega)
    have e : M * (6 + 2 * M) = 6 * M ^ 1 + 2 * M ^ 2 := by ring
    have e1 : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
    have e2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    omega

/-- **Shape of the tail payoff block**, for any bound `M` of the chain states, reward literals,
table entries and players. -/
theorem qshape_tailPayoffConstraints {M : ℕ} (hM : 1 ≤ M) (hR : rewards ≤ M) (hE : entries ≤ M)
    (hk : k ≤ M) {extra : ℕ} (kind : TailKind) (numbers : Fin extra → InputNumber)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (hN : GameInput.stateCount (states := states) (signals := signals) b ≤ M)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    qshape (G.tailPayoffConstraints kind numbers b hb player x y w c) ≤ 1000 * M ^ 5 := by
  unfold GameInput.tailPayoffConstraints
  simp only [qshape_allOf_cons, qshape_allOf_nil]
  have h1 := qshape_labelConstraints G hM hR hE hk numbers b hb player hN x c (tailWitnessAt w)
  have h2 := qshape_closureConstraints hM hN hR (tailWitnessAt w)
  have h3 := qshape_componentConstraints hM hN hR (tailWitnessAt w)
  have h4 := qshape_valueConstraints G hM hR kind numbers c (G.stateCount_pos b hb) hN
    (tailWitnessAt w) y
  have e3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  have e4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  have e1 : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ hM
  omega

/-! ### Degree -/

theorem deg_anyOf {d : ℕ} (ps : List (QFMatrix n)) (h : ∀ p ∈ ps, p.degree ≤ d) :
    (anyOf ps).degree ≤ d := by
  induction ps with
  | nil => exact deg_falsity
  | cons p ps ih =>
    exact deg_disj (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem deg_allOf {d : ℕ} (ps : List (QFMatrix n)) (h : ∀ p ∈ ps, p.degree ≤ d) :
    (allOf ps).degree ≤ d := by
  induction ps with
  | nil => exact deg_allOf_nil
  | cons p ps ih =>
    exact deg_allOf_cons (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem deg_anyOf_ofFn {d m : ℕ} {f : Fin m → QFMatrix n} (h : ∀ i, (f i).degree ≤ d) :
    (anyOf (List.ofFn f)).degree ≤ d :=
  deg_anyOf _ fun p hp => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i

theorem pdeg_sum_ofFn {d m : ℕ} {f : Fin m → SparsePoly n} (h : ∀ i, (f i).degree ≤ d) :
    (sum (List.ofFn f)).degree ≤ d := by
  rw [List.ofFn_eq_map]
  exact pdeg_sum_map fun i _ => h i

theorem deg_isOne {d : ℕ} (i : Fin n) (hd : 1 ≤ d) : (isOne i).degree ≤ d :=
  deg_eq (pdeg_var hd) pdeg_constant

theorem deg_isZero {d : ℕ} (i : Fin n) (hd : 1 ≤ d) : (isZero i).degree ≤ d :=
  deg_eq (pdeg_var hd) pdeg_constant

theorem deg_boolFlag {d : ℕ} {g : QFMatrix n} (i : Fin n) (hd : 1 ≤ d) (hg : g.degree ≤ d) :
    (boolFlag g i).degree ≤ d :=
  deg_casesOn hg (deg_isOne i hd) (deg_isZero i hd)

theorem deg_present {d N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R)
    (hd : 1 ≤ d) : (tw.present x y ρ).degree ≤ d :=
  deg_lt pdeg_constant (pdeg_var hd)

/-- **Degree of the tail payoff block.** -/
theorem degree_tailPayoffConstraints {extra : ℕ} (kind : TailKind)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    (G.tailPayoffConstraints kind numbers b hb player x y w c).degree ≤ max 3 (2 * k + 2) := by
  have hd : 1 ≤ max 3 (2 * k + 2) := by omega
  set tw := tailWitnessAt w
  unfold GameInput.tailPayoffConstraints
  refine deg_allOf_cons ?_ (deg_allOf_cons ?_ (deg_allOf_cons ?_ (deg_allOf_cons ?_
    deg_allOf_nil)))
  · unfold GameInput.labelConstraints
    refine deg_allOf_ofFn fun src => ?_
    generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm src = t₁
    obtain ⟨v, m, s⟩ := t₁
    refine deg_allOf_ofFn fun dst => ?_
    generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm dst = t₂
    obtain ⟨v', m', s'⟩ := t₂
    refine deg_allOf_ofFn fun ρ => deg_eq (pdeg_var hd) (pdeg_mk ?_)
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, _, rfl⟩ := ht
    simp only [List.length_cons, length_flatten_pairs]
    omega
  · unfold closureConstraints
    refine deg_conj (deg_allOf_ofFn fun x => deg_allOf_ofFn fun y => ?_)
      (deg_allOf_ofFn fun s => deg_allOf_ofFn fun x => deg_allOf_ofFn fun z =>
        deg_boolFlag _ hd (deg_anyOf_ofFn fun y =>
          deg_conj (deg_isOne _ hd) (deg_isOne _ hd)))
    split_ifs
    · exact deg_isOne _ hd
    · exact deg_boolFlag _ hd (deg_anyOf_ofFn fun ρ => deg_present _ _ _ _ hd)
  · unfold componentConstraints
    refine deg_allOf_cons (deg_allOf_ofFn fun x => deg_boolFlag _ hd (deg_allOf_ofFn fun y =>
      deg_imp (deg_isOne _ hd) (deg_isOne _ hd))) (deg_allOf_cons ?_ (deg_allOf_cons ?_
        deg_allOf_nil))
    · exact deg_allOf_ofFn fun y => deg_allOf_ofFn fun ρ => deg_boolFlag _ hd
        (deg_anyOf_ofFn fun z => deg_present _ _ _ _ hd)
    · exact deg_allOf_ofFn fun x => deg_allOf_ofFn fun ρ => deg_boolFlag _ hd
        (deg_anyOf_ofFn fun y => deg_conj (deg_isOne _ hd) (deg_isOne _ hd))
  · unfold GameInput.valueConstraints
    refine deg_conj (deg_eq (pdeg_var hd) (pdeg_var hd)) (deg_allOf_ofFn fun x =>
      deg_casesOn (deg_isOne _ hd) ?_ (deg_eq (pdeg_var hd) (pdeg_sum_ofFn fun z =>
        pdeg_sum_ofFn fun ρ => pdeg_monomial (by simp))))
    · cases kind
      · simp only [GameInput.componentValue]
        refine deg_casesOn (deg_anyOf _ fun p hp => ?_) (deg_isZero _ hd) (deg_isOne _ hd)
        simp only [List.mem_map] at hp
        obtain ⟨ρ, -, rfl⟩ := hp
        refine deg_conj (deg_isOne _ hd) (deg_allOf _ fun q hq => ?_)
        simp only [List.mem_map] at hq
        obtain ⟨ρ', -, rfl⟩ := hq
        exact deg_isZero _ hd
      all_goals
        simp only [GameInput.componentValue, extremumValue]
        exact deg_disj (deg_conj (deg_allOf_ofFn fun ρ => deg_isZero _ hd) (deg_isZero _ hd))
          (deg_conj (deg_anyOf_ofFn fun ρ => deg_conj (deg_isOne _ hd)
            (deg_eq (pdeg_var hd) (pdeg_var hd)))
            (deg_allOf_ofFn fun ρ => deg_imp (deg_isOne _ hd)
              (deg_le (pdeg_var hd) (pdeg_var hd))))

end Game

end FMS.Sec8

end
