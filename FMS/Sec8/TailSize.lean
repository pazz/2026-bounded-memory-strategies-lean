module

public import FMS.Sec8.TailTransfer
public import FMS.Sec6.SentenceSize

/-!
# Size and degree of the sentences with the tail block

* `qshape_tailPayoffConstraints`: the tail formula has shape at most `4000 m⁵` for
  `m = N + R + E + k + 1` (`N` chain states, `R` reward literals, `E` table entries); the labelled
  masses contribute `N²·R·E·(2k+1)` symbols, the closure `O(N³ log N)`, the rest less.
* `tailCoreBounds`: the bounds of `FMS/Sec6/SentenceSize.lean` (`CoreBounds`) with the tail block
  in place of the mean-payoff block, at the same scale `P = (inputSize + N + 1)^5` and with the
  same constants, so the arithmetic of `nashSentence_size_le` and `thresholdSentence_size_le`
  carries over verbatim (`tailNashSentence_size_le`, `tailThresholdSentence_size_le`).
* `tailNash_depth`, `tailThr_depth`: one `∃` block, one `∀` block, matrix degree at most
  `max 3 (2k+2)` (from `tailPayoffConstraints_degree_le`, `≤ max 2 (2k+1)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FMS.Sec8.TailSize

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {n : ℕ}

/-! ### Shape helpers -/

theorem qshape_allOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (allOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [qshape_allOf_cons, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem qshape_anyOf_le (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, qshape p ≤ B) :
    qshape (anyOf ps) ≤ 1 + ps.length * (1 + B) := by
  induction ps with
  | nil => simp [anyOf]
  | cons p ps ih =>
    have e : qshape (anyOf (p :: ps)) = 1 + qshape p + qshape (anyOf ps) := rfl
    rw [e, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem qshape_anyOf_ofFn_le {d : ℕ} (f : Fin d → QFMatrix n) (B : ℕ)
    (h : ∀ i, qshape (f i) ≤ B) : qshape (anyOf (List.ofFn f)) ≤ 1 + d * (1 + B) := by
  have := qshape_anyOf_le (List.ofFn f) B (fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact h i)
  simpa using this

/-- One nesting level: `1 + d(1 + B) ≤ (c+2) m^(j+1)` when `d ≤ m` and `B ≤ c m^j`. -/
theorem step_le {d m c j B : ℕ} (hd : d ≤ m) (hm : 1 ≤ m) (hB : B ≤ c * m ^ j) :
    1 + d * (1 + B) ≤ (c + 2) * m ^ (j + 1) := by
  have h1 : 1 ≤ m ^ (j + 1) := Nat.one_le_pow _ _ hm
  have h2 : m ≤ m ^ (j + 1) := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
  have h3 : d * (1 + B) ≤ m * (1 + c * m ^ j) := Nat.mul_le_mul hd (by omega)
  have h4 : m * (1 + c * m ^ j) = m + c * m ^ (j + 1) := by ring
  nlinarith

theorem pow_le_pow_of_le' {m a b : ℕ} (hm : 1 ≤ m) (h : a ≤ b) : m ^ a ≤ m ^ b :=
  Nat.pow_le_pow_right hm h

@[simp] theorem qshape_isOne (f : Fin n) : qshape (isOne f) = 14 := by
  simp [isOne]
@[simp] theorem qshape_isZero (f : Fin n) : qshape (isZero f) = 13 := by
  simp [isZero]

theorem qshape_boolFlag (g : QFMatrix n) (f : Fin n) :
    qshape (boolFlag g f) = 31 + 2 * qshape g := by
  simp [boolFlag]; ring

theorem qshape_present {N R : ℕ} (tw : TailWitness N R n) (x y : Fin N) (ρ : Fin R) :
    qshape (tw.present x y ρ) = 13 := by
  simp [TailWitness.present]

theorem allOf_step {d m c j : ℕ} (f : Fin d → QFMatrix n) (hd : d ≤ m) (hm : 1 ≤ m)
    (h : ∀ i, qshape (f i) ≤ c * m ^ j) : qshape (allOf (List.ofFn f)) ≤ (c + 2) * m ^ (j + 1) :=
  (qshape_allOf_ofFn_le f _ h).trans (step_le hd hm le_rfl)

theorem anyOf_step {d m c j : ℕ} (f : Fin d → QFMatrix n) (hd : d ≤ m) (hm : 1 ≤ m)
    (h : ∀ i, qshape (f i) ≤ c * m ^ j) : qshape (anyOf (List.ofFn f)) ≤ (c + 2) * m ^ (j + 1) :=
  (qshape_anyOf_ofFn_le f _ h).trans (step_le hd hm le_rfl)

/-! ### The pieces of the tail formula -/

section Pieces

variable {N R m : ℕ} (tw : TailWitness N R n) (hN : N ≤ m) (hR : R ≤ m) (hm : 1 ≤ m)
include hN hR hm

theorem qshape_closure : qshape (closureConstraints tw) ≤ 200 * m ^ 4 := by
  have hL : closureRounds N ≤ m := (Nat.size_le.2 N.lt_two_pow_self).trans hN
  have hbase : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun y : Fin N =>
      if x = y then isOne (tw.reach 0 x y)
      else boolFlag (anyOf (List.ofFn fun ρ => tw.present x y ρ)) (tw.reach 0 x y)))) ≤
      (61 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun x => allOf_step _ hN hm fun y => ?_
    have hany := qshape_anyOf_ofFn_le (fun ρ => tw.present x y ρ) 13
      (fun ρ => (qshape_present tw x y ρ).le)
    split_ifs
    · simp only [qshape_isOne, pow_one]; omega
    · rw [qshape_boolFlag, pow_one]
      have : R * (1 + 13) ≤ m * 14 := Nat.mul_le_mul hR le_rfl
      omega
  have hround : qshape (allOf (List.ofFn fun s : Fin (closureRounds N) =>
      allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun z : Fin N =>
        boolFlag (anyOf (List.ofFn fun y : Fin N =>
            .conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))))
          (tw.reach s.succ x z))))) ≤ (93 + 2 + 2 + 2) * m ^ (1 + 1 + 1 + 1) := by
    refine allOf_step _ hL hm fun s => allOf_step _ hN hm fun x => allOf_step _ hN hm fun z => ?_
    rw [qshape_boolFlag, pow_one]
    have hany := qshape_anyOf_ofFn_le (fun y : Fin N =>
      QFMatrix.conj (isOne (tw.reach s.castSucc x y)) (isOne (tw.reach s.castSucc y z))) 29
      (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have e3 : m ^ 3 ≤ m ^ 4 := pow_le_pow_of_le' hm (by omega)
  have e1 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have f3 : m ^ (1 + 1 + 1) = m ^ 3 := rfl
  have f4 : m ^ (1 + 1 + 1 + 1) = m ^ 4 := rfl
  rw [closureConstraints, qshape_conj]
  omega

theorem qshape_component : qshape (componentConstraints tw) ≤ 400 * m ^ 3 := by
  have ha : qshape (allOf (List.ofFn fun x : Fin N =>
      boolFlag (allOf (List.ofFn fun y : Fin N =>
          .imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))))
        (tw.bottom x))) ≤ (93 + 2) * m ^ (1 + 1) := by
    refine allOf_step _ hN hm fun x => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_allOf_ofFn_le (fun y : Fin N =>
      QFMatrix.imp (isOne (tw.reachable x y)) (isOne (tw.reachable y x))) 29 (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have hb : qshape (allOf (List.ofFn fun y : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun z => tw.present y z ρ)) (tw.out y ρ)))) ≤
      (61 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun y => allOf_step _ hR hm fun ρ => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_anyOf_ofFn_le (fun z => tw.present y z ρ) 13
      (fun z => (qshape_present tw y z ρ).le)
    have : N * (1 + 13) ≤ m * 14 := Nat.mul_le_mul hN le_rfl
    omega
  have hc : qshape (allOf (List.ofFn fun x : Fin N => allOf (List.ofFn fun ρ : Fin R =>
      boolFlag (anyOf (List.ofFn fun y : Fin N =>
          .conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))))
        (tw.occ x ρ)))) ≤ (93 + 2 + 2) * m ^ (1 + 1 + 1) := by
    refine allOf_step _ hN hm fun x => allOf_step _ hR hm fun ρ => ?_
    rw [qshape_boolFlag, pow_one]
    have h := qshape_anyOf_ofFn_le (fun y : Fin N =>
      QFMatrix.conj (isOne (tw.reachable x y)) (isOne (tw.out y ρ))) 29 (fun y => by simp)
    have : N * (1 + 29) ≤ m * 30 := Nat.mul_le_mul hN le_rfl
    omega
  have e2 : m ^ 2 ≤ m ^ 3 := pow_le_pow_of_le' hm (by omega)
  have e1 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have f2 : m ^ (1 + 1) = m ^ 2 := rfl
  have f3 : m ^ (1 + 1 + 1) = m ^ 3 := rfl
  rw [componentConstraints, qshape_allOf_cons, qshape_allOf_cons, qshape_allOf_cons,
    qshape_allOf_nil]
  omega

end Pieces

theorem pshape_sum_le (ps : List (SparsePoly n)) (B : ℕ) (h : ∀ p ∈ ps, pshape p ≤ B) :
    pshape (sum ps) ≤ 1 + ps.length * B := by
  have h1 := pshape_sum ps
  have h2 := sum_map_le ps pshape B h
  omega

theorem qshape_extremumValue {R m : ℕ} (hR : R ≤ m) (hm : 1 ≤ m) {N : ℕ}
    (tw : TailWitness N R n) (x : Fin N) (const : Fin R → Fin n)
    (bound : Fin n → Fin n → QFMatrix n) (hb : ∀ a b, qshape (bound a b) ≤ 15) :
    qshape (extremumValue tw x const bound) ≤ 100 * m ^ 2 := by
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have h1 := qshape_allOf_ofFn_le (fun ρ => isZero (tw.occ x ρ)) 13 (fun _ => by simp)
  have h2 := qshape_anyOf_ofFn_le (fun ρ => QFMatrix.conj (isOne (tw.occ x ρ))
    (eq (var (tw.value x)) (var (const ρ)))) 30 (fun _ => by simp)
  have h3 := qshape_allOf_ofFn_le (fun ρ => QFMatrix.imp (isOne (tw.occ x ρ))
    (bound (tw.value x) (const ρ))) 30 (fun ρ => by
      have := hb (tw.value x) (const ρ); simp only [qshape_imp, qshape_isOne]; omega)
  have e : R * (1 + 30) ≤ m * 31 := Nat.mul_le_mul hR le_rfl
  have e' : R * (1 + 13) ≤ m * 14 := Nat.mul_le_mul hR le_rfl
  simp only [extremumValue, qshape_disj, qshape_conj, qshape_isZero]
  omega

section GamePieces

variable {k states actions signals rewards entries extra : ℕ}
  (G : GameInput k states actions signals rewards entries) (numbers : Fin extra → InputNumber)
  {m : ℕ} (hR : rewards ≤ m) (hm : 1 ≤ m)
include hR hm

theorem qshape_componentValue (kind : TailKind) (c : Fin (G.constantWidth numbers) → Fin n)
    {N : ℕ} (tw : TailWitness N rewards n) (x : Fin N) :
    qshape (G.componentValue kind numbers c tw x) ≤ 100 * m ^ 2 := by
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hRR : rewards * rewards ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hR hR
  cases kind
  · have hlen : ∀ (q : Fin rewards → Prop) [DecidablePred q],
        ((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ => q ρ).length ≤ rewards :=
      fun q _ => (List.length_filter_le _ _).trans (by simp)
    have hinner : ∀ ρ : Fin rewards, qshape (QFMatrix.conj (isOne (tw.occ x ρ))
        (allOf (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ' =>
          G.priority ρ < G.priority ρ').map fun ρ' => isZero (tw.occ x ρ')))) ≤ 16 + 14 * rewards := by
      intro ρ
      have h := qshape_allOf_le (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ' =>
          G.priority ρ < G.priority ρ').map fun ρ' => isZero (tw.occ x ρ')) 13
        (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp)
      rw [List.length_map] at h
      have := Nat.mul_le_mul_right (1 + 13) (hlen fun ρ' => G.priority ρ < G.priority ρ')
      rw [qshape_conj, qshape_isOne]
      omega
    have hbad := qshape_anyOf_le (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ =>
        ¬ Even (G.priority ρ)).map fun ρ => QFMatrix.conj (isOne (tw.occ x ρ))
          (allOf (((List.ofFn (id : Fin rewards → Fin rewards)).filter fun ρ' =>
            G.priority ρ < G.priority ρ').map fun ρ' => isZero (tw.occ x ρ'))))
      (16 + 14 * rewards) (fun p hp => by obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hp; exact hinner ρ)
    rw [List.length_map] at hbad
    have hl := hlen fun ρ => ¬ Even (G.priority ρ)
    have := Nat.mul_le_mul hl (le_refl (1 + (16 + 14 * rewards)))
    simp only [GameInput.componentValue, qshape_casesOn, qshape_isOne, qshape_isZero]
    nlinarith
  all_goals
    simp only [GameInput.componentValue]
    refine qshape_extremumValue hR hm tw x _ _ fun a b => ?_
    simp

theorem qshape_valueConstraints (kind : TailKind) (c : Fin (G.constantWidth numbers) → Fin n)
    {N : ℕ} (hN : N ≤ m) (hN0 : 0 < N) (tw : TailWitness N rewards n) (y : Fin n) :
    qshape (G.valueConstraints kind numbers c hN0 tw y) ≤ 200 * m ^ 3 := by
  have hcv := fun x => qshape_componentValue G numbers hR hm kind c tw x
  have hsum : ∀ x : Fin N, pshape (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
      monomial 1 [tw.lab x z ρ, tw.value z]))) ≤ 1 + N * (1 + rewards * 8) := by
    intro x
    refine (pshape_sum_le _ (1 + rewards * 8) fun p hp => ?_).trans (by simp)
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hp
    refine (pshape_sum_le _ 8 fun q hq => ?_).trans (by simp)
    obtain ⟨ρ, rfl⟩ := List.mem_ofFn.mp hq
    simp
  have hrow : ∀ x : Fin N, qshape (ExFOR.casesOn (isOne (tw.bottom x))
      (G.componentValue kind numbers c tw x)
      (eq (var (tw.value x)) (sum (List.ofFn fun z : Fin N => sum (List.ofFn fun ρ =>
        monomial 1 [tw.lab x z ρ, tw.value z]))))) ≤ 160 * m ^ 2 := by
    intro x
    have h1 := hcv x
    have h2 := hsum x
    have e1 : N * (1 + rewards * 8) ≤ m * (1 + m * 8) := Nat.mul_le_mul hN (by nlinarith)
    have e2 : m * (1 + m * 8) = m + 8 * m ^ 2 := by ring
    have hm2 : m ≤ m ^ 2 := by nlinarith
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    simp only [qshape_casesOn, qshape_isOne, qshape_eq, pshape_var]
    omega
  have hall := allOf_step _ hN hm hrow
  have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have f : m ^ (2 + 1) = m ^ 3 := rfl
  simp only [GameInput.valueConstraints, qshape_conj, qshape_eq, pshape_var]
  omega

theorem qshape_labelConstraints (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n)
    (tw : TailWitness (GameInput.stateCount (states := states) (signals := signals) b) rewards n)
    (hN : GameInput.stateCount (states := states) (signals := signals) b ≤ m)
    (hE : entries ≤ m) (hk : k ≤ m) :
    qshape (G.labelConstraints numbers b hb player x c tw) ≤ 23 * m ^ 5 := by
  unfold GameInput.labelConstraints
  refine allOf_step (c := 21) (j := 4) _ hN hm fun src => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm src = q
  obtain ⟨v, mm, s⟩ := q
  refine allOf_step (c := 19) (j := 3) _ hN hm fun dst => ?_
  generalize (G.stateIndex b hb (G.stateCount_pos b hb)).symm dst = q'
  obtain ⟨v', mm', s'⟩ := q'
  refine allOf_step (c := 17) (j := 2) _ hR hm fun ρ => ?_
  simp only [qshape_eq, pshape_var]
  have hp := pshape_outcomes (G.labelOutcomes player v v' s' ρ)
    (fun t => c (G.probIndex numbers t) :: (List.ofFn fun i : Fin k =>
      [x i (actionIndex (s i) (mm i) ((G.entry t).action i)),
        x i (updateIndex (s i) (mm i) ((G.entry t).action i) (mm' i))]).flatten)
    (fun _ => 1) (1 + 2 * k) (fun _ => rfl)
    (fun t => by simp only [List.length_cons, length_flatten_pairs]; omega)
  have hl : (G.labelOutcomes player v v' s' ρ).length ≤ entries :=
    (List.length_filter_le _ _).trans (by simp)
  have e1 : (G.labelOutcomes player v v' s' ρ).length * (5 + (1 + 2 * k)) ≤ m * (6 + 2 * m) :=
    Nat.mul_le_mul (hl.trans hE) (by omega)
  have e2 : m * (6 + 2 * m) = 6 * m + 2 * m ^ 2 := by ring
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  omega

end GamePieces

/-- **Shape of the tail formula**: at most `1000 m⁵` for `m = N + R + E + k + 1`. -/
theorem qshape_tailPayoffConstraints {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (kind : TailKind)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (player : Fin k)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (tailWitnessWidth (GameInput.stateCount (states := states) (signals := signals) b)
      rewards) → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n) :
    qshape (G.tailPayoffConstraints kind numbers b hb player x y w c) ≤
      1000 * (GameInput.stateCount (states := states) (signals := signals) b + rewards + entries +
        k + 1) ^ 5 := by
  generalize hmdef : GameInput.stateCount (states := states) (signals := signals) b + rewards +
    entries + k + 1 = m
  have hNm : GameInput.stateCount (states := states) (signals := signals) b ≤ m := by omega
  have hm : 1 ≤ m := by omega
  have h1 := qshape_labelConstraints G numbers (m := m) (by omega) hm b hb player x c
    (tailWitnessAt w) hNm (by omega) (by omega)
  have h2 := qshape_closure (tailWitnessAt w) hNm (by omega : rewards ≤ m) hm
  have h3 := qshape_component (tailWitnessAt w) hNm (by omega : rewards ≤ m) hm
  have h4 := qshape_valueConstraints G numbers (m := m) (by omega) hm kind c hNm
    (G.stateCount_pos b hb) (tailWitnessAt w) y
  have e3 : m ^ 3 ≤ m ^ 5 := pow_le_pow_of_le' hm (by omega)
  have e4 : m ^ 4 ≤ m ^ 5 := pow_le_pow_of_le' hm (by omega)
  have e1 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  simp only [GameInput.tailPayoffConstraints, qshape_allOf_cons, qshape_allOf_nil]
  omega

/-! ### Bounds at the scale of §6 -/

section Core

variable {k states actions signals rewards entries extra : ℕ}

/-- `CoreBounds` with the tail block. -/
structure TailCoreBounds (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (kind : TailKind) (P : ℕ) : Prop where
  core : CoreBounds G numbers b P
  W_le : (G.tailBlock kind b).width ≤ 11 * P
  qpay : ∀ (hb : ∀ i, 0 < b i) (player : Fin k) (n : ℕ)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (G.tailBlock kind b).width → Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n),
    qshape ((G.tailBlock kind b).constraints numbers hb player x y w c) ≤ 4000 * P

theorem tailCoreBounds (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (kind : TailKind) :
    TailCoreBounds G numbers b kind
      ((G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b
        + 1) ^ 5) := by
  set N := GameInput.stateCount (states := states) (signals := signals) b with hNdef
  set m := G.inputSize b numbers + N + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ G.inputSize b numbers := by unfold GameInput.inputSize; omega
  have e4 : m ^ 4 ≤ m ^ 5 := pow_le_pow_of_le' hm1 (by omega)
  refine ⟨coreBounds G numbers b, ?_, ?_⟩
  · change tailWitnessWidth N rewards ≤ 11 * m ^ 5
    have h := tailWitnessWidth_le N rewards
    have h1 : (N + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (N + 1) ^ 3 * (rewards + 1) ≤ m ^ 3 * m := Nat.mul_le_mul h1 (by omega)
    have h3 : m ^ 3 * m = m ^ 4 := by ring
    rw [show 6 * (N + 1) ^ 3 * (rewards + 1) = 6 * ((N + 1) ^ 3 * (rewards + 1)) by ring] at h
    omega
  · intro hb player n x y w c
    have h := qshape_tailPayoffConstraints G kind numbers b hb player x y w c
    have h1 : (GameInput.stateCount (states := states) (signals := signals) b + rewards + entries +
        k + 1) ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left (by omega) 5
    change qshape (G.tailPayoffConstraints kind numbers b hb player x y w c) ≤ 4000 * m ^ 5
    omega

end Core

/-! ### Sentence sizes -/

section Size

variable {k states actions signals rewards entries : ℕ}

theorem tailNashSentence_size_le (G : GameInput k states actions signals rewards entries)
    (kind : TailKind) (b : Fin k → ℕ) (θ ε : InputNumber) :
    (G.tailNashSentence kind b θ ε).size ≤ 30000000 *
      ((G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 8 := by
  have tcore := tailCoreBounds G (decisionNumbers θ ε) b kind
  have core := tcore.core
  set P := (G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5
  have hP := core.one_le
  rw [GameInput.tailNashSentence, GameInput.nashSentenceWith]
  split_ifs with hb
  · refine (size_existsForall_le _).trans ?_
    simp only [qshape_conj, qshape_relabel]
    have p12 : P ^ 1 ≤ P ^ 2 := pow_le_pow_of_one_le hP (by omega)
    have p1 : P ^ 1 = P := pow_one P
    refine nash_arith hP core.k_le ?_ ?_ core.qconst (le_refl _)
      (qshape_allOf_ofFn_le _ _ fun i => ?_)
    · have hW := tcore.W_le
      have := Nat.mul_le_mul core.k_le (show 1 + (G.tailBlock kind b).width ≤ 1 + 11 * P by omega)
      have e : P * (1 + 11 * P) = P + 11 * P ^ 2 := by ring
      have := core.C_le
      have := core.X_le
      omega
    · have := sum_le_card_mul (fun i => stratWidth signals (b i) actions +
          (1 + (G.tailBlock kind b).width))
        (13 * P) (fun i => by have := core.sw_le i; have := tcore.W_le; omega)
      have := Nat.mul_le_mul_right (13 * P) core.k_le
      have e : P * (13 * P) = 13 * P ^ 2 := by ring
      omega
    · refine (qshape_player_le (s := 328125 * P ^ 5) (p := 4000 * P) _ _ _ _ _
        (by rw [qshape_relabel]; exact core.qstrat i)
        (by rw [qshape_relabel]; exact core.qstrat i) (tcore.qpay hb i _ _ _ _ _)
        (tcore.qpay hb i _ _ _ _ _)).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 P hP
    omega

theorem tailThresholdSentence_size_le (G : GameInput 2 states actions signals rewards entries)
    (kind : TailKind) (b : Fin 2 → ℕ) (θ ε : InputNumber) :
    (G.tailThresholdSentence kind b θ ε).size ≤ 30000000 *
      ((G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 8 := by
  have tcore := tailCoreBounds G (decisionNumbers θ ε) b kind
  have core := tcore.core
  set P := (G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5
  have hP := core.one_le
  rw [GameInput.tailThresholdSentence, GameInput.thresholdSentenceWith]
  split_ifs with hb
  · refine (size_existsForall_le _).trans (threshold_arith hP ?_ ?_ ?_)
    · have := core.C_le; have := core.sw_le 0; omega
    · have := core.sw_le 1; have := tcore.W_le; omega
    · have p25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p15 : P ^ 1 ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p1 : P ^ 1 = P := pow_one P
      refine (qshape_player_le (s := 328125 * P ^ 5 + 15625 * P ^ 2)
        (p := 328125 * P ^ 5 + 4000 * P) _ _ _ _ _
        (by rw [qshape_relabel]; have := core.qconst; omega)
        (by rw [qshape_relabel]; have := core.qstrat 1; omega)
        (by rw [qshape_relabel]; have := core.qstrat 0; omega)
        (le_trans (tcore.qpay hb 0 _ _ _ _ _) (by omega))).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', pshape_monomial, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      have h1 : (-1 : ℚ).num.natAbs.size = 1 := by simp
      have h2 : (-1 : ℚ).den.size = 1 := by simp
      rw [h1, h2]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 P hP
    omega

/-! ### Degree -/

theorem tailNashSentence_matrixDegree (G : GameInput k states actions signals rewards entries)
    (kind : TailKind) (b : Fin k → ℕ) (θ ε : InputNumber) :
    (G.tailNashSentence kind b θ ε).matrixDegree ≤ max 3 (2 * k + 2) := by
  have hpay : ∀ {n : ℕ} hb (i : Fin k) (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n)
      y w c, (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i x y w c).degree ≤
        max 3 (2 * k + 2) := fun hb i x y w c =>
    (G.tailPayoffConstraints_degree_le kind _ b hb i x y w c).trans
      (max_le_max (by norm_num) (by omega))
  rw [GameInput.tailNashSentence, GameInput.nashSentenceWith]
  split_ifs with hb
  · refine (matrixDegree_existsForall _).trans ?_
    apply deg_conj (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
    apply deg_allOf_ofFn
    intro i
    refine deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
      (deg_allOf_cons (hpay hb i _ _ _ _)
        (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
          (by omega))) (hpay hb i _ _ _ _))
          (deg_le (pdeg_var (by omega)) (pdeg_sum_cons (pdeg_var (by omega))
            (pdeg_sum_cons (pdeg_var (by omega)) pdeg_sum_nil)))) deg_allOf_nil))
  · exact (matrixDegree_existsForall _).trans deg_falsity

theorem tailThresholdSentence_matrixDegree (G : GameInput 2 states actions signals rewards entries)
    (kind : TailKind) (b : Fin 2 → ℕ) (θ ε : InputNumber) :
    (G.tailThresholdSentence kind b θ ε).matrixDegree ≤ 6 := by
  have hpay : ∀ {n : ℕ} hb (i : Fin 2) (x : (i : Fin 2) → Fin (stratWidth signals (b i) actions) → Fin n)
      y w c, (G.tailPayoffConstraints kind (decisionNumbers θ ε) b hb i x y w c).degree ≤ 6 :=
    fun hb i x y w c => (G.tailPayoffConstraints_degree_le kind _ b hb i x y w c).trans
      (by norm_num)
  rw [GameInput.tailThresholdSentence, GameInput.thresholdSentenceWith]
  split_ifs with hb
  · refine (matrixDegree_existsForall _).trans ?_
    refine deg_allOf_cons (deg_relabel ((Const.degree_constantMatrix _ _).trans (by omega)))
      (deg_allOf_cons (deg_relabel ((degree_strat _ _ _).trans (by omega)))
        (deg_allOf_cons (deg_imp (deg_conj (deg_relabel ((degree_strat _ _ _).trans
          (by omega))) (hpay hb 0 _ _ _ _))
          (deg_le (pdeg_sum_cons (pdeg_var (by omega)) (pdeg_sum_cons
            (pdeg_monomial (by simp)) pdeg_sum_nil)) (pdeg_var (by omega)))) deg_allOf_nil))
  · exact (matrixDegree_existsForall _).trans deg_falsity

end Size

end FMS.Sec8.TailSize

end
