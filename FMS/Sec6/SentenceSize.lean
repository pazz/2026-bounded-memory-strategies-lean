module

public import FMS.Sec6.ElimSize
public import FMS.Sec6.Sentences
public import FMS.Defs.FORClear

/-!
# Lemma 6.4: size of the ∃∀ sentences

`lemma_6_4_size`: both sentences of Step 3 and their denominator-cleared forms have size
polynomial in the encoded input for fixed `k`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

/-! ### Bounds in terms of `P = (inputSize + stateCount + 1)^5` -/

section Core

variable {k states actions signals rewards entries extra : ℕ}

/-- The widths and shapes used by the Step 3 sentences, all bounded by powers of one scale. -/
structure CoreBounds (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (P : ℕ) : Prop where
  one_le : 1 ≤ P
  k_le : k ≤ P
  C_le : G.constantWidth numbers ≤ 3 * P
  X_le : profileWidth signals actions b ≤ P
  W_le : witnessWidth (GameInput.stateCount (states := states) (signals := signals) b) ≤ 11 * P
  sw_le : ∀ i, stratWidth signals (b i) actions ≤ P
  qconst : qshape (G.constantMatrix numbers) ≤ 15625 * P ^ 2
  qstrat : ∀ i, qshape (strat signals (b i) actions) ≤ 328125 * P ^ 5
  qpay : ∀ (hb : ∀ i, 0 < b i) (player : Fin k) (n : ℕ)
    (x : (i : Fin k) → Fin (stratWidth signals (b i) actions) → Fin n) (y : Fin n)
    (w : Fin (witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)) →
      Fin n)
    (c : Fin (G.constantWidth numbers) → Fin n),
    qshape (G.payoffConstraints numbers b hb player x y w c) ≤ 4000 * P

theorem coreBounds (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) :
    CoreBounds G numbers b
      ((G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b
        + 1) ^ 5) := by
  set N := GameInput.stateCount (states := states) (signals := signals) b with hNdef
  set n := G.inputSize b numbers + N
  set m := n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ G.inputSize b numbers := by unfold GameInput.inputSize; omega
  have hbj (j : Fin k) : b j ≤ n := by
    have := le_sum_ofFn (fun i => 1 + b i) j
    have : (List.ofFn fun i => 1 + b i).sum ≤ G.inputSize b numbers := by
      unfold GameInput.inputSize; omega
    omega
  have hn0 : G.inputSize (fun _ => 0) numbers ≤ n := by
    have : (List.ofFn fun _ : Fin k => 1 + 0).sum ≤ (List.ofFn fun i => 1 + b i).sum := by
      simp only [List.sum_ofFn]
      exact Finset.sum_le_sum fun j _ => by omega
    have h2 : G.inputSize (fun _ => 0) numbers = G.gameSize +
        (List.ofFn fun _ : Fin k => 1 + 0).sum +
        (List.ofFn fun i => (numbers i).bitSize).sum := rfl
    have h3 : G.inputSize b numbers = G.gameSize + (List.ofFn fun i => 1 + b i).sum +
        (List.ofFn fun i => (numbers i).bitSize).sum := rfl
    omega
  have hk : k ≤ n := by omega
  have hs : signals ≤ n := by omega
  have ha : actions ≤ n := by omega
  have hN : N ≤ n := by omega
  have e2 : m ^ 2 ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have e3 : m ^ 3 ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have e4 : m ^ 4 ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have e1 : m ≤ m ^ 5 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 5 := pow_mono_le hm1 (by omega)
  have hsw (j : Fin k) : stratWidth signals (b j) actions ≤ m ^ 4 := by
    unfold stratWidth
    have := hbj j
    have h1 : signals * b j ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have h2 : signals * b j * actions ≤ m * m * m := Nat.mul_le_mul h1 (by omega)
    calc signals * b j * actions * (1 + b j) ≤ m * m * m * m := Nat.mul_le_mul h2 (by omega)
      _ = m ^ 4 := by ring
  refine ⟨Nat.one_le_pow _ _ hm1, by omega, ?_, ?_, ?_, fun j => (hsw j).trans e4, ?_, ?_, ?_⟩
  · have := Const.width_le G numbers
    have : (G.inputSize (fun _ => 0) numbers + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · unfold profileWidth
    calc ∑ j, stratWidth signals (b j) actions ≤ ∑ _j : Fin k, m ^ 4 :=
          Finset.sum_le_sum fun j _ => hsw j
      _ = k * m ^ 4 := by simp
      _ ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ 5 := by ring
  · unfold witnessWidth snapshotWidth
    have : N ≤ m := by omega
    have h1 : N * N ≤ m * m := Nat.mul_le_mul this this
    have h3 : N * (N * N * 4) ≤ m * (m * m * 4) := Nat.mul_le_mul this (by omega)
    have : 2 * N * (N + N * N * 4) + N ≤ 2 * m * (m + m * m * 4) + m := by
      have := Nat.mul_le_mul (show 2 * N ≤ 2 * m by omega)
        (show N + N * N * 4 ≤ m + m * m * 4 by omega)
      omega
    have : 2 * m * (m + m * m * 4) + m ≤ 11 * m ^ 3 := by nlinarith
    show 2 * N * (N + N * N * 4) + N ≤ 11 * m ^ 5
    omega
  · have := Const.size_le G numbers
    have h6 : (G.inputSize (fun _ => 0) numbers + 1) ^ 6 ≤ m ^ 6 :=
      Nat.pow_le_pow_left (by omega) 6
    have h10 : m ^ 6 ≤ (m ^ 5) ^ 2 := by rw [← pow_mul]; exact pow_mono_le hm1 (by omega)
    have := qshape_le_size (G.constantMatrix numbers)
    omega
  · intro j
    have h := (qshape_le_size _).trans (size_strat_le_aux signals (b j) actions)
    have hj := hbj j
    have hX : stratWidth signals (b j) actions + signals + b j + actions + 1 ≤ 5 * m ^ 5 := by
      have := hsw j; omega
    have := Nat.pow_le_pow_left hX 5
    have h5 : (5 * m ^ 5) ^ 5 = 3125 * (m ^ 5) ^ 5 := by ring
    omega
  · intro hb player n' x y w c
    have h := qshape_payoffConstraints G numbers b hb player x y w c
    have h1 : (N + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (entries + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (N + 1) ^ 3 * ((entries + 1) * (k + 1)) ≤ m ^ 3 * (m * m) := Nat.mul_le_mul h1 h2
    have h4 : m ^ 3 * (m * m) = m ^ 5 := by ring
    rw [show 4000 * (N + 1) ^ 3 * (entries + 1) * (k + 1) =
      4000 * ((N + 1) ^ 3 * ((entries + 1) * (k + 1))) by ring] at h
    omega

end Core

/-! ### Shapes of the prenex sentences -/

theorem size_relabel_le_shape {m n' : ℕ} (f : Fin m → Fin n') (M : QFMatrix m) :
    (M.relabel f).size ≤ (n' + 1) * qshape M := by
  have := qsize_le (M.relabel f)
  rwa [qshape_relabel] at this

theorem size_existsForall_le {e u : ℕ} (M : QFMatrix (e + u)) :
    (existsForall M).size ≤ 3 + e + u + (e + u + 1) * qshape M := by
  simp only [existsForall, Formula.size]
  have := size_relabel_le_shape (n' := 0 + e + u) (Fin.cast (by omega)) M
  rw [show 0 + e + u + 1 = e + u + 1 by omega] at this
  omega

theorem qshape_allOf_ofFn_le {n d : ℕ} (f : Fin d → QFMatrix n) (B : ℕ)
    (h : ∀ i, qshape (f i) ≤ B) : qshape (allOf (List.ofFn f)) ≤ 1 + d * (1 + B) := by
  rw [qshape_allOf_ofFn]
  have := sum_le_card_mul (fun i => 1 + qshape (f i)) (1 + B) (fun i => by have := h i; omega)
  omega

theorem qshape_player_le {n : ℕ} (S₁ S₂ P₁ P₂ L : QFMatrix n) {s p : ℕ}
    (h₁ : qshape S₁ ≤ s) (h₂ : qshape S₂ ≤ s) (h₃ : qshape P₁ ≤ p) (h₄ : qshape P₂ ≤ p) :
    qshape (allOf [S₁, P₁, .imp (.conj S₂ P₂) L]) ≤ 2 * s + 2 * p + qshape L + 6 := by
  simp only [qshape_allOf_cons, qshape_allOf_nil, qshape_imp, qshape_conj]
  omega

theorem pow_le_pow_of_one_le {P : ℕ} (hP : 1 ≤ P) {a b : ℕ} (h : a ≤ b) : P ^ a ≤ P ^ b :=
  Nat.pow_le_pow_right hP h

theorem nash_arith {P k E U c A B : ℕ} (hP : 1 ≤ P) (hk : k ≤ P) (hE : E ≤ 16 * P ^ 2)
    (hU : U ≤ 13 * P ^ 2) (hc : c ≤ 15625 * P ^ 2) (hB : B ≤ 656250 * P ^ 5 + 8000 * P + 30)
    (hA : A ≤ 1 + k * (1 + B)) :
    3 + E + U + (E + U + 1) * (1 + c + A) ≤ 30000000 * P ^ 8 := by
  have p12 : P ^ 1 ≤ P ^ 2 := pow_le_pow_of_one_le hP (by omega)
  have p26 : P ^ 2 ≤ P ^ 6 := pow_le_pow_of_one_le hP (by omega)
  have p28 : P ^ 2 ≤ P ^ 8 := pow_le_pow_of_one_le hP (by omega)
  have p0 : 1 ≤ P ^ 1 := by simpa using hP
  have hkB : k * (1 + B) ≤ P * (656250 * P ^ 5 + 8000 * P + 31) :=
    Nat.mul_le_mul hk (by omega)
  have e1 : P * (656250 * P ^ 5 + 8000 * P + 31) = 656250 * P ^ 6 + 8000 * P ^ 2 + 31 * P ^ 1 := by
    ring
  have hA' : 1 + c + A ≤ 680000 * P ^ 6 := by omega
  have hEU : E + U + 1 ≤ 30 * P ^ 2 := by omega
  have hm := Nat.mul_le_mul hEU hA'
  have e2 : 30 * P ^ 2 * (680000 * P ^ 6) = 20400000 * P ^ 8 := by ring
  omega

section Nash

variable {k states actions signals rewards entries : ℕ}

theorem nashSentence_size_le (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (θ ε : InputNumber) :
    (G.nashSentence b θ ε).size ≤ 30000000 *
      ((G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 8 := by
  have core := coreBounds G (decisionNumbers θ ε) b
  set P := (G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5
  have hP := core.one_le
  rw [GameInput.nashSentence]
  split_ifs with hb
  · refine (size_existsForall_le _).trans ?_
    simp only [qshape_conj, qshape_relabel]
    have p12 : P ^ 1 ≤ P ^ 2 := pow_le_pow_of_one_le hP (by omega)
    have p1 : P ^ 1 = P := pow_one P
    refine nash_arith hP core.k_le ?_ ?_ core.qconst (le_refl _)
      (qshape_allOf_ofFn_le _ _ fun i => ?_)
    · have hW := core.W_le
      have := Nat.mul_le_mul core.k_le (show 1 + witnessWidth
        (GameInput.stateCount (states := states) (signals := signals) b) ≤ 1 + 11 * P by omega)
      have e : P * (1 + 11 * P) = P + 11 * P ^ 2 := by ring
      have := core.C_le
      have := core.X_le
      omega
    · have := sum_le_card_mul (fun i => stratWidth signals (b i) actions +
          (1 + witnessWidth (GameInput.stateCount (states := states) (signals := signals) b)))
        (13 * P) (fun i => by have := core.sw_le i; have := core.W_le; omega)
      have := Nat.mul_le_mul_right (13 * P) core.k_le
      have e : P * (13 * P) = 13 * P ^ 2 := by ring
      omega
    · refine (qshape_player_le (s := 328125 * P ^ 5) (p := 4000 * P) _ _ _ _ _ (by rw [qshape_relabel]; exact core.qstrat i)
        (by rw [qshape_relabel]; exact core.qstrat i) (core.qpay hb i _ _ _ _ _)
        (core.qpay hb i _ _ _ _ _)).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 P hP
    omega


theorem threshold_arith {P E U Q : ℕ} (hP : 1 ≤ P) (hE : E ≤ 4 * P) (hU : U ≤ 13 * P)
    (hQ : Q ≤ 1400000 * P ^ 5) :
    3 + E + U + (E + U + 1) * Q ≤ 30000000 * P ^ 8 := by
  have p0 : 1 ≤ P ^ 1 := by simpa using hP
  have p18 : P ^ 1 ≤ P ^ 8 := pow_le_pow_of_one_le hP (by omega)
  have p1 : P ^ 1 = P := pow_one P
  have hm := Nat.mul_le_mul (show E + U + 1 ≤ 18 * P by omega) hQ
  have e : 18 * P * (1400000 * P ^ 5) = 25200000 * P ^ 6 := by ring
  have p68 : P ^ 6 ≤ P ^ 8 := pow_le_pow_of_one_le hP (by omega)
  omega

theorem thresholdSentence_size_le (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) :
    (G.thresholdSentence b θ ε).size ≤ 30000000 *
      ((G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 8 := by
  have core := coreBounds G (decisionNumbers θ ε) b
  set P := (G.inputSize b (decisionNumbers θ ε) +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5
  have hP := core.one_le
  rw [GameInput.thresholdSentence]
  split_ifs with hb
  · refine (size_existsForall_le _).trans (threshold_arith hP ?_ ?_ ?_)
    · have := core.C_le; have := core.sw_le 0; omega
    · have := core.sw_le 1; have := core.W_le; omega
    · have p25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p15 : P ^ 1 ≤ P ^ 5 := pow_le_pow_of_one_le hP (by omega)
      have p1 : P ^ 1 = P := pow_one P
      refine (qshape_player_le (s := 328125 * P ^ 5 + 15625 * P ^ 2)
        (p := 328125 * P ^ 5 + 4000 * P) _ _ _ _ _
        (by rw [qshape_relabel]; have := core.qconst; omega)
        (by rw [qshape_relabel]; have := core.qstrat 1; omega)
        (by rw [qshape_relabel]; have := core.qstrat 0; omega)
        (le_trans (core.qpay hb 0 _ _ _ _ _) (by omega))).trans ?_
      simp only [qshape_le, pshape_var, pshape_sum', pshape_monomial, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      have h1 : (-1 : ℚ).num.natAbs.size = 1 := by simp
      have h2 : (-1 : ℚ).den.size = 1 := by simp
      rw [h1, h2]
      omega
  · simp [existsForall, Formula.size, QFMatrix.size, QFMatrix.relabel]
    have := Nat.one_le_pow 8 P hP
    omega

end Nash

/-! ### From the scale `P` to the input size -/

theorem stateCount_le {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (numbers : Fin extra → InputNumber) :
    GameInput.stateCount (states := states) (signals := signals) b ≤
      (G.inputSize b numbers + 1) ^ (2 * k + 1) := by
  set n := G.inputSize b numbers
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ n := by unfold n GameInput.inputSize; omega
  have hbj (j : Fin k) : b j ≤ n := by
    have := le_sum_ofFn (fun i => 1 + b i) j
    have : (List.ofFn fun i => 1 + b i).sum ≤ n := by
      unfold n GameInput.inputSize; omega
    omega
  have hprod : ∏ i, b i ≤ n ^ k := by
    simpa using Finset.prod_le_pow_card Finset.univ b n (fun j _ => hbj j)
  have hsig : ∏ _i : Fin k, signals ≤ n ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) k
  unfold GameInput.stateCount
  calc states * ((∏ i, b i) * ∏ _i : Fin k, signals) ≤ n * (n ^ k * n ^ k) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hprod hsig)
    _ = n ^ (2 * k + 1) := by ring
    _ ≤ (n + 1) ^ (2 * k + 1) := Nat.pow_le_pow_left (by omega) _

theorem scale_le {k states actions signals rewards entries extra : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (numbers : Fin extra → InputNumber) :
    30000000 * ((G.inputSize b numbers +
        GameInput.stateCount (states := states) (signals := signals) b + 1) ^ 5) ^ 8 ≤
      (30000000 * 2 ^ 40) * (G.inputSize b numbers + 1) ^ (40 * (2 * k + 1)) := by
  set n := G.inputSize b numbers
  have hN : GameInput.stateCount (states := states) (signals := signals) b ≤
      (n + 1) ^ (2 * k + 1) := stateCount_le G b numbers
  have h1 : n + 1 ≤ (n + 1) ^ (2 * k + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hm : n + GameInput.stateCount (states := states) (signals := signals) b + 1 ≤
      2 * (n + 1) ^ (2 * k + 1) := by omega
  rw [← pow_mul, mul_assoc]
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm _).trans (le_of_eq ?_))
  rw [mul_pow, ← pow_mul]
  ring_nf

/-! ### Clearing denominators -/

theorem final_bounds (p : Sentence) {K e₀ n d : ℕ} (hK : 2 ≤ K)
    (hp : p.size ≤ K * (n + 1) ^ e₀) (hd : p.matrixDegree ≤ d) :
    let B := (3 * K ^ 2) * (n + 1) ^ (2 * e₀)
    p.size ≤ B ∧ p.clearDenominators.size ≤ B ∧ p.clearDenominators.integerCoefficients ∧
      p.clearDenominators.matrixBounds B d B := by
  intro B
  set A := K * (n + 1) ^ e₀
  have hA : 2 ≤ A := le_trans hK (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hB : B = 3 * (A * A) := by simp only [B, A]; ring
  have hAA : 2 * A ≤ A * A := Nat.mul_le_mul_right A hA
  have hS : p.size ≤ B := by rw [hB]; nlinarith
  have hτ : 3 * p.size + 1 ≤ B := by rw [hB]; nlinarith
  refine ⟨hS, ?_, p.integerCoefficients_clearDenominators,
    p.matrixBounds_clearDenominators hS hd hτ⟩
  refine p.size_clearDenominators_le.trans ?_
  rw [hB]
  have := Nat.mul_le_mul (show p.size + p.size + 1 ≤ 2 * A + 1 by omega) hp
  nlinarith

theorem matrixDegree_existsForall {e u : ℕ} (M : QFMatrix (e + u)) :
    (existsForall M).matrixDegree ≤ M.degree := by
  simp only [existsForall, Formula.matrixDegree]
  exact degree_relabel_le _ _

/-- **Lemma 6.4**, size and integer-coefficient part. -/
theorem lemma_6_4_size : Statements.lemma_6_4_size_stmt := by
  refine ⟨fun k => ⟨3 * (30000000 * 2 ^ 40) ^ 2, 2 * (40 * (2 * k + 1)), ?_⟩,
    ⟨3 * (30000000 * 2 ^ 40) ^ 2, 2 * (40 * (2 * 2 + 1)), ?_⟩⟩
  · intro states actions signals rewards entries G b θ ε
    obtain ⟨-, eW, uW, M, hM, hdeg, -⟩ := lemma_6_4_depth.1 k _ _ _ _ _ G b θ ε
    exact final_bounds _ (by norm_num)
      ((nashSentence_size_le G b θ ε).trans (scale_le G b _))
      (hM ▸ (matrixDegree_existsForall M).trans hdeg)
  · intro states actions signals rewards entries G b θ ε
    obtain ⟨-, eW, uW, M, hM, hdeg, -⟩ := lemma_6_4_depth.2 _ _ _ _ _ G b θ ε
    exact final_bounds _ (by norm_num)
      ((thresholdSentence_size_le G b θ ε).trans (scale_le G b _))
      (hM ▸ (matrixDegree_existsForall M).trans hdeg)

end FMS.Sec6

end
