module

public import FMS.Statements.Sec4.OnePlayer

/-!
# Lemma 4.1 and Theorem 3.4: the one-player reduction from 3SAT

Proofs of the statements in `FMS/Statements/Sec4/OnePlayer.lean`, following
the proof of Lemma 4.1 and Theorem 3.4 in Section 4.

* Every reachability probability is computed at the absorption bound `m + 1`
  (`absorbedWithin`, then `reachProb_stable`; `reachProb_eq_m_succ`).
* `rf σ r s h` is the one-player `reachFrom` at state `s`, past `h` and the signal emitted on
  entering `s`. Stage 0 averages over the uniformly drawn clause (`rf_init`); from `(i, t+1)`,
  `t < m`, an action that makes a literal of `C_{i+1}` over `X_{t+1}` true moves to `(w, t+2)`
  and wins surely (`rf_win`), otherwise the pebble moves to `(i, t+2)` (`rf_clause_succ`,
  which uses `NoComplementaryLiterals`).
* Lemma 4.1: by induction over the stages, a strategy that plays `ν(j)` at the reachable pasts
  of stage `j` wins from `(i, t+1)` iff `ν` makes a literal of `C_{i+1}` over `X_{j+1}`,
  `j ≥ t`, true (`satGe`, `rf_clause_of_plays`); summing over the clauses gives `b / n`.
* Upper bound: for an arbitrary behavioural strategy the winning probabilities from the
  clause states of a column are averages of `satGe` under one common probability vector on
  interpretations (`rf_clause_weights`), so the overall probability is an average of
  `numSat φ ν / n` and at most `max_ν numSat φ ν / n` (`rf_le`).
* Hence the value w.r.t. every class containing the MD strategy `mdOf ν` of a best `ν` is
  `numSat φ ν / n` (`value_eq`), which gives the promise and items 1 and 2 (`numSat φ ν ≤ n`,
  with equality iff `ν` satisfies `φ`) and the memoryless part.
* Simplicity: the rank `0` for `s₀`, `j` for `(*, j)` strictly increases along every support
  edge except the self-loops at the absorbing states `(*, m+1)` (`supportEdge_cases`).
-/

@[expose] public section

namespace FMS.Sec4

open Statements Statements.LowerBound ReachabilityGame

namespace OnePlayer

variable {n m : ℕ} [NeZero n] (φ : CNF3 n m)

/-- One-player reach probability from state `s` with personal past `h`, the current signal
being the one emitted on entering `s`. -/
noncomputable def rf (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) (s : LBState n m)
    (h : PersonalPast Bool (Fin (m + 2))) : ℝ :=
  (lbGame φ).reachFrom (lbTarget n m) ![σ] r s (fun _ => h) (fun _ => s.sig)

theorem reachProb_eq_rf (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) :
    (lbGame φ).reachProb (lbTarget n m) r ![σ] = rf φ σ r .init [] := rfl

/-- Sums over one-player action vectors are sums over `Bool`. -/
theorem sum_fin_one (F : (Fin 1 → Bool) → ℝ) :
    ∑ a, F a = ∑ b : Bool, F (fun _ => b) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  rfl

theorem jointAction_one (σ : HistoryStrategy Bool (Fin (m + 2)))
    (h : PersonalPast Bool (Fin (m + 2))) (t : Fin (m + 2)) (b : Bool) :
    jointAction ![σ] (fun _ => h) (fun _ => t) (fun _ => b) = σ h t b := by
  simp [jointAction]

theorem rf_succ_of_ne_init (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) (s : LBState n m)
    (hs : s ≠ .init) (h : PersonalPast Bool (Fin (m + 2))) :
    rf φ σ (r + 1) s h = if s ∈ lbTarget n m then 1 else
      ∑ b : Bool, σ h s.sig b * rf φ σ r (lbStep φ s b) (h ++ [(s.sig, b)]) := by
  have htr : ∀ a, (lbGame φ).trans s a = Distr.dirac (lbStep φ s (a 0)).emit := by
    intro a; cases s with
    | init => exact absurd rfl hs
    | win t => rfl
    | clause i t => rfl
  unfold rf
  rw [reachFrom]
  split_ifs with hT
  · rfl
  rw [sum_fin_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jointAction_one, htr]
  congr 1
  simp only [Distr.dirac]
  rw [Finset.sum_eq_single (lbStep φ s b).emit]
  · simp [LBState.emit]
  · intro o _ ho; simp [ho]
  · simp

omit [NeZero n] in
theorem win_mem_target (t : Fin (m + 1)) :
    (LBState.win t : LBState n m) ∈ lbTarget n m ↔ t = Fin.last m := by
  simp [lbTarget]

omit [NeZero n] in
theorem clause_not_mem_target (i : Fin n) (t : Fin (m + 1)) :
    (LBState.clause i t : LBState n m) ∉ lbTarget n m := by
  simp [lbTarget]

theorem sum_mul_one (σ : HistoryStrategy Bool (Fin (m + 2)))
    (h : PersonalPast Bool (Fin (m + 2))) (t : Fin (m + 2)) :
    ∑ b : Bool, σ h t b * 1 = 1 := by
  simp only [mul_one]; exact (σ h t).sum_eq_one

/-- From `(w, t+1)` the target is reached surely once enough rounds remain. -/
theorem rf_win (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) :
    ∀ (t : Fin (m + 1)) (h : PersonalPast Bool (Fin (m + 2))), m ≤ t.val + r →
      rf φ σ r (.win t) h = 1 := by
  induction r with
  | zero =>
    intro t h ht
    have : t = Fin.last m := Fin.ext (by simp; omega)
    subst this
    simp [rf, reachFrom, lbTarget]
  | succ r ih =>
    intro t h ht
    rw [rf_succ_of_ne_init φ σ r _ (by simp)]
    split_ifs with hT
    · rfl
    have htm : t.val < m := by
      rw [win_mem_target] at hT
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) (fun e => hT (Fin.ext (by simp [e])))
    simp only [lbStep, htm, dite_true]
    conv_lhs => arg 2; ext b; rw [ih _ _ (by simp; omega)]
    exact sum_mul_one σ h _

/-- The absorbing non-target states `(i, m+1)`. -/
theorem rf_clause_last (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) :
    ∀ (i : Fin n) (h : PersonalPast Bool (Fin (m + 2))),
      rf φ σ r (.clause i (Fin.last m)) h = 0 := by
  induction r with
  | zero => intro i h; simp [rf, reachFrom, lbTarget]
  | succ r ih =>
    intro i h
    rw [rf_succ_of_ne_init φ σ r _ (by simp), ite_eq_right_of_eq_false _ _ (eq_false (clause_not_mem_target i _))]
    simp [lbStep, ih]

/-- The literal `(X_{t+1}, b)` occurs in clause `i`. -/
def LitIn (i : Fin n) (t : Fin m) (b : Bool) : Prop := ∃ ℓ, φ i ℓ = (t, b)

instance (i : Fin n) (t : Fin m) (b : Bool) : Decidable (LitIn φ i t b) := by
  unfold LitIn; infer_instance

/-- One round from the clause state `(i, t+1)`, `t < m`. -/
theorem rf_clause_succ (hφ : NoComplementaryLiterals φ) (σ : HistoryStrategy Bool (Fin (m + 2)))
    (r : ℕ) (i : Fin n) (t : Fin (m + 1)) (htm : t.val < m) (hr : m ≤ t.val + 1 + r)
    (h : PersonalPast Bool (Fin (m + 2))) :
    rf φ σ (r + 1) (.clause i t) h = ∑ b : Bool, σ h t.succ b *
      (if LitIn φ i ⟨t.val, htm⟩ b then 1 else
        rf φ σ r (.clause i ⟨t.val + 1, by omega⟩) (h ++ [(t.succ, b)])) := by
  rw [rf_succ_of_ne_init φ σ r _ (by simp), ite_eq_right_of_eq_false _ _ (eq_false (clause_not_mem_target i _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hwin : rf φ σ r (.win ⟨t.val + 1, by omega⟩) (h ++ [(t.succ, b)]) = 1 :=
    rf_win φ σ r _ _ (by simp; omega)
  simp only [lbStep, htm, dite_true, LBState.sig]
  by_cases hp : ∃ ℓ, φ i ℓ = (⟨t.val, htm⟩, true)
  · have hnf : ¬ LitIn φ i ⟨t.val, htm⟩ false := by
      rintro ⟨ℓ', hℓ'⟩
      obtain ⟨ℓ, hℓ⟩ := hp
      have := hφ i ℓ ℓ' (by rw [hℓ, hℓ'])
      rw [hℓ, hℓ'] at this
      simp at this
    cases b
    · simp [hp, hnf]
    · simp [hp, LitIn, hwin]
  · by_cases hn : ∃ ℓ, φ i ℓ = (⟨t.val, htm⟩, false)
    · cases b
      · simp [hp, hn, LitIn, hwin]
      · simp [hp, hn, LitIn]
    · cases b <;> simp [hp, hn, LitIn]

/-- Clause `i` contains a literal over a variable `X_{j+1}` with `t ≤ j` that `ν` makes true. -/
noncomputable def satGe (i : Fin n) (t : ℕ) (ν : Interpretation m) : ℝ :=
  if ∃ ℓ, t ≤ (φ i ℓ).1.val ∧ ν (φ i ℓ).1 = (φ i ℓ).2 then 1 else 0

omit [NeZero n] in
theorem satGe_eq (i : Fin n) (t : Fin m) (ν : Interpretation m) :
    satGe φ i t.val ν = if LitIn φ i t (ν t) then 1 else satGe φ i (t.val + 1) ν := by
  unfold satGe
  by_cases hl : LitIn φ i t (ν t)
  · obtain ⟨ℓ, hℓ⟩ := hl
    have hl : LitIn φ i t (ν t) := ⟨ℓ, hℓ⟩
    have he : ∃ ℓ, t.val ≤ (φ i ℓ).1.val ∧ ν (φ i ℓ).1 = (φ i ℓ).2 := ⟨ℓ, by simp [hℓ]⟩
    simp only [hl, he, ite_true]
  · rw [ite_eq_right hl]
    congr 1
    apply propext
    constructor
    · rintro ⟨ℓ, h1, h2⟩
      refine ⟨ℓ, ?_, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso; apply hl
        refine ⟨ℓ, Prod.ext (Fin.ext h.symm) ?_⟩
        have : (φ i ℓ).1 = t := Fin.ext h.symm
        rw [← h2, this]
    · rintro ⟨ℓ, h1, h2⟩
      exact ⟨ℓ, by omega, h2⟩

omit [NeZero n] in
theorem satGe_update (i : Fin n) (t : Fin m) (ν : Interpretation m) (b : Bool) :
    satGe φ i (t.val + 1) (Function.update ν t b) = satGe φ i (t.val + 1) ν := by
  unfold satGe
  congr 1
  apply propext
  refine exists_congr fun ℓ => and_congr_right fun h1 => ?_
  rw [Function.update_of_ne (fun e => by rw [e] at h1; omega)]

omit [NeZero n] in
theorem satGe_last (i : Fin n) (ν : Interpretation m) : satGe φ i m ν = 0 := by
  unfold satGe
  rw [ite_eq_right]
  rintro ⟨ℓ, h1, -⟩
  have := (φ i ℓ).1.isLt
  omega

omit [NeZero n] in
theorem satGe_zero (i : Fin n) (ν : Interpretation m) :
    satGe φ i 0 ν = if ClauseSat φ ν i then 1 else 0 := by
  simp [satGe, ClauseSat]

theorem sum_dirac_mul (b₀ : Bool) (F : Bool → ℝ) :
    ∑ b : Bool, Distr.dirac b₀ b * F b = F b₀ := by
  cases b₀ <;> simp [Distr.dirac]

theorem reachableStagePast_append (σ : HistoryStrategy Bool (Fin (m + 2)))
    (h : PersonalPast Bool (Fin (m + 2))) (hr : ReachableStagePast σ h) (x : Fin (m + 2))
    (b : Bool) (hx : (x : ℕ) = h.length) (hb : 0 < σ h x b) :
    ReachableStagePast σ (h ++ [(x, b)]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i h.length with hlt | hge
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hr i hlt
  · have hi' : i = h.length := by omega
    subst hi'
    simp [hx, hb]

/-- Lemma 4.1 for the clause states: a strategy that plays `ν(j)` at the reachable pasts of
stage `j` reaches the target from `(i, t+1)` iff `ν` satisfies a literal of `C_{i+1}` over a
variable `X_{j+1}` with `j ≥ t`. -/
theorem rf_clause_of_plays (hφ : NoComplementaryLiterals φ) (ν : Interpretation m)
    (σ : HistoryStrategy Bool (Fin (m + 2)))
    (hσ : ∀ (j : Fin m) (h : PersonalPast Bool (Fin (m + 2))), h.length = j.val + 1 →
        ReachableStagePast σ h → σ h (stageSignal j) = Distr.dirac (ν j)) (k : ℕ) :
    ∀ (t : Fin (m + 1)), t.val + k = m → ∀ (i : Fin n) (h : PersonalPast Bool (Fin (m + 2))),
      h.length = t.val + 1 → ReachableStagePast σ h →
        rf φ σ k (.clause i t) h = satGe φ i t.val ν := by
  induction k with
  | zero =>
    intro t ht i h _ _
    have : t = Fin.last m := Fin.ext (by simp; omega)
    subst this
    rw [rf_clause_last, Fin.val_last, satGe_last]
  | succ k ih =>
    intro t ht i h hlen hr
    have htm : t.val < m := by omega
    rw [rf_clause_succ φ hφ σ k i t htm (by omega) h]
    have hsig : t.succ = stageSignal (⟨t.val, htm⟩ : Fin m) := Fin.ext (by simp [stageSignal])
    rw [hsig, hσ ⟨t.val, htm⟩ h hlen hr, sum_dirac_mul, ← hsig]
    have := satGe_eq φ i ⟨t.val, htm⟩ ν
    simp only at this
    rw [this]
    split_ifs
    · rfl
    · refine ih ⟨t.val + 1, by omega⟩ (by simp; omega) i _ (by simp [hlen]) ?_
      refine reachableStagePast_append σ h hr _ _ (by simp [hlen]) ?_
      rw [hsig, hσ ⟨t.val, htm⟩ h hlen hr]
      simp [Distr.dirac]

/-- Stage 0: the clause is drawn uniformly. -/
theorem rf_init (σ : HistoryStrategy Bool (Fin (m + 2))) (r : ℕ) :
    rf φ σ (r + 1) .init [] = ∑ b : Bool, σ [] 0 b *
      ((1 / n : ℝ) * ∑ i : Fin n, rf φ σ r (.clause i 0) [(0, b)]) := by
  unfold rf
  rw [reachFrom, ite_eq_right_of_eq_false _ _ (eq_false (by simp [lbTarget])), sum_fin_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jointAction_one]
  congr 1
  change ∑ o, (∑ i : Fin n, if (LBState.clause i 0 : LBState n m).emit = o then (1 / n : ℝ)
    else 0) * _ = _
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  rfl

/-! ### Absorption -/

/-- The column `j` of a state `(*, j+1)`. -/
def col : LBState n m → ℕ
  | .init => 0
  | .win t => t.val
  | .clause _ t => t.val

theorem trans_of_ne_init (s : LBState n m) (hs : s ≠ .init) (a : Fin 1 → Bool) :
    (lbGame φ).trans s a = Distr.dirac (lbStep φ s (a 0)).emit := by
  cases s with
  | init => exact absurd rfl hs
  | win t => rfl
  | clause i t => rfl

theorem eq_of_dirac_pos {X : Type*} [Fintype X] [DecidableEq X] {x o : X}
    (h : 0 < Distr.dirac x o) : o = x := by
  by_contra hne
  simp [Distr.dirac, hne] at h

omit [NeZero n] in
theorem lbStep_ne_init (s : LBState n m) (hs : s ≠ .init) (b : Bool) :
    lbStep φ s b ≠ .init := by
  cases s with
  | init => exact absurd rfl hs
  | win t => simp only [lbStep]; split_ifs <;> simp
  | clause i t => simp only [lbStep]; split_ifs <;> simp

omit [NeZero n] in
theorem lbStep_of_col (s : LBState n m) (hs : s ≠ .init) (hc : m ≤ col s) (b : Bool) :
    lbStep φ s b = s := by
  cases s with
  | init => exact absurd rfl hs
  | win t =>
    simp only [col] at hc
    simp only [lbStep]; rw [dite_eq_right (by omega)]
  | clause i t =>
    simp only [col] at hc
    simp only [lbStep]; rw [dite_eq_right (by omega)]

omit [NeZero n] in
theorem col_lbStep (s : LBState n m) (hs : s ≠ .init) (b : Bool) :
    min (col s + 1) m ≤ col (lbStep φ s b) := by
  cases s with
  | init => exact absurd rfl hs
  | win t =>
    simp only [lbStep]; split_ifs <;> simp [col]; omega
  | clause i t =>
    simp only [lbStep]; split_ifs <;> simp [col]; omega

theorem absorbedFrom (r : ℕ) : ∀ s : LBState n m, s ≠ .init → m ≤ col s + r →
    (lbGame φ).AbsorbedFrom r s := by
  induction r with
  | zero =>
    intro s hs hc a o ho
    rw [trans_of_ne_init φ s hs] at ho
    rw [eq_of_dirac_pos ho]
    exact lbStep_of_col φ s hs (by omega) _
  | succ r ih =>
    intro s hs hc a o ho
    rw [trans_of_ne_init φ s hs] at ho
    rw [eq_of_dirac_pos ho]
    have := col_lbStep φ s hs (a 0)
    exact ih _ (lbStep_ne_init φ s hs _) (by simp only [LBState.emit]; omega)

theorem absorbedWithin : (lbGame φ).IsAbsorbedWithin (m + 1) := by
  intro a o ho
  change 0 < ∑ i : Fin n, if (LBState.clause i 0 : LBState n m).emit = o then (1 / n : ℝ)
    else 0 at ho
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho.ne'
  have : (LBState.clause i 0 : LBState n m).emit = o := by
    by_contra hne; simp [hne] at hi
  subst this
  exact absorbedFrom φ m _ (by simp [LBState.emit]) (by simp [col, LBState.emit])

/-- Any absorption bound gives the probability at the bound `m + 1`. -/
theorem reachProb_eq_m_succ (σ : HistoryStrategy Bool (Fin (m + 2))) (N : ℕ)
    (hN : (lbGame φ).IsAbsorbedWithin N) :
    (lbGame φ).reachProb (lbTarget n m) N ![σ] = rf φ σ (m + 1) .init [] := by
  rw [← reachProb_eq_rf]
  rcases le_total N (m + 1) with h | h
  · rw [← (lbGame φ).reachProb_stable _ _ N (m + 1 - N) hN, Nat.add_sub_cancel' h]
  · rw [← (lbGame φ).reachProb_stable _ _ (m + 1) (N - (m + 1)) (absorbedWithin φ),
      Nat.add_sub_cancel' h]

omit [NeZero n] in
theorem sum_satGe_zero (ν : Interpretation m) :
    ∑ i : Fin n, satGe φ i 0 ν = numSat φ ν := by
  simp only [satGe_zero, numSat, Finset.natCast_card_filter]

/-- For any strategy, the reach probabilities from the clause states of column `t` are, for a
common probability vector `w` on interpretations, the `w`-averages of `satGe`. (The weight of `ν`
is the probability that the strategy's choices at the remaining stages are those of `ν`.) -/
theorem rf_clause_weights (hφ : NoComplementaryLiterals φ)
    (σ : HistoryStrategy Bool (Fin (m + 2))) (k : ℕ) :
    ∀ (t : Fin (m + 1)), t.val + k = m → ∀ h : PersonalPast Bool (Fin (m + 2)),
      ∃ w : Interpretation m → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
        ∀ i : Fin n, rf φ σ k (.clause i t) h = ∑ ν, w ν * satGe φ i t.val ν := by
  induction k with
  | zero =>
    intro t ht h
    have : t = Fin.last m := Fin.ext (by simp; omega)
    subst this
    refine ⟨fun ν => if ν = fun _ => false then 1 else 0, fun ν => by positivity, by simp,
      fun i => ?_⟩
    simp [rf_clause_last, satGe_last]
  | succ k ih =>
    intro t ht h
    have htm : t.val < m := by omega
    set tt : Fin m := ⟨t.val, htm⟩
    have := fun b : Bool => ih ⟨t.val + 1, by omega⟩ (by simp; omega) (h ++ [(t.succ, b)])
    choose W hW0 hW1 hW2 using this
    set p : Bool → ℝ := fun b => σ h t.succ b
    let w : Interpretation m → ℝ := fun ν =>
      ∑ b, p b * ∑ ν', if Function.update ν' tt b = ν then W b ν' else 0
    have hw : ∀ f : Interpretation m → ℝ,
        ∑ ν, w ν * f ν = ∑ b, p b * ∑ ν', W b ν' * f (Function.update ν' tt b) := by
      intro f
      simp only [w, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      simp only [mul_ite, ite_mul, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [mul_assoc]
    refine ⟨w, fun ν => Finset.sum_nonneg fun b _ => mul_nonneg ((σ h t.succ).nonneg b)
      (Finset.sum_nonneg fun ν' _ => by split_ifs <;> simp [hW0]), ?_, fun i => ?_⟩
    · have := hw (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      simp only [hW1, mul_one]
      exact (σ h t.succ).sum_eq_one
    · rw [rf_clause_succ φ hφ σ k i t htm (by omega) h, hw]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hs : ∀ ν', satGe φ i t.val (Function.update ν' tt b) =
          if LitIn φ i tt b then 1 else satGe φ i (t.val + 1) ν' := by
        intro ν'
        have := satGe_eq φ i tt (Function.update ν' tt b)
        simp only [Function.update_self, satGe_update] at this
        exact this
      simp only [hs]
      split_ifs
      · simp [hW1]
      · exact hW2 b i

/-- Lemma 4.1 with explicit arguments. -/
theorem lemma_4_1_aux (hφ : NoComplementaryLiterals φ) (ν : Interpretation m)
    (σ : HistoryStrategy Bool (Fin (m + 2)))
    (hσ : ∀ (j : Fin m) (h : PersonalPast Bool (Fin (m + 2))), h.length = j.val + 1 →
        ReachableStagePast σ h → σ h (stageSignal j) = Distr.dirac (ν j))
    (N : ℕ) (hN : (lbGame φ).IsAbsorbedWithin N) :
    (lbGame φ).reachProb (lbTarget n m) N ![σ] = (numSat φ ν : ℝ) / n := by
  rw [reachProb_eq_m_succ φ σ N hN, rf_init]
  have key : ∀ b : Bool, σ [] 0 b * ((1 / n : ℝ) *
      ∑ i : Fin n, rf φ σ m (.clause i 0) [(0, b)]) = σ [] 0 b * ((numSat φ ν : ℝ) / n) := by
    intro b
    by_cases hb : σ [] 0 b = 0
    · simp [hb]
    congr 1
    have hr : ReachableStagePast σ [(0, b)] :=
      reachableStagePast_append (h := []) σ (fun i hi => absurd hi (by simp)) 0 b (by simp)
        (lt_of_le_of_ne ((σ [] 0).nonneg b) (Ne.symm hb))
    have : ∀ i : Fin n, rf φ σ m (.clause i 0) [(0, b)] = satGe φ i 0 ν := fun i =>
      rf_clause_of_plays φ hφ ν σ hσ m 0 (by simp) i _ (by simp) hr
    simp only [this, sum_satGe_zero]
    ring
  rw [Finset.sum_congr rfl fun b _ => key b, ← Finset.sum_mul, (σ [] 0).sum_eq_one, one_mul]


/-- Every strategy reaches the target with probability at most `M / n` if every interpretation
satisfies at most `M` clauses. -/
theorem rf_le (hφ : NoComplementaryLiterals φ) (σ : HistoryStrategy Bool (Fin (m + 2)))
    (M : ℕ) (hM : ∀ ν, numSat φ ν ≤ M) : rf φ σ (m + 1) .init [] ≤ (M : ℝ) / n := by
  rw [rf_init]
  have key : ∀ b : Bool, (1 / n : ℝ) * ∑ i : Fin n, rf φ σ m (.clause i 0) [(0, b)] ≤
      (M : ℝ) / n := by
    intro b
    obtain ⟨w, hw0, hw1, hw⟩ := rf_clause_weights φ hφ σ m 0 (by simp) [(0, b)]
    simp only [hw, Fin.val_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_satGe_zero]
    rw [one_div_mul_eq_div]
    gcongr
    calc ∑ ν, w ν * (numSat φ ν : ℝ) ≤ ∑ ν, w ν * (M : ℝ) :=
          Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hM ν) (hw0 ν)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  calc ∑ b : Bool, σ [] 0 b * ((1 / n : ℝ) * ∑ i : Fin n, rf φ σ m (.clause i 0) [(0, b)])
      ≤ ∑ b : Bool, σ [] 0 b * ((M : ℝ) / n) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key b) ((σ [] 0).nonneg b)
    _ = (M : ℝ) / n := by rw [← Finset.sum_mul, (σ [] 0).sum_eq_one, one_mul]

/-- The MD strategy that plays `ν(j)` on signal `j` (`1 ≤ j ≤ m`). -/
noncomputable def mdOf (ν : Interpretation m) : HistoryStrategy Bool (Fin (m + 2)) :=
  HistoryStrategy.ofAction fun x =>
    if hx : 1 ≤ x.val ∧ x.val - 1 < m then ν ⟨x.val - 1, hx.2⟩ else false

theorem mdOf_plays (ν : Interpretation m) (j : Fin m) (h : PersonalPast Bool (Fin (m + 2))) :
    mdOf ν h (stageSignal j) = Distr.dirac (ν j) := by
  simp [mdOf, HistoryStrategy.ofAction, HistoryStrategy.ofSignal, stageSignal]

theorem reachProb_mdOf (hφ : NoComplementaryLiterals φ) (ν : Interpretation m) (N : ℕ)
    (hN : (lbGame φ).IsAbsorbedWithin N) :
    (lbGame φ).reachProb (lbTarget n m) N ![mdOf ν] = (numSat φ ν : ℝ) / n :=
  lemma_4_1_aux φ hφ ν (mdOf ν) (fun j h _ _ => mdOf_plays ν j h) N hN

omit [NeZero n] in
/-- An interpretation satisfying the maximum number of clauses. -/
theorem exists_best : ∃ ν : Interpretation m, ∀ ν', numSat φ ν' ≤ numSat φ ν := by
  obtain ⟨ν, -, hν⟩ := Finset.exists_max_image Finset.univ (numSat φ) Finset.univ_nonempty
  exact ⟨ν, fun ν' => hν ν' (Finset.mem_univ _)⟩

/-- The value w.r.t. any class containing the MD strategy of a best interpretation. -/
theorem value_eq (hφ : NoComplementaryLiterals φ) (ν : Interpretation m)
    (hν : ∀ ν', numSat φ ν' ≤ numSat φ ν) (N : ℕ) (hN : (lbGame φ).IsAbsorbedWithin N)
    (C : Set (HistoryStrategy Bool (Fin (m + 2)))) (hC : mdOf ν ∈ C) :
    (lbGame φ).value (lbTarget n m) N C = (numSat φ ν : ℝ) / n := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨mdOf ν, hC, reachProb_mdOf φ hφ ν N hN⟩, ?_⟩
  rintro _ ⟨σ, -, rfl⟩
  change (lbGame φ).reachProb (lbTarget n m) N ![σ] ≤ _
  rw [reachProb_eq_m_succ φ σ N hN]
  exact rf_le φ hφ σ _ hν

omit [NeZero n] in
theorem numSat_le (ν : Interpretation m) : numSat φ ν ≤ n := by
  simpa [numSat] using Finset.card_filter_le Finset.univ (ClauseSat φ ν)

omit [NeZero n] in
theorem numSat_eq_iff (ν : Interpretation m) : numSat φ ν = n ↔ ∀ i, ClauseSat φ ν i := by
  have := Finset.card_filter_eq_iff (s := Finset.univ) (p := ClauseSat φ ν)
  simpa [numSat] using this

omit [NeZero n] in
theorem satisfiable_iff (ν : Interpretation m) (hν : ∀ ν', numSat φ ν' ≤ numSat φ ν) :
    Satisfiable φ ↔ n ≤ numSat φ ν := by
  constructor
  · rintro ⟨ν', hν'⟩
    calc n = numSat φ ν' := ((numSat_eq_iff φ ν').2 hν').symm
      _ ≤ numSat φ ν := hν ν'
  · intro h
    exact ⟨ν, (numSat_eq_iff φ ν).1 (le_antisymm (numSat_le φ ν) h)⟩

theorem one_le_div_iff' (b : ℕ) : (1 : ℝ) ≤ b / n ↔ n ≤ b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [le_div_iff₀ hn, one_mul]
  exact_mod_cast Iff.rfl

theorem div_le_one_sub_iff (b : ℕ) : (b : ℝ) / n ≤ 1 - 1 / n ↔ b + 1 ≤ n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn, one_mul]
  exact_mod_cast Iff.rfl

/-- The value of `G_φ` w.r.t. a class containing `mdOf ν` for a best `ν`. -/
theorem value_best (hφ : NoComplementaryLiterals φ) (N : ℕ)
    (hN : (lbGame φ).IsAbsorbedWithin N) :
    ∃ ν : Interpretation m, (∀ ν', numSat φ ν' ≤ numSat φ ν) ∧
      (lbGame φ).value (lbTarget n m) N Set.univ = (numSat φ ν : ℝ) / n := by
  obtain ⟨ν, hν⟩ := exists_best φ
  exact ⟨ν, hν, value_eq φ hφ ν hν N hN _ (Set.mem_univ _)⟩

/-! ### Simplicity -/

/-- A rank that strictly increases along every support edge except the absorbing self-loops. -/
def rank : LBState n m → ℕ
  | .init => 0
  | .win t => t.val + 1
  | .clause _ t => t.val + 1

theorem init_trans_pos (a : Fin 1 → Bool) (o : (Fin 1 → Fin (m + 2)) × LBState n m)
    (ho : 0 < (lbGame φ).trans .init a o) : ∃ i : Fin n, o = (LBState.clause i 0).emit := by
  change 0 < ∑ i : Fin n, if (LBState.clause i 0 : LBState n m).emit = o then (1 / n : ℝ)
    else 0 at ho
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho.ne'
  refine ⟨i, ?_⟩
  by_contra hne; simp [Ne.symm hne] at hi

theorem supportEdge_cases (s s' : LBState n m) (he : SupportEdge (lbGame φ) s s') :
    (s' = s ∧ (lbGame φ).IsAbsorbing s) ∨ rank s < rank s' := by
  obtain ⟨a, o, ho, rfl⟩ := he
  by_cases hs : s = .init
  · subst hs
    obtain ⟨i, rfl⟩ := init_trans_pos φ a o ho
    right; simp [rank, LBState.emit]
  · rw [trans_of_ne_init φ s hs] at ho
    rw [eq_of_dirac_pos ho]
    by_cases hc : m ≤ col s
    · left
      exact ⟨lbStep_of_col φ s hs hc _, absorbedFrom φ 0 s hs (by omega)⟩
    · right
      have h1 := col_lbStep φ s hs (a 0)
      have h2 := lbStep_ne_init φ s hs (a 0)
      simp only [LBState.emit]
      revert h1 h2 hc hs
      generalize lbStep φ s (a 0) = s'
      intro hs hc h1 h2
      cases s <;> cases s' <;> simp_all [rank, col]

theorem transGen_cases (s s' : LBState n m) (h : Relation.TransGen (SupportEdge (lbGame φ)) s s') :
    (s' = s ∧ (lbGame φ).IsAbsorbing s) ∨ rank s < rank s' := by
  induction h with
  | single he => exact supportEdge_cases φ _ _ he
  | tail _ he ih =>
    rcases ih with ⟨rfl, _⟩ | hlt
    · exact supportEdge_cases φ _ _ he
    · rcases supportEdge_cases φ _ _ he with ⟨rfl, _⟩ | hlt'
      · exact Or.inr hlt
      · exact Or.inr (hlt.trans hlt')

theorem isSimple : IsSimple (lbGame φ) := by
  classical
  refine ⟨fun s hs => ?_, ⟨Finset.univ.image fun i : Fin n => LBState.clause i 0, ?_, ?_⟩, ?_⟩
  · rcases transGen_cases φ s s hs with ⟨-, h⟩ | h
    · exact h
    · exact absurd h (lt_irrefl _)
  · exact ⟨.clause ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 0, Finset.mem_image_of_mem _
      (Finset.mem_univ _)⟩
  · intro a s'
    have hinj : Function.Injective fun i : Fin n => (LBState.clause i 0 : LBState n m) :=
      fun i j h => by simpa using h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    change ∑ t : Fin 1 → Fin (m + 2), ∑ i : Fin n,
      (if (LBState.clause i 0 : LBState n m).emit = (t, s') then (1 / n : ℝ) else 0) = _
    rw [Finset.sum_comm]
    simp only [LBState.emit, Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs with hs'
    · obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hs'
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    · apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right]
      rintro rfl
      exact hs' (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro s hs a
    rw [trans_of_ne_init φ s hs]
    exact ⟨(lbStep φ s (a 0)).emit, by simp [Distr.dirac]⟩

end OnePlayer

open OnePlayer

/-- **Lemma 4.1**. -/
theorem lemma_4_1 : Statements.lemma_4_1_stmt := by
  intro n m _ φ hφ ν σ hσ N hN
  exact lemma_4_1_aux φ hφ ν σ hσ N hN

/-- **Theorem 3.4**, thresholds `0 ≤ 1 - 1/n < 1 ≤ 1`. -/
theorem theorem_3_4_thresholds : Statements.theorem_3_4_thresholds_stmt := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, le_rfl⟩
  · rw [sub_nonneg, div_le_one (by linarith)]; exact hn'
  · have : (0 : ℝ) < 1 / n := by positivity
    linarith

/-- **Theorem 3.4**, `G_φ` is simple and absorbed within `m + 1` rounds. -/
theorem theorem_3_4_simple : Statements.theorem_3_4_simple_stmt := by
  intro n m _ φ _
  exact ⟨isSimple φ, m + 1, absorbedWithin φ⟩

/-- **Theorem 3.4**, the promise: the value is not in `(1 - 1/n, 1)` and an MD strategy is
optimal. -/
theorem theorem_3_4_promise : Statements.theorem_3_4_promise_stmt := by
  intro n m _ φ hφ N hN
  obtain ⟨ν, hν, hval⟩ := value_best φ hφ N hN
  refine ⟨?_, mdOf ν, HistoryStrategy.ofAction_mem_md _, Set.mem_univ _, ?_⟩
  · rw [hval]
    rintro ⟨h1, h2⟩
    have hlt : numSat φ ν < n := by
      by_contra hc
      exact absurd ((one_le_div_iff' (numSat φ ν)).2 (not_lt.1 hc)) (not_le.2 h2)
    exact absurd ((div_le_one_sub_iff (numSat φ ν)).2 hlt) (not_le.2 h1)
  · rw [hval, reachProb_mdOf φ hφ ν N hN, sub_self]

/-- **Theorem 3.4 (1)**: the value is at least `1` iff `φ` is satisfiable. -/
theorem theorem_3_4_1 : Statements.theorem_3_4_1_stmt := by
  intro n m _ φ hφ N hN
  obtain ⟨ν, hν, hval⟩ := value_best φ hφ N hN
  rw [hval, one_le_div_iff', satisfiable_iff φ ν hν]

/-- **Theorem 3.4 (2)**: the value is at most `1 - 1/n` iff `φ` is unsatisfiable. -/
theorem theorem_3_4_2 : Statements.theorem_3_4_2_stmt := by
  intro n m _ φ hφ N hN
  obtain ⟨ν, hν, hval⟩ := value_best φ hφ N hN
  rw [hval, div_le_one_sub_iff, satisfiable_iff φ ν hν]
  omega

/-- **Theorem 3.4**, memoryless value equals the value. -/
theorem theorem_3_4_memoryless : Statements.theorem_3_4_memoryless_stmt := by
  intro n m _ φ hφ N hN
  obtain ⟨ν, hν, hval⟩ := value_best φ hφ N hN
  rw [hval]
  exact value_eq φ hφ ν hν N hN _ (HistoryStrategy.ofAction_mem_md _).1

end FMS.Sec4

end
