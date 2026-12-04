module

public import FMS.Statements.Sec4.Irredundant
public import FMS.Hypotheses

/-!
# Lemma 4.2 and Theorem 3.5

Proofs of Lemma 4.2 and of
the parts of Theorem 3.5 stated in `FMS/Statements/Sec4/Irredundant.lean`,
except `theorem_3_5_minimax_stmt` (see below).

* **Graph.** `depth` bounds the number of rounds left; every support edge out of a state other
  than `⊤`, `⊥_r` decreases it (`supportEdge_depth`). This gives acyclicity except for the
  absorbing self-loops and the absorption bound `depth start = 1 + m + n(m+1) + 1`.
* **Positive instances, lower bound** (`pos_reachProb`). Player 1 plays the witness set `S`
  (`selStrat`). Instead of the paper's coupling of Player 2's random choices, the `m` plays
  for the `m` values of `β` are followed together (`PosFam`): Player 2's signals, and hence its
  histories, coincide in all of them until some `β` is caught, which is worth `1 ≥ m·p`. If no
  `β` is caught, every query was answered by the initial value of its variable (as `β = j` is
  among the plays), so the plays reach `g` with `V = φ(x) = φ_S(x) = V_S`.
* **Upper bounds** (`sum_reachProb_le`). For a family of consistent assignments `ν ι` of
  Player 2 (`assignStrat`) and any strategy of Player 1, the plays for all `ι` are followed
  together (`UFam`; Player 1's signals coincide in all of them), and the sum of the payoffs is
  at most `p` times the largest number of `ι` with `φ_R(ν ι) = φ(ν ι)` over legal `R`. With a
  single assignment this caps the payoff at `p` (`assign_cap`); with all `2^m` assignments it
  gives the paper's averaging argument on negative instances (`exists_assign_neg`).

`theorem_3_5_minimax_stmt` is proved assuming `FMS.Hypotheses.BehaviouralMinimax`
(von Neumann + Kuhn for finite two-player reachability games with perfect recall). On
positive instances it also follows without the hypothesis from the above
(`minimax_of_positive`); in general it is the minimax theorem for the finite perfect-recall
truncation of `G_φ`.
-/

@[expose] public section

namespace FMS

namespace Sec4

open Statements Statements.IrredundantLB ReachabilityGame

variable {n m k : ℕ}

/-! ## The transition kernel of `G_φ` -/

section Kernel

variable [NeZero m] (φ : DNF n m)

theorem irGame_trans_start (a : Fin 2 → Bool) :
    (irGame φ k).trans .start a =
      uniformImage fun β : Fin m => (IRState.initQ β false 0 : IRState n m k).emit := rfl

theorem irGame_trans_g (a : Fin 2 → Bool) :
    (irGame φ k).trans .g a =
      uniformImage fun r : Fin (2 * m) => (gSucc r : IRState n m k).emit := rfl

theorem irGame_trans_det (s : IRState n m k) (hs : s ≠ .start) (hg : s ≠ .g)
    (a : Fin 2 → Bool) : (irGame φ k).trans s a = Distr.dirac (irStep φ s a).emit := by
  cases s <;> first | rfl | exact absurd rfl hs | exact absurd rfl hg

theorem uniformImage_pos {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) (x : X) (hx : 0 < uniformImage f x) : ∃ i, f i = x := by
  by_contra h
  push Not at h
  have : uniformImage f x = 0 := by
    change (∑ i, if f i = x then (1 / r : ℝ) else 0) = 0
    exact Finset.sum_eq_zero fun i _ => by simp [h i]
  linarith

theorem uniformImage_sum {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) (F : X → ℝ) :
    ∑ x, uniformImage f x * F x = (1 / r : ℝ) * ∑ i, F (f i) := by
  change ∑ x, (∑ i, if f i = x then (1 / r : ℝ) else 0) * F x = _
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

theorem dirac_pos {X : Type*} [Fintype X] [DecidableEq X] (y x : X)
    (hx : 0 < Distr.dirac y x) : x = y := by
  by_contra h
  simp [Distr.dirac, h] at hx

theorem dirac_sum {X : Type*} [Fintype X] [DecidableEq X] (y : X) (F : X → ℝ) :
    ∑ x, Distr.dirac y x * F x = F y := by
  change ∑ x, (if x = y then (1 : ℝ) else 0) * F x = F y
  simp

end Kernel

/-! ## Depth, absorption and acyclicity -/

/-- Remaining rounds from the selection point of term `i`. -/
def dSel (n m : ℕ) (i : ℕ) : ℕ := (n - 1 - i) * (m + 1) + 2

/-- An upper bound on the number of rounds until absorption. -/
def depth : IRState n m k → ℕ
  | .start => 1 + m + m + dSel n m 0
  | .initQ _ _ j => (m - j.val) + m + dSel n m 0
  | .evalQ _ _ i j _ _ _ _ => (m - j.val) + dSel n m i.val
  | .select _ _ i _ _ _ _ => dSel n m i.val
  | .g => 1
  | .top => 0
  | .bot _ => 0

theorem dSel_succ {i : ℕ} (h : i + 1 < n) : dSel n m i = dSel n m (i + 1) + (m + 1) := by
  unfold dSel
  obtain ⟨q, hq⟩ : ∃ q, n - 1 - i = q + 1 := ⟨n - 2 - i, by omega⟩
  rw [hq, show n - 1 - (i + 1) = q by omega]
  ring

theorem two_le_dSel (i : ℕ) : 2 ≤ dSel n m i := by unfold dSel; omega

section Graph

variable [NeZero m] (φ : DNF n m)

@[simp] theorem depth_botOne : depth (botOne : IRState n m k) = 0 := rfl

theorem depth_afterTerm (β : Fin m) (γ : Bool) (i : Fin n) (V VS : Bool) (b : Fin (k + 1)) :
    depth (afterTerm β γ i V VS b : IRState n m k) < dSel n m i.val := by
  have := two_le_dSel (n := n) (m := m) i.val
  unfold afterTerm
  split_ifs with h
  · have := dSel_succ (n := n) (m := m) h
    simp only [depth]
    omega
  · simp only [depth]
    omega
  · rw [depth_botOne]; omega

theorem depth_irStep (s : IRState n m k) (hs : s ≠ .start) (hg : s ≠ .g) (ht : s ≠ .top)
    (hb : ∀ r, s ≠ .bot r) (a : Fin 2 → Bool) : depth (irStep φ s a) < depth s := by
  cases s with
  | start => exact absurd rfl hs
  | g => exact absurd rfl hg
  | top => exact absurd rfl ht
  | bot r => exact absurd rfl (hb r)
  | initQ β γ j =>
    simp only [irStep]
    split_ifs
    all_goals first | (rw [depth_botOne]; simp only [depth]; omega) | (simp only [depth]; omega)
  | evalQ β γ i j v V VS b =>
    simp only [irStep]
    split_ifs
    all_goals simp only [depth]; omega
  | select β γ i v V VS b =>
    simp only [irStep]
    split_ifs with h1 h2
    · rw [depth_botOne]; simp only [depth]; have := two_le_dSel (n := n) (m := m) i.val; omega
    · exact depth_afterTerm _ _ _ _ _ _
    · exact depth_afterTerm _ _ _ _ _ _

omit [NeZero m] in
theorem gSucc_depth (r : Fin (2 * m)) : depth (gSucc r : IRState n m k) = 0 := by
  unfold gSucc; split_ifs <;> rfl

theorem isAbsorbing_top : (irGame φ k).IsAbsorbing .top := by
  intro a o ho
  rw [irGame_trans_det φ _ (by simp) (by simp)] at ho
  rw [dirac_pos _ _ ho]; rfl

theorem isAbsorbing_bot (r : Fin (2 * m - 1)) : (irGame φ k).IsAbsorbing (.bot r) := by
  intro a o ho
  rw [irGame_trans_det φ _ (by simp) (by simp)] at ho
  rw [dirac_pos _ _ ho]; rfl

/-- Every support edge either is a self-loop at `⊤`/`⊥_r` or decreases `depth`. -/
theorem supportEdge_depth (s s' : IRState n m k) (h : SupportEdge (irGame φ k) s s') :
    (s = .top ∨ ∃ r, s = .bot r) ∧ s' = s ∨ depth s' < depth s := by
  obtain ⟨a, o, ho, rfl⟩ := h
  by_cases hst : s = .start
  · subst hst
    rw [irGame_trans_start] at ho
    obtain ⟨β, rfl⟩ := uniformImage_pos _ _ ho
    right; simp only [IRState.emit, depth]; omega
  by_cases hg : s = .g
  · subst hg
    rw [irGame_trans_g] at ho
    obtain ⟨r, rfl⟩ := uniformImage_pos _ _ ho
    right; simp only [IRState.emit]; rw [gSucc_depth]; simp [depth]
  by_cases ht : s = .top
  · subst ht; left; exact ⟨Or.inl rfl, isAbsorbing_top φ a o ho⟩
  by_cases hb : ∃ r, s = .bot r
  · obtain ⟨r, rfl⟩ := hb; left; exact ⟨Or.inr ⟨r, rfl⟩, isAbsorbing_bot φ r a o ho⟩
  push Not at hb
  rw [irGame_trans_det φ _ hst hg] at ho
  rw [dirac_pos _ _ ho]
  right; exact depth_irStep φ s hst hg ht hb a

theorem absorbedFrom_of_depth (N : ℕ) (s : IRState n m k) (hN : depth s ≤ N) :
    (irGame φ k).AbsorbedFrom N s := by
  induction N generalizing s with
  | zero =>
    cases s with
    | top => exact isAbsorbing_top φ
    | bot r => exact isAbsorbing_bot φ r
    | g => simp [depth] at hN
    | start => have := two_le_dSel (n := n) (m := m) 0; simp only [depth] at hN; omega
    | initQ => have := two_le_dSel (n := n) (m := m) 0; simp only [depth] at hN; omega
    | evalQ _ _ i => have := two_le_dSel (n := n) (m := m) i.val; simp only [depth] at hN; omega
    | select _ _ i => have := two_le_dSel (n := n) (m := m) i.val; simp only [depth] at hN; omega
  | succ N ih =>
    intro a o ho
    rcases supportEdge_depth φ s o.2 ⟨a, o, ho, rfl⟩ with ⟨hs, h⟩ | h
    · rw [h]
      apply ih
      rcases hs with rfl | ⟨r, rfl⟩ <;> simp [depth]
    · exact ih _ (by omega)

theorem depth_le_of_reflTransGen {s s' : IRState n m k}
    (h : Relation.ReflTransGen (SupportEdge (irGame φ k)) s s') : depth s' ≤ depth s := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih =>
    rcases supportEdge_depth φ _ _ he with ⟨_, h⟩ | h
    · rw [h]; exact ih
    · omega

theorem irGame_acyclic : IsAcyclicExceptAbsorbing (irGame φ k) := by
  intro s hs
  obtain ⟨b, hb, hbs⟩ := Relation.TransGen.head'_iff.mp hs
  rcases supportEdge_depth φ _ _ hb with ⟨hs', _⟩ | h
  · rcases hs' with rfl | ⟨r, rfl⟩
    · exact isAbsorbing_top φ
    · exact isAbsorbing_bot φ r
  · have := depth_le_of_reflTransGen φ hbs
    omega

/-- The absorption bound `1 + m + n(m+1) + 1` (for `n ≥ 1`). -/
theorem irGame_absorbed : (irGame φ k).IsAbsorbedWithin (depth (IRState.start : IRState n m k)) :=
  absorbedFrom_of_depth φ _ _ le_rfl

end Graph

theorem theorem_3_5_acyclic : theorem_3_5_acyclic_stmt := by
  intro n m k _ _ φ _
  exact ⟨irGame_acyclic φ, _, irGame_absorbed φ⟩

/-- `p · 2^{-m} = η`. -/
theorem eta_eq (m : ℕ) (hm : 1 ≤ m) :
    (1 / (m * 2 ^ (m + 1)) : ℝ) = 1 / (2 * m) * (1 / 2 ^ m) := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [pow_succ]; field_simp

theorem theorem_3_5_thresholds : theorem_3_5_thresholds_stmt := by
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < 1 / (2 * m) := by positivity
  have h2 : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hq : 1 / (2 : ℝ) ^ m < 1 := by rw [div_lt_one (by positivity)]; exact h2
  have hq0 : 0 < 1 / (2 : ℝ) ^ m := by positivity
  rw [eta_eq m hm]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [div_le_one (by positivity)]; linarith

/-! ## One-step expansions of `reachFrom` in `G_φ` -/

section Expansion

variable [NeZero m] (φ : DNF n m)

theorem sum_fin_two_bool (F : (Fin 2 → Bool) → ℝ) :
    ∑ a, F a = ∑ x, ∑ y, F ![x, y] := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ fun a => by
    congr 1; ext i; fin_cases i <;> rfl)

theorem sum_jointAction_two {Sig : Type*} (σ π : HistoryStrategy Bool Sig)
    (h : Fin 2 → PersonalPast Bool Sig) (t : Fin 2 → Sig) (X : (Fin 2 → Bool) → ℝ) :
    ∑ a, jointAction ![σ, π] h t a * X a =
      ∑ x, ∑ y, σ (h 0) (t 0) x * π (h 1) (t 1) y * X ![x, y] := by
  rw [sum_fin_two_bool]
  simp only [jointAction, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

theorem sum_jointAction_ofAction_left {Sig : Type*} (g : Sig → Bool) (π : HistoryStrategy Bool Sig)
    (h : Fin 2 → PersonalPast Bool Sig) (t : Fin 2 → Sig) (X : (Fin 2 → Bool) → ℝ) :
    ∑ a, jointAction ![HistoryStrategy.ofAction g, π] h t a * X a =
      ∑ y, π (h 1) (t 1) y * X ![g (t 0), y] := by
  rw [sum_jointAction_two]
  simp only [HistoryStrategy.ofAction, HistoryStrategy.ofSignal]
  rw [Fintype.sum_eq_single (g (t 0))]
  · simp [Distr.dirac]
  · intro x hx; simp [Distr.dirac, hx]

theorem sum_jointAction_ofAction_right {Sig : Type*} (σ : HistoryStrategy Bool Sig)
    (g : Sig → Bool)
    (h : Fin 2 → PersonalPast Bool Sig) (t : Fin 2 → Sig) (X : (Fin 2 → Bool) → ℝ) :
    ∑ a, jointAction ![σ, HistoryStrategy.ofAction g] h t a * X a =
      ∑ x, σ (h 0) (t 0) x * X ![x, g (t 1)] := by
  rw [sum_jointAction_two]
  simp only [HistoryStrategy.ofAction, HistoryStrategy.ofSignal]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (g (t 1))]
  · simp [Distr.dirac]
  · intro y hy; simp [Distr.dirac, hy]

variable (σ : HistoryProfile 2 Bool (IRSig n m))

theorem reachFrom_top (f : ℕ) (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ f .top h t = 1 := by
  cases f <;> simp [reachFrom, irTarget]

theorem reachFrom_bot (f : ℕ) (r : Fin (2 * m - 1)) (h : Fin 2 → PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ f (.bot r) h t = 0 := by
  rw [reachFrom_eq_of_absorbing _ _ _ _ (isAbsorbing_bot φ r)]
  simp [irTarget]

theorem reachFrom_botOne (f : ℕ) (h : Fin 2 → PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ f botOne h t = 0 :=
  reachFrom_bot φ σ f _ h t

theorem reachFrom_g (f : ℕ) (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ (f + 1) .g h t = 1 / (2 * m) := by
  have hT : (IRState.g : IRState n m k) ∉ irTarget n m k := by simp [irTarget]
  simp only [reachFrom, hT, ↓reduceIte]
  have hin : ∀ a, ∑ o, (irGame φ k).trans .g a o *
      (irGame φ k).reachFrom (irTarget n m k) σ f o.2 (fun j => h j ++ [(t j, a j)]) o.1 =
      1 / (2 * m) := by
    intro a
    rw [irGame_trans_g, uniformImage_sum]
    have : ∀ r : Fin (2 * m), (irGame φ k).reachFrom (irTarget n m k) σ f
        ((gSucc r : IRState n m k).emit).2 (fun j => h j ++ [(t j, a j)])
        ((gSucc r : IRState n m k).emit).1 = if r = 0 then 1 else 0 := by
      intro r
      simp only [IRState.emit, gSucc]
      split_ifs with h1 h2 h2
      · exact reachFrom_top φ σ _ _ _
      · exact absurd (Fin.ext h1) h2
      · exact absurd (by rw [h2]; rfl) h1
      · exact reachFrom_bot φ σ _ _ _ _
    simp_rw [this]
    simp
  simp_rw [hin, ← Finset.sum_mul, Distr.sum_eq_one, one_mul]

theorem reachFrom_g_le (f : ℕ) (h : Fin 2 → PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ f .g h t ≤ 1 / (2 * m) := by
  cases f with
  | zero => simp [reachFrom, irTarget]
  | succ f => rw [reachFrom_g]

theorem reachFrom_det (f : ℕ) (s : IRState n m k) (hs : s ≠ .start) (hg : s ≠ .g)
    (ht : s ≠ .top) (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ (f + 1) s h t =
      ∑ a, jointAction σ h t a * (irGame φ k).reachFrom (irTarget n m k) σ f (irStep φ s a)
        (fun j => h j ++ [(t j, a j)]) (irStep φ s a).sig := by
  have hT : s ∉ irTarget n m k := by simp [irTarget, ht]
  simp only [reachFrom, hT, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [irGame_trans_det φ s hs hg, dirac_sum]
  rfl

theorem reachFrom_start (f : ℕ) (h : Fin 2 → PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) :
    (irGame φ k).reachFrom (irTarget n m k) σ (f + 1) .start h t =
      ∑ a, jointAction σ h t a * ((1 / m : ℝ) * ∑ β : Fin m,
        (irGame φ k).reachFrom (irTarget n m k) σ f (.initQ β false 0)
          (fun j => h j ++ [(t j, a j)]) (IRState.initQ β false 0 : IRState n m k).sig) := by
  have hT : (IRState.start : IRState n m k) ∉ irTarget n m k := by simp [irTarget]
  simp only [reachFrom, hT, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [irGame_trans_start, uniformImage_sum]
  rfl

end Expansion

/-! ## Invariants of consistent play

Along a play in which every query for `X_j` is answered by `x j`, the accumulated values are
those of the formula under the valuation `x`. `R` is the set of terms selected so far. -/

section Invariants

variable (φ : DNF n m)

/-- The invariant before term `c` (0-based) is evaluated. -/
def Inv (x : Valuation m) (c : ℕ) (R : Finset (Fin n)) (V VS : Bool) (b : Fin (k + 1)) :
    Prop :=
  (∀ r ∈ R, r.val < c) ∧ b.val + R.card = k ∧
    (V = true ↔ ∃ i : Fin n, i.val < c ∧ TermSat φ x i) ∧
    (VS = true ↔ ∃ i ∈ R, TermSat φ x i)

/-- The current term value after the queries for `X_1, …, X_c` of term `i`. -/
def VI (x : Valuation m) (i : Fin n) (c : ℕ) (v : Bool) : Prop :=
  v = true ↔ ∀ j : Fin m, j.val < c → ∀ pol, φ i j = some pol → x j = pol

theorem inv_zero (x : Valuation m) : Inv (k := k) φ x 0 ∅ false false (Fin.last k) := by
  simp [Inv]

theorem vI_zero (x : Valuation m) (i : Fin n) : VI φ x i 0 true := by
  simp [VI]

theorem vI_step (x : Valuation m) (i : Fin n) (j : Fin m) (v : Bool) (hv : VI φ x i j.val v) :
    VI φ x i (j.val + 1) (match φ i j with
      | some pol => v && litVal pol (x j)
      | none => v) := by
  unfold VI at *
  have key : ∀ P : Prop, (P ↔ ∀ j' : Fin m, j'.val < j.val + 1 → ∀ pol, φ i j' = some pol →
      x j' = pol) ↔ (P ↔ (∀ j' : Fin m, j'.val < j.val → ∀ pol, φ i j' = some pol →
      x j' = pol) ∧ ∀ pol, φ i j = some pol → x j = pol) := by
    intro P
    apply iff_congr Iff.rfl
    constructor
    · intro h
      exact ⟨fun j' hj' => h j' (by omega), h j (by omega)⟩
    · rintro ⟨h1, h2⟩ j' hj' pol hpol
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · exact h1 j' hlt pol hpol
      · exact Fin.ext heq ▸ h2 pol (Fin.ext heq ▸ hpol)
  rw [key]
  rcases hφ : φ i j with _ | pol0
  · simp only [reduceCtorEq, false_implies, implies_true, and_true]
    exact hv
  · simp only [Bool.and_eq_true, litVal, beq_iff_eq, Option.some.injEq, forall_eq', hv]

theorem vI_full (x : Valuation m) (i : Fin n) (v : Bool) (hv : VI φ x i m v) :
    (v = true ↔ TermSat φ x i) := by
  unfold VI at hv
  rw [hv]
  exact ⟨fun h j pol hp => h j j.isLt pol hp, fun h j _ pol hp => h j pol hp⟩

theorem inv_skip (x : Valuation m) (i : Fin n) (R : Finset (Fin n)) (V VS v : Bool)
    (b : Fin (k + 1)) (hI : Inv φ x i.val R V VS b) (hv : v = true ↔ TermSat φ x i) :
    Inv φ x (i.val + 1) R (V || v) VS b := by
  obtain ⟨hR, hb, hV, hVS⟩ := hI
  refine ⟨fun r hr => by have := hR r hr; omega, hb, ?_, hVS⟩
  rw [Bool.or_eq_true, hV, hv]
  constructor
  · rintro (⟨i', hi', ht⟩ | ht)
    · exact ⟨i', by omega, ht⟩
    · exact ⟨i, by omega, ht⟩
  · rintro ⟨i', hi', ht⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
    · exact Or.inl ⟨i', hlt, ht⟩
    · exact Or.inr (Fin.ext heq ▸ ht)

theorem inv_take (x : Valuation m) (i : Fin n) (R : Finset (Fin n)) (V VS v : Bool)
    (b : Fin (k + 1)) (hI : Inv φ x i.val R V VS b) (hv : v = true ↔ TermSat φ x i)
    (hb0 : b.val ≠ 0) :
    Inv φ x (i.val + 1) (insert i R) (V || v) (VS || v)
      (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin (k + 1)) := by
  have hiR : i ∉ R := fun h => by have := hI.1 i h; omega
  obtain ⟨hV', -, -, -⟩ := inv_skip φ x i R V VS v b hI hv
  obtain ⟨hR, hb, hV, hVS⟩ := hI
  refine ⟨?_, ?_, (inv_skip φ x i R V VS v b ⟨hR, hb, hV, hVS⟩ hv).2.2.1, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · omega
    · have := hR r hr; omega
  · rw [Finset.card_insert_of_notMem hiR]; simp only; omega
  · rw [Bool.or_eq_true, hVS, hv]
    constructor
    · rintro (⟨i', hi', ht⟩ | ht)
      · exact ⟨i', Finset.mem_insert_of_mem hi', ht⟩
      · exact ⟨i, Finset.mem_insert_self _ _, ht⟩
    · rintro ⟨i', hi', ht⟩
      rcases Finset.mem_insert.mp hi' with rfl | hi'
      · exact Or.inr ht
      · exact Or.inl ⟨i', hi', ht⟩

theorem inv_final (x : Valuation m) (R : Finset (Fin n)) (V VS : Bool) (b : Fin (k + 1))
    (hI : Inv φ x n R V VS b) :
    R.card ≤ k ∧ (V = true ↔ EvalOn φ Finset.univ x) ∧ (VS = true ↔ EvalOn φ R x) := by
  obtain ⟨-, hb, hV, hVS⟩ := hI
  refine ⟨by omega, ?_, ?_⟩
  · rw [hV]; simp [EvalOn]
  · rw [hVS]; rfl

end Invariants

/-! ## Positive instances: the witness strategy of Player 1 guarantees `p`

Player 1 (Lean player `0`) includes term `t_{i+1}` iff `i ∈ S`. Against an arbitrary
strategy of Player 2, the play is tracked simultaneously for all `m` values of `β`: Player 2
cannot distinguish them, so its histories coincide, and the plays agree until some `β` is
caught (then that `β` reaches `⊤`, which is worth `1 ≥ m·p`). If no `β` is ever caught, every
query for `X_j` was answered by its initial value (otherwise `β = j` would have been caught),
so `V = φ(x) = φ_S(x) = V_S` and all `m` plays reach `g`. -/

section Positive

variable [NeZero m] (φ : DNF n m) (S : Finset (Fin n))

/-- The selection rule of Player 1: include `t_{i+1}` iff `i ∈ S`. -/
def selAct (S : Finset (Fin n)) : IRSig n m → Bool
  | .term i => decide (i ∈ S)
  | _ => false

/-- The deterministic memoryless witness strategy of Player 1. -/
noncomputable def selStrat (S : Finset (Fin n)) : HistoryStrategy Bool (IRSig n m) :=
  HistoryStrategy.ofAction (selAct S)

omit [NeZero m] in
theorem gamma_update (x : Valuation m) (j β : Fin m) (y : Bool) :
    (if j = β then y else if β.val < j.val then x β else false) =
      if β.val < j.val + 1 then Function.update x j y β else false := by
  by_cases h : j = β
  · subst h; simp
  · have hne : β.val ≠ j.val := fun h' => h (Fin.ext h'.symm)
    simp only [h, ↓reduceIte, Function.update_of_ne (Ne.symm h)]
    split_ifs <;> first | rfl | omega

/-- The families of `m` coupled plays (one for each `β`) along consistent play. -/
inductive PosFam (φ : DNF n m) (S : Finset (Fin n)) : (Fin m → IRState n m k) → Prop
  | init (x : Valuation m) (j : Fin m) :
      PosFam φ S fun β => .initQ β (if β.val < j.val then x β else false) j
  | eval (x : Valuation m) (i : Fin n) (j : Fin m) (v V VS : Bool) (b : Fin (k + 1))
      (hI : Inv φ x i.val (S.filter fun r => r.val < i.val) V VS b) (hv : VI φ x i j.val v) :
      PosFam φ S fun β => .evalQ β (x β) i j v V VS b
  | select (x : Valuation m) (i : Fin n) (v V VS : Bool) (b : Fin (k + 1))
      (hI : Inv φ x i.val (S.filter fun r => r.val < i.val) V VS b)
      (hv : v = true ↔ TermSat φ x i) :
      PosFam φ S fun β => .select β (x β) i v V VS b
  | gg : PosFam φ S fun _ => .g

theorem filter_succ_of_mem (i : Fin n) (hi : i ∈ S) :
    S.filter (fun r => r.val < i.val + 1) = insert i (S.filter fun r => r.val < i.val) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hr, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr ⟨hr, h⟩
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | ⟨hr, h⟩)
    · exact ⟨hi, by omega⟩
    · exact ⟨hr, by omega⟩

theorem filter_succ_of_notMem (i : Fin n) (hi : i ∉ S) :
    S.filter (fun r => r.val < i.val + 1) = S.filter fun r => r.val < i.val := by
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact ⟨hr, h⟩
    · exact absurd (Fin.ext h ▸ hr) hi
  · rintro ⟨hr, h⟩; exact ⟨hr, by omega⟩

variable {φ S}

omit [NeZero m] in
theorem posFam_sig {fam : Fin m → IRState n m k} (hf : PosFam φ S fam) (β β' : Fin m) :
    (fam β).sig = (fam β').sig := by
  cases hf <;> rfl

variable [NeZero n]

theorem posFam_step (hS : S.card ≤ k)
    (hpos : ∀ ν, (EvalOn φ S ν ↔ EvalOn φ Finset.univ ν))
    {fam : Fin m → IRState n m k} (hf : PosFam φ S fam) (hg : fam ≠ fun _ => .g)
    (β₀ : Fin m) (y : Bool) :
    (∃ β, irStep φ (fam β) ![selAct S ((fam β₀).sig 0), y] = .top) ∨
      PosFam φ S (fun β => irStep φ (fam β) ![selAct S ((fam β₀).sig 0), y]) := by
  cases hf with
  | init x j =>
    right
    by_cases hj : j.val + 1 < m
    · convert PosFam.init (φ := φ) (S := S) (Function.update x j y) ⟨j.val + 1, hj⟩ using 1
      funext β
      simp only [irStep, hj, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        IRState.initQ.injEq, true_and, and_true]
      exact gamma_update x j β y
    · have h0 : 0 < n := NeZero.pos n
      convert PosFam.eval (φ := φ) (S := S) (Function.update x j y) ⟨0, h0⟩ 0 true false false
        (Fin.last k) (by simpa using inv_zero (k := k) φ (Function.update x j y))
        (vI_zero φ _ _) using 1
      funext β
      simp only [irStep, hj, h0, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        IRState.evalQ.injEq, true_and, and_true]
      rw [gamma_update]
      simp only [show β.val < j.val + 1 by omega, ↓reduceIte]
  | eval x i j v V VS b hI hv =>
    by_cases hy : y = x j
    · subst hy
      right
      have hno : ∀ β : Fin m, ¬ (j = β ∧ x j ≠ x β) := by
        rintro β ⟨rfl, h⟩; exact h rfl
      by_cases hj : j.val + 1 < m
      · convert PosFam.eval (φ := φ) (S := S) x i ⟨j.val + 1, hj⟩ _ V VS b hI
          (vI_step φ x i j v hv) using 1
        funext β
        simp only [irStep, hno, hj, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rfl
      · convert PosFam.select (φ := φ) (S := S) x i _ V VS b hI
          (vI_full φ x i _ (by have := vI_step φ x i j v hv; rwa [show j.val + 1 = m by omega]
            at this)) using 1
        funext β
        simp only [irStep, hno, hj, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rfl
    · left
      exact ⟨j, by simp [irStep, hy]⟩
  | select x i v V VS b hI hv =>
    right
    have hsel : selAct S ((IRState.select β₀ (x β₀) i v V VS b : IRState n m k).sig 0) =
        decide (i ∈ S) := rfl
    rw [hsel]
    by_cases hi : i ∈ S
    · have hb0 : b.val ≠ 0 := by
        have hlt : (S.filter fun r => r.val < i.val).card < S.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, hi, by simp⟩)
        have := hI.2.1
        omega
      have hI' := inv_take φ x i _ V VS v b hI hv hb0
      rw [← filter_succ_of_mem S i hi] at hI'
      by_cases hn : i.val + 1 < n
      · convert PosFam.eval (φ := φ) (S := S) x ⟨i.val + 1, hn⟩ 0 true _ _ _ hI'
          (vI_zero φ _ _) using 1
        funext β
        simp only [irStep, hi, hb0, decide_true, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero,
          afterTerm, hn]
      · have hn' : i.val + 1 = n := by omega
        rw [hn'] at hI'
        obtain ⟨-, hV, hVS⟩ := inv_final φ x _ _ _ _ hI'
        rw [Finset.filter_true_of_mem (fun r _ => r.isLt)] at hVS
        have heq : (V || v) = (VS || v) := by
          rw [Bool.eq_iff_iff, hV, hVS, hpos]
        convert PosFam.gg (φ := φ) (S := S) (k := k) using 1
        funext β
        simp only [irStep, hi, hb0, decide_true, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero,
          afterTerm, hn, heq]
    · have hI' := inv_skip φ x i _ V VS v b hI hv
      rw [← filter_succ_of_notMem S i hi] at hI'
      by_cases hn : i.val + 1 < n
      · convert PosFam.eval (φ := φ) (S := S) x ⟨i.val + 1, hn⟩ 0 true _ _ _ hI'
          (vI_zero φ _ _) using 1
        funext β
        simp only [irStep, hi, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          Matrix.cons_val_zero, afterTerm, hn]
      · have hn' : i.val + 1 = n := by omega
        rw [hn'] at hI'
        obtain ⟨-, hV, hVS⟩ := inv_final φ x _ _ _ _ hI'
        rw [Finset.filter_true_of_mem (fun r _ => r.isLt)] at hVS
        have heq : (V || v) = VS := by
          rw [Bool.eq_iff_iff, hV, hVS, hpos]
        convert PosFam.gg (φ := φ) (S := S) (k := k) using 1
        funext β
        simp only [irStep, hi, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          Matrix.cons_val_zero, afterTerm, hn, heq]
  | gg => exact absurd rfl hg

omit [NeZero n] in
theorem posFam_depth_pos {fam : Fin m → IRState n m k} (hf : PosFam φ S fam) :
    1 ≤ depth (fam 0) := by
  cases hf with
  | init x j => simp only [depth]; have := two_le_dSel (n := n) (m := m) 0; omega
  | eval x i j => simp only [depth]; have := two_le_dSel (n := n) (m := m) i.val; omega
  | select x i => simp only [depth]; have := two_le_dSel (n := n) (m := m) i.val; omega
  | gg => simp [depth]

omit [NeZero m] [NeZero n] in
theorem posFam_live {fam : Fin m → IRState n m k} (hf : PosFam φ S fam)
    (hg : fam ≠ fun _ => .g) (β : Fin m) :
    fam β ≠ .start ∧ fam β ≠ .g ∧ fam β ≠ .top ∧ ∀ r, fam β ≠ .bot r := by
  cases hf with
  | gg => exact absurd rfl hg
  | _ => simp

theorem le_sum_distr_mul {X : Type*} [Fintype X] (d : Distr X) (Z : X → ℝ) (c : ℝ)
    (h : ∀ x, c ≤ Z x) : c ≤ ∑ x, d x * Z x := by
  calc c = ∑ x, d x * c := by rw [← Finset.sum_mul, d.sum_eq_one, one_mul]
    _ ≤ ∑ x, d x * Z x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (d.nonneg x)

theorem sum_distr_mul_le {X : Type*} [Fintype X] (d : Distr X) (Z : X → ℝ) (c : ℝ)
    (h : ∀ x, Z x ≤ c) : ∑ x, d x * Z x ≤ c := by
  calc ∑ x, d x * Z x ≤ ∑ x, d x * c :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (d.nonneg x)
    _ = c := by rw [← Finset.sum_mul, d.sum_eq_one, one_mul]

theorem posFam_bound (hS : S.card ≤ k)
    (hpos : ∀ ν, (EvalOn φ S ν ↔ EvalOn φ Finset.univ ν))
    (π : HistoryStrategy Bool (IRSig n m)) (f : ℕ) :
    ∀ (fam : Fin m → IRState n m k) (h : Fin 2 → PersonalPast Bool (IRSig n m)),
      PosFam φ S fam → depth (fam 0) ≤ f →
        1 / 2 ≤ ∑ β, (irGame φ k).reachFrom (irTarget n m k) ![selStrat S, π] f (fam β) h
          (fam β).sig := by
  induction f with
  | zero =>
    intro fam h hf hd
    have := posFam_depth_pos hf
    omega
  | succ f ih =>
    intro fam h hf hd
    by_cases hgg : fam = fun _ => .g
    · subst hgg
      simp only [reachFrom_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
      field_simp
      rfl
    have hlive := posFam_live hf hgg
    have hsig := posFam_sig hf
    have expand : ∀ β, (irGame φ k).reachFrom (irTarget n m k) ![selStrat S, π] (f + 1) (fam β)
        h (fam β).sig = ∑ a, jointAction ![selStrat S, π] h (fam 0).sig a *
          (irGame φ k).reachFrom (irTarget n m k) ![selStrat S, π] f (irStep φ (fam β) a)
            (fun j => h j ++ [((fam 0).sig j, a j)]) (irStep φ (fam β) a).sig := by
      intro β
      rw [reachFrom_det φ _ f _ (hlive β).1 (hlive β).2.1 (hlive β).2.2.1, hsig β 0]
    simp_rw [expand]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [selStrat, sum_jointAction_ofAction_left]
    apply le_sum_distr_mul
    intro y
    rcases posFam_step hS hpos hf hgg 0 y with ⟨β₁, htop⟩ | hf'
    · calc (1 / 2 : ℝ) ≤ 1 := by norm_num
        _ = (irGame φ k).reachFrom (irTarget n m k) ![selStrat S, π] f
              (irStep φ (fam β₁) ![selAct S ((fam 0).sig 0), y])
              (fun j => h j ++ [((fam 0).sig j, ![selAct S ((fam 0).sig 0), y] j)])
              (irStep φ (fam β₁) ![selAct S ((fam 0).sig 0), y]).sig := by
            rw [htop, reachFrom_top]
        _ ≤ _ := Finset.single_le_sum (f := fun β => (irGame φ k).reachFrom (irTarget n m k)
              ![selStrat S, π] f (irStep φ (fam β) ![selAct S ((fam 0).sig 0), y])
              (fun j => h j ++ [((fam 0).sig j, ![selAct S ((fam 0).sig 0), y] j)])
              (irStep φ (fam β) ![selAct S ((fam 0).sig 0), y]).sig)
            (fun β _ => (reachFrom_mem_Icc _ _ _ _ _ _ _).1) (Finset.mem_univ β₁)
    · apply ih _ _ hf'
      have := depth_irStep φ (fam 0) (hlive 0).1 (hlive 0).2.1 (hlive 0).2.2.1 (hlive 0).2.2.2
        ![selAct S ((fam 0).sig 0), y]
      omega

theorem pos_reachProb (hS : S.card ≤ k)
    (hpos : ∀ ν, (EvalOn φ S ν ↔ EvalOn φ Finset.univ ν))
    (π : HistoryStrategy Bool (IRSig n m)) (N : ℕ) (hN : (irGame φ k).IsAbsorbedWithin N) :
    1 / (2 * m) ≤ (irGame φ k).reachProb (irTarget n m k) N ![selStrat S, π] := by
  rw [← reachProb_stable _ _ _ N (depth (IRState.start : IRState n m k)) hN]
  have hf : N + depth (IRState.start : IRState n m k) = (N + m + m + dSel n m 0) + 1 := by
    simp only [depth]; omega
  rw [reachProb, hf]
  change _ ≤ (irGame φ k).reachFrom (irTarget n m k) _ _ .start _ _
  rw [reachFrom_start, selStrat, sum_jointAction_ofAction_left]
  apply le_sum_distr_mul
  intro y
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hfam := posFam_bound hS hpos π (N + m + m + dSel n m 0)
    (fun β => .initQ β (if β.val < (0 : Fin m).val then (fun _ => false) β else false) 0)
    (fun j => [] ++ [((irGame φ k).sig₀ j, ![selAct S ((irGame φ k).sig₀ 0), y] j)])
    (PosFam.init _ _) (by simp only [depth]; omega)
  simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte] at hfam
  calc 1 / (2 * m : ℝ) = 1 / m * (1 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfam (by positivity)

end Positive

/-! ## Consistent assignments of Player 2 cap the payoff

Player 2 (Lean player `1`) answers every query for `X_j` by `ν j`. Then no mismatch is ever
detected, and the play reaches `⊤` only through `g`, which happens iff the selected set `R` is
legal and `φ_R(ν) = φ(ν)`. For a family of assignments `ν ι` and a fixed `β`, the plays of all
`ι` are tracked together (Player 1 sees the same signals in all of them), and the total
probability is at most `p · B`, where `B` bounds, for every legal `R`, the number of `ι` with
`φ_R(ν ι) = φ(ν ι)`. -/

section Upper

variable [NeZero m] (φ : DNF n m)

/-- Player 2's consistent strategy for the assignment `ν`. -/
def assignAct (ν : Valuation m) : IRSig n m → Bool
  | .var j => ν j
  | _ => false

/-- The deterministic memoryless strategy `π^ν` of Player 2. -/
noncomputable def assignStrat (ν : Valuation m) : HistoryStrategy Bool (IRSig n m) :=
  HistoryStrategy.ofAction (assignAct ν)

/-- Families of plays (one for each assignment `ν ι`, for a fixed `β`) under consistent play. -/
inductive UFam {ι : Type*} (φ : DNF n m) (β : Fin m) (ν : ι → Valuation m) :
    (ι → IRState n m k) → Prop
  | init (j : Fin m) :
      UFam φ β ν fun ι => .initQ β (if β.val < j.val then ν ι β else false) j
  | eval (i : Fin n) (j : Fin m) (v V VS : ι → Bool) (b : Fin (k + 1)) (R : Finset (Fin n))
      (hI : ∀ ι, Inv φ (ν ι) i.val R (V ι) (VS ι) b) (hv : ∀ ι, VI φ (ν ι) i j.val (v ι)) :
      UFam φ β ν fun ι => .evalQ β (ν ι β) i j (v ι) (V ι) (VS ι) b
  | select (i : Fin n) (v V VS : ι → Bool) (b : Fin (k + 1)) (R : Finset (Fin n))
      (hI : ∀ ι, Inv φ (ν ι) i.val R (V ι) (VS ι) b)
      (hv : ∀ ι, v ι = true ↔ TermSat φ (ν ι) i) :
      UFam φ β ν fun ι => .select β (ν ι β) i (v ι) (V ι) (VS ι) b
  | final (R : Finset (Fin n)) (hR : R.card ≤ k) (V VS : ι → Bool)
      (hV : ∀ ι, V ι = true ↔ EvalOn φ Finset.univ (ν ι))
      (hVS : ∀ ι, VS ι = true ↔ EvalOn φ R (ν ι)) :
      UFam φ β ν fun ι => if V ι = VS ι then .g else botOne
  | overflow : UFam φ β ν fun _ => botOne

variable {φ}

variable [NeZero n] {ι : Type*} [Fintype ι] {β : Fin m} {ν : ι → Valuation m}

omit [Fintype ι] in
theorem uFam_step_init (j : Fin m) (x : Bool) :
    UFam (k := k) φ β ν fun ι => irStep φ (.initQ β (if β.val < j.val then ν ι β else false) j)
      ![x, assignAct (ν ι) ((IRState.initQ β (if β.val < j.val then ν ι β else false) j :
        IRState n m k).sig 1)] := by
  by_cases hj : j.val + 1 < m
  · convert UFam.init (φ := φ) (β := β) (ν := ν) (k := k) ⟨j.val + 1, hj⟩ using 1
    funext ι
    simp only [irStep, hj, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      IRState.initQ.injEq, true_and, and_true]
    rw [show assignAct (ν ι) ((IRState.initQ β (if β.val < j.val then ν ι β else false) j :
      IRState n m k).sig 1) = ν ι j from rfl, gamma_update, Function.update_eq_self]
  · have h0 : 0 < n := NeZero.pos n
    convert UFam.eval (φ := φ) (β := β) (ν := ν) ⟨0, h0⟩ 0 (fun _ => true) (fun _ => false)
      (fun _ => false) (Fin.last k) ∅ (fun ι => inv_zero φ (ν ι)) (fun ι => vI_zero φ _ _)
      using 1
    funext ι
    simp only [irStep, hj, h0, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      IRState.evalQ.injEq, true_and, and_true]
    rw [show assignAct (ν ι) ((IRState.initQ β (if β.val < j.val then ν ι β else false) j :
      IRState n m k).sig 1) = ν ι j from rfl, gamma_update, Function.update_eq_self]
    simp only [show β.val < j.val + 1 by omega, ↓reduceIte]

omit [NeZero n] [Fintype ι] in
theorem uFam_step_eval (i : Fin n) (j : Fin m) (v V VS : ι → Bool) (b : Fin (k + 1))
    (R : Finset (Fin n)) (hI : ∀ ι, Inv φ (ν ι) i.val R (V ι) (VS ι) b)
    (hv : ∀ ι, VI φ (ν ι) i j.val (v ι)) (x : Bool) :
    UFam (k := k) φ β ν fun ι => irStep φ (.evalQ β (ν ι β) i j (v ι) (V ι) (VS ι) b)
      ![x, assignAct (ν ι) ((IRState.evalQ β (ν ι β) i j (v ι) (V ι) (VS ι) b :
        IRState n m k).sig 1)] := by
  have hno : ∀ ι, ¬ (j = β ∧ ν ι j ≠ ν ι β) := by
    rintro ι ⟨rfl, h⟩; exact h rfl
  by_cases hj : j.val + 1 < m
  · convert UFam.eval (φ := φ) (β := β) (ν := ν) i ⟨j.val + 1, hj⟩ _ V VS b R hI
      (fun ι => vI_step φ (ν ι) i j (v ι) (hv ι)) using 1
    funext ι
    simp only [irStep, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show assignAct (ν ι) ((IRState.evalQ β (ν ι β) i j (v ι) (V ι) (VS ι) b :
      IRState n m k).sig 1) = ν ι j from rfl]
    simp only [hno, hj, ↓reduceIte, ↓reduceDIte]
    rfl
  · convert UFam.select (φ := φ) (β := β) (ν := ν) i _ V VS b R hI
      (fun ι => vI_full φ (ν ι) i _ (by
        have := vI_step φ (ν ι) i j (v ι) (hv ι)
        rwa [show j.val + 1 = m by omega] at this)) using 1
    funext ι
    simp only [irStep, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show assignAct (ν ι) ((IRState.evalQ β (ν ι β) i j (v ι) (V ι) (VS ι) b :
      IRState n m k).sig 1) = ν ι j from rfl]
    simp only [hno, hj, ↓reduceIte, ↓reduceDIte]
    rfl

omit [NeZero n] [Fintype ι] in
theorem uFam_step_select (i : Fin n) (v V VS : ι → Bool) (b : Fin (k + 1))
    (R : Finset (Fin n)) (hI : ∀ ι, Inv φ (ν ι) i.val R (V ι) (VS ι) b)
    (hv : ∀ ι, v ι = true ↔ TermSat φ (ν ι) i) (x : Bool) (a1 : ι → Bool) :
    UFam (k := k) φ β ν fun ι => irStep φ (.select β (ν ι β) i (v ι) (V ι) (VS ι) b)
      ![x, a1 ι] := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨ι₀⟩⟩
  · convert UFam.overflow (φ := φ) (β := β) (ν := ν) (k := k) using 1
  cases x with
  | true =>
    by_cases hb0 : b.val = 0
    · convert UFam.overflow (φ := φ) (β := β) (ν := ν) (k := k) using 1
      funext ι
      simp [irStep, hb0]
    have hI' := fun ι => inv_take φ (ν ι) i R (V ι) (VS ι) (v ι) b (hI ι) (hv ι) hb0
    by_cases hn : i.val + 1 < n
    · convert UFam.eval (φ := φ) (β := β) (ν := ν) ⟨i.val + 1, hn⟩ 0 (fun _ => true) _ _ _ _
        hI' (fun ι => vI_zero φ _ _) using 1
      funext ι
      simp only [irStep, hb0, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero, afterTerm, hn]
    · have hn' : i.val + 1 = n := by omega
      rw [hn'] at hI'
      have hR := (inv_final φ _ _ _ _ _ (hI' ι₀)).1
      convert UFam.final (φ := φ) (β := β) (ν := ν) (k := k) _ hR (fun ι => V ι || v ι)
        (fun ι => VS ι || v ι) (fun ι => (inv_final φ _ _ _ _ _ (hI' ι)).2.1)
        (fun ι => (inv_final φ _ _ _ _ _ (hI' ι)).2.2) using 1
      funext ι
      simp only [irStep, hb0, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero, afterTerm, hn]
  | false =>
    have hI' := fun ι => inv_skip φ (ν ι) i R (V ι) (VS ι) (v ι) b (hI ι) (hv ι)
    by_cases hn : i.val + 1 < n
    · convert UFam.eval (φ := φ) (β := β) (ν := ν) ⟨i.val + 1, hn⟩ 0 (fun _ => true) _ _ _ _
        hI' (fun ι => vI_zero φ _ _) using 1
      funext ι
      simp only [irStep, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero,
        afterTerm, hn]
    · have hn' : i.val + 1 = n := by omega
      rw [hn'] at hI'
      have hR := (inv_final φ _ _ _ _ _ (hI' ι₀)).1
      convert UFam.final (φ := φ) (β := β) (ν := ν) (k := k) _ hR (fun ι => V ι || v ι)
        VS (fun ι => (inv_final φ _ _ _ _ _ (hI' ι)).2.1)
        (fun ι => (inv_final φ _ _ _ _ _ (hI' ι)).2.2) using 1
      funext ι
      simp only [irStep, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Matrix.cons_val_zero,
        afterTerm, hn]

variable (σ : HistoryStrategy Bool (IRSig n m))

omit [NeZero n] in
theorem upper_live (c : ℝ) (f : ℕ) (fam : ι → IRState n m k)
    (H : ι → Fin 2 → PersonalPast Bool (IRSig n m)) (h0 : PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) (hH : ∀ ι, H ι 0 = h0) (ht : ∀ ι, (fam ι).sig = t)
    (hlive : ∀ ι, fam ι ≠ .start ∧ fam ι ≠ .g ∧ fam ι ≠ .top)
    (hstep : ∀ x, ∑ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] f
      (irStep φ (fam ι) ![x, assignAct (ν ι) (t 1)])
      (fun j => H ι j ++ [(t j, ![x, assignAct (ν ι) (t 1)] j)])
      (irStep φ (fam ι) ![x, assignAct (ν ι) (t 1)]).sig ≤ c) :
    ∑ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] (f + 1) (fam ι) (H ι)
      (fam ι).sig ≤ c := by
  have expand : ∀ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] (f + 1)
      (fam ι) (H ι) (fam ι).sig = ∑ x, σ h0 (t 0) x *
        (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] f
          (irStep φ (fam ι) ![x, assignAct (ν ι) (t 1)])
          (fun j => H ι j ++ [(t j, ![x, assignAct (ν ι) (t 1)] j)])
          (irStep φ (fam ι) ![x, assignAct (ν ι) (t 1)]).sig := by
    intro ι
    rw [reachFrom_det φ _ f _ (hlive ι).1 (hlive ι).2.1 (hlive ι).2.2, ht ι, assignStrat,
      sum_jointAction_ofAction_right, hH ι]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact sum_distr_mul_le _ _ _ hstep

theorem uFam_bound (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ R : Finset (Fin n), R.card ≤ k → ∀ V VS : ι → Bool,
      (∀ ι, V ι = true ↔ EvalOn φ Finset.univ (ν ι)) → (∀ ι, VS ι = true ↔ EvalOn φ R (ν ι)) →
        ((Finset.univ.filter fun ι => V ι = VS ι).card : ℝ) ≤ B)
    (f : ℕ) : ∀ (fam : ι → IRState n m k) (h0 : PersonalPast Bool (IRSig n m))
      (H : ι → Fin 2 → PersonalPast Bool (IRSig n m)), UFam φ β ν fam → (∀ ι, H ι 0 = h0) →
        ∑ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] f (fam ι) (H ι)
          (fam ι).sig ≤ 1 / (2 * m) * B := by
  have hp : (0 : ℝ) ≤ 1 / (2 * m) := by positivity
  have hc : (0 : ℝ) ≤ 1 / (2 * m) * B := mul_nonneg hp hB0
  -- terminal families
  have hfinal : ∀ f (R : Finset (Fin n)) (hR : R.card ≤ k) (V VS : ι → Bool)
      (hV : ∀ ι, V ι = true ↔ EvalOn φ Finset.univ (ν ι))
      (hVS : ∀ ι, VS ι = true ↔ EvalOn φ R (ν ι)) (H : ι → Fin 2 → PersonalPast Bool (IRSig n m)),
      ∑ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] f
        (if V ι = VS ι then .g else botOne) (H ι)
        (if V ι = VS ι then (IRState.g : IRState n m k) else botOne).sig ≤ 1 / (2 * m) * B := by
    intro f R hR V VS hV hVS H
    calc _ ≤ ∑ ι, if V ι = VS ι then (1 / (2 * m) : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ι _ => ?_
          split_ifs
          · exact reachFrom_g_le φ _ _ _ _
          · rw [reachFrom_botOne]
      _ = ((Finset.univ.filter fun ι => V ι = VS ι).card : ℝ) * (1 / (2 * m)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * (1 / (2 * m)) := mul_le_mul_of_nonneg_right (hB R hR V VS hV hVS) hp
      _ = _ := mul_comm _ _
  have hover : ∀ f (H : ι → Fin 2 → PersonalPast Bool (IRSig n m)), ∑ ι, (irGame φ k).reachFrom (irTarget n m k) ![σ, assignStrat (ν ι)] f
      botOne (H ι) (botOne : IRState n m k).sig ≤ 1 / (2 * m) * B := by
    intro f H
    simp_rw [reachFrom_botOne]
    simpa using hc
  induction f with
  | zero =>
    intro fam h0 H hfam hH
    cases hfam with
    | final R hR V VS hV hVS => exact hfinal 0 R hR V VS hV hVS H
    | overflow => exact hover 0 H
    | _ =>
      refine le_trans (le_of_eq ?_) hc
      refine Finset.sum_eq_zero fun ι _ => ?_
      simp [reachFrom, irTarget]
  | succ f ih =>
    intro fam h0 H hfam hH
    cases hfam with
    | final R hR V VS hV hVS => exact hfinal _ R hR V VS hV hVS H
    | overflow => exact hover _ H
    | init j =>
      refine upper_live σ _ f _ H h0 (IRState.initQ β false j : IRState n m k).sig hH
        (fun _ => rfl) (fun _ => by simp) fun x => ?_
      exact ih _ (h0 ++ [((IRState.initQ β false j : IRState n m k).sig 0, x)]) _
        (uFam_step_init j x) (fun ι => by simp [hH ι])
    | eval i j v V VS b R hI hv =>
      refine upper_live σ _ f _ H h0
        (IRState.evalQ β false i j false false false b : IRState n m k).sig hH
        (fun _ => rfl) (fun _ => by simp) fun x => ?_
      exact ih _ (h0 ++ [((IRState.evalQ β false i j false false false b : IRState n m k).sig 0,
        x)]) _ (uFam_step_eval i j v V VS b R hI hv x) (fun ι => by simp [hH ι])
    | select i v V VS b R hI hv =>
      refine upper_live σ _ f _ H h0
        (IRState.select β false i false false false b : IRState n m k).sig hH
        (fun _ => rfl) (fun _ => by simp) fun x => ?_
      exact ih _ (h0 ++ [((IRState.select β false i false false false b : IRState n m k).sig 0,
        x)]) _ (uFam_step_select i v V VS b R hI hv x _) (fun ι => by simp [hH ι])

theorem sum_reachProb_le (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ R : Finset (Fin n), R.card ≤ k → ∀ V VS : ι → Bool,
      (∀ ι, V ι = true ↔ EvalOn φ Finset.univ (ν ι)) → (∀ ι, VS ι = true ↔ EvalOn φ R (ν ι)) →
        ((Finset.univ.filter fun ι => V ι = VS ι).card : ℝ) ≤ B) (N : ℕ) :
    ∑ ι, (irGame φ k).reachProb (irTarget n m k) N ![σ, assignStrat (ν ι)] ≤
      1 / (2 * m) * B := by
  have hc : (0 : ℝ) ≤ 1 / (2 * m) * B := by positivity
  cases N with
  | zero =>
    refine le_trans (le_of_eq ?_) hc
    refine Finset.sum_eq_zero fun ι _ => ?_
    simp [reachProb, reachFrom, irTarget, irGame]
  | succ f =>
    simp only [reachProb]
    change ∑ ι, (irGame φ k).reachFrom (irTarget n m k) _ _ .start _ _ ≤ _
    simp_rw [reachFrom_start, assignStrat, sum_jointAction_ofAction_right]
    have hact : ∀ ι, assignAct (ν ι) ((irGame φ k).sig₀ 1) = false := fun _ => rfl
    simp_rw [hact]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply sum_distr_mul_le
    intro x
    rw [Finset.sum_comm]
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    calc (1 / m : ℝ) * ∑ β : Fin m, ∑ ι, (irGame φ k).reachFrom (irTarget n m k)
          ![σ, assignStrat (ν ι)] f (.initQ β false 0)
          (fun j => [] ++ [((irGame φ k).sig₀ j, ![x, false] j)])
          (IRState.initQ β false 0 : IRState n m k).sig
        ≤ (1 / m : ℝ) * ∑ _β : Fin m, 1 / (2 * m) * B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => ?_) (by positivity)
          have := uFam_bound (k := k) (β := β) (ν := ν) σ B hB0 hB f
            (fun ι => .initQ β (if β.val < (0 : Fin m).val then ν ι β else false) 0)
            ([] ++ [((irGame φ k).sig₀ 0, x)])
            (fun _ => fun j => [] ++ [((irGame φ k).sig₀ j, ![x, false] j)])
            (UFam.init 0) (fun _ => rfl)
          simpa only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte] using this
      _ = 1 / (2 * m) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end Upper

/-! ## Lower values -/

section Values

variable {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]

theorem lowerValue_le_of (G : ReachabilityGame 2 S A Sig) (T : Finset S) (N : ℕ)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) (c : ℝ) (hC₁ : C₁.Nonempty)
    (h : ∀ σ ∈ C₁, ∃ π ∈ C₂, G.reachProb T N ![σ, π] ≤ c) : G.lowerValue T N C₁ C₂ ≤ c := by
  apply csSup_le (hC₁.image _)
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨π, hπ, hle⟩ := h σ hσ
  exact le_trans (csInf_le (G.reachProb_image_bddBelow T N (fun π => ![σ, π]) C₂) ⟨π, hπ, rfl⟩)
    hle

theorem le_lowerValue_of (G : ReachabilityGame 2 S A Sig) (T : Finset S) (N : ℕ)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) (c : ℝ) (hC₂ : C₂.Nonempty)
    (h : ∃ σ ∈ C₁, ∀ π ∈ C₂, c ≤ G.reachProb T N ![σ, π]) : c ≤ G.lowerValue T N C₁ C₂ := by
  obtain ⟨σ, hσ, hle⟩ := h
  obtain ⟨π₀, hπ₀⟩ := hC₂
  have hbdd : BddAbove ((fun σ => sInf ((fun π => G.reachProb T N ![σ, π]) '' C₂)) '' C₁) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨σ', _, rfl⟩
    exact le_trans (csInf_le (G.reachProb_image_bddBelow T N (fun π => ![σ', π]) C₂)
      ⟨π₀, hπ₀, rfl⟩) (G.reachProb_mem_Icc T _ N).2
  refine le_trans ?_ (le_csSup hbdd ⟨σ, hσ, rfl⟩)
  refine le_csInf (Set.Nonempty.image _ ⟨π₀, hπ₀⟩) ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact hle π hπ

theorem lowerValue_le_upperValue (G : ReachabilityGame 2 S A Sig) (T : Finset S) (N : ℕ)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    G.lowerValue T N C₁ C₂ ≤ G.upperValue T N C₁ C₂ := by
  apply csSup_le (hC₁.image _)
  rintro _ ⟨σ, hσ, rfl⟩
  apply le_csInf (hC₂.image _)
  rintro _ ⟨π, hπ, rfl⟩
  exact le_trans (csInf_le (G.reachProb_image_bddBelow T N (fun π => ![σ, π]) C₂) ⟨π, hπ, rfl⟩)
    (le_csSup (G.reachProb_image_bddAbove T N (fun σ => ![σ, π]) C₁) ⟨σ, hσ, rfl⟩)

theorem upperValue_le_of (G : ReachabilityGame 2 S A Sig) (T : Finset S) (N : ℕ)
    (C₁ C₂ : Set (HistoryStrategy A Sig)) (c : ℝ) (hC₁ : C₁.Nonempty)
    (h : ∃ π ∈ C₂, ∀ σ ∈ C₁, G.reachProb T N ![σ, π] ≤ c) : G.upperValue T N C₁ C₂ ≤ c := by
  obtain ⟨π, hπ, hle⟩ := h
  obtain ⟨σ₀, hσ₀⟩ := hC₁
  have hbdd : BddBelow ((fun π => sSup ((fun σ => G.reachProb T N ![σ, π]) '' C₁)) '' C₂) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π', _, rfl⟩
    exact le_trans (G.reachProb_mem_Icc T _ N).1
      (le_csSup (G.reachProb_image_bddAbove T N (fun σ => ![σ, π']) C₁) ⟨σ₀, hσ₀, rfl⟩)
  refine le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) ?_
  refine csSup_le (Set.Nonempty.image _ ⟨σ₀, hσ₀⟩) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact hle σ hσ

end Values

section Main

variable [NeZero m] [NeZero n] {φ : DNF n m}

omit [NeZero m] [NeZero n] in
theorem ofAction_mem_irClasses {C : Set (HistoryStrategy Bool (IRSig n m))}
    (hC : C ∈ irClasses n m) (g : IRSig n m → Bool) : HistoryStrategy.ofAction g ∈ C := by
  simp only [irClasses, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
  rcases hC with rfl | rfl
  · exact Set.mem_univ _
  · exact ⟨_, rfl⟩

omit [NeZero m] [NeZero n] in
theorem irClasses_nonempty {C : Set (HistoryStrategy Bool (IRSig n m))}
    (hC : C ∈ irClasses n m) : C.Nonempty :=
  ⟨_, ofAction_mem_irClasses hC (fun _ => false)⟩

/-- A consistent assignment caps the payoff of every strategy of Player 1 at `p`. -/
theorem assign_cap (σ : HistoryStrategy Bool (IRSig n m)) (ν : Valuation m) (N : ℕ) :
    (irGame φ k).reachProb (irTarget n m k) N ![σ, assignStrat ν] ≤ 1 / (2 * m) := by
  have := sum_reachProb_le (φ := φ) (k := k) (ι := Unit) (ν := fun _ => ν) σ 1 zero_le_one
    (fun R _ V VS _ _ => by
      have := Finset.card_le_univ (Finset.univ.filter fun ι : Unit => V ι = VS ι)
      simp only [Fintype.card_unit] at this
      exact_mod_cast this) N
  simpa using this

/-- On a negative instance, for every strategy of Player 1 some consistent assignment holds
the payoff to `p(1 - 2^{-m})`. -/
theorem exists_assign_neg (hneg : ¬ Positive φ k) (σ : HistoryStrategy Bool (IRSig n m))
    (N : ℕ) : ∃ ν : Valuation m, (irGame φ k).reachProb (irTarget n m k) N ![σ, assignStrat ν] ≤
      1 / (2 * m) * (1 - 1 / 2 ^ m) := by
  have hcard : Fintype.card (Valuation m) = 2 ^ m := by simp
  have hsum := sum_reachProb_le (φ := φ) (k := k) (ι := Valuation m) (ν := id) σ (2 ^ m - 1)
    (by have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); linarith)
    (fun R hR V VS hV hVS => by
      have : ∃ ν₀, ¬ (EvalOn φ R ν₀ ↔ EvalOn φ Finset.univ ν₀) := by
        by_contra h
        push Not at h
        exact hneg ⟨R, hR, h⟩
      obtain ⟨ν₀, hν₀⟩ := this
      have hlt : (Finset.univ.filter fun ν => V ν = VS ν).card < 2 ^ m := by
        rw [← hcard]
        apply Finset.card_lt_card
        refine Finset.filter_ssubset.mpr ⟨ν₀, Finset.mem_univ _, fun heq => hν₀ ?_⟩
        have hV' := hV ν₀
        have hVS' := hVS ν₀
        simp only [id] at hV' hVS'
        rw [← hVS', ← hV', heq]
      have : ((Finset.univ.filter fun ν => V ν = VS ν).card : ℝ) + 1 ≤ 2 ^ m := by
        exact_mod_cast hlt
      linarith) N
  simp only [id] at hsum
  by_contra h
  push Not at h
  have hlt : ∑ _ν : Valuation m, (1 / (2 * m) * (1 - 1 / 2 ^ m) : ℝ) <
      ∑ ν : Valuation m, (irGame φ k).reachProb (irTarget n m k) N ![σ, assignStrat ν] :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ν _ => h ν
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hlt
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have : ((2 ^ m : ℕ) : ℝ) * (1 / (2 * m) * (1 - 1 / 2 ^ m) : ℝ) =
      1 / (2 * m) * (2 ^ m - 1) := by
    push_cast; field_simp
  linarith

theorem lowerValue_pos (hk : Positive φ k) {C₁ C₂ : Set (HistoryStrategy Bool (IRSig n m))}
    (hC₁ : C₁ ∈ irClasses n m) (hC₂ : C₂ ∈ irClasses n m) (N : ℕ)
    (hN : (irGame φ k).IsAbsorbedWithin N) :
    (irGame φ k).lowerValue (irTarget n m k) N C₁ C₂ = 1 / (2 * m) := by
  obtain ⟨S, hS, hSeq⟩ := hk
  apply le_antisymm
  · exact lowerValue_le_of _ _ _ _ _ _ (irClasses_nonempty hC₁) fun σ _ =>
      ⟨_, ofAction_mem_irClasses hC₂ _, assign_cap σ (fun _ => false) N⟩
  · exact le_lowerValue_of _ _ _ _ _ _ (irClasses_nonempty hC₂)
      ⟨_, ofAction_mem_irClasses hC₁ _, fun π _ => pos_reachProb hS hSeq π N hN⟩

theorem lowerValue_neg (hk : ¬ Positive φ k) {C₁ C₂ : Set (HistoryStrategy Bool (IRSig n m))}
    (hC₁ : C₁ ∈ irClasses n m) (hC₂ : C₂ ∈ irClasses n m) (N : ℕ) :
    (irGame φ k).lowerValue (irTarget n m k) N C₁ C₂ ≤ 1 / (2 * m) * (1 - 1 / 2 ^ m) := by
  apply lowerValue_le_of _ _ _ _ _ _ (irClasses_nonempty hC₁)
  intro σ _
  obtain ⟨ν, hν⟩ := exists_assign_neg hk σ N
  exact ⟨_, ofAction_mem_irClasses hC₂ _, hν⟩

/-- On positive instances the unrestricted lower and upper values agree (both are `p`): the
consistent assignment `π^ν` caps every strategy of Player 1 at `p`. The negative case needs
the minimax theorem. -/
theorem minimax_of_positive (hk : Positive φ k) (N : ℕ) (hN : (irGame φ k).IsAbsorbedWithin N) :
    (irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ =
      (irGame φ k).upperValue (irTarget n m k) N Set.univ Set.univ := by
  have hU : (Set.univ : Set (HistoryStrategy Bool (IRSig n m))) ∈ irClasses n m := by
    simp [irClasses]
  apply le_antisymm
  · exact lowerValue_le_upperValue _ _ _ _ _ (irClasses_nonempty hU) (irClasses_nonempty hU)
  · rw [lowerValue_pos hk hU hU N hN]
    exact upperValue_le_of _ _ _ _ _ _ (irClasses_nonempty hU)
      ⟨_, Set.mem_univ _, fun σ _ => assign_cap σ (fun _ => false) N⟩

end Main

theorem lemma_4_2_pos : lemma_4_2_pos_stmt := by
  intro n m k _ _ φ _ C₁ hC₁ C₂ hC₂ N hN hk
  exact lowerValue_pos hk hC₁ hC₂ N hN

theorem lemma_4_2_neg : lemma_4_2_neg_stmt := by
  intro n m k _ _ φ _ C₁ hC₁ C₂ hC₂ N _ hk
  exact lowerValue_neg hk hC₁ hC₂ N

/-- `l = p − η = p(1 − 2^{−m})`. -/
theorem l_eq (m : ℕ) (hm : 1 ≤ m) :
    (1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) = 1 / (2 * m) * (1 - 1 / 2 ^ m) := by
  rw [eta_eq m hm]; ring

/-- Items 1 and 2 of Theorem 3.5 for a class `C ∈ irClasses` used by both players. -/
theorem promise_decision [NeZero n] [NeZero m] (φ : DNF n m) {C : Set (HistoryStrategy Bool (IRSig n m))}
    (hC : C ∈ irClasses n m) (N : ℕ) (hN : (irGame φ k).IsAbsorbedWithin N) :
    ¬ ((1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) <
          (irGame φ k).lowerValue (irTarget n m k) N C C ∧
        (irGame φ k).lowerValue (irTarget n m k) N C C < 1 / (2 * m)) ∧
      ((1 / (2 * m) : ℝ) ≤ (irGame φ k).lowerValue (irTarget n m k) N C C ↔ Positive φ k) := by
  have hm : 1 ≤ m := NeZero.one_le
  obtain ⟨-, hlt, -⟩ := theorem_3_5_thresholds m hm
  rw [l_eq m hm] at hlt ⊢
  by_cases hk : Positive φ k
  · rw [lowerValue_pos hk hC hC N hN]
    exact ⟨fun h => lt_irrefl _ h.2, iff_of_true le_rfl hk⟩
  · have := lowerValue_neg hk hC hC N
    exact ⟨fun h => by linarith [h.1], iff_of_false (by intro h; linarith) hk⟩

theorem theorem_3_5_1 : theorem_3_5_1_stmt := by
  intro n m k _ _ φ _ N hN
  exact promise_decision φ (by simp [irClasses]) N hN

theorem theorem_3_5_2 : theorem_3_5_2_stmt := by
  intro n m k _ _ φ _ N hN
  exact promise_decision φ (by simp [irClasses]) N hN

theorem theorem_3_5_approx : theorem_3_5_approx_stmt := by
  intro n m k _ _ φ _ C hC N hN x hx
  have hm : 1 ≤ m := NeZero.one_le
  have hη : (0 : ℝ) < 1 / (m * 2 ^ (m + 1)) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hl := l_eq m hm
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  by_cases hk : Positive φ k
  · rw [lowerValue_pos hk hC hC N hN] at hx1
    exact iff_of_true (by linarith) hk
  · have := lowerValue_neg hk hC hC N
    exact iff_of_false (by intro h; linarith) hk

/-- The unrestricted lower and upper values of `G_φ` coincide (Theorem 3.5, the minimax remark in Section 4), assuming the minimax theorem for finite
two-player reachability games with behavioural strategies (`FMS.Hypotheses.BehaviouralMinimax`). -/
theorem theorem_3_5_minimax (hM : FMS.Hypotheses.BehaviouralMinimax) :
    theorem_3_5_minimax_stmt := by
  intro n m k _ _ φ _ N _
  exact hM.lowerValue_eq_upperValue _ _ _ (irGame φ k) (irTarget n m k) N

end Sec4

end FMS

end
