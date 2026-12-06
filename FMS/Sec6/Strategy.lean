module

public import FMS.Statements.Sec6

/-!
# Strategy variables (Lemma 6.1)

* Correspondence: a valuation satisfies `Strat` iff it is `encodeStrategy act up` of some
  `b`-mode table (`b > 0`); decoding and re-encoding is the identity (`encode_decodeStrategy`).
* Padding: `toHistoryStrategy_eq_of_push` is a simulation lemma. If `f : τ.Mem → τ'.Mem` maps
  the initial mode to the initial mode, preserves action rows and pushes update rows forward,
  then the memory weights of `τ'` are the push-forward of those of `τ` (induction on the
  personal history), so the masses and action numerators agree and the behavioural
  representatives coincide (at zero-mass histories both use the initial mode's row). It is
  applied with `f = label.embed` to the decoding of `encodePadded τ label`.
* Size: `strat s b a` has size at most `105 X^5` with `X = stratWidth + s + b + a + 1`, hence
  at most `3360 (s + b + a + 1)^20`. The generic size lemmas here are also used for the input constants (`FMS/Sec6/Constants.lean`).
-/

@[expose] public section

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

/-! ### Simulation of an implementation along a map of modes -/

section Simulation

variable {A Sig : Type*} [Fintype A]

/-- Push weights forward along a map of modes. -/
noncomputable def pushWeights {M M' : Type} [Fintype M] [DecidableEq M'] (f : M → M')
    (w : M → ℝ) : M' → ℝ :=
  fun m' => ∑ m, if f m = m' then w m else 0

theorem sum_pushWeights {M M' : Type} [Fintype M] [Fintype M'] [DecidableEq M'] (f : M → M')
    (w : M → ℝ) (g : M' → ℝ) :
    ∑ m', pushWeights f w m' * g m' = ∑ m, w m * g (f m) := by
  simp only [pushWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (f m)]
  · simp
  · intro m' _ hm'; simp [Ne.symm hm']
  · simp

theorem memoryWeightsFrom_push (τ τ' : FMStrategy A Sig) (f : τ.Mem → τ'.Mem)
    (hact : ∀ m, τ'.act (f m) = τ.act m)
    (hup : ∀ m s a m', τ'.up (f m) s a m' = pushWeights f (τ.up m s a) m')
    (h : PersonalPast A Sig) (w : τ.Mem → ℝ) :
    τ'.memoryWeightsFrom h (pushWeights f w) = pushWeights f (τ.memoryWeightsFrom h w) := by
  induction h generalizing w with
  | nil => rfl
  | cons sa h ih =>
    simp only [FMStrategy.memoryWeightsFrom]
    rw [← ih]
    congr 1
    funext m''
    have lhs := sum_pushWeights f w (fun m' => τ'.act m' sa.1 sa.2 * τ'.up m' sa.1 sa.2 m'')
    simp only [← mul_assoc] at lhs
    rw [lhs]
    simp only [hact, hup, pushWeights, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

theorem toHistoryStrategy_eq_of_push (τ τ' : FMStrategy A Sig) (f : τ.Mem → τ'.Mem)
    (h0 : τ'.m₀ = f τ.m₀) (hact : ∀ m, τ'.act (f m) = τ.act m)
    (hup : ∀ m s a m', τ'.up (f m) s a m' = pushWeights f (τ.up m s a) m') :
    τ'.toHistoryStrategy = τ.toHistoryStrategy := by
  have hw : ∀ h, τ'.memoryWeights h = pushWeights f (τ.memoryWeights h) := by
    intro h
    unfold FMStrategy.memoryWeights
    rw [← memoryWeightsFrom_push τ τ' f hact hup]
    congr 1
    funext m'
    simp only [pushWeights, Distr.dirac, h0]
    rw [Finset.sum_eq_single τ.m₀ (fun m _ hm => by simp [hm]) (by simp)]
    simp [eq_comm]
  have hmass : ∀ h, ∑ m, τ'.memoryWeights h m = ∑ m, τ.memoryWeights h m := by
    intro h
    have := sum_pushWeights f (τ.memoryWeights h) (fun _ => 1)
    simpa [hw] using this
  have hnum : ∀ h s a, ∑ m, τ'.memoryWeights h m * τ'.act m s a =
      ∑ m, τ.memoryWeights h m * τ.act m s a := by
    intro h s a
    rw [hw, sum_pushWeights]
    simp [hact]
  funext h s
  apply Distr.ext
  intro x
  unfold FMStrategy.toHistoryStrategy
  dsimp only
  split_ifs with h1 h2 h2
  · rw [h0, hact]
  · exact absurd (hmass h ▸ h1) h2
  · exact absurd ((hmass h).trans h2) h1
  · change (∑ m, τ'.memoryWeights h m * τ'.act m s x) / (∑ m, τ'.memoryWeights h m) =
      (∑ m, τ.memoryWeights h m * τ.act m s x) / (∑ m, τ.memoryWeights h m)
    rw [hnum, hmass]

end Simulation

/-! ### One player -/

section OnePlayer

variable {s b a : ℕ}

theorem stochasticRow_of {n d : ℕ} (upper : Bool) (x : Fin d → Fin n) (v : Fin n → ℝ)
    (hnn : ∀ j, 0 ≤ v (x j)) (hs : ∑ j, v (x j) = 1) : (stochasticRow upper x).realize v := by
  have hle : ∀ j, v (x j) ≤ 1 := fun j => by
    rw [← hs]; exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
  simp only [stochasticRow, eq, QFMatrix.realize, Comparison.realize, realize_rowSum,
    realize_constant, Rat.cast_one, realize_allOf, List.mem_ofFn]
  refine ⟨hs, ?_⟩
  rintro _ ⟨j, rfl⟩
  cases upper <;>
    simp [QFMatrix.realize, le, Comparison.realize, realize_var, realize_constant, hnn j, hle j]

theorem strat_of_rows (hb : 0 < b) (x : Fin (stratWidth s b a) → ℝ)
    (h : ∀ signal mode, (stochasticRow true (actionIndex signal mode)).realize x ∧
      ∀ act, (stochasticRow false (updateIndex (a := a) signal mode act)).realize x) :
    (strat s b a).realize x := by
  simp only [strat, ite_eq_right hb.ne', realize_allOf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, QFMatrix.realize]
  exact h

@[simp] theorem encodeStrategy_actionIndex (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) (signal : Fin s) (mode : Fin b)
    (action : Fin a) :
    encodeStrategy act up (actionIndex signal mode action) = act mode signal action := by
  simp [encodeStrategy, actionIndex]

@[simp] theorem encodeStrategy_updateIndex (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) (signal : Fin s) (mode : Fin b)
    (action : Fin a) (next : Fin b) :
    encodeStrategy act up (updateIndex signal mode action next) =
      up mode signal action next := by
  simp [encodeStrategy, updateIndex]

theorem realize_encodeStrategy (hb : 0 < b) (act : Fin b → Fin s → Distr (Fin a))
    (up : Fin b → Fin s → Fin a → Distr (Fin b)) :
    (strat s b a).realize (encodeStrategy act up) :=
  strat_of_rows hb _ fun signal mode =>
    ⟨stochasticRow_of _ _ _ (fun j => by simp [(act mode signal).nonneg])
        (by simp [(act mode signal).sum_eq_one]),
      fun action => stochasticRow_of _ _ _ (fun j => by simp [(up mode signal action).nonneg])
        (by simp [(up mode signal action).sum_eq_one])⟩

theorem encode_decodeStrategy (x : Fin (stratWidth s b a) → ℝ) (h : (strat s b a).realize x) :
    encodeStrategy (b := b) (decodeStrategy x h).act (decodeStrategy x h).up = x := by
  funext j
  obtain ⟨⟨⟨⟨signal, mode⟩, action⟩, kind⟩, rfl⟩ := (stratIndex s b a).surjective j
  rcases kind with z | next
  · obtain rfl : z = 0 := Subsingleton.elim _ _
    exact encodeStrategy_actionIndex (s := s) _ _ signal mode action
  · exact encodeStrategy_updateIndex (s := s) _ _ signal mode action next

theorem padStrategy_act (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (m : τ.Mem) : (padStrategy τ label).act (label.embed m) = τ.act m := by
  have hex : ∃ u, label.embed u = label.embed m := ⟨m, rfl⟩
  have hc := label.embed.injective hex.choose_spec
  simp only [padStrategy, dite_eq_left hex, hc]

theorem padStrategy_up (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b)
    (m : τ.Mem) (signal : Fin s) (action : Fin a) (next : Fin b) :
    (padStrategy τ label).up (label.embed m) signal action next =
      pushWeights label.embed (τ.up m signal action) next := by
  have hex : ∃ u, label.embed u = label.embed m := ⟨m, rfl⟩
  have hc := label.embed.injective hex.choose_spec
  simp only [padStrategy, dite_eq_left hex, hc]
  rfl

theorem realize_encodePadded (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b) :
    (strat s b a).realize (encodePadded τ label) :=
  realize_encodeStrategy (Fin.pos (label.embed τ.m₀)) _ _

theorem decodeStrategy_toHistoryStrategy (τ : FMStrategy (Fin a) (Fin s))
    (label : InitialLabel τ b) (x : Fin (stratWidth s b a) → ℝ) (hx : x = encodePadded τ label)
    (h : (strat s b a).realize x) :
    (decodeStrategy x h).toHistoryStrategy = τ.toHistoryStrategy := by
  subst hx
  refine toHistoryStrategy_eq_of_push τ _ label.embed (Fin.ext label.initial.symm)
    (fun m => ?_) (fun m signal action next => ?_)
  · funext signal
    apply Distr.ext
    intro action
    change encodePadded τ label (actionIndex signal (label.embed m) action) = _
    exact (encodeStrategy_actionIndex (b := b) _ _ _ _ _).trans (by rw [padStrategy_act])
  · change encodePadded τ label (updateIndex signal (label.embed m) action next) = _
    exact (encodeStrategy_updateIndex (b := b) _ _ _ _ _ _).trans (padStrategy_up _ _ _ _ _ _)

end OnePlayer

/-! ### Size bookkeeping -/

theorem sum_map_le {α : Type*} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, g x ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    nlinarith

theorem size_le_self' (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_allOf_le {n : ℕ} (ps : List (QFMatrix n)) (B : ℕ) (h : ∀ p ∈ ps, p.size ≤ B) :
    (allOf ps).size ≤ 1 + ps.length * (B + 1) := by
  induction ps with
  | nil => simp [allOf, QFMatrix.size]
  | cons p ps ih =>
    simp only [allOf, List.foldr_cons, QFMatrix.size, List.length_cons] at ih ⊢
    have := ih fun q hq => h q (by simp [hq])
    have := h p (by simp)
    nlinarith

theorem size_allOf_ofFn_le {n d : ℕ} (f : Fin d → QFMatrix n) (B : ℕ) (h : ∀ i, (f i).size ≤ B) :
    (allOf (List.ofFn f)).size ≤ 1 + d * (B + 1) := by
  have := size_allOf_le (List.ofFn f) B (by
    simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact h i)
  simpa using this

theorem size_var {n : ℕ} (x : Fin n) : (var x).size = 7 + x.val.size := by
  simp [var, monomial, SparsePoly.size]
  omega

theorem size_constant_zero {n : ℕ} : (constant (n := n) 0).size = 5 := by
  simp [constant, monomial, SparsePoly.size]

theorem size_constant_one {n : ℕ} : (constant (n := n) 1).size = 6 := by
  simp [constant, monomial, SparsePoly.size]

theorem size_rowSum_le {n d : ℕ} (x : Fin d → Fin n) :
    (rowSum x).size ≤ 1 + d * (6 + n) := by
  simp only [rowSum, SparsePoly.size, List.map_ofFn]
  have := sum_map_le (List.ofFn x) (fun i => 6 + i.val.size) (6 + n) (fun i _ => by
    have := size_le_self' i.val; have := i.isLt; omega)
  simp only [List.length_ofFn, List.map_ofFn] at this
  convert Nat.add_le_add_left this 1 using 4
  funext j
  simp
  omega

theorem size_stochasticRow_le {n d : ℕ} (upper : Bool) (x : Fin d → Fin n) :
    (stochasticRow upper x).size ≤ 10 + d * (6 + n) + d * (2 * n + 30) := by
  unfold stochasticRow
  simp only [QFMatrix.size, eq]
  have h1 := size_rowSum_le x
  have h2 := size_allOf_ofFn_le (fun j => let nonneg := le (constant 0) (var (x j))
      if upper then QFMatrix.conj nonneg (le (var (x j)) (constant 1)) else nonneg) (2 * n + 29)
    (fun j => by
      have := size_le_self' (x j).val
      have := (x j).isLt
      cases upper <;> simp [QFMatrix.size, le, size_var, size_constant_zero, size_constant_one] <;>
        omega)
  rw [size_constant_one]
  nlinarith

theorem bound_step {B c j d X : ℕ} (hB : B ≤ c * X ^ j) (hd : d ≤ X) (hX : 1 ≤ X) :
    1 + d * (B + 1) ≤ (c + 2) * X ^ (j + 1) := by
  have h1 : 1 ≤ X ^ j := Nat.one_le_pow _ _ hX
  have h2 : 1 ≤ X ^ (j + 1) := Nat.one_le_pow _ _ hX
  have h3 : d * (B + 1) ≤ X * (c * X ^ j + X ^ j) :=
    Nat.mul_le_mul hd (by omega)
  have h4 : X * (c * X ^ j + X ^ j) = (c + 1) * X ^ (j + 1) := by ring
  nlinarith

theorem size_strat_le_aux (s b a : ℕ) :
    (strat s b a).size ≤ 105 * (stratWidth s b a + s + b + a + 1) ^ 5 := by
  set X := stratWidth s b a + s + b + a + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hrow : ∀ (upper : Bool) {d : ℕ} (x : Fin d → Fin (stratWidth s b a)), d ≤ X →
      (stochasticRow upper x).size ≤ 49 * X ^ 2 := by
    intro upper d x hd
    have := size_stochasticRow_le upper x
    have hW : stratWidth s b a ≤ X := by omega
    nlinarith
  unfold strat
  split_ifs with hb
  · simp [QFMatrix.size]
    have := Nat.one_le_pow 5 X hX1; omega
  · have hinner : ∀ (signal : Fin s) (mode : Fin b),
        (QFMatrix.conj (stochasticRow true (actionIndex signal mode))
          (allOf (List.ofFn fun act : Fin a =>
            stochasticRow false (updateIndex signal mode act)))).size ≤ 101 * X ^ 3 := by
      intro signal mode
      simp only [QFMatrix.size]
      have h1 := hrow true (actionIndex signal mode) (by omega)
      have h2 := size_allOf_ofFn_le _ _ fun act : Fin a =>
        hrow false (updateIndex signal mode act) (by omega)
      have h3 := bound_step (c := 49) (j := 2) (d := a) (le_refl _) (by omega) hX1
      have h4 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
      have h5 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX1
      nlinarith
    have hmode : ∀ signal : Fin s, (allOf (List.ofFn fun mode : Fin b =>
        QFMatrix.conj (stochasticRow true (actionIndex signal mode))
          (allOf (List.ofFn fun act : Fin a =>
            stochasticRow false (updateIndex signal mode act))))).size ≤ 103 * X ^ 4 :=
      fun signal => (size_allOf_ofFn_le _ _ (hinner signal)).trans
        (bound_step (le_refl _) (by omega) hX1)
    exact (size_allOf_ofFn_le _ _ hmode).trans (bound_step (le_refl _) (by omega) hX1)

theorem lemma_6_1 : Statements.lemma_6_1_stmt := by
  intro s b a
  refine ⟨rfl, fun x => ⟨fun h => ?_, ?_⟩, fun x h => ⟨?_, rfl, encode_decodeStrategy x h⟩,
    fun τ => ⟨fun h => ⟨initialLabelOfBound τ h⟩, fun ⟨l⟩ => ?_⟩,
    fun τ label => ⟨realize_encodePadded τ label, ?_⟩⟩
  · exact ⟨realize_strat_pos x h, _, _, (encode_decodeStrategy x h).symm⟩
  · rintro ⟨hb, act, up, rfl⟩
    exact realize_encodeStrategy hb act up
  · change Fintype.card (Fin b) ≤ b
    simp
  · change Fintype.card τ.Mem ≤ b
    simpa using Fintype.card_le_of_embedding l.embed
  · exact decodeStrategy_toHistoryStrategy τ label _ rfl _

theorem lemma_6_1_profile : Statements.lemma_6_1_profile_stmt := by
  intro k s a b
  have hreal : ∀ x : Fin (profileWidth s a b) → ℝ, (stratProfile s a b).realize x ↔
      ∀ i, (strat s (b i) a).realize (fun j => x (profileIndex b ⟨i, j⟩)) := by
    intro x
    simp only [stratProfile, realize_allOf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, QFMatrix.realize_relabel, Function.comp_def]
  refine ⟨hreal, fun x hx i => ?_, fun σ hσ => ?_⟩
  · change Fintype.card (Fin (b i)) ≤ b i
    simp
  · have hblock : ∀ i, (fun j => encodeBoundedProfile σ hσ (profileIndex b ⟨i, j⟩)) =
        encodePadded (σ i) (initialLabelOfBound (σ i) (hσ i)) := by
      intro i
      funext j
      simp only [encodeBoundedProfile, encodeProfile]
      rw [Equiv.symm_apply_apply]
    have h : (stratProfile s a b).realize (encodeBoundedProfile σ hσ) :=
      (hreal _).mpr fun i => (hblock i) ▸ realize_encodePadded _ _
    exact ⟨h, fun i => decodeStrategy_toHistoryStrategy (σ i) _ _ (hblock i) ((hreal _).mp h i)⟩

theorem lemma_6_1_size : Statements.lemma_6_1_size_stmt := by
  refine ⟨3360, 20, fun s b a => (size_strat_le_aux s b a).trans ?_⟩
  set N := s + b + a + 1
  have hN : 1 ≤ N := by omega
  have hW : stratWidth s b a ≤ N ^ 4 := by
    unfold stratWidth
    have : s * b * a * (1 + b) ≤ N * N * N * N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    simpa [pow_succ] using this
  have hN4 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have hX : stratWidth s b a + s + b + a + 1 ≤ 2 * N ^ 4 := by omega
  calc 105 * (stratWidth s b a + s + b + a + 1) ^ 5 ≤ 105 * (2 * N ^ 4) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 5)
    _ = 3360 * N ^ 20 := by rw [mul_pow, ← pow_mul, ← mul_assoc]; norm_num

end FMS.Sec6

end
