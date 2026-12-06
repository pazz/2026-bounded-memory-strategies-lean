module

public import FMS.Sec8.MemorylessShapley
public import FMS.Sec6.ThresholdSentence
public import FMS.Statements.Sec8.ZeroSumComplexity

/-!
# Corollary 8.7(1): semantics of the memoryless-optimality sentence

`GameInput.memorylessOptimalSentence` has five quantifier blocks
`∃ (𝒞, x₀, x₁, v) ∀ (η, test slots) ∃ λ₀ ∀ λ ∃ (v_λ, p, q)`. Over the layout `MLayout`:

* the constants are those of the input (`exFO_constants`), `x₀`, `x₁` decode to memoryless
  strategies `σ`, `π`;
* the two test conjuncts say, through the payoff relation of Lemma 6.3 (as in the threshold
  sentence, `FMS/Sec6/ThresholdSentence.lean`), that `σ` guarantees `v - ε` and `π` guarantees
  `v + ε` against every memory-one opponent; by `guarantee_min_iff`, `guarantee_max_iff`
  (Puterman) this is the guarantee against every behavioural opponent;
* the value conjunct says `v_λ(s₀) → v` as `λ → 0⁺`, where `v_λ` solves Shapley's equations at
  weight `λ`; by `FMS/Sec8/MemorylessShapley.lean` `v_λ(s₀)` is the discounted value, so
  `v = val(G)` (Mertens–Neyman, `eq_value_of_limit`). Conversely a fixed point exists for every
  `λ ∈ (0,1)` and the discounted values converge to `val(G)` (`limit_of_value`).

`exact_sound` and `exact_complete` are the two directions of the correctness claim.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.MemorylessExact
open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec8.ZeroSum

namespace MLayout

variable {states actions signals rewards entries : ℕ}
  (G : GameInput 2 states actions signals rewards entries) (ε : InputNumber)

abbrev Sw := oneStratWidth actions signals
abbrev Ww := oneWitnessWidth states signals
abbrev E₁ := G.valueExWidth ε
abbrev U₁ := valueUnivWidth states actions signals
abbrev E₅ := shapleyWidth states actions
abbrev Nw := E₁ G ε + (U₁ (states := states) (actions := actions) (signals := signals) +
  (1 + (1 + E₅ (states := states) (actions := actions))))

def e₁ (j : Fin (E₁ G ε)) : Fin (Nw G ε) := Fin.castAdd _ j
def u₁ (j : Fin (U₁ (states := states) (actions := actions) (signals := signals))) : Fin (Nw G ε) :=
  Fin.natAdd _ (Fin.castAdd _ j)
def lam₀ : Fin (Nw G ε) := Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def lam : Fin (Nw G ε) := Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 (Fin.castAdd _ (0 : Fin 1))))
def e₅ (j : Fin (E₅ (states := states) (actions := actions))) : Fin (Nw G ε) :=
  Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 (Fin.natAdd 1 j)))
def cI (j : Fin (G.constantWidth (valueNumbers ε))) : Fin (Nw G ε) := e₁ G ε (Fin.castAdd _ j)
def x₀ (j : Fin (Sw (actions := actions) (signals := signals))) : Fin (Nw G ε) :=
  e₁ G ε (G.valueStrat₀Coord ε j)
def x₁ (j : Fin (Sw (actions := actions) (signals := signals))) : Fin (Nw G ε) :=
  e₁ G ε (G.valueStrat₁Coord ε j)
def vI : Fin (Nw G ε) := e₁ G ε (G.valueCoord ε)
def ηI : Fin (Nw G ε) := u₁ G ε (Fin.castAdd _ (0 : Fin 1))
def slot₁ (j : Fin (Sw (actions := actions) (signals := signals) + (1 + Ww (states := states) (signals := signals)))) :
    Fin (Nw G ε) := u₁ G ε (Fin.natAdd 1 (Fin.castAdd _ j))
def slot₀ (j : Fin (Sw (actions := actions) (signals := signals) + (1 + Ww (states := states) (signals := signals)))) :
    Fin (Nw G ε) := u₁ G ε (Fin.natAdd 1 (Fin.natAdd _ j))
def x₁' (j : Fin (Sw (actions := actions) (signals := signals))) : Fin (Nw G ε) :=
  slot₁ G ε (Fin.castAdd _ j)
def yI : Fin (Nw G ε) := slot₁ G ε (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def wI (j : Fin (Ww (states := states) (signals := signals))) : Fin (Nw G ε) :=
  slot₁ G ε (Fin.natAdd _ (Fin.natAdd 1 j))
def x₀' (j : Fin (Sw (actions := actions) (signals := signals))) : Fin (Nw G ε) :=
  slot₀ G ε (Fin.castAdd _ j)
def yI' : Fin (Nw G ε) := slot₀ G ε (Fin.natAdd _ (Fin.castAdd _ (0 : Fin 1)))
def wI' (j : Fin (Ww (states := states) (signals := signals))) : Fin (Nw G ε) :=
  slot₀ G ε (Fin.natAdd _ (Fin.natAdd 1 j))
def vlam (x : Fin states) : Fin (Nw G ε) := e₅ G ε (Fin.castAdd _ x)
def pI (x : Fin states) (a : Fin actions) : Fin (Nw G ε) :=
  e₅ G ε (Fin.natAdd states (Fin.castAdd _ (finProdFinEquiv (x, a))))
def qI (x : Fin states) (a : Fin actions) : Fin (Nw G ε) :=
  e₅ G ε (Fin.natAdd states (Fin.natAdd _ (finProdFinEquiv (x, a))))
def epsI : Fin (Nw G ε) := cI G ε (G.extraIndex (valueNumbers ε) 0)
def profile (s₀ s₁ : Fin (Sw (actions := actions) (signals := signals)) → Fin (Nw G ε)) :
    (i : Fin 2) → Fin (stratWidth signals ((fun _ : Fin 2 => 1) i) actions) → Fin (Nw G ε) :=
  Fin.cases s₀ (fun i => Fin.cases s₁ (fun j => Fin.elim0 j) i)

def mat : QFMatrix (Nw G ε) :=
  allOf [
    (G.constantMatrix (valueNumbers ε)).relabel (cI G ε),
    (strat signals 1 actions).relabel (x₀ G ε),
    (strat signals 1 actions).relabel (x₁ G ε),
    .imp (.conj ((strat signals 1 actions).relabel (x₁' G ε))
        (G.payoffConstraints (valueNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos) 0
          (profile G ε (x₀ G ε) (x₁' G ε)) (yI G ε) (wI G ε) (cI G ε)))
      (le (sum [var (vI G ε), monomial (-1) [epsI G ε]]) (var (yI G ε))),
    .imp (.conj ((strat signals 1 actions).relabel (x₀' G ε))
        (G.payoffConstraints (valueNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos) 0
          (profile G ε (x₀' G ε) (x₁ G ε)) (yI' G ε) (wI' G ε) (cI G ε)))
      (le (var (yI' G ε)) (sum [var (vI G ε), var (epsI G ε)])),
    .imp (lt (constant 0) (var (ηI G ε)))
      (.conj (lt (constant 0) (var (lam₀ G ε)))
        (.imp (allOf [lt (constant 0) (var (lam G ε)), lt (var (lam G ε)) (var (lam₀ G ε)),
            lt (var (lam G ε)) (constant 1)])
          (allOf [
            G.shapleyConstraints (valueNumbers ε) (cI G ε) (lam G ε) (vlam G ε) (pI G ε) (qI G ε),
            lt (sum [var (vlam G ε G.initial), monomial (-1) [vI G ε]]) (var (ηI G ε)),
            lt (sum [var (vI G ε), monomial (-1) [vlam G ε G.initial]]) (var (ηI G ε))])))]

theorem mat_eq : G.memorylessOptimalMatrix ε = mat G ε := rfl

open FMS.Sec6 (realize_conj realize_eq realize_constant' realize_allOf' realize_le realize_var'
  realize_lt realize_imp elim_realize_sum elim_realize_monomial)

theorem realize_mat (V : Fin (Nw G ε) → ℝ) :
    (mat G ε).realize V ↔
      (G.constantMatrix (valueNumbers ε)).realize (V ∘ cI G ε) ∧
      (strat signals 1 actions).realize (V ∘ x₀ G ε) ∧
      (strat signals 1 actions).realize (V ∘ x₁ G ε) ∧
      ((strat signals 1 actions).realize (V ∘ x₁' G ε) ∧
          (G.payoffConstraints (valueNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos) 0
            (profile G ε (x₀ G ε) (x₁' G ε)) (yI G ε) (wI G ε) (cI G ε)).realize V →
        V (vI G ε) - V (epsI G ε) ≤ V (yI G ε)) ∧
      ((strat signals 1 actions).realize (V ∘ x₀' G ε) ∧
          (G.payoffConstraints (valueNumbers ε) (fun _ => 1) (fun _ => Nat.one_pos) 0
            (profile G ε (x₀' G ε) (x₁ G ε)) (yI' G ε) (wI' G ε) (cI G ε)).realize V →
        V (yI' G ε) ≤ V (vI G ε) + V (epsI G ε)) ∧
      (0 < V (ηI G ε) → 0 < V (lam₀ G ε) ∧
        (0 < V (lam G ε) ∧ V (lam G ε) < V (lam₀ G ε) ∧ V (lam G ε) < 1 →
          (G.shapleyConstraints (valueNumbers ε) (cI G ε) (lam G ε) (vlam G ε) (pI G ε)
            (qI G ε)).realize V ∧ |V (vlam G ε G.initial) - V (vI G ε)| < V (ηI G ε))) := by
  simp only [mat, realize_allOf', QFMatrix.realize_relabel, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_imp, realize_conj, realize_le, realize_lt,
    realize_var', realize_constant', elim_realize_sum, elim_realize_monomial, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one,
    abs_lt]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := h4 h; linarith
    · have := h5 h; linarith
    · obtain ⟨h6a, h6b⟩ := h6 h
      refine ⟨h6a, fun h' => ?_⟩
      obtain ⟨h7, h8, h9⟩ := h6b h'
      exact ⟨h7, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := h4 h; linarith
    · have := h5 h; linarith
    · obtain ⟨h6a, h6b⟩ := h6 h
      refine ⟨h6a, fun h' => ?_⟩
      obtain ⟨h7, h8, h9⟩ := h6b h'
      exact ⟨h7, by linarith, by linarith⟩

section Eval

variable {G ε}
variable (a₁ : Fin (E₁ G ε) → ℝ)
  (u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ)
  (l₀ l : Fin 1 → ℝ) (a₅ : Fin (E₅ (states := states) (actions := actions)) → ℝ)

/-- The valuation of the five blocks. -/
def W : Fin (Nw G ε) → ℝ := Fin.append a₁ (Fin.append u (Fin.append l₀ (Fin.append l a₅)))

@[simp] theorem W_cI (j) : W a₁ u l₀ l a₅ (cI G ε j) = a₁ (Fin.castAdd _ j) := by
  unfold W; exact Fin.append_left a₁ _ _
@[simp] theorem W_x₀ (j) : W a₁ u l₀ l a₅ (x₀ G ε j) = a₁ (G.valueStrat₀Coord ε j) := by
  simp [W, x₀, e₁]
@[simp] theorem W_x₁ (j) : W a₁ u l₀ l a₅ (x₁ G ε j) = a₁ (G.valueStrat₁Coord ε j) := by
  simp [W, x₁, e₁]
@[simp] theorem W_vI : W a₁ u l₀ l a₅ (vI G ε) = a₁ (G.valueCoord ε) := by
  simp [W, vI, e₁]
@[simp] theorem W_ηI : W a₁ u l₀ l a₅ (ηI G ε) = u (Fin.castAdd _ (0 : Fin 1)) := by
  simp [W, ηI, u₁]
@[simp] theorem W_slot₁ (j) : W a₁ u l₀ l a₅ (slot₁ G ε j) = u (Fin.natAdd 1 (Fin.castAdd _ j)) := by
  simp [W, slot₁, u₁]
@[simp] theorem W_slot₀ (j) : W a₁ u l₀ l a₅ (slot₀ G ε j) = u (Fin.natAdd 1 (Fin.natAdd _ j)) := by
  simp [W, slot₀, u₁]
@[simp] theorem W_lam₀ : W a₁ u l₀ l a₅ (lam₀ G ε) = l₀ 0 := by
  simp [W, lam₀]
@[simp] theorem W_lam : W a₁ u l₀ l a₅ (lam G ε) = l 0 := by
  simp [W, lam]
@[simp] theorem W_e₅ (j) : W a₁ u l₀ l a₅ (e₅ G ε j) = a₅ j := by
  simp [W, e₅]

end Eval

/-- Profile coordinates as the blocks of a profile vector. -/
theorem V_profile (V : Fin (Nw G ε) → ℝ) (s₀ s₁ : Fin (Sw (actions := actions) (signals := signals)) → Fin (Nw G ε))
    (i : Fin 2) (j) :
    V (profile G ε s₀ s₁ i j) = Sec6.ofBlocks (Sec6.ThrLayout.blocks2 (b := fun _ : Fin 2 => 1)
      (V ∘ s₀) (V ∘ s₁)) (profileIndex (fun _ : Fin 2 => 1) ⟨i, j⟩) := by
  rw [Sec6.ofBlocks_apply]
  revert j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => Fin.elim0 l) i) i <;> intro j <;> rfl

end MLayout

theorem append_cast5 {a b c d e : ℕ} (h : a + (b + (c + (d + e))) = 0 + a + b + c + d + e)
    (x₁ : Fin a → ℝ) (x₂ : Fin b → ℝ) (x₃ : Fin c → ℝ) (x₄ : Fin d → ℝ) (x₅ : Fin e → ℝ) :
    Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.elim0 : Fin 0 → ℝ) x₁) x₂)
      x₃) x₄) x₅ ∘ Fin.cast h = Fin.append x₁ (Fin.append x₂ (Fin.append x₃ (Fin.append x₄ x₅))) := by
  funext i
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.castAdd _ j) = Fin.castAdd e (Fin.castAdd d (Fin.castAdd c
      (Fin.castAdd b (Fin.natAdd 0 j)))) from Fin.ext (by simp)]
    simp only [Fin.append_left, Fin.append_right]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.castAdd _ j)) = Fin.castAdd e (Fin.castAdd d
      (Fin.castAdd c (Fin.natAdd _ j))) from Fin.ext (by simp)]
    simp only [Fin.append_left, Fin.append_right]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j))) = Fin.castAdd e
      (Fin.castAdd d (Fin.natAdd _ j)) from Fin.ext (by simp; omega)]
    simp only [Fin.append_left, Fin.append_right]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j)))) =
      Fin.castAdd e (Fin.natAdd _ j) from Fin.ext (by simp; omega)]
    simp only [Fin.append_left, Fin.append_right]
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ j)))) =
      Fin.natAdd _ j from Fin.ext (by simp; omega)]
    simp only [Fin.append_right]

variable {states actions signals rewards entries : ℕ}

/-- The five quantifier blocks of the sentence over the layout `MLayout`. -/
theorem realize_sentence (G : GameInput 2 states actions signals rewards entries)
    (ε : InputNumber) :
    Sentence.realize (G.memorylessOptimalSentence ε) ↔
      ∃ e₁ : Fin (G.valueExWidth ε) → ℝ, ∀ u : Fin (valueUnivWidth states actions signals) → ℝ,
        ∃ l₀ : Fin 1 → ℝ, ∀ l : Fin 1 → ℝ, ∃ e₅ : Fin (shapleyWidth states actions) → ℝ,
          (MLayout.mat G ε).realize (MLayout.W e₁ u l₀ l e₅) := by
  simp only [Sentence.realize, memorylessOptimalSentence, memorylessOptimalCompanion,
    Formula.realize, QFMatrix.realize_relabel, append_cast5, MLayout.mat_eq]
  rfl

theorem pos_of_distr {a : ℕ} (d : Distr (Fin a)) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · have := d.sum_eq_one; simp at this
  · exact h

theorem decode_memoryless {s a : ℕ} (x : Fin (stratWidth s 1 a) → ℝ) (h : (strat s 1 a).realize x) :
    (decodeStrategy x h).IsMemoryless := by
  change Fintype.card (Fin 1) = 1; rfl

theorem decode_bounded {s a : ℕ} (x : Fin (stratWidth s 1 a) → ℝ) (h : (strat s 1 a).realize x) :
    decodeStrategy x h ∈ boundedStrategies 1 := by
  change Fintype.card (Fin 1) ≤ 1; simp

section Main

open MLayout

variable {G : GameInput 2 states actions signals rewards entries}
  {game : Game 2 (Fin states) (Fin actions) (Fin signals)}

/-- Facts about the constants block. -/
theorem constants_facts (hv : G.Valid) (ε : ℚ) (cc : Fin (G.constantWidth
    (valueNumbers (InputNumber.binary ε))) → ℝ)
    (h : (G.constantMatrix (valueNumbers (InputNumber.binary ε))).realize cc) :
    (∀ t, cc (G.probIndex (valueNumbers (InputNumber.binary ε)) t) = G.probability t) ∧
    (∀ r, cc (G.rewardIndex (valueNumbers (InputNumber.binary ε)) r) = (G.reward r).value) ∧
    cc (G.extraIndex (valueNumbers (InputNumber.binary ε)) 0) = ε := by
  obtain ⟨hp, -, hr, hext⟩ := (Sec6.exFO_constants 2 states actions signals rewards entries 1 G
    (valueNumbers (InputNumber.binary ε)) hv).2.1 cc h
  exact ⟨hp, hr, by rw [hext 0]; rfl⟩

/-- A solution of the Shapley block at `λ ∈ (0,1)` takes the discounted value at `s₀`. -/
theorem shapley_value (hSh : Hypotheses.ShapleyDiscounted) (hRep : G.Represents game)
    (hact : 0 < actions) {n extra : ℕ} (numbers : Fin extra → InputNumber)
    (c : Fin (G.constantWidth numbers) → Fin n) (lam : Fin n) (vlam : Fin states → Fin n)
    (p q : Fin states → Fin actions → Fin n) (V : Fin n → ℝ)
    (hcV : ∀ t, V (c (G.probIndex numbers t)) = G.probability t)
    (hrV : ∀ r, V (c (G.rewardIndex numbers r)) = (G.reward r).value)
    (h0 : 0 < V lam) (h1 : V lam < 1)
    (h : (G.shapleyConstraints numbers c lam vlam p q).realize V) :
    V (vlam G.initial) = valD game (V lam) := by
  have hS := (realize_shapleyConstraints (game := game) hRep numbers c lam vlam p q V hcV hrV).1 h
  have hF := (exists_shapleyAt_iff game (V lam) _).1 ⟨_, _, hS⟩
  have := fixedPoint_value game hSh hact h0 h1 hF
  rw [hRep.1] at this
  exact this

/-- **Decoding**: the first block of a true sentence decodes to memoryless `ε`-optimal
strategies, and its value coordinate is `val(G)`. -/
theorem decode_sound (hSh : Hypotheses.ShapleyDiscounted) (hML : Hypotheses.MeanDiscountLimit)
    (hP : Hypotheses.FiniteAverageMDP) (hv : G.Valid) (hRep : G.Represents game)
    (hPI : game.IsPerfectInformation) (hSR : game.SignalRevealsPublicObservation) (ε : ℚ)
    (a₁ : Fin (G.valueExWidth (InputNumber.binary ε)) → ℝ)
    (H : ∀ u : Fin (valueUnivWidth states actions signals) → ℝ, ∃ l₀ : Fin 1 → ℝ,
      ∀ l : Fin 1 → ℝ, ∃ a₅ : Fin (shapleyWidth states actions) → ℝ,
        (mat G (InputNumber.binary ε)).realize (W a₁ u l₀ l a₅)) :
    ∃ σ π : FMStrategy (Fin actions) (Fin signals),
      σ ∈ boundedStrategies 1 ∧ π ∈ boundedStrategies 1 ∧
      σ.IsMemoryless ∧ π.IsMemoryless ∧
      (∀ x a, σ.act σ.m₀ x a =
        a₁ (G.valueStrat₀Coord (InputNumber.binary ε) (actionIndex x 0 a))) ∧
      (∀ x a, π.act π.m₀ x a =
        a₁ (G.valueStrat₁Coord (InputNumber.binary ε) (actionIndex x 0 a))) ∧
      a₁ (G.valueCoord (InputNumber.binary ε)) = value game ∧
      (∀ η : HistoryStrategy (Fin actions) (Fin signals),
        value game - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) ∧
      (∀ τ : HistoryStrategy (Fin actions) (Fin signals),
        game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value game + ε) := by
  classical
  -- the first block
  obtain ⟨l₀', Hl'⟩ := H 0
  obtain ⟨a₅', H0⟩ := Hl' 0
  obtain ⟨hconst, hs0, hs1, -, -, -⟩ := (realize_mat G (InputNumber.binary ε) _).1 H0
  let cc : Fin (G.constantWidth (valueNumbers (InputNumber.binary ε))) → ℝ := fun j => a₁ (Fin.castAdd _ j)
  have hcc : (W a₁ 0 l₀' 0 a₅' ∘ cI G (InputNumber.binary ε)) = cc := funext fun j => by simp [cc]
  rw [hcc] at hconst
  obtain ⟨hp, hr, hε⟩ := constants_facts hv ε cc hconst
  let u₀ : Fin (Sw (actions := actions) (signals := signals)) → ℝ :=
    fun j => a₁ (G.valueStrat₀Coord (InputNumber.binary ε) j)
  let u₁' : Fin (Sw (actions := actions) (signals := signals)) → ℝ :=
    fun j => a₁ (G.valueStrat₁Coord (InputNumber.binary ε) j)
  have hu₀ : (strat signals 1 actions).realize u₀ := by
    convert hs0 using 1; funext j; simp [u₀]
  have hu₁ : (strat signals 1 actions).realize u₁' := by
    convert hs1 using 1; funext j; simp [u₁']
  let σ := decodeStrategy u₀ hu₀
  let π := decodeStrategy u₁' hu₁
  have hact : 0 < actions := pos_of_distr (σ.act σ.m₀ (game.sig₀ 0))
  set v := a₁ (G.valueCoord (InputNumber.binary ε)) with hvdef
  -- generic facts on any valuation of the five blocks
  have hcV : ∀ (u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ)
      (l₀ l : Fin 1 → ℝ) (a₅ : Fin (E₅ (states := states) (actions := actions)) → ℝ) t,
      W a₁ u l₀ l a₅ (cI G (InputNumber.binary ε) (G.probIndex (valueNumbers (InputNumber.binary ε)) t)) = G.probability t :=
    fun u l₀ l a₅ t => by simp only [W_cI]; exact hp t
  have hrV : ∀ (u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ)
      (l₀ l : Fin 1 → ℝ) (a₅ : Fin (E₅ (states := states) (actions := actions)) → ℝ) r,
      W a₁ u l₀ l a₅ (cI G (InputNumber.binary ε) (G.rewardIndex (valueNumbers (InputNumber.binary ε)) r)) = (G.reward r).value :=
    fun u l₀ l a₅ r => by simp only [W_cI]; exact hr r
  have hεV : ∀ (u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ)
      (l₀ l : Fin 1 → ℝ) (a₅ : Fin (E₅ (states := states) (actions := actions)) → ℝ),
      W a₁ u l₀ l a₅ (epsI G (InputNumber.binary ε)) = ε :=
    fun u l₀ l a₅ => by simp only [epsI, W_cI]; exact hε
  -- the value
  have hval : v = value game := by
    refine eq_value_of_limit game hML hPI hSR hact fun η hη => ?_
    let u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ :=
      Fin.append (fun _ : Fin 1 => η) 0
    have huη : u (Fin.castAdd _ (0 : Fin 1)) = η := by simp [u]
    obtain ⟨l₀, Hl⟩ := H u
    obtain ⟨a₅, Hm⟩ := Hl 0
    obtain ⟨-, -, -, -, -, hlim⟩ := (realize_mat G (InputNumber.binary ε) _).1 Hm
    obtain ⟨hl₀, -⟩ := hlim (by rw [W_ηI, huη]; exact hη)
    rw [W_lam₀] at hl₀
    refine ⟨l₀ 0, hl₀, fun lam h0 hl h1 => ?_⟩
    obtain ⟨a₅, Hm⟩ := Hl fun _ => lam
    obtain ⟨-, -, -, -, -, hlim⟩ := (realize_mat G (InputNumber.binary ε) _).1 Hm
    obtain ⟨-, hlim⟩ := hlim (by rw [W_ηI, huη]; exact hη)
    obtain ⟨hsh, habs⟩ := hlim (by simp only [W_lam, W_lam₀]; exact ⟨h0, hl, h1⟩)
    have hsv := shapley_value (game := game) hSh hRep hact _ _ _ _ _ _ _ (hcV u l₀ _ a₅)
      (hrV u l₀ _ a₅) (by rw [W_lam]; exact h0) (by rw [W_lam]; exact h1) hsh
    rw [W_ηI, huη, W_vI, hsv, W_lam] at habs
    exact habs
  -- player 1's test
  have hT1 : ∀ π' ∈ boundedStrategies 1, value game - ε ≤ game.payoff ![σ, π'] 0 := by
    intro π' hπ'
    let label := initialLabelOfBound (b := 1) π' hπ'
    let enc := encodePadded π' label
    have henc : (strat signals 1 actions).realize enc := Sec6.realize_encodePadded _ _
    have hxd := Sec6.ThrLayout.realize_blocks2 (b := fun _ : Fin 2 => 1) hu₀ henc
    let σd := decodeProfileAssignment _ hxd
    have hsim (i : Fin 2) : Nonempty (Sec6.Simulation (![σ, π'] i) (σd i)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · exact ⟨Sec6.Simulation.ofEq (Sec6.ThrLayout.decode_blocks2_zero hu₀ hxd).symm⟩
      · exact ⟨(Sec6.simulationPadded π' label henc).congrRight
          (Sec6.ThrLayout.decode_blocks2_one henc hxd).symm⟩
    have hpay : game.payoff σd 0 = game.payoff ![σ, π'] 0 :=
      Sec6.payoff_eq_of_simulation game (fun i => (hsim i).some) 0
    obtain ⟨wv, hwv⟩ := Sec6.payoffConstraints_complete (valueNumbers (InputNumber.binary ε))
      (fun _ => Nat.one_pos) hxd 0 (profile G (InputNumber.binary ε) (x₀ G (InputNumber.binary ε)) (x₁' G (InputNumber.binary ε))) (yI G (InputNumber.binary ε)) (wI G (InputNumber.binary ε))
      (cI G (InputNumber.binary ε)) hRep
    let u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ :=
      Fin.append (fun _ : Fin 1 => 0)
        (Fin.append (Fin.append enc (Fin.append (fun _ : Fin 1 => game.payoff σd 0) wv)) 0)
    obtain ⟨l₀, Hl⟩ := H u
    obtain ⟨a₅, Hm⟩ := Hl 0
    obtain ⟨-, -, -, himp, -, -⟩ := (realize_mat G (InputNumber.binary ε) _).1 Hm
    have hV1 : (W a₁ u l₀ 0 a₅ ∘ x₁' G (InputNumber.binary ε)) = enc := funext fun j => by simp [x₁', u]
    have hV0 : (W a₁ u l₀ 0 a₅ ∘ x₀ G (InputNumber.binary ε)) = u₀ := funext fun j => by simp [u₀]
    have hy : W a₁ u l₀ 0 a₅ (yI G (InputNumber.binary ε)) = game.payoff σd 0 := by simp [yI, u]
    have hle := himp ⟨hV1 ▸ henc, hwv _ (fun j => by simp [wI, u])
      (fun i j => (V_profile _ _ _ _ _ i j).trans (by rw [hV0, hV1])) (hcV u l₀ 0 a₅) (hrV u l₀ 0 a₅) hy⟩
    rw [W_vI, hεV, ← hvdef, hval, hy, hpay] at hle
    exact hle
  -- player 2's test
  have hT2 : ∀ σ' ∈ boundedStrategies 1, game.payoff ![σ', π] 0 ≤ value game + ε := by
    intro σ' hσ'
    let label := initialLabelOfBound (b := 1) σ' hσ'
    let enc := encodePadded σ' label
    have henc : (strat signals 1 actions).realize enc := Sec6.realize_encodePadded _ _
    have hxd := Sec6.ThrLayout.realize_blocks2 (b := fun _ : Fin 2 => 1) henc hu₁
    let σd := decodeProfileAssignment _ hxd
    have hsim (i : Fin 2) : Nonempty (Sec6.Simulation (![σ', π] i) (σd i)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · exact ⟨(Sec6.simulationPadded σ' label henc).congrRight
          (Sec6.ThrLayout.decode_blocks2_zero henc hxd).symm⟩
      · exact ⟨Sec6.Simulation.ofEq (Sec6.ThrLayout.decode_blocks2_one hu₁ hxd).symm⟩
    have hpay : game.payoff σd 0 = game.payoff ![σ', π] 0 :=
      Sec6.payoff_eq_of_simulation game (fun i => (hsim i).some) 0
    obtain ⟨wv, hwv⟩ := Sec6.payoffConstraints_complete (valueNumbers (InputNumber.binary ε))
      (fun _ => Nat.one_pos) hxd 0 (profile G (InputNumber.binary ε) (x₀' G (InputNumber.binary ε)) (x₁ G (InputNumber.binary ε))) (yI' G (InputNumber.binary ε)) (wI' G (InputNumber.binary ε))
      (cI G (InputNumber.binary ε)) hRep
    let u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ :=
      Fin.append (fun _ : Fin 1 => 0)
        (Fin.append 0 (Fin.append enc (Fin.append (fun _ : Fin 1 => game.payoff σd 0) wv)))
    obtain ⟨l₀, Hl⟩ := H u
    obtain ⟨a₅, Hm⟩ := Hl 0
    obtain ⟨-, -, -, -, himp, -⟩ := (realize_mat G (InputNumber.binary ε) _).1 Hm
    have hV0 : (W a₁ u l₀ 0 a₅ ∘ x₀' G (InputNumber.binary ε)) = enc := funext fun j => by
      simp only [Function.comp_apply, x₀', W_slot₀, u, Fin.append_right, Fin.append_left]
    have hV1 : (W a₁ u l₀ 0 a₅ ∘ x₁ G (InputNumber.binary ε)) = u₁' := funext fun j => by simp [u₁']
    have hy : W a₁ u l₀ 0 a₅ (yI' G (InputNumber.binary ε)) = game.payoff σd 0 := by
      simp only [yI', W_slot₀, u, Fin.append_right, Fin.append_left]
    have hle := himp ⟨hV0 ▸ henc, hwv _ (fun j => by simp only [wI', W_slot₀, u, Fin.append_right])
      (fun i j => (V_profile _ _ _ _ _ i j).trans (by rw [hV0, hV1])) (hcV u l₀ 0 a₅) (hrV u l₀ 0 a₅) hy⟩
    rw [W_vI, hεV, ← hvdef, hval, hy, hpay] at hle
    exact hle
  have hσm := decode_memoryless u₀ hu₀
  have hπm := decode_memoryless u₁' hu₁
  exact ⟨σ, π, decode_bounded u₀ hu₀, decode_bounded u₁' hu₁, hσm, hπm,
    fun x a => rfl, fun x a => rfl, hval,
    (guarantee_min_iff game hP hSR hact σ hσm _).1 hT1,
    (guarantee_max_iff game hP hSR hact π hπm _).1 hT2⟩

/-- **Soundness**: a true sentence yields memoryless `ε`-optimal strategies for both players. -/
theorem exact_sound (hSh : Hypotheses.ShapleyDiscounted) (hML : Hypotheses.MeanDiscountLimit)
    (hP : Hypotheses.FiniteAverageMDP) (hv : G.Valid) (hRep : G.Represents game)
    (hPI : game.IsPerfectInformation) (hSR : game.SignalRevealsPublicObservation) (ε : ℚ)
    (h : Sentence.realize (G.memorylessOptimalSentence (InputNumber.binary ε))) :
    ∃ σ π : FMStrategy (Fin actions) (Fin signals),
      σ.IsMemoryless ∧ π.IsMemoryless ∧
      (∀ η : HistoryStrategy (Fin actions) (Fin signals),
        value game - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) ∧
      (∀ τ : HistoryStrategy (Fin actions) (Fin signals),
        game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value game + ε) := by
  rw [realize_sentence] at h
  obtain ⟨a₁, H⟩ := h
  obtain ⟨σ, π, -, -, hσ, hπ, -, -, -, h₁, h₂⟩ := decode_sound hSh hML hP hv hRep hPI hSR ε a₁ H
  exact ⟨σ, π, hσ, hπ, h₁, h₂⟩

/-- The first block built from constants, two strategy encodings and a value. -/
def firstBlock (G : GameInput 2 states actions signals rewards entries) (ε : InputNumber)
    (cc : Fin (G.constantWidth (valueNumbers ε)) → ℝ)
    (e₀ e₁ : Fin (oneStratWidth actions signals) → ℝ) (v : ℝ) : Fin (G.valueExWidth ε) → ℝ :=
  Fin.append cc (Fin.append e₀ (Fin.append e₁ fun _ : Fin 1 => v))

section FirstBlock

variable (G : GameInput 2 states actions signals rewards entries) (ε : InputNumber)
  (cc : Fin (G.constantWidth (valueNumbers ε)) → ℝ)
  (e₀ e₁ : Fin (oneStratWidth actions signals) → ℝ) (v : ℝ)

@[simp] theorem firstBlock_c (j) : firstBlock G ε cc e₀ e₁ v (Fin.castAdd _ j) = cc j := by
  unfold firstBlock; exact Fin.append_left cc _ _
@[simp] theorem firstBlock_x₀ (j) : firstBlock G ε cc e₀ e₁ v (G.valueStrat₀Coord ε j) = e₀ j := by
  unfold firstBlock valueStrat₀Coord
  rw [Fin.append_right]; exact Fin.append_left e₀ _ _
@[simp] theorem firstBlock_x₁ (j) : firstBlock G ε cc e₀ e₁ v (G.valueStrat₁Coord ε j) = e₁ j := by
  unfold firstBlock valueStrat₁Coord
  rw [Fin.append_right, Fin.append_right]; exact Fin.append_left e₁ _ _
@[simp] theorem firstBlock_v : firstBlock G ε cc e₀ e₁ v (G.valueCoord ε) = v := by
  unfold firstBlock valueCoord
  rw [Fin.append_right, Fin.append_right, Fin.append_right]

end FirstBlock

/-- The Shapley block built from a value vector and two row families. -/
def shapleyBlock (v : Fin states → ℝ) (P Q : Fin states → Fin actions → ℝ) :
    Fin (shapleyWidth states actions) → ℝ :=
  Fin.append v (Fin.append (fun j => P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun j => Q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))

section ShapleyBlock

open MLayout

variable {G : GameInput 2 states actions signals rewards entries} {ε : InputNumber}
  (a₁ : Fin (E₁ G ε) → ℝ)
  (u : Fin (U₁ (states := states) (actions := actions) (signals := signals)) → ℝ)
  (l₀ l : Fin 1 → ℝ) (v : Fin states → ℝ) (P Q : Fin states → Fin actions → ℝ)

@[simp] theorem W_vlam (x) : W a₁ u l₀ l (shapleyBlock v P Q) (vlam G ε x) = v x := by
  simp only [vlam, W_e₅, shapleyBlock, Fin.append_left]
@[simp] theorem W_pI (x a) : W a₁ u l₀ l (shapleyBlock v P Q) (pI G ε x a) = P x a := by
  simp only [pI, W_e₅, shapleyBlock, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
@[simp] theorem W_qI (x a) : W a₁ u l₀ l (shapleyBlock v P Q) (qI G ε x a) = Q x a := by
  simp only [qI, W_e₅, shapleyBlock, Fin.append_right, Equiv.symm_apply_apply]

end ShapleyBlock

/-- **Completeness**: memoryless `ε`-optimal strategies for both players make the sentence
true. -/
theorem exact_complete (hSh : Hypotheses.ShapleyDiscounted) (hML : Hypotheses.MeanDiscountLimit)
    (hv : G.Valid) (hRep : G.Represents game)
    (hPI : game.IsPerfectInformation) (hSR : game.SignalRevealsPublicObservation) (ε : ℚ)
    (σ π : FMStrategy (Fin actions) (Fin signals)) (hσ : σ.IsMemoryless) (hπ : π.IsMemoryless)
    (h₁ : ∀ η : HistoryStrategy (Fin actions) (Fin signals),
      value game - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0)
    (h₂ : ∀ τ : HistoryStrategy (Fin actions) (Fin signals),
      game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value game + ε) :
    Sentence.realize (G.memorylessOptimalSentence (InputNumber.binary ε)) := by
  classical
  set εn := InputNumber.binary ε with hεn
  have hact : 0 < actions := pos_of_distr (σ.act σ.m₀ (game.sig₀ 0))
  obtain ⟨cc, hcc, -⟩ := (Sec6.exFO_constants 2 states actions signals rewards entries 1 G
    (valueNumbers εn) hv).1
  obtain ⟨hp, hr, hε⟩ := constants_facts hv ε cc hcc
  have hσb := memoryless_bounded hσ
  have hπb := memoryless_bounded hπ
  let labσ := initialLabelOfBound (b := 1) σ hσb
  let labπ := initialLabelOfBound (b := 1) π hπb
  let encσ := encodePadded σ labσ
  let encπ := encodePadded π labπ
  have hencσ : (strat signals 1 actions).realize encσ := Sec6.realize_encodePadded _ _
  have hencπ : (strat signals 1 actions).realize encπ := Sec6.realize_encodePadded _ _
  let a₁ := firstBlock G εn cc encσ encπ (value game)
  rw [realize_sentence]
  refine ⟨a₁, fun u => ?_⟩
  set η := u (Fin.castAdd _ (0 : Fin 1)) with hηdef
  have hδ : ∃ δ : ℝ, 0 < η → 0 < δ ∧
      ∀ lam, 0 < lam → lam < δ → lam < 1 → |valD game lam - value game| < η := by
    by_cases hη : 0 < η
    · obtain ⟨δ, hδ, h⟩ := limit_of_value game hML hPI hSR hact hη
      exact ⟨δ, fun _ => ⟨hδ, h⟩⟩
    · exact ⟨0, fun h => absurd h hη⟩
  obtain ⟨δ, hδ⟩ := hδ
  refine ⟨fun _ => δ, fun l => ?_⟩
  have hfix : ∃ (v : Fin states → ℝ) (P Q : Fin states → Fin actions → ℝ),
      0 < l 0 → l 0 < 1 → ShapleyAt game (l 0) v P Q ∧ v G.initial = valD game (l 0) := by
    by_cases hl : 0 < l 0 ∧ l 0 < 1
    · obtain ⟨v, hfv⟩ := exists_fixedPoint game hSh hact hl.1 hl.2
      obtain ⟨P, Q, hPQ⟩ := (exists_shapleyAt_iff game (l 0) v).2 hfv
      refine ⟨v, P, Q, fun _ _ => ⟨hPQ, ?_⟩⟩
      rw [hRep.1.symm]
      exact fixedPoint_value game hSh hact hl.1 hl.2 hfv
    · exact ⟨0, 0, 0, fun h0 h1 => absurd ⟨h0, h1⟩ hl⟩
  obtain ⟨v, P, Q, hvPQ⟩ := hfix
  refine ⟨shapleyBlock v P Q, ?_⟩
  set V := W a₁ u (fun _ => δ) l (shapleyBlock v P Q) with hVdef
  have hcV : ∀ t, V (cI G εn (G.probIndex (valueNumbers εn) t)) = G.probability t :=
    fun t => by simp only [V, W_cI, a₁, firstBlock_c]; exact hp t
  have hrV : ∀ r, V (cI G εn (G.rewardIndex (valueNumbers εn) r)) = (G.reward r).value :=
    fun r => by simp only [V, W_cI, a₁, firstBlock_c]; exact hr r
  have hεV : V (epsI G εn) = ε := by simp only [V, epsI, W_cI, a₁, firstBlock_c]; exact hε
  have hvV : V (vI G εn) = value game := by simp only [V, W_vI, a₁, firstBlock_v]
  have hV0 : (V ∘ x₀ G εn) = encσ := funext fun j => by simp only [Function.comp_apply, V, W_x₀, a₁, firstBlock_x₀]
  have hV1 : (V ∘ x₁ G εn) = encπ := funext fun j => by simp only [Function.comp_apply, V, W_x₁, a₁, firstBlock_x₁]
  refine (realize_mat G εn V).2 ⟨?_, hV0 ▸ hencσ, hV1 ▸ hencπ, ?_, ?_, ?_⟩
  · convert hcc using 1; funext j; simp only [Function.comp_apply, V, W_cI, a₁, firstBlock_c]
  · -- player 1's test
    rintro ⟨hs, hpc⟩
    have hu₀ : (strat signals 1 actions).realize (V ∘ x₀ G εn) := hV0 ▸ hencσ
    have hxd := Sec6.ThrLayout.realize_blocks2 (b := fun _ : Fin 2 => 1) hu₀ hs
    have hy := Sec6.payoffConstraints_sound (valueNumbers εn) (fun _ => Nat.one_pos) hxd 0
      (profile G εn (x₀ G εn) (x₁' G εn)) (yI G εn) (wI G εn) (cI G εn) hRep V
      (fun i j => V_profile _ _ _ _ _ i j) hcV hrV hpc
    let π' := decodeStrategy (V ∘ x₁' G εn) hs
    have hsim (i : Fin 2) : Nonempty (Sec6.Simulation (![σ, π'] i)
        (decodeProfileAssignment _ hxd i)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · refine ⟨(Sec6.simulationPadded σ labσ hencσ).congrRight ?_⟩
        rw [Sec6.ThrLayout.decode_blocks2_zero hu₀ hxd]
        exact Sec6.decodeStrategy_congr hV0.symm _ _
      · exact ⟨Sec6.Simulation.ofEq (Sec6.ThrLayout.decode_blocks2_one hs hxd).symm⟩
    have hpay := Sec6.payoff_eq_of_simulation game (fun i => (hsim i).some) 0
    rw [hεV, hvV, hy, hpay, payoff_pair]
    exact h₁ _
  · -- player 2's test
    rintro ⟨hs, hpc⟩
    have hu₁ : (strat signals 1 actions).realize (V ∘ x₁ G εn) := hV1 ▸ hencπ
    have hxd := Sec6.ThrLayout.realize_blocks2 (b := fun _ : Fin 2 => 1) hs hu₁
    have hy := Sec6.payoffConstraints_sound (valueNumbers εn) (fun _ => Nat.one_pos) hxd 0
      (profile G εn (x₀' G εn) (x₁ G εn)) (yI' G εn) (wI' G εn) (cI G εn) hRep V
      (fun i j => V_profile _ _ _ _ _ i j) hcV hrV hpc
    let σ' := decodeStrategy (V ∘ x₀' G εn) hs
    have hsim (i : Fin 2) : Nonempty (Sec6.Simulation (![σ', π] i)
        (decodeProfileAssignment _ hxd i)) := by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · exact ⟨Sec6.Simulation.ofEq (Sec6.ThrLayout.decode_blocks2_zero hs hxd).symm⟩
      · refine ⟨(Sec6.simulationPadded π labπ hencπ).congrRight ?_⟩
        change _ = decodeProfileAssignment _ hxd 1
        rw [Sec6.ThrLayout.decode_blocks2_one hu₁ hxd]
        exact Sec6.decodeStrategy_congr hV1.symm _ _
    have hpay := Sec6.payoff_eq_of_simulation game (fun i => (hsim i).some) 0
    rw [hεV, hvV, hy, hpay, payoff_pair]
    exact h₂ _
  · -- the value clause
    intro hη
    have hη' : 0 < η := by simpa [V, hηdef] using hη
    obtain ⟨hδpos, hδv⟩ := hδ hη'
    refine ⟨by simpa [V] using hδpos, fun ⟨h0, hl, h1⟩ => ?_⟩
    simp only [V, W_lam, W_lam₀] at h0 hl h1
    obtain ⟨hsh, hval⟩ := hvPQ h0 h1
    refine ⟨?_, ?_⟩
    · refine (realize_shapleyConstraints (game := game) hRep _ _ _ _ _ _ V hcV hrV).2 ?_
      simp only [V, W_lam, W_vlam, W_pI, W_qI]
      exact hsh
    · simp only [V, W_vlam, W_vI, W_ηI, a₁, firstBlock_v]
      rw [hval]
      exact hδv _ h0 hl h1

end Main

end FMS.Sec8.MemorylessExact
end
