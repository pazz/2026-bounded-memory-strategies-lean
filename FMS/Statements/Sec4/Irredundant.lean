module

public import FMS.Defs.ReachabilitySolution

/-!
# Irredundancy instances and an auxiliary reachability game

The simple-game reduction uses the DNF instances and strategy classes defined here.
Its proof compares the pre-sampled arena with `irGame`, which samples the checked
variable initially and samples the successor of `g` only when that state is reached.

The strategy of the player selecting terms depends on which signals are seen.
The hidden draw made by the simple arena has no effect on those signals.
`FMS/Sec4/SimpleIrredundant.lean` averages over that draw to transfer the values.

This module also supplies the acyclicity predicate used in the general membership
search of Corollary 3.6.
-/

@[expose] public section

namespace FMS

namespace Statements

namespace IrredundantLB

/-! ## IRREDUNDANT instances (Section 4.2) -/

/-- A DNF formula `φ = ⋁_{i=1}^n t_i` over the variables `X_1, …, X_m`, *after* the paper's
preprocessing "Delete contradictory terms and repeated copies of literals; … then each
variable occurs at most once in each term": `φ i j = some true` if `X_{j+1}` occurs
positively in `t_{i+1}` (`ℓ_{j+1}^{i+1} = X_{j+1}`), `some false` if it occurs negatively
(`ℓ_{j+1}^{i+1} = ¬X_{j+1}`), and `none` if `X_{j+1}` does not occur in `t_{i+1}`. -/
abbrev DNF (n m : ℕ) := Fin n → Fin m → Option Bool

/-- A valuation `ν ∈ {true, false}^m`. -/
abbrev Valuation (m : ℕ) := Fin m → Bool

/-- Term `t_{i+1}` (a conjunction of literals) is true under `ν`. -/
def TermSat {n m : ℕ} (φ : DNF n m) (ν : Valuation m) (i : Fin n) : Prop :=
  ∀ j b, φ i j = some b → ν j = b

/-- `φ_S(ν)`, where `φ_S = ⋁_{i ∈ S} t_i`; `φ` itself is `φ_univ`. -/
def EvalOn {n m : ℕ} (φ : DNF n m) (S : Finset (Fin n)) (ν : Valuation m) : Prop :=
  ∃ i ∈ S, TermSat φ ν i

/-- "It is positive if some set `S ⊆ {1,…,n}` of size at most `k` satisfies `φ_S ≡ φ`,
where `φ_S = ⋁_{i∈S} t_i`." -/
def Positive {n m : ℕ} (φ : DNF n m) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ ν : Valuation m, (EvalOn φ S ν ↔ EvalOn φ Finset.univ ν)

/-! ## Acyclic transition graphs (Theorem 3.5) -/

/-- The support graph of a reachability game: `s → s'` if some action vector moves from `s`
to `s'` with positive probability. -/
def SupportEdge {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame k S A Sig) (s s' : S) : Prop :=
  ∃ a o, 0 < G.trans s a o ∧ o.2 = s'

/-- "transition graph is acyclic except for self-loops at absorbing states": every state lying
on a cycle of the support graph is absorbing (an absorbing state's only successor is itself,
so the only cycles are those self-loops). -/
def IsAcyclicExceptAbsorbing {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame k S A Sig) : Prop :=
  ∀ s, Relation.TransGen (SupportEdge G) s s → G.IsAbsorbing s

/-! ## The game `G_φ` (Section 4.2) -/

/-- The states of `G_φ`, for a DNF with `n` terms over `m` variables and budget `k`:

* `start`: the initial state, where "nature selects `β ∈ {1,…,m}` uniformly";
* `initQ β γ j`: the initialisation query for `X_{j+1}`, with the selected variable
  `X_{β+1}` and the stored value `γ` ("The value `γ` chosen for `X_β` is stored in the game
  state"; before the query for `X_β` it holds the placeholder `false`, which is never read);
* `evalQ β γ i j v V VS b`: the query for `X_{j+1}` while evaluating term `t_{i+1}`, with the
  current term value `v`, the disjunction `V` of all evaluated terms, the disjunction `VS` of
  the selected terms (`V_S`) and the remaining budget `b`;
* `select β γ i v V VS b`: Player 1's selection point after term `t_{i+1}` is evaluated, with
  its value `v`;
* `g`: the auxiliary state `g`;
* `top`: the absorbing target state `⊤`;
* `bot r`: the absorbing non-target state `⊥_{r+1}`, `0 ≤ r < 2m-1`. -/
inductive IRState (n m k : ℕ)
  | start
  | initQ (β : Fin m) (γ : Bool) (j : Fin m)
  | evalQ (β : Fin m) (γ : Bool) (i : Fin n) (j : Fin m) (v V VS : Bool) (b : Fin (k + 1))
  | select (β : Fin m) (γ : Bool) (i : Fin n) (v V VS : Bool) (b : Fin (k + 1))
  | g
  | top
  | bot (r : Fin (2 * m - 1))
  deriving DecidableEq

set_option synthInstance.maxSize 1024 in
deriving instance Fintype for IRState

/-- The signals: `neutral`, the variable index `var j` (the paper's signal `j+1` to Player 2)
and the term index `term i` (the paper's signal `i+1` to Player 1). -/
inductive IRSig (n m : ℕ)
  | neutral
  | var (j : Fin m)
  | term (i : Fin n)
  deriving DecidableEq, Fintype

/-- The signal vector emitted on entering a state (Section 4.2):
"Player 1 receives only neutral signals during initialisation and variable queries, and the
term index at each selection point. Player 2 receives the variable index at initialisation and
evaluation points and neutral signals at Player 1's selection points." Both players receive
neutral signals on entering `start`, `g`, `⊤` and the `⊥_r` (no decision there affects
the outcome). Index `0` is Player 1, index `1` is Player 2. -/
def IRState.sig {n m k : ℕ} : IRState n m k → Fin 2 → IRSig n m
  | .initQ _ _ j, p => if p = 1 then .var j else .neutral
  | .evalQ _ _ _ j _ _ _ _, p => if p = 1 then .var j else .neutral
  | .select _ _ i _ _ _ _, p => if p = 0 then .term i else .neutral
  | _, _ => .neutral

/-- The outcome (signal vector, next state) of entering `s`. -/
def IRState.emit {n m k : ℕ} (s : IRState n m k) : (Fin 2 → IRSig n m) × IRState n m k :=
  (s.sig, s)

/-- `⊥ = ⊥_1` ("we write `⊥` for `⊥_1`"). -/
def botOne {n m k : ℕ} [NeZero m] : IRState n m k :=
  .bot ⟨0, by have := NeZero.pos m; omega⟩

/-- The `2m` successors `⊤, ⊥_1, …, ⊥_{2m-1}` of `g`: `0 ↦ ⊤` and `r+1 ↦ ⊥_{r+1}`. -/
def gSucc {n m k : ℕ} (r : Fin (2 * m)) : IRState n m k :=
  if h : r.val = 0 then .top else .bot ⟨r.val - 1, by have := r.isLt; omega⟩

/-- The image under `f` of the uniform distribution on `Fin r` (`r ≥ 1`). -/
noncomputable def uniformImage {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) : Distr X where
  prob x := ∑ i, if f i = x then (1 / r : ℝ) else 0
  nonneg x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(NeZero.ne r : r ≠ 0)]

/-- `λ(ℓ, a)` for the literal `ℓ` of polarity `pol` (`true` for `X_j`, `false` for `¬X_j`):
"`λ(X_j,true) = λ(¬X_j,false) = 1`, `λ(X_j,false) = λ(¬X_j,true) = 0`". -/
def litVal (pol a : Bool) : Bool := a == pol

/-- The state after term `t_{i+1}` has been processed at its selection point, with the
updated `V`, `V_S` and `b`: the first query of the next term (`v` starts at `1`), or, after the
final term, "the game moves to `g` if `V = V_S` and to `⊥` otherwise". -/
def afterTerm {n m k : ℕ} [NeZero m] (β : Fin m) (γ : Bool) (i : Fin n) (V VS : Bool)
    (b : Fin (k + 1)) : IRState n m k :=
  if h : i.val + 1 < n then .evalQ β γ ⟨i.val + 1, h⟩ 0 true V VS b
  else if V = VS then .g else botOne

/-- The deterministic moves of `G_φ` (Section 4.2), given the
action `a 0` of Player 1 and `a 1` of Player 2. The random states `start` and `g` are handled
by `irGame` (their clauses here are unused); `⊤` and `⊥_r` are absorbing.

* Initialisation (`initQ β γ j`): "Player 2 then chooses an initial value for each variable in
  order … The value `γ` chosen for `X_β` is stored in the game state." After `X_m` the game
  starts evaluating `t_1` with `v = 1`, `V = V_S = false` and `b = k` (the branch for `n = 0`
  is excluded by the standing assumption `n ≥ 1`).
* Evaluation (`evalQ β γ i j v V VS b`): "At each query for `X_j` while evaluating term `t_i`,
  Player 2 … chooses a value `a ∈ {true, false}`. If `j = β` and `a ≠ γ`, the game moves
  immediately to `⊤`. Otherwise, if `X_j` occurs in `t_i`, update the current term value `v`
  using `v ← v ∧ λ(ℓ_j^i, a)` … If `X_j` is absent from `t_i`, leave `v` unchanged."
  After `X_m` the game moves to the selection point of `t_i`.
* Selection (`select β γ i v V VS b`): "Player 1 … chooses whether to include the term in `S`.
  … Update `V ← V ∨ v`; if Player 1 includes the term and `b > 0`, also update
  `V_S ← V_S ∨ v` and `b ← b − 1`. Including a term when `b = 0` moves to `⊥`." Action `true`
  is "include". -/
def irStep {n m k : ℕ} [NeZero m] (φ : DNF n m) :
    IRState n m k → (Fin 2 → Bool) → IRState n m k
  | .start, _ => .start
  | .initQ β γ j, a =>
    let γ' := if j = β then a 1 else γ
    if h : j.val + 1 < m then .initQ β γ' ⟨j.val + 1, h⟩
    else if h0 : 0 < n then .evalQ β γ' ⟨0, h0⟩ 0 true false false (Fin.last k)
    else botOne
  | .evalQ β γ i j v V VS b, a =>
    if j = β ∧ a 1 ≠ γ then .top
    else
      let v' := match φ i j with
        | some pol => v && litVal pol (a 1)
        | none => v
      if h : j.val + 1 < m then .evalQ β γ i ⟨j.val + 1, h⟩ v' V VS b
      else .select β γ i v' V VS b
  | .select β γ i v V VS b, a =>
    if a 0 then
      if hb : b.val = 0 then botOne
      else afterTerm β γ i (V || v) (VS || v) ⟨b.val - 1, by have := b.isLt; omega⟩
    else afterTerm β γ i (V || v) VS b
  | .g, _ => .g
  | .top, _ => .top
  | .bot r, _ => .bot r

/-- The game `G_φ` of Section 4.2 for the IRREDUNDANT instance
`(φ, k)`: two players, actions `Bool`, signals `IRSig n m`, initial state `start` with neutral
initial signals.

"At the start, nature selects `β ∈ {1,…,m}` uniformly" (the move out of `start`, under every
action vector, to the initialisation query for `X_1`). "From `g`, move uniformly at random to
one of the `2m` states `⊤, ⊥_1, …, ⊥_{2m−1}`." Every other move is the Dirac move `irStep`. -/
noncomputable def irGame {n m : ℕ} [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityGame 2 (IRState n m k) Bool (IRSig n m) where
  trans s a := match s with
    | .start => uniformImage fun β : Fin m => (IRState.initQ β false 0 : IRState n m k).emit
    | .g => uniformImage fun r : Fin (2 * m) => (gSucc r : IRState n m k).emit
    | s => Distr.dirac (irStep φ s a).emit
  s₀ := .start
  sig₀ _ := .neutral

/-- The target `⊤`; `W_⊤` is the set of plays that reach `⊤`. -/
def irTarget (n m k : ℕ) : Finset (IRState n m k) := {IRState.top}

/-- The strategy classes of Lemma 4.2, as subsets of behavioural strategies: `Σ` (resp. `Π`),
all strategies, is `Set.univ`; `𝔅_i(1⃗)`, the randomised memoryless strategies, is
`HistoryStrategy.memoryless` (equal to `HistoryStrategy.bounded 1` by
`HistoryStrategy.bounded_one_eq_memoryless`). Both players have the same action and signal
types, so one set of classes serves for both. -/
def irClasses (n m : ℕ) : Set (Set (HistoryStrategy Bool (IRSig n m))) :=
  {Set.univ, HistoryStrategy.memoryless}

end IrredundantLB

end Statements

end FMS

end
