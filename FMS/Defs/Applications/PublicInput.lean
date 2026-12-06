module

public import FMS.Defs.ApproxSearch
public import FMS.Defs.Applications.Public
public import FMS.Defs.Applications.RewardInput

/-!
# Encoded public-memory expansion for Corollary 8.2 and its applications

Paper, proof of Corollary 8.2: "We apply the constructions of Theorems 3.2 and 3.3, indexing
action distributions by the current signal and public-mode vector, and update distributions
additionally by the player's own selected action. For fixed `k` and unary `𝐛`, there are
polynomially many rows and at most `|S| |𝕊|^k ∏_j 𝐛[j]` induced-chain states."

Instead of re-indexing the §6/§7 constructions, this file translates the public-memory problem
into the private-memory problem with memory bound `1` on an expanded encoded game, so that
`GameInput.nashSentence`, `ApproxSearch.UpperPayoff`, Lemmas 6.4–6.5 and 7.13–7.15 apply
unchanged.

**The expansion** `GameInput.publicInput G b m` (for an initial public-mode vector `m`).

* *States* are the public observations of the public-mode model of `game.asObserved`:
  triples `(v, s, m)` of a game state, the signal vector just received and the public-mode
  vector, numbered by `publicIndex` (`Fin (states * ((∏ _ : Fin k, signals) * ∏ i, b i))`).
* *Signals* are the same numbers: after every transition each player receives the code of the
  whole new public observation. A one-mode (memoryless) strategy of the expansion is therefore
  exactly a stationary row on `(x, m)` with `x = (v, s)`, the domain of
  `ObservedGame.PublicRows` on `game.asObserved`.
* *What a row reads.* The paper's rows read the player's own current signal and the public
  modes (Corollary 8.2); rows of the expansion read the whole public observation.
  The two coincide on reachable observations when each player's own signal determines the
  state and signal vector, which perfect information gives at stages `i > 0` and
  `Game.SignalRevealsPublicObservation` adds at stage 0. The §8 statements on these encodings
  assume that premise.
* *Actions* are pairs `(a, m')` of an original action and a requested next own mode, numbered by
  `finProdFinEquiv` in `Fin (actions * publicModeBound b)` with
  `publicModeBound b = Finset.univ.sup b`. The alphabet is shared by all players (as in
  `GameInput`), so player `i` may request a mode `m' ≥ b i`; such a request is projected to mode
  `0` (`publicClamp`). This is the padding that projects surplus modes onto old ones. Projection maps memoryless strategies of the
  expansion onto public rows and every public row lifts, so the two strategy classes induce
  the same plays.
* *Entries*: one copy of each original entry `t` for every source signal vector, source mode
  vector and requested mode vector, with the original coefficient and reward vector.
  The coefficient table is independent of `m`; only `initial` and `initialSignal` depend on it.
* A joint row of the expansion is a joint distribution of `(a, m')`, i.e. the paper's sampling
  "action first, then that action's update" (`PublicRows.paired`) after factoring by marginal
  and conditional; `publicStationary` decodes a one-mode profile to these joint rows.
  The paper rounds the factored rows (action row, then update row per action); here a
  candidate is a joint row of the expansion. The classes coincide: every joint law factors
  (`PublicRows.paired` of its marginal and conditionals, with arbitrary update rows on actions
  of probability zero), and every factored pair gives a joint row. For the `u`-bit searches the
  completeness direction lifts a represented witness directly on the expansion (Lemma 7.5 on the
  expanded game), and soundness only needs decoded rows to be distributions.

**Initial modes.** A public profile fixes an initial mode vector, and a deviator may choose its
own initial mode (`ObservedGame.IsPublicEpsNash`). The initial vector is
therefore not a strategy coordinate of the expansion but a parameter: `publicInput G b m`
starts at `(s₀, 𝐬₀, m)`, and a deviation of player `i` with initial mode `m'` is evaluated in
`publicInput G b (Function.update m i m')`. The search relations below and the sentence in
`FMS/Defs/Applications/PublicSentence.lean` range over all `m` and all such deviations.

**Size.** For fixed `k` and unary `b`, the expansion has polynomially many states, actions and
entries. The induced chain of the expansion has `N * N^k` states for `N` expanded states (one
signal-vector component per player, all equal on reachable states), polynomial for fixed `k`;
the paper's count `|S||𝕊|^k∏b` is that of the reachable part.

**Survival flags (Theorem 8.4).** `GameInput.survivalInput` adds the survival vector
`F ∈ {0,1}^k` to the *state* only. Signals are unchanged, so applied to the expansion the rows
still read only `(v, s, m)`, as Theorem 8.4 requires ("Candidate and deviation rows depend only
on the original current signal and public modes"). Player `j`'s reward is `F[j]` after the
transition. The target state also records the original entry, so distinct original entries
keep distinct keys and `GameInput.Valid` is preserved without appeal to perfect information
(`ObservedGame.rememberLabel` uses the same device).
-/

@[expose] public section

namespace FMS.FOR.ExFOR

open FMS.ObservedGame (Modes)

namespace GameInput

variable {k states actions signals rewards entries : ℕ}
variable (G : GameInput k states actions signals rewards entries)

/-- Uniform bound on requested modes: `max_i b i`. -/
def publicModeBound (b : Fin k → ℕ) : ℕ := Finset.univ.sup b

/-- Number of public observations `(v, s, m)`. -/
abbrev publicStates (k states signals : ℕ) (b : Fin k → ℕ) : ℕ :=
  states * ((∏ _ : Fin k, signals) * ∏ i, b i)

/-- Number of expanded actions `(a, m')`. -/
abbrev publicActions (actions : ℕ) (b : Fin k → ℕ) : ℕ := actions * publicModeBound b

/-- Number of expanded entries. -/
abbrev publicEntries (k signals entries : ℕ) (b : Fin k → ℕ) : ℕ :=
  entries * (((∏ _ : Fin k, signals) * ∏ i, b i) * publicModeBound b ^ k)

/-- A public observation: game state, signal vector, public-mode vector. -/
abbrev PublicState (k states signals : ℕ) (b : Fin k → ℕ) :=
  Fin states × (Fin k → Fin signals) × Modes b

/-- Numbering of public observations; these are both the states and the signals of the
expansion. -/
def publicIndex (b : Fin k → ℕ) :
    PublicState k states signals b ≃ Fin (publicStates k states signals b) :=
  ((Equiv.refl _).prodCongr ((finPiFinEquiv.prodCongr finPiFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Numbering of expanded actions. -/
def publicAction (b : Fin k → ℕ) : Fin actions × Fin (publicModeBound b) ≃
    Fin (publicActions actions b) :=
  finProdFinEquiv

/-- Numbering of expanded entries: original entry, source signals and modes, requested modes. -/
def publicEntryIndex (b : Fin k → ℕ) :
    Fin entries × ((Fin k → Fin signals) × Modes b) × (Fin k → Fin (publicModeBound b)) ≃
      Fin (publicEntries k signals entries b) :=
  ((Equiv.refl _).prodCongr
    ((((finPiFinEquiv.prodCongr finPiFinEquiv).trans finProdFinEquiv).prodCongr
      finFunctionFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Project a requested mode to player `i`'s mode set; out-of-range requests become mode `0`.
The current mode vector `m` witnesses that the mode set is nonempty. -/
def publicClamp {b : Fin k → ℕ} (m : Modes b) (i : Fin k) (m' : Fin (publicModeBound b)) :
    Fin (b i) :=
  if h : m'.val < b i then ⟨m'.val, h⟩ else ⟨0, Nat.zero_lt_of_lt (m i).isLt⟩

/-- The expanded outcome table (independent of the initial modes). -/
def publicEntry (b : Fin k → ℕ) (j : Fin (publicEntries k signals entries b)) :
    OutcomeEntry k (publicStates k states signals b) (publicActions actions b)
      (publicStates k states signals b) rewards :=
  let x := (publicEntryIndex (entries := entries) b).symm j
  let o := G.entry x.1
  let m := x.2.1.2
  let target := publicIndex b (o.target, o.signal, fun i => publicClamp m i (x.2.2 i))
  { source := publicIndex b (o.source, x.2.1.1, m)
    action := fun i => publicAction b (o.action i, x.2.2 i)
    reward := o.reward
    signal := fun _ => target
    target := target
    coeff := o.coeff }

/-- The code of the initial public observation for initial modes `m`. -/
def publicStart {b : Fin k → ℕ} (m : Modes b) : Fin (publicStates k states signals b) :=
  publicIndex b (G.initial, G.initialSignal, m)

/-- The public-memory expansion of `G` with initial public modes `m` (module docstring).
Memory bound `1` in this game is `PBSB(b)` in `G`. -/
def publicInput (b : Fin k → ℕ) (m : Modes b) :
    GameInput k (publicStates k states signals b) (publicActions actions b)
      (publicStates k states signals b) rewards (publicEntries k signals entries b) where
  precision := G.precision
  initial := G.publicStart m
  initialSignal := fun _ => G.publicStart m
  reward := G.reward
  entry := G.publicEntry b

/-- Decode a profile of the expansion (memory bound one: only the initial mode is read) to
joint stationary rows of the public-mode model of `game.asObserved`: the row at `((v, s), m)`
is the image of the action row at signal `(v, s, m)` under `(a, m') ↦ (a, publicClamp m i m')`. -/
noncomputable def publicStationary (b : Fin k → ℕ)
    (σ : FMProfile k (Fin (publicActions actions b)) (Fin (publicStates k states signals b))) :
    ObservedGame.Stationary ((Fin states × (Fin k → Fin signals)) × Modes b)
      (fun i => Fin actions × Fin (b i)) :=
  fun i y =>
    ((σ i).act (σ i).m₀ (publicIndex b (y.1.1, y.1.2, y.2))).image fun c =>
      ((publicAction b).symm c |>.1, publicClamp y.2 i ((publicAction b).symm c).2)

/-! ### Survival flags kept in the state only (Theorem 8.4) -/

/-- Number of states with survival vector and last-entry tag. -/
abbrev survivalStates (k states entries : ℕ) : ℕ := states * (2 ^ k * (entries + 1))

/-- Number of entries of the survival expansion. -/
abbrev survivalEntries (k entries : ℕ) : ℕ := entries * (2 ^ k * (entries + 1))

/-- Numbering of `(state, survival vector, last-entry tag)`; tag `Fin.last` at the start. -/
def survivalIndex :
    Fin states × (Fin k → Fin 2) × Fin (entries + 1) ≃ Fin (survivalStates k states entries) :=
  ((Equiv.refl _).prodCongr (finFunctionFinEquiv.prodCongr (Equiv.refl _) |>.trans
    finProdFinEquiv)).trans finProdFinEquiv

/-- Numbering of `(entry, source survival vector, source tag)`. -/
def survivalEntryIndex :
    Fin entries × (Fin k → Fin 2) × Fin (entries + 1) ≃ Fin (survivalEntries k entries) :=
  ((Equiv.refl _).prodCongr (finFunctionFinEquiv.prodCongr (Equiv.refl _) |>.trans
    finProdFinEquiv)).trans finProdFinEquiv

/-- The survival update `F[i] ∧ (y ∈ safe i)`, with `1` for true. -/
def survivalStep (safe : Fin k → Fin states → Bool) (F : Fin k → Fin 2) (y : Fin states) :
    Fin k → Fin 2 :=
  fun i => if F i = 1 ∧ safe i y = true then 1 else 0

/-- Survival expansion: the state records the survival vector (initially `[s₀ ∈ safe i]`) and
the last original entry; signals are unchanged; player `j` receives reward `F[j]` of the
target survival vector.

The reward alphabet is `Fin (rewards + 2)` with literal `j` at index `j`: indices `0` and `1`
carry the survival rewards, the others are unused padding. Keeping at least `rewards` literals
keeps the closeness index `rewards^k · signals^k · states` of `GameInput.HasANR` from shrinking,
so `HasANR` transfers (`hasANR_survivalInput`); the padding never occurs on an outcome. -/
def survivalInput (safe : Fin k → Fin states → Bool) :
    GameInput k (survivalStates k states entries) actions signals (rewards + 2)
      (survivalEntries k entries) where
  precision := G.precision
  initial := survivalIndex (G.initial, survivalStep safe (fun _ => 1) G.initial, Fin.last entries)
  initialSignal := G.initialSignal
  reward := fun j => .binary (j.val : ℚ)
  entry j :=
    let x := (survivalEntryIndex (k := k)).symm j
    let o := G.entry x.1
    let F' := survivalStep safe x.2.1 o.target
    { source := survivalIndex (o.source, x.2.1, x.2.2)
      action := o.action
      reward := fun i => Fin.castLE (by omega) (F' i)
      signal := o.signal
      target := survivalIndex (o.target, F', Fin.castSucc x.1)
      coeff := o.coeff }

/-- The safe sets of the original game lifted to public observations. -/
def publicSafe (b : Fin k → ℕ) (safe : Fin k → Fin states → Bool) :
    Fin k → Fin (publicStates k states signals b) → Bool :=
  fun i x => safe i ((publicIndex b).symm x).1

/-! ### Public expansion: input-class facts -/

theorem publicInput_entry (b : Fin k → ℕ) (m : Modes b) (t : Fin entries)
    (sv : Fin k → Fin signals) (mm : Modes b) (nm : Fin k → Fin (publicModeBound b)) :
    (G.publicInput b m).entry (publicEntryIndex b (t, (sv, mm), nm)) =
      { source := publicIndex b ((G.entry t).source, sv, mm)
        action := fun i => publicAction b ((G.entry t).action i, nm i)
        reward := (G.entry t).reward
        signal := fun _ => publicIndex b ((G.entry t).target, (G.entry t).signal,
          fun i => publicClamp mm i (nm i))
        target := publicIndex b ((G.entry t).target, (G.entry t).signal,
          fun i => publicClamp mm i (nm i))
        coeff := (G.entry t).coeff } := by
  simp only [publicInput, publicEntry, Equiv.symm_apply_apply]

theorem rowMass_publicInput (b : Fin k → ℕ) (m : Modes b) (v : Fin states)
    (sv : Fin k → Fin signals) (mm : Modes b) (a : Fin k → Fin actions)
    (n : Fin k → Fin (publicModeBound b)) :
    (G.publicInput b m).rowMass (publicIndex b (v, sv, mm)) (fun i => publicAction b (a i, n i)) =
      G.rowMass v a := by
  rw [rowMass_eq_sum_ite, rowMass_eq_sum_ite, ← (publicEntryIndex b).sum_comp]
  simp only [Fintype.sum_prod_type, publicInput_entry]
  refine Finset.sum_congr rfl fun t _ => ?_
  have key : ∀ sv' mm' nm', (publicIndex b ((G.entry t).source, sv', mm') = publicIndex b (v, sv, mm) ∧
      (fun i => publicAction b ((G.entry t).action i, nm' i)) = fun i => publicAction b (a i, n i)) ↔
      (((G.entry t).source = v ∧ (G.entry t).action = a) ∧ sv' = sv ∧ mm' = mm ∧ nm' = n) := by
    intro sv' mm' nm'
    rw [(publicIndex b).injective.eq_iff]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have h4' := fun i => (publicAction b).injective (congrFun h4 i)
      exact ⟨⟨h1, funext fun i => (Prod.mk.inj (h4' i)).1⟩, h2, h3,
        funext fun i => (Prod.mk.inj (h4' i)).2⟩
    · rintro ⟨⟨h1, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨⟨h1, rfl, rfl⟩, rfl⟩
  simp only [key, ite_and]
  by_cases h1 : (G.entry t).source = v <;> by_cases h2 : (G.entry t).action = a <;> simp [h1, h2]
omit G in
theorem publicAction_eta (b : Fin k → ℕ) (α : Fin k → Fin (publicActions actions b)) :
    α = fun i => publicAction b (((publicAction b).symm (α i)).1,
      ((publicAction b).symm (α i)).2) := by
  funext i; simp

/-- The expansion is in the input class whenever `G` is. -/
theorem valid_publicInput (b : Fin k → ℕ) (m : Modes b) (h : G.Valid) :
    (G.publicInput b m).Valid := by
  refine ⟨fun j => ?_, fun y α => ?_, fun j j' hj => ?_, h.2.2.2⟩
  · obtain ⟨⟨t, ⟨sv, mm⟩, nm⟩, rfl⟩ := (publicEntryIndex (entries := entries) b).surjective j
    rw [publicInput_entry]
    exact h.1 t
  · obtain ⟨⟨v, sv, mm⟩, rfl⟩ := (publicIndex (states := states) (signals := signals) b).surjective y
    rw [publicAction_eta b α, rowMass_publicInput]
    exact h.2.1 _ _
  · obtain ⟨⟨t, ⟨sv, mm⟩, nm⟩, rfl⟩ := (publicEntryIndex (entries := entries) b).surjective j
    obtain ⟨⟨t', ⟨sv', mm'⟩, nm'⟩, rfl⟩ := (publicEntryIndex (entries := entries) b).surjective j'
    simp only [publicInput_entry, Prod.mk.injEq] at hj
    obtain ⟨hs, ha, hr, -, ht⟩ := hj
    rw [(publicIndex b).injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq] at hs ht
    have ha' := fun i => Prod.mk.inj ((publicAction b).injective (congrFun ha i))
    have htt : t = t' := h.2.2.1 (by
      simp only [Prod.mk.injEq]
      exact ⟨hs.1, funext fun i => (ha' i).1, hr, ht.2.1, ht.1⟩)
    subst htt
    have hnm : nm = nm' := funext fun i => (ha' i).2
    rw [hs.2.1, hs.2.2, hnm]

/-- The expansion satisfies the ANR condition whenever `G` does: its rows are copies of rows of
`G`, and the closeness index `rewards^k · N^k · N` only grows. -/
theorem hasANR_publicInput (b : Fin k → ℕ) (m : Modes b) (h : G.HasANR) :
    (G.publicInput b m).HasANR := by
  intro y α
  obtain ⟨⟨v, sv, mm⟩, rfl⟩ := (publicIndex (states := states) (signals := signals) b).surjective y
  rw [publicAction_eta b α, rowMass_publicInput]
  refine (h v _).mono_index ?_
  have hb : 0 < ∏ i, b i := Finset.prod_pos fun i _ => Nat.zero_lt_of_lt (mm i).isLt
  have hs : 0 < states := Nat.zero_lt_of_lt v.isLt
  have hN₁ : states ≤ publicStates k states signals b := by
    unfold publicStates
    have hsg : 0 < signals ^ k := by
      rcases k with _ | k
      · simp
      · exact pow_pos (Nat.zero_lt_of_lt (sv 0).isLt) _
    have : 1 ≤ (∏ _ : Fin k, signals) * ∏ i, b i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_pos hsg hb
    nlinarith
  have hN₂ : signals ^ k ≤ publicStates k states signals b := by
    unfold publicStates
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc signals ^ k ≤ signals ^ k * ∏ i, b i := Nat.le_mul_of_pos_right _ hb
      _ ≤ states * (signals ^ k * ∏ i, b i) := Nat.le_mul_of_pos_left _ hs
  have hN₃ : signals ^ k ≤ publicStates k states signals b ^ k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rcases Nat.eq_zero_or_pos signals with hsg | hsg
      · rw [hsg, zero_pow (by omega)]; exact Nat.zero_le _
      · exact Nat.pow_le_pow_left ((Nat.le_self_pow (by omega) _).trans hN₂) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hN₃) hN₁


/-! ### Survival expansion: input-class facts -/

theorem survivalInput_entry (safe : Fin k → Fin states → Bool) (t : Fin entries)
    (F : Fin k → Fin 2) (tag : Fin (entries + 1)) :
    (G.survivalInput safe).entry (survivalEntryIndex (t, F, tag)) =
      { source := survivalIndex ((G.entry t).source, F, tag)
        action := (G.entry t).action
        reward := fun i => Fin.castLE (by omega) (survivalStep safe F (G.entry t).target i)
        signal := (G.entry t).signal
        target := survivalIndex ((G.entry t).target, survivalStep safe F (G.entry t).target,
          Fin.castSucc t)
        coeff := (G.entry t).coeff } := by
  simp only [survivalInput, Equiv.symm_apply_apply]

theorem rowMass_survivalInput (safe : Fin k → Fin states → Bool) (v : Fin states)
    (F : Fin k → Fin 2) (tag : Fin (entries + 1)) (a : Fin k → Fin actions) :
    (G.survivalInput safe).rowMass (survivalIndex (v, F, tag)) a = G.rowMass v a := by
  rw [rowMass_eq_sum_ite, rowMass_eq_sum_ite, ← (survivalEntryIndex (k := k)).sum_comp]
  simp only [Fintype.sum_prod_type, survivalInput_entry, survivalIndex.injective.eq_iff,
    Prod.mk.injEq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : (G.entry t).source = v <;> by_cases h2 : (G.entry t).action = a <;>
    simp [h1, h2, ite_and]

/-- The survival expansion is in the input class whenever `G` is. -/
theorem valid_survivalInput (safe : Fin k → Fin states → Bool) (h : G.Valid) :
    (G.survivalInput safe).Valid := by
  refine ⟨fun j => ?_, fun y a => ?_, fun j j' hj => ?_, fun i j hij => ?_⟩
  · obtain ⟨⟨t, F, tag⟩, rfl⟩ := (survivalEntryIndex (k := k) (entries := entries)).surjective j
    rw [survivalInput_entry]
    exact h.1 t
  · obtain ⟨⟨v, F, tag⟩, rfl⟩ :=
      (survivalIndex (k := k) (states := states) (entries := entries)).surjective y
    rw [rowMass_survivalInput]
    exact h.2.1 v a
  · obtain ⟨⟨t, F, tag⟩, rfl⟩ := (survivalEntryIndex (k := k) (entries := entries)).surjective j
    obtain ⟨⟨t', F', tag'⟩, rfl⟩ :=
      (survivalEntryIndex (k := k) (entries := entries)).surjective j'
    simp only [survivalInput_entry, Prod.mk.injEq] at hj
    obtain ⟨hs, -, -, -, ht⟩ := hj
    rw [survivalIndex.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq] at hs ht
    have htt : t = t' := Fin.castSucc_injective _ ht.2.2
    rw [htt, hs.2.1, hs.2.2]
  · have : (i.val : ℚ) = j.val := hij
    exact Fin.ext (by exact_mod_cast this)

/-- The ANR condition transfers: rows are copies of rows of `G`, and the closeness index does
not shrink because the reward alphabet keeps `rewards + 2 ≥ rewards` literals. -/
theorem hasANR_survivalInput (safe : Fin k → Fin states → Bool) (h : G.HasANR) :
    (G.survivalInput safe).HasANR := by
  intro y a
  obtain ⟨⟨v, F, tag⟩, rfl⟩ :=
    (survivalIndex (k := k) (states := states) (entries := entries)).surjective y
  rw [rowMass_survivalInput]
  refine (h v a).mono_index ?_
  have h1 : rewards ^ k ≤ (rewards + 2) ^ k := Nat.pow_le_pow_left (by omega) _
  have h2 : states ≤ survivalStates k states entries := by
    unfold survivalStates
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos k) (by omega))
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2

/-! ### Sizes -/

/-- Explicit size bound for the expansion, in terms of its dimensions and `G.gameSize` (which
bounds every reward literal and coefficient of `G`). For fixed `k` and unary `b` the dimensions
are polynomial in the input length. -/
theorem gameSize_publicInput_le (b : Fin k → ℕ) (m : Modes b) :
    (G.publicInput b m).gameSize ≤ (k + 3) * (1 + rewards + publicEntries k signals entries b) *
      (4 + publicStates k states signals b + publicActions actions b +
        publicStates k states signals b + rewards + publicEntries k signals entries b +
        G.precision + G.gameSize + G.gameSize) := by
  refine (G.publicInput b m).gameSize_le G.gameSize G.gameSize
    (fun r => G.reward_bitSize_le_gameSize r) (fun j => ?_)
  obtain ⟨⟨t, ⟨sv, mm⟩, nm⟩, rfl⟩ := (publicEntryIndex (entries := entries) b).surjective j
  rw [publicInput_entry]
  exact G.coeff_bitSize_le_gameSize t

/-- Explicit size bound for the survival expansion. The padded literals `j < rewards + 2` cost
at most `rewards + 4` bits each. -/
theorem gameSize_survivalInput_le (safe : Fin k → Fin states → Bool) :
    (G.survivalInput safe).gameSize ≤ (k + 3) * (1 + (rewards + 2) + survivalEntries k entries) *
      (4 + survivalStates k states entries + actions + signals + (rewards + 2) +
        survivalEntries k entries + G.precision + (rewards + 4) + G.gameSize) := by
  refine (G.survivalInput safe).gameSize_le (rewards + 4) G.gameSize (fun r => ?_) (fun j => ?_)
  · change InputNumber.bitSize (.binary (r.val : ℚ)) ≤ rewards + 4
    simp only [InputNumber.bitSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    have := size_le_self' r.val
    have : (1 : ℕ).size = 1 := by decide
    omega
  · obtain ⟨⟨t, F, tag⟩, rfl⟩ := (survivalEntryIndex (k := k) (entries := entries)).surjective j
    rw [survivalInput_entry]
    exact G.coeff_bitSize_le_gameSize t

end GameInput

/-! ### The public-memory searches (Corollary 8.2(2), Theorem 8.4, Corollary 8.5) -/

namespace PublicSearch

variable {k S A Sig R E : ℕ}

/-- One evaluator per initial public-mode vector. -/
abbrev Evaluator (b : Fin k → ℕ) (A Sig : ℕ) :=
  Modes b → ApproxSearch.Evaluator k (Fin A) (Fin Sig)

/-- The memory bound of the expanded games. -/
abbrev one (k : ℕ) : Fin k → ℕ := fun _ => 1

/-- `eval m` implements the §7.4 evaluator on the expanded game with initial modes `m`
(`inputs m`, representing `games m`), for one-mode profiles. For Corollary 8.2(2) and 8.5,
`inputs = G.publicInput b`; for Theorem 8.4, `inputs m = (G.publicInput b m).survivalInput
(G.publicSafe b safe)`. -/
def Implements {b : Fin k → ℕ} (inputs : Modes b → GameInput k S A Sig R E)
    (games : Modes b → Game k (Fin S) (Fin A) (Fin Sig)) (u u' : ℕ) (ε : ℚ)
    (eval : Evaluator b A Sig) : Prop :=
  ∀ m, ApproxSearch.Implements (inputs m) (games m) (one k) u u' ε (eval m)

section Nash

variable {b : Fin k → ℕ} (eval : Evaluator b A Sig) (ε : ℚ)

/-- The deviation oracle's yes-language: some player `i`, initial mode `m'` and `u'`-bit
represented one-mode strategy `τ` of the expansion improve player `i`'s estimate by more than
`7ε/3`. The deviation is evaluated from initial modes `Function.update m i m'`, so the
deviator chooses its own initial mode while the opponents' initial modes and rows are kept. -/
def NashRejects (u' : ℕ) (m : Modes b) (σ : FMProfile k (Fin A) (Fin Sig)) : Prop :=
  ∃ (i : Fin k) (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin Sig)), τ.IsUBitRepresented u' 1 ∧
    (7/3 : ℚ) * ε < eval (Function.update m i m') (Function.update σ i τ) i - eval m σ i

/-- An output: initial modes and a `u`-bit represented one-mode profile of the expansion that
the oracle does not reject. -/
def NashAccepts (u u' : ℕ) (m : Modes b) (σ : FMProfile k (Fin A) (Fin Sig)) : Prop :=
  FMProfile.IsUBitRepresented σ u (one k) ∧ ¬ NashRejects eval ε u' m σ

/-- Whether the search has an accepting guess. -/
def NashSucceeds (u u' : ℕ) : Prop := ∃ m σ, NashAccepts eval ε u u' m σ

end Nash

/-- Guess budget: the initial modes in binary plus the §7.4 profile budget on the expansion
with memory bound one. -/
def profileBits (b : Fin k → ℕ) (actions signals u : ℕ) : ℕ :=
  (∑ i, (1 + (b i).size)) + ApproxSearch.profileBits actions signals (one k) u

/-- Certificate budget: player index, its initial mode and a one-mode strategy. -/
def deviationBits (b : Fin k → ℕ) (actions signals u' : ℕ) : ℕ :=
  (∑ i, (1 + (b i).size)) + ApproxSearch.deviationBits actions signals (one k) u'

end PublicSearch

end FMS.FOR.ExFOR

end
