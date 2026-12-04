module

public import FMS.Sec8.ZeroSumDiscount

/-!
# The absorbing game of Corollary 8.6 with a fresh initial signal

Corollary 8.6 runs the search on `GameInput.discountInputFresh G Q`: the absorbing
table of `GameInput.discountInput G Q` with its signals embedded into `Fin (signals + 1)` by
`Fin.castSucc` and the last code `Fin.last signals` reserved for stage 0. This file reduces the
fresh game to the absorbing game with the original alphabet, whose payoff is computed in
`FMS/Sec8/ZeroSumDiscount.lean`.

* `encPast`, `encSig`, `encStrat`: a personal history of the original alphabet read in the fresh
  one (its stage-0 signal becomes `Fin.last`, every later signal is embedded). A strategy `τ` of
  the fresh game is read as the strategy `encStrat τ` of the original alphabet.
* `playMeasure_fresh`: if a game `h'` over `Fin (m + 1)` has the transitions of `h` with embedded
  signals and the fresh initial signal, its play measure under `ρ` is the image of the play
  measure of `h` under `encProfile ρ` (Ionescu–Tulcea images, `Traj.map_trajMeasure_of_nodewise`).
* `discount_playPayoff_fresh`: for every behavioural profile `ρ` of the fresh game, its payoff is
  the expected normalised `λ`-discounted reward of `encProfile ρ` in `game`.
* `gameSize_discountInputFresh_le'`: a polynomial size bound for two players.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open MeasureTheory ProbabilityTheory
open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-! ### Histories of the original alphabet in the fresh alphabet -/

section Enc

variable {A : Type*} [Fintype A] {m : ℕ}

/-- The current signal in the fresh alphabet: the reserved code at stage 0, else embedded. -/
def encSig (p : PersonalPast A (Fin m)) (x : Fin m) : Fin (m + 1) :=
  if p = [] then Fin.last m else x.castSucc

/-- A personal history in the fresh alphabet: the stage-0 signal becomes the reserved code. -/
def encPast : PersonalPast A (Fin m) → PersonalPast A (Fin (m + 1))
  | [] => []
  | e :: rest => (Fin.last m, e.2) :: rest.map fun e => (e.1.castSucc, e.2)

/-- A strategy of the fresh alphabet read on histories of the original alphabet. -/
def encStrat (τ : HistoryStrategy A (Fin (m + 1))) : HistoryStrategy A (Fin m) :=
  fun p x => τ (encPast p) (encSig p x)

/-- A profile of the fresh alphabet read on histories of the original alphabet. -/
def encProfile {k : ℕ} (ρ : HistoryProfile k A (Fin (m + 1))) : HistoryProfile k A (Fin m) :=
  fun i => encStrat (ρ i)

theorem encPast_append (l : PersonalPast A (Fin m)) (x : Fin m) (a : A) :
    encPast (l ++ [(x, a)]) = encPast l ++ [(encSig l x, a)] := by
  cases l with
  | nil => simp [encPast, encSig]
  | cons e rest => simp [encPast, encSig]

theorem encProfile_pair (τ η : HistoryStrategy A (Fin (m + 1))) :
    encProfile ![τ, η] = ![encStrat τ, encStrat η] := by
  funext i; fin_cases i <;> rfl

end Enc

/-! ### Games with a fresh initial signal -/

section Fresh

variable {k : ℕ} {S A : Type*} [Fintype S] [Fintype A] {m : ℕ}

/-- The game `h` with transition kernel `T` over the fresh alphabet and the reserved initial
signal. -/
abbrev freshGame (h : Game k S A (Fin m))
    (T : S → (Fin k → A) → Distr ((Fin k → h.rewards) × (Fin k → Fin (m + 1)) × S)) :
    Game k S A (Fin (m + 1)) :=
  ⟨h.rewards, T, h.s₀, fun _ => Fin.last m⟩

variable (h : Game k S A (Fin m))
  (T : S → (Fin k → A) → Distr ((Fin k → h.rewards) × (Fin k → Fin (m + 1)) × S))

/-- A stage of `h` read in the fresh alphabet. -/
def recodeStep (x : h.Step) : (freshGame h T).Step :=
  show (Fin k → A) × (Fin k → h.rewards) × (Fin k → Fin (m + 1)) × S from
    (x.1, x.2.1, fun i => (x.2.2.1 i).castSucc, x.2.2.2)

theorem recodeStep_injective : Function.Injective (recodeStep h T) := by
  intro x y hxy
  have e : ((x.1, x.2.1, fun i => (x.2.2.1 i).castSucc, x.2.2.2) :
      (Fin k → A) × (Fin k → h.rewards) × (Fin k → Fin (m + 1)) × S) =
      (y.1, y.2.1, fun i => (y.2.2.1 i).castSucc, y.2.2.2) := hxy
  simp only [Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3, h4⟩ := e
  have h3' : x.2.2.1 = y.2.2.1 := funext fun i => Fin.castSucc_injective _ (congrFun h3 i)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3' h4))

/-- A play of `h` read in the fresh alphabet. -/
def recodePlay (ω : ℕ → h.Step) : ℕ → (freshGame h T).Step := fun n => recodeStep h T (ω n)

theorem measurable_recodePlay : Measurable (recodePlay h T) :=
  measurable_pi_iff.2 fun n =>
    (measurable_of_countable (recodeStep h T)).comp (measurable_pi_apply n)

theorem playState_recode (ω : ℕ → h.Step) :
    ∀ n, (freshGame h T).playState (recodePlay h T ω) n = h.playState ω n
  | 0 => rfl
  | _ + 1 => rfl

theorem playPast_succ_ne_nil (ω : ℕ → h.Step) (n : ℕ) (i : Fin k) :
    h.playPast ω (n + 1) i ≠ [] := by
  simp [Game.playPast]

theorem playSig_recode (ω : ℕ → h.Step) (n : ℕ) :
    (freshGame h T).playSig (recodePlay h T ω) n =
      fun i => encSig (h.playPast ω n i) (h.playSig ω n i) := by
  funext i
  cases n with
  | zero => simp [encSig, Game.playSig, Game.playPast]
  | succ n =>
    rw [encSig, ite_eq_right (playPast_succ_ne_nil h ω n i)]
    rfl

theorem playPast_recode (ω : ℕ → h.Step) :
    ∀ n, (freshGame h T).playPast (recodePlay h T ω) n = fun i => encPast (h.playPast ω n i)
  | 0 => by funext i; rfl
  | n + 1 => by
    funext i
    have ih := congrFun (playPast_recode ω n) i
    have hs := congrFun (playSig_recode h T ω n) i
    simp only [Game.playPast] at ih ⊢
    rw [ih, hs, encPast_append]
    rfl

variable {h T}
variable (hT1 : ∀ v a c (t : Fin k → Fin m) v',
    T v a (c, (fun i => (t i).castSucc), v') = h.trans v a (c, t, v'))
  (hT0 : ∀ v a c (t' : Fin k → Fin (m + 1)) v',
    (∀ t : Fin k → Fin m, t' ≠ fun i => (t i).castSucc) → T v a (c, t', v') = 0)

open Classical in
include hT1 hT0 in
/-- One stage of `h`, read in the fresh alphabet. -/
theorem sum_recode_step (ρ : HistoryProfile k A (Fin (m + 1))) (v : S) (s : Fin k → Fin m)
    (p : Fin k → PersonalPast A (Fin m)) (y : (freshGame h T).Step) :
    ∑ x, (if recodeStep h T x = y then h.stepDistr (encProfile ρ) v s p x else 0) =
      (freshGame h T).stepDistr ρ v (fun i => encSig (p i) (s i)) (fun i => encPast (p i)) y := by
  classical
  by_cases hy : ∃ x, recodeStep h T x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Finset.sum_eq_single x (fun x' _ hx' => ite_eq_right fun e => hx' (recodeStep_injective h T e))
      (by simp), ite_eq_left rfl, Game.stepDistr_apply, Game.stepDistr_apply]
    change _ * h.trans v x.1 (x.2.1, x.2.2.1, x.2.2.2) =
      _ * T v x.1 (x.2.1, (fun i => (x.2.2.1 i).castSucc), x.2.2.2)
    rw [hT1]
    rfl
  · rw [Finset.sum_eq_zero fun x _ => ite_eq_right fun e => hy ⟨x, e⟩, Game.stepDistr_apply]
    change 0 = _ * T v y.1 (y.2.1, y.2.2.1, y.2.2.2)
    rw [hT0 _ _ _ _ _ fun t ht => hy ⟨(y.1, y.2.1, t, y.2.2.2), ?_⟩, mul_zero]
    change ((y.1, y.2.1, fun i => (t i).castSucc, y.2.2.2) :
      (Fin k → A) × (Fin k → h.rewards) × (Fin k → Fin (m + 1)) × S) = y
    rw [← ht]
    rfl

include hT1 hT0 in
/-- **Fresh initial signal.** The play measure of the fresh game is the image of the play
measure of `h` under the read profile. -/
theorem playMeasure_fresh (ρ : HistoryProfile k A (Fin (m + 1))) :
    (freshGame h T).playMeasure ρ = (h.playMeasure (encProfile ρ)).map (recodePlay h T) := by
  classical
  symm
  unfold Game.playMeasure
  refine FMS.Sec8.Traj.map_trajMeasure_of_nodewise
    (h.stepDistr (encProfile ρ) h.s₀ h.sig₀ (fun _ => []))
    (fun n z => h.stepDistr (encProfile ρ) (h.playState (Game.extendHist z) (n + 1))
      (h.playSig (Game.extendHist z) (n + 1)) (h.playPast (Game.extendHist z) (n + 1)))
    (h.stageKernel (encProfile ρ)) (fun n z => by
      simp only [Game.stageKernel, Kernel.ofFunOfCountable, Kernel.coe_mk])
    ((freshGame h T).stepDistr ρ (freshGame h T).s₀ (freshGame h T).sig₀ (fun _ => []))
    (fun n z => (freshGame h T).stepDistr ρ
      ((freshGame h T).playState (Game.extendHist z) (n + 1))
      ((freshGame h T).playSig (Game.extendHist z) (n + 1))
      ((freshGame h T).playPast (Game.extendHist z) (n + 1)))
    ((freshGame h T).stageKernel ρ) (fun n z => by
      simp only [Game.stageKernel, Kernel.ofFunOfCountable, Kernel.coe_mk])
    (recodeStep h T) (fun y => ?_) (fun n ω _ y => ?_)
  · have := sum_recode_step hT1 hT0 ρ h.s₀ h.sig₀ (fun _ => []) y
    exact this
  · have e : Game.extendHist (fun i : Finset.Iic n => recodeStep h T (ω i)) =
        recodePlay h T (Game.extendHist (Preorder.frestrictLe n ω)) := rfl
    rw [e, playState_recode, playSig_recode, playPast_recode]
    exact sum_recode_step hT1 hT0 ρ _ _ _ y

include hT1 hT0 in
/-- The payoff of the fresh game is the payoff of `h` under the read profile. -/
theorem playPayoff_fresh (ρ : HistoryProfile k A (Fin (m + 1))) (j : Fin k) :
    (freshGame h T).playPayoff ρ j = h.playPayoff (encProfile ρ) j := by
  unfold Game.playPayoff Game.playExpectedObjective
  rw [playMeasure_fresh hT1 hT0 ρ, integral_map (measurable_recodePlay h T).aemeasurable
    ((freshGame h T).measurable_LMP j).aestronglyMeasurable]
  rfl

end Fresh

/-! ### The absorbing game with a fresh initial signal -/

variable {k states actions signals rewards entries : ℕ}

theorem discountInputFresh_reward (G : GameInput k states actions signals rewards entries)
    (Q : ℕ) : (G.discountInputFresh Q).reward = G.reward := rfl

theorem discountInputFresh_precision (G : GameInput k states actions signals rewards entries)
    (Q : ℕ) : (G.discountInputFresh Q).precision = G.precision := rfl

/-- **Payoff of the absorbing game with a fresh initial signal.** For every behavioural profile
`ρ` of the represented game, its payoff is the expected normalised `λ`-discounted reward of the
read profile `encProfile ρ` in `game`. -/
theorem discount_playPayoff_fresh (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (h' : Game k (Fin (states + entries)) (Fin actions) (Fin (signals + 1))) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH' : (G.discountInputFresh Q).Represents h')
    (ρ : HistoryProfile k (Fin actions) (Fin (signals + 1))) (j : Fin k) :
    h'.playPayoff ρ j =
      game.playExpectedObjective (discPlay game (discountHazard Q) j) (encProfile ρ) := by
  classical
  obtain ⟨h, hH⟩ := (G.discountInput Q).exists_represents (valid_discountInput G Q hv)
  rw [← discount_playPayoff G game h Q hv hRep hH]
  obtain ⟨R, T, s0, sg0⟩ := h'
  have hR : R = h.rewards := by
    ext q
    rw [hH'.2.2.1 q, hH.2.2.1 q]
    rfl
  subst hR
  have hs : s0 = h.s₀ := by rw [hH.1]; exact hH'.1
  have hsg : sg0 = fun _ => Fin.last signals := hH'.2.1
  subst hs hsg
  have hsig : ∀ s t : Fin k → Fin signals,
      ((fun i => (s i).castSucc) = fun i => (t i).castSucc) ↔ s = t :=
    fun s t => ⟨fun e => funext fun i => Fin.castSucc_injective _ (congrFun e i),
      fun e => e ▸ rfl⟩
  refine playPayoff_fresh (h := h) (T := T) (fun v a c t v' => ?_) (fun v a c t' v' ht' => ?_) ρ j
  · have h1 := Sec6.trans_eq_table hH' v a c (fun i => (t i).castSucc) v'
    change T _ _ _ = _ at h1
    rw [h1, Sec6.trans_eq_table hH]
    refine Finset.sum_congr rfl fun e _ => if_congr ?_ rfl rfl
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hsig _ _) Iff.rfl))
  · have h1 := Sec6.trans_eq_table hH' v a c t' v'
    change T _ _ _ = _ at h1
    rw [h1]
    push_cast
    refine Finset.sum_eq_zero fun e _ => ite_eq_right fun hc => ht' _ hc.2.2.1.symm

/-- Size of the absorbing game with a fresh initial signal for two players. -/
theorem gameSize_discountInputFresh_le' (G : GameInput 2 states actions signals rewards entries)
    (Q : ℕ) : (G.discountInputFresh Q).gameSize + 1 ≤ 1024 * (G.gameSize + Q + 1) ^ 6 := by
  have h := G.gameSize_discountInputFresh_le Q
  obtain ⟨hs, ha, hsg, hr, he, hp, -⟩ := G.dims_le_gameSize
  set g := G.gameSize
  set X := g + Q + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hgX : g ≤ X := by omega
  have hQX : Q ≤ X := by omega
  have hX3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) _
  have hDE : discountEntries 2 actions entries ≤ 3 * X ^ 3 := by
    have : entries * actions ^ 2 ≤ X * X ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have e : X * X ^ 2 = X ^ 3 := by ring
    unfold discountEntries; omega
  have hf1 : 1 + rewards + discountEntries 2 actions entries ≤ 5 * X ^ 3 := by omega
  have hf2 : 4 + (states + entries) + actions + (signals + 1) + rewards +
      discountEntries 2 actions entries + G.precision + g + (2 * g + Q + 3) ≤ 30 * X ^ 3 := by
    omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hf1) hf2
  have e : 5 * (5 * X ^ 3) * (30 * X ^ 3) = 750 * X ^ 6 := by ring
  have h6 : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ hX1
  have e5 : (2 + 3 : ℕ) = 5 := rfl
  rw [e5] at h
  omega

end FMS.Sec8.ZeroSum

end
