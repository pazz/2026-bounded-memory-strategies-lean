module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import FMS.Statements.Sec8.QuitBridge
public import FMS.Sec8.PublicQuitProof

/-!
# Corollary 8.5 for the encoded quitting game

Encode a quitting trace one stage at a time. Its public state determines the
signal vector, and its source state and action determine the encoded reward
label. Matching behavioural profiles therefore induce the same law under this
encoding, even when one player changes their policy and initial register.
-/

@[expose] public section

namespace FMS.Sec8.QuitBridge

open ObservedGame FOR.ExFOR FOR.ExFOR.GameInput FOR.ExFOR.QuitInput MeasureTheory
open Classical
noncomputable section

variable {k : ℕ} {b : Fin k → ℕ}
abbrev S (k : ℕ) := Finset (Fin k)
abbrev X := PublicQuitProof.X
abbrev QX (b : Fin k → ℕ) := S k × Modes b
abbrev EX (b : Fin k → ℕ) := X k × Modes b
abbrev QA (b : Fin k → ℕ) (j : Fin k) := Bool × Fin (b j)
abbrev EA (b : Fin k → ℕ) (j : Fin k) := Fin 2 × Fin (b j)
variable {r : {s : S k // s.Nonempty} → Fin k → ℚ}
  {gm : Game k (Fin (2^k)) (Fin 2) (Fin (2^k))}
abbrev Label (g : Game k (Fin (2^k)) (Fin 2) (Fin (2^k))) := PublicQuitProof.Lb g

def sc (s : S k) := code fun i => if i ∈ s then 1 else 0
def obs (s : S k) : X k := (sc s, fun _ => sc s)
def encX (x : QX b) : EX b := (obs x.1, x.2)
def decX (x : EX b) : QX b := (stopSet x.1.1, x.2)
def enc {j} (a : QA b j) : EA b j := (if a.1 then 1 else 0, a.2)
def dec {j} (a : EA b j) : QA b j := (decide (a.1 = 1), a.2)

@[simp] theorem dec_enc {j} (a : QA b j) : dec (enc a) = a := by
  rcases a with ⟨_ | _, m⟩ <;> rfl
@[simp] theorem enc_dec {j} (a : EA b j) : enc (dec a) = a := by
  rcases a with ⟨a,m⟩
  fin_cases a <;> rfl
@[simp] theorem stop_sc (s : S k) : stopSet (sc s) = s := by
  ext i
  simp [sc, stopSet, QuitInput.code]
@[simp] theorem dec_encX (x : QX b) : decX (encX x) = x := by simp [encX, decX, obs]

def rows (p : PublicRows (X k) (fun _ => Fin 2) b) :
    PublicRows (S k) (fun _ => Bool) b :=
  ⟨fun i s m => (p.act i (obs s) m).image fun a => decide (a = 1),
   fun i s m a => p.up i (obs s) m (if a then 1 else 0)⟩

theorem rows_pair (p : PublicRows (X k) (fun _ => Fin 2) b) (i) (x : QX b) :
    ((rows p).paired i x).image enc = p.paired i (encX x) := by
  rcases x with ⟨s,m⟩
  simp only [rows, PublicRows.paired, encX, Distr.image_mix, Distr.mix_image]
  congr 1
  funext a
  rw [Function.comp_apply, Distr.image_image]
  fin_cases a <;> rfl

variable (hr : (quitInput r).Represents gm)

def lab (s : S k) (a : ∀ j, QA b j) : Label gm :=
  Sec6.entryRewards hr (entryIndex (sc s, fun j => (enc (a j)).1))

def encStage (v : QX b × (∀ j, QA b j) × Unit) :
    EX b × (∀ j, EA b j) × Label gm :=
  (encX v.1, fun j => enc (v.2.1 j), lab hr v.1.1 v.2.1)

def decStage (v : EX b × (∀ j, EA b j) × Label gm) :
    QX b × (∀ j, QA b j) × Unit := (decX v.1, fun j => dec (v.2.1 j), ())

@[simp] theorem dec_encStage (v : QX b × (∀ j, QA b j) × Unit) :
    decStage (encStage hr v) = v := by simp [decStage, encStage]

/-- Policies agree on all histories obtained by encoding completed quitting stages. -/
def Match (P : Profile (QX b) (QA b) Unit) (R : Profile (EX b) (EA b) (Label gm)) :=
  ∀ i h x, (P i h x).image enc = R i (h.map (encStage hr)) (encX x)

def target (s : S k) (a : ∀ j, QA b j) : QX b :=
  (if s = ∅ then QuitRewards.stoppers (fun j => (a j).1) else s, fun j => (a j).2)

theorem sc_stoppers (a : ∀ j, QA b j) :
    sc (QuitRewards.stoppers fun j => (a j).1) = QuitInput.code (fun j => (enc (a j)).1) := by
  apply congrArg QuitInput.code
  funext j
  simp [QuitRewards.stoppers, enc]

theorem enc_trans (init : Modes b) (x : QX b) (a : ∀ j, QA b j) :
    (gm.asObserved.withPublicModes b init).trans (encX x) (fun j => enc (a j)) =
      Distr.dirac (lab hr x.1 a, encX (target x.1 a)) := by
  simp only [withPublicModes, Game.asObserved, encX, obs, PublicQuitProof.trans_dirac hr,
    Distr.image_dirac]
  congr 1
  simp only [lab, quitInput, Equiv.symm_apply_apply, target, stop_sc]
  by_cases hs : x.1 = ∅
  · simp [hs, sc_stoppers]
    rfl
  · simp [hs, Finset.nonempty_iff_ne_empty.mpr hs, enc]

def encNode (s : S k) (y : Node (QX b) (QA b) Unit) : Node (EX b) (EA b) (Label gm) :=
  (encX y.1, y.2.map fun al => (fun j => enc (al.1 j), lab hr s al.1))

/-- Node `t` carries the preceding stage’s label. At time zero the initial node has none. -/
def encodeTrace (ω : Trace (QX b) (QA b) Unit) (t : ℕ) :=
  encNode hr (ω (t-1)).1.1 (ω t)

theorem adapted : ∀ t (ω ω' : Trace (QX b) (QA b) Unit),
    (∀ u ≤ t, ω u = ω' u) → encodeTrace hr ω t = encodeTrace hr ω' t := by
  intro t ω ω' h
  simp only [encodeTrace, h t le_rfl, h (t-1) (Nat.sub_le ..)]

theorem past_encode (ω : Trace (QX b) (QA b) Unit) (n : ℕ)
    (hh : ∀ t < n, ∃ al, (ω (t+1)).2 = some al) :
    pastOf n (encodeTrace hr ω) = (pastOf n ω).map (encStage hr) := by
  induction n with
  | zero => simp [pastOf]
  | succ n ih =>
    obtain ⟨al,ha⟩ := hh n n.lt_succ_self
    have he : (encodeTrace hr ω (n+1)).2 =
        some (fun j => enc (al.1 j), lab hr (ω n).1.1 al.1) := by simp [encodeTrace, encNode, ha]
    rw [Stay.pastOf_succ ha, Stay.pastOf_succ he, ih (fun t ht => hh t (by omega))]
    simp [encStage, encodeTrace, encNode]

theorem next_encode (init : Modes b) (P : Profile (QX b) (QA b) Unit)
    (R : Profile (EX b) (EA b) (Label gm)) (hp : Match hr P R)
    (h : Past (QX b) (QA b) Unit) (x : QX b) :
    (((QuitRewards.game.withPublicModes b init).next P h x).image (encNode hr x.1)) =
      (gm.asObserved.withPublicModes b init).next R (h.map (encStage hr)) (encX x) := by
  unfold Match at hp
  simp only [next, ← hp, ← Stay.independent_image, Distr.mix_image, Distr.image_mix]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [enc_trans hr init x a]
  simp [withPublicModes, QuitRewards.game, Distr.image_dirac, target, encNode]

include hr in
theorem start_enc : gm.asObserved.start = obs (∅ : S k) := by
  change (gm.s₀, gm.sig₀) = _
  rw [hr.1, hr.2.1]
  simp [quitInput, obs, sc]

theorem law_encode (init m : Modes b) (P : Profile (QX b) (QA b) Unit)
    (R : Profile (EX b) (EA b) (Label gm)) (hp : Match hr P R) :
    ((QuitRewards.game.withPublicModes b init).playLaw P (∅,m)).map (encodeTrace hr) =
    (gm.asObserved.withPublicModes b init).playLaw R (gm.asObserved.start,m) := by
  let G := QuitRewards.game.withPublicModes b init
  let H := gm.asObserved.withPublicModes b init
  rw [playLaw_eq, playLaw_eq]
  apply Traj.map_trajMeasure_of_adapted _ (G.stageD P) _ (G.historyKernel_eq P)
    _ (H.stageD R) _ (H.historyKernel_eq R) _ (adapted hr)
  · intro y
    rw [Finset.sum_eq_single (((∅,m),none) : Node (QX b) (QA b) Unit)]
    · simp [encodeTrace, encNode, encX, start_enc hr, Distr.dirac_apply, eq_comm]
    · intro z _ hz
      simp [Distr.dirac_apply, hz]
    · simp
  · intro n ω hg y
    rw [G.stageD_frestrictLe, H.stageD_frestrictLe, past_encode hr ω n (fun t ht => by
      obtain ⟨a,l,ha,-⟩ := Quit.next_pos G P (Quit.good_succ G P (∅,m) hg t ht)
      exact ⟨_,ha⟩)]
    have he := next_encode hr init P R hp (pastOf n ω) (ω n).1
    rw [← show encX (ω n).1 = (encodeTrace hr ω n).1 from rfl, ← he]
    simp [Distr.image_apply, encodeTrace, G]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> rfl

open Filter Quit
open scoped Topology
private theorem mean_of_eventually_constant {f : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (h : ∀ t ≥ N, f t = c) :
    liminf (fun n => (∑ t ∈ Finset.range n, f t) / (n : ℝ)) atTop = c := by
  have ht : Tendsto f atTop (𝓝 c) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun t ht => (h t ht).symm)
  simpa only [div_eq_inv_mul] using ht.cesaro.liminf_eq

theorem lab_val (s : S k) (a : ∀ j, QA b j) (i : Fin k) :
    (lab hr s a i : ℚ) = if h : s.Nonempty then r ⟨s,h⟩ i else 0 := by
  change ((quitInput r).reward (((quitInput r).entry (entryIndex (sc s, _))).reward i)).value = _
  simp only [quitInput, Equiv.symm_apply_apply, stop_sc]
  split <;> simp_all [InputNumber.value, QuitInput.rewardIndex]

theorem expected_match (init m : Modes b) (P : Profile (QX b) (QA b) Unit)
    (R : Profile (EX b) (EA b) (Label gm)) (h : Match hr P R) (i : Fin k) :
    (gm.asObserved.withPublicModes b init).expected R (gm.asObserved.start,m)
      (meanObjective fun w => ((w i : ℚ) : ℝ)) =
    (QuitRewards.game.withPublicModes b init).expected P (∅,m)
      (fun ω => QuitRewards.objective (fun s j => (r s j : ℝ)) i (Statements.forgetModes ω)) := by
  unfold expected
  rw [← law_encode hr init m P R h, integral_map
    (Traj.measurable_of_adapted _ (((∅,m),none) : Node (QX b) (QA b) Unit) (adapted hr)).aemeasurable
    (measurable_meanObjective _).aestronglyMeasurable]
  let G := QuitRewards.game.withPublicModes b init
  apply integral_congr_ae
  filter_upwards [ae_good' G P (∅,m)] with ω hg
  let path := fun t => (ω t).1.1
  have step (t : ℕ) :
      ((path t).Nonempty → path (t+1) = path t) ∧
      rewardAt (fun l : Label gm => ((l i : ℚ) : ℝ)) (encodeTrace hr ω) t =
        if h : (path t).Nonempty then (r ⟨path t,h⟩ i : ℝ) else 0 := by
    obtain ⟨a,l,ha,-,ht⟩ := next_pos G P (good_succ G P (∅,m) (hg (t+1)) t t.lt_succ_self)
    constructor
    · intro hs
      simp only [G, withPublicModes, QuitRewards.game, Distr.image_dirac, Distr.dirac_apply] at ht
      have hn : (ω t).1.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hs
      rw [ite_eq_right hn] at ht
      split at ht
      next he =>
        have hx := congrArg (fun z : Unit × QX b => z.2.1) he
        simpa [path, Finset.nonempty_iff_ne_empty.mp hs] using hx
      next => linarith
    · by_cases hs : (ω t).1.1.Nonempty <;> simp [rewardAt, encodeTrace, encNode, ha, lab_val, path, hs]
  rw [objective_eq_Ob]
  change _ = Ob (fun s j => (r s j : ℝ)) i path
  by_cases hs : ∃ t, (path t).Nonempty
  · let n := Nat.find hs
    have hn : (path n).Nonempty := Nat.find_spec hs
    have stay (t : ℕ) (ht : n ≤ t) : path t = path n := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => exact ((step t).1 (ih.symm ▸ hn)).trans ih
    rw [Ob_eq_of_first _ _ path n hn (fun _ ht => Nat.find_min hs ht)]
    apply mean_of_eventually_constant (N := n)
    intro t ht
    rw [(step t).2]
    simp [stay t ht, hn]
  · rw [Ob, dite_eq_right hs]
    apply mean_of_eventually_constant (N := 0)
    intro t _
    rw [(step t).2, dite_eq_right (fun h => hs ⟨t,h⟩)]

end
end FMS.Sec8.QuitBridge

namespace FMS.Sec8
open ObservedGame QuitBridge
theorem corollary_8_5_bridge : Statements.corollary_8_5_bridge_stmt := by
  classical
  intro k r gm hr b init p ε
  dsimp only
  let P := stationaryProfile (L := Unit) (rows p).paired
  let R := stationaryProfile (L := Label gm) p.paired
  have base : Match hr P R := fun i _ x => rows_pair p i x
  have upd (i : Fin k) (q : Policy (QX b) (QA b) Unit i)
      (d : Policy (EX b) (EA b) (Label gm) i)
      (hd : ∀ h x, (q h x).image enc = d (h.map (encStage hr)) (encX x)) :
      Match hr (Function.update P i q) (Function.update R i d) := by
    intro j h x
    by_cases he : j = i
    · subst j
      simpa using hd h x
    · simpa [Function.update_of_ne he] using base j h x
  have start : (gm.asObserved.withPublicModes b init).start = (gm.asObserved.start, init) := rfl
  constructor
  · intro ne i m hm q hq
    let d : Policy (EX b) (EA b) (Label gm) i := fun h x =>
      (q (h.map decStage) (decX x)).image enc
    have hd := upd i q d (by simp [d, List.map_map, Function.comp_def])
    have hh := ne i m hm d (Set.mem_univ _)
    rw [expected_match hr init _ _ _ hd i, start, expected_match hr init init _ _ base i] at hh
    exact hh
  · intro ne i m hm d hd
    let q : Policy (QX b) (QA b) Unit i := fun h x =>
      (d (h.map (encStage hr)) (encX x)).image dec
    have hq := upd i q d (by simp [q, Distr.image_image, Function.comp_def, Stay.image_id'])
    rw [expected_match hr init _ _ _ hq i, start, expected_match hr init init _ _ base i]
    exact ne i m hm q (Set.mem_univ _)
end FMS.Sec8
end
