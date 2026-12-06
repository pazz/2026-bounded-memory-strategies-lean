module

public import FMS.Statements.Sec4.SimpleIrredundant
public import FMS.Sec4.Irredundant
public import FMS.Sec4.CompleteSize
public import FMS.Defs.SimpleReachabilityReward
public import FMS.Defs.SimpleIrredundantInput

@[expose] public section

namespace FMS.ReachabilityGame

open Sec4

/-- Relabelling all three alphabets preserves simplicity. -/
theorem IsSimpleArena.relabel {k : ℕ} {S A Sig S' A' Sig' : Type*}
    [Fintype S] [Fintype A] [Fintype Sig] [DecidableEq S] [DecidableEq Sig]
    [Fintype S'] [Fintype A'] [Fintype Sig'] [DecidableEq S'] [DecidableEq Sig']
    {G : ReachabilityGame k S A Sig} (hG : G.IsSimpleArena)
    (eS : S ≃ S') (eA : A ≃ A') (eSig : Sig ≃ Sig') :
    (G.relabel eS eA eSig).IsSimpleArena := by
  obtain ⟨hk, ht, hg, ⟨U, i, sig, hsize, hinit⟩, hd⟩ := hG
  refine ⟨hk, ?_, isAcyclicExceptAbsorbing_relabel G eS eA eSig hg,
    ⟨U.map eS.toEmbedding, i, fun s => eSig ∘ sig (eS.symm s), by simpa using hsize, ?_⟩, ?_⟩
  · intro s
    obtain ⟨j, hj⟩ := ht (eS.symm s)
    refine ⟨j, fun a a' he => Distr.ext (fun o => ?_)⟩
    rw [relabel_trans, relabel_trans, hj (eA.symm ∘ a) (eA.symm ∘ a') (congrArg eA.symm he)]
  · intro a o
    rw [relabel_trans]
    change G.trans (eS.symm (eS G.s₀)) _ _ = _
    rw [eS.symm_apply_apply, hinit]
    have hmem : eS.symm o.2 ∈ U ↔ o.2 ∈ U.map eS.toEmbedding := by
      simp
    have hsig : eSig.symm ∘ o.1 = sig (eS.symm o.2) ↔
        o.1 = eSig ∘ sig (eS.symm o.2) := by
      constructor <;> intro h <;> funext j
      · simpa using congrArg eSig (congrFun h j)
      · simpa using congrArg eSig.symm (congrFun h j)
    simp only [hmem, hsig, Finset.card_map]
  · intro s hs a
    have hs₀ : eS.symm s ≠ G.s₀ := fun he => hs (by simpa [ReachabilityGame.relabel] using congrArg eS he)
    obtain ⟨o, ho⟩ := hd (eS.symm s) hs₀ (eA.symm ∘ a)
    refine ⟨(eSig ∘ o.1, eS o.2), ?_⟩
    rw [relabel_trans]
    simpa [Function.comp_def] using ho

end FMS.ReachabilityGame

namespace FMS.SimpleIrredundant

open Statements.IrredundantLB Sec4 ReachabilityGame

variable {n m k : ℕ} [NeZero m] (φ : DNF n m)

omit [NeZero m] in
private theorem card_draw (i : ℕ) (hi : m = 2 ^ i) : m * (2 * m) = 2 ^ (2 * i + 1) := by
  rw [hi, pow_succ, Nat.mul_comm 2 i, pow_mul]
  ring

private theorem initial_injective : Function.Injective (initial : Fin (m * (2 * m)) → State n m k) := by
  intro x y h
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact (State.initQ.inj h).2.1
  · exact (State.initQ.inj h).1

private theorem attach_erase (s : State n m k) : attach s.sample s.erase = s := by
  cases s <;> rfl

private theorem depth_erase_attach (r : Fin (2 * m)) (s : IRState n m k) :
    depth (attach r s).erase = depth s := by
  cases s <;> rfl

private theorem trans_start (a : Fin 2 → Bool) :
    (game φ k).trans .start a = uniformImage (fun q => (initial q : State n m k).emit) := by
  simp [game]

private theorem trans_det {s : State n m k} (hs : s ≠ .start) (a : Fin 2 → Bool) :
    (game φ k).trans s a = Distr.dirac (step φ s a).emit := by
  simp [game, hs]

theorem isTurnBased : (game φ k).IsTurnBased := by
  intro s
  cases s with
  | start => exact ⟨0, fun _ _ _ => by simp [game]⟩
  | top | bot | g => exact ⟨0, fun _ _ _ => by simp [game, step, State.erase, irStep, botOne,
      State.sample, attach]⟩
  | initQ | evalQ => exact ⟨1, fun _ _ h => by simp [game, step, State.erase, irStep, h]⟩
  | select => exact ⟨0, fun _ _ h => by simp [game, step, State.erase, irStep, h]⟩

private theorem absorbing_top : (game φ k).IsAbsorbing .top := by
  intro a o hp
  rw [trans_det φ (by simp)] at hp
  rw [dirac_pos _ _ hp]
  rfl

private theorem absorbing_bot : (game φ k).IsAbsorbing .bot := by
  intro a o hp
  rw [trans_det φ (by simp)] at hp
  rw [dirac_pos _ _ hp]
  rfl

private theorem edge_depth {s t : State n m k} (h : (game φ k).SimpleSupportEdge s t) :
    (game φ k).IsAbsorbing s ∧ t = s ∧ depth s.erase = 0 ∨ depth t.erase < depth s.erase := by
  obtain ⟨a, o, ho, rfl⟩ := h
  cases s with
  | start =>
    rw [trans_start] at ho
    obtain ⟨q, rfl⟩ := uniformImage_pos _ _ ho
    right
    simp only [initial, State.emit, State.erase, depth]
    omega
  | g r =>
    rw [trans_det φ (by simp)] at ho
    rw [dirac_pos _ _ ho]
    right
    by_cases hr : r = 0 <;> simp [step, hr, State.emit, State.erase, depth, botOne]
  | top => exact Or.inl ⟨absorbing_top φ, absorbing_top φ a o ho, rfl⟩
  | bot => exact Or.inl ⟨absorbing_bot φ, absorbing_bot φ a o ho, rfl⟩
  | initQ | evalQ | select =>
    rw [trans_det φ (by simp)] at ho
    rw [dirac_pos _ _ ho]
    right
    simp only [State.emit, step, depth_erase_attach]
    apply depth_irStep
    all_goals simp [State.erase]

private theorem absorbedFrom_of_depth (N : ℕ) (s : State n m k) (hs : depth s.erase ≤ N) :
    (game φ k).AbsorbedFrom N s := by
  induction N generalizing s with
  | zero =>
    cases s with
    | top => exact absorbing_top φ
    | bot => exact absorbing_bot φ
    | start | g => simp [depth, State.erase] at hs
    | initQ | evalQ | select =>
      simp [depth, State.erase, dSel] at hs
  | succ N ih =>
    intro a o ho
    rcases edge_depth φ ⟨a, o, ho, rfl⟩ with ⟨_, he, hz⟩ | h
    · exact ih _ (by rw [he, hz]; exact Nat.zero_le _)
    · exact ih _ (by omega)

theorem absorbed : (game φ k).IsAbsorbedWithin (depth (IRState.start : IRState n m k)) :=
  absorbedFrom_of_depth φ _ _ le_rfl

theorem isSimpleArena (i : ℕ) (hi : m = 2 ^ i) : (game φ k).IsSimpleArena := by
  refine ⟨Or.inr rfl, isTurnBased φ, ?_, ?_, ?_⟩
  · intro s hc
    obtain ⟨t, he, ht⟩ := Relation.TransGen.head'_iff.mp hc
    rcases edge_depth φ he with ⟨ha, _, _⟩ | hlt
    · exact ha
    · have hle : depth s.erase ≤ depth t.erase := by
        clear hc he hlt
        induction ht with
        | refl => exact le_rfl
        | tail _ he ih =>
          rcases edge_depth φ he with ⟨_, heq, _⟩ | h
          · simpa only [heq] using ih
          · exact h.le.trans ih
      omega
  · refine ⟨Finset.univ.image initial, 2 * i + 1, fun s => s.erase.sig, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ initial_injective, Finset.card_univ, Fintype.card_fin]
      exact card_draw i hi
    · intro a o
      change (game φ k).trans .start a o = _
      rw [trans_start, Finset.card_image_of_injective _ initial_injective, Finset.card_univ,
        Fintype.card_fin]
      change (∑ q, if (initial q : State n m k).emit = o then
          (1 / ((m * (2 * m) : ℕ) : ℝ)) else 0) = _
      have he (q : Fin (m * (2 * m))) : (initial q : State n m k).emit = o ↔
          initial q = o.2 ∧ o.1 = o.2.erase.sig := by
        rcases o with ⟨sig, s⟩
        simp only [State.emit, Prod.mk.injEq]
        constructor
        · rintro ⟨ht, hs⟩
          exact ⟨hs, by rw [← hs, ht]⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      split_ifs with h
      · obtain ⟨hs, ht⟩ := h
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hs
        have hhit : (initial q : State n m k).emit = o := (he q).2 ⟨hq, ht⟩
        rw [Finset.sum_eq_single q, if_pos hhit]
        · intro q' _ hne
          apply if_neg
          intro hh
          exact hne (initial_injective (((he q').1 hh).1.trans hq.symm))
        · simp
      · apply Finset.sum_eq_zero
        intro q _
        apply if_neg
        intro hh
        obtain ⟨hs, ht⟩ := (he q).1 hh
        exact h ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hs⟩, ht⟩
  · intro s hs a
    rw [trans_det φ hs]
    exact ⟨(step φ s a).emit, by simp [Distr.dirac]⟩

theorem card_state_le :
    Fintype.card (State n m k) ≤ Fintype.card (IRState n m k) * (2 * m) := by
  have h : Function.Injective (fun s : State n m k => (s.erase, s.sample)) := by
    intro s t he
    have hs : s.erase = t.erase := congrArg Prod.fst he
    have hr : s.sample = t.sample := congrArg Prod.snd he
    rw [← attach_erase s, ← attach_erase t, hs, hr]
  simpa using Fintype.card_le_of_injective _ h

theorem card_state_le_poly (hk : k ≤ n) :
    Fintype.card (State n m k) ≤ 80 * (n + m + 1) ^ 5 := by
  calc
    _ ≤ (40 * (n + m + 1) ^ 4) * (2 * m) :=
      card_state_le.trans (Nat.mul_le_mul_right _ (card_irState_le_poly hk))
    _ ≤ (40 * (n + m + 1) ^ 4) * (2 * (n + m + 1)) := by gcongr; omega
    _ = _ := by ring

@[simp] private theorem attach_sig (r : Fin (2 * m)) (s : IRState n m k) :
    (attach r s).erase.sig = s.sig := by
  cases s <;> rfl

omit [NeZero m] in
private theorem attach_ne_start (r : Fin (2 * m)) {s : IRState n m k} (hs : s ≠ .start) :
    attach r s ≠ .start := by
  cases s <;> simp_all [attach]

private theorem step_attach (r : Fin (2 * m)) (s : IRState n m k) (hg : s ≠ .g)
    (a : Fin 2 → Bool) : step φ (attach r s) a = attach r (irStep φ s a) := by
  cases s <;> first | rfl | exact (hg rfl).elim

private theorem irStep_ne_start (s : IRState n m k) (hs : s ≠ .start) (a : Fin 2 → Bool) :
    irStep φ s a ≠ .start := by
  cases s <;> simp only [irStep]
  all_goals try exact hs
  all_goals (try simp only [afterTerm, botOne]); split_ifs <;> simp

private theorem reach_det (T : Finset (State n m k))
    (σ : HistoryProfile 2 Bool (IRSig n m)) (f : ℕ) (s : State n m k) (hs : s ≠ .start)
    (hT : s ∉ T) (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (game φ k).reachFrom T σ (f + 1) s h t =
      ∑ a, jointAction σ h t a * (game φ k).reachFrom T σ f (step φ s a)
        (fun j => h j ++ [(t j, a j)]) (step φ s a).erase.sig := by
  simp only [reachFrom, hT, ite_false]
  exact Finset.sum_congr rfl fun a _ => by rw [trans_det φ hs, dirac_sum]; rfl

private theorem reach_start (T : Finset (State n m k))
    (σ : HistoryProfile 2 Bool (IRSig n m)) (f : ℕ) (hT : State.start ∉ T)
    (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (game φ k).reachFrom T σ (f + 1) .start h t =
      ∑ a, jointAction σ h t a * ((1 / (m : ℝ)) *
        ∑ β : Fin m, (1 / (2 * m) : ℝ) * ∑ r : Fin (2 * m),
          (game φ k).reachFrom T σ f (attach r (.initQ β false 0))
            (fun j => h j ++ [(t j, a j)]) (IRState.initQ β false 0 : IRState n m k).sig) := by
  simp only [reachFrom, hT, ite_false]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  rw [trans_start, uniformImage_sum]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, initial, Equiv.symm_apply_apply, State.emit, State.erase,
    attach, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring

private theorem reach_aux (T : Finset (State n m k)) (ht : State.top ∉ T)
    (hb : State.bot ∉ T) (σ : HistoryProfile 2 Bool (IRSig n m))
    (f : ℕ) (r : Fin (2 * m)) (h : Fin 2 → PersonalPast Bool (IRSig n m))
    (t : Fin 2 → IRSig n m) :
    (game φ k).reachFrom T σ f (.g r) h t = if State.g r ∈ T then 1 else 0 := by
  cases f with
  | zero => rfl
  | succ f =>
    by_cases hg : State.g r ∈ T
    · simp [reachFrom, hg]
    · rw [reach_det φ T σ f _ (by simp) hg, if_neg hg]
      apply Finset.sum_eq_zero
      intro a _
      apply mul_eq_zero.mpr
      right
      by_cases hr : r = 0
      · simpa only [step, hr, ite_true] using
          show (game φ k).reachFrom T σ f .top _ _ = 0 by
            rw [reachFrom_eq_of_absorbing _ _ _ _ (absorbing_top φ)]
            simp [ht]
      · simpa only [step, hr, ite_false] using
          show (game φ k).reachFrom T σ f .bot _ _ = 0 by
            rw [reachFrom_eq_of_absorbing _ _ _ _ (absorbing_bot φ)]
            simp [hb]

omit [NeZero m] in
private theorem mem_auxiliary (s : State n m k) :
    s ∈ auxiliary n m k ↔ ∃ r, s = .g r := by
  simp [auxiliary, eq_comm]

private theorem aux_continuation (T : Finset (State n m k))
    (hT : ∀ s ∈ T, s ∈ auxiliary n m k)
    (σ : HistoryProfile 2 Bool (IRSig n m)) (f : ℕ) (r : Fin (2 * m))
    (s : IRState n m k) (hs : s ≠ .start)
    (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (game φ k).reachFrom T σ f (attach r s) h t =
      (if State.g r ∈ T then 1 else 0) *
        (game φ k).reachFrom (auxiliary n m k) σ f (attach 0 s) h t := by
  have hn (r : Fin (2 * m)) (s : IRState n m k) (hg : s ≠ .g) :
      attach r s ∉ auxiliary n m k := by
    cases s <;> simp_all [attach, mem_auxiliary]
  have ht' : State.top ∉ T := fun hm => hn r .top (by simp) (hT _ hm)
  have hb' : State.bot ∉ T := fun hm => by
    simpa [mem_auxiliary] using hT _ hm
  induction f generalizing s h t with
  | zero =>
    by_cases hg : s = .g
    · subst s
      simp [reachFrom, attach, mem_auxiliary]
      by_cases hr : State.g r ∈ T <;> simp [hr]
    · have ha := hn r s hg
      have ha0 := hn 0 s hg
      simp [reachFrom, ha0, show attach r s ∉ T from fun hm => ha (hT _ hm)]
  | succ f ih =>
    by_cases hg : s = .g
    · subst s
      simp only [attach]
      rw [reach_aux φ T ht' hb', reach_aux φ]
      · simp [mem_auxiliary]
      · simp [mem_auxiliary]
      · simp [mem_auxiliary]
    · rw [reach_det φ T σ f _ (attach_ne_start r hs) (fun hm => hn r s hg (hT _ hm)),
        reach_det φ _ σ f _ (attach_ne_start 0 hs) (hn 0 s hg), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [step_attach φ r s hg, step_attach φ 0 s hg, attach_sig, attach_sig,
        ih _ (irStep_ne_start φ s hs a)]
      ring

private theorem mean_const (x : ℝ) :
    (1 / (2 * m) : ℝ) * (∑ _ : Fin (2 * m), x) = x := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem after_g : Statements.simple_irredundant_after_g_stmt := by
  intro n m k _ _ φ σ N
  change (game φ k).reachFrom {.g 0} σ N .start (fun _ => []) (fun _ => .neutral) = _
  cases N with
  | zero => simp [reachProb, reachFrom, game, mem_auxiliary]
  | succ N =>
    rw [reach_start φ _ σ N (by simp)]
    change _ = _ * (game φ k).reachFrom (auxiliary n m k) σ (N + 1)
      .start (fun _ => []) (fun _ => .neutral)
    rw [reach_start φ _ σ N (by simp [mem_auxiliary]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have h₁ : ∀ s ∈ ({.g 0} : Finset (State n m k)), s ∈ auxiliary n m k := by
      simp [mem_auxiliary]
    let hist (j : Fin 2) : PersonalPast Bool (IRSig n m) := [(.neutral, a j)]
    have hm (β : Fin m) :
        (1 / (2 * m) : ℝ) * (∑ r : Fin (2 * m),
          (game φ k).reachFrom {.g 0} σ N (attach r (.initQ β false 0))
            hist (IRState.initQ β false 0 : IRState n m k).sig) =
        (1 / (2 * m) : ℝ) * ((1 / (2 * m) : ℝ) * ∑ r : Fin (2 * m),
          (game φ k).reachFrom (auxiliary n m k) σ N (attach r (.initQ β false 0))
            hist (IRState.initQ β false 0 : IRState n m k).sig) := by
      let s : IRState n m k := .initQ β false 0
      let q := (game φ k).reachFrom (auxiliary n m k) σ N (attach 0 s) hist s.sig
      have hpoint (r : Fin (2 * m)) :
          (game φ k).reachFrom (auxiliary n m k) σ N (attach r s) hist s.sig = q := by
        simpa [q, mem_auxiliary] using
          aux_continuation φ _ (fun _ h => h) σ N r s (by simp [s]) hist s.sig
      change _ = (1 / (2 * m) : ℝ) * ((1 / (2 * m) : ℝ) *
        ∑ r : Fin (2 * m), (game φ k).reachFrom (auxiliary n m k) σ N (attach r s) hist s.sig)
      simp only [hpoint, mean_const]
      congr 1
      calc
        _ = ∑ r : Fin (2 * m), if r = 0 then q else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          rw [aux_continuation φ _ h₁ σ N r s (by simp [s])]
          by_cases hr : r = 0 <;> simp [hr, q, s]
        _ = q := by simp
    change jointAction σ (fun _ => []) (fun _ => .neutral) a *
        ((1 / (m : ℝ)) * ∑ β : Fin m, _) = _
    simp only [List.nil_append]
    dsimp only [hist] at hm
    simp_rw [hm]
    rw [← Finset.mul_sum]
    ring


private theorem reach_sample_target (σ : HistoryProfile 2 Bool (IRSig n m)) (f : ℕ)
    (r : Fin (2 * m)) (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (game φ k).reachFrom (target n m k) σ (f + 1) (.g r) h t = if r = 0 then 1 else 0 := by
  rw [reach_det φ _ σ f _ (by simp) (by simp [target])]
  have he a : (game φ k).reachFrom (target n m k) σ f (step φ (.g r : State n m k) a)
      (fun j => h j ++ [(t j, a j)]) (step φ (.g r : State n m k) a).erase.sig = if r = 0 then 1 else 0 := by
    by_cases hr : r = 0
    · simp only [step, hr, ite_true]
      cases f <;> simp [reachFrom, target]
    · simp only [step, hr, ite_false]
      rw [reachFrom_eq_of_absorbing _ _ _ _ (absorbing_bot φ)]
      simp [target]
  simp_rw [he, ← Finset.sum_mul, Distr.sum_eq_one, one_mul]

private theorem reach_mean (σ : HistoryProfile 2 Bool (IRSig n m)) (f : ℕ)
    (s : IRState n m k) (hs : s ≠ .start)
    (h : Fin 2 → PersonalPast Bool (IRSig n m)) (t : Fin 2 → IRSig n m) :
    (1 / (2 * m) : ℝ) * (∑ r : Fin (2 * m),
      (game φ k).reachFrom (target n m k) σ f (attach r s) h t) =
        (irGame φ k).reachFrom (irTarget n m k) σ f s h t := by
  have htop (s : IRState n m k) (r : Fin (2 * m)) : attach r s ∈ target n m k ↔ s = .top := by
    cases s <;> simp [attach, target]
  induction f generalizing s h t with
  | zero => simp only [reachFrom, htop, irTarget, Finset.mem_singleton, mean_const]
  | succ f ih =>
    by_cases hg : s = .g
    · subst s
      simp_rw [attach, reach_sample_target φ σ, reachFrom_g φ σ]
      simp [Finset.sum_ite_eq']
    by_cases ht : s = .top
    · subst s
      simp only [attach, reachFrom, target, irTarget, Finset.mem_singleton, ite_true, mean_const]
    simp_rw [reach_det φ _ σ f _ (attach_ne_start _ hs) (fun h => ht ((htop s _).mp h)),
      step_attach φ _ s hg, attach_sig]
    rw [Sec4.reachFrom_det φ σ f s hs hg ht, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, mul_left_comm, ih _ (irStep_ne_start φ s hs a)]

/-- Averaging over the hidden initial draw preserves the reachability probability
for every behavioural profile and every horizon. -/
theorem reachProb_eq_original (σ : HistoryProfile 2 Bool (IRSig n m)) (N : ℕ) :
    (game φ k).reachProb (target n m k) N σ =
      (irGame φ k).reachProb (irTarget n m k) N σ := by
  cases N with
  | zero => simp [reachProb, reachFrom, game, irGame, target, irTarget]
  | succ f =>
    change (game φ k).reachFrom (target n m k) σ (f + 1) .start _ _ =
      (irGame φ k).reachFrom (irTarget n m k) σ (f + 1) .start _ _
    rw [reach_start φ _ σ f (by simp [target]), Sec4.reachFrom_start φ σ f]
    have hh (β : Fin m) := reach_mean φ σ f (.initQ β false 0 : IRState n m k) (by simp)
    simp_rw [hh]
    rfl

private theorem trans_top (a : Fin 2 → Bool) :
    (game φ k).trans .top a = Distr.dirac ((game φ k).sig₀, .top) := by
  rw [trans_det φ (by simp)]
  rfl

theorem isSimpleArena_toZeroSumMeanPayoff (i : ℕ) (hi : m = 2 ^ i) :
    ((game φ k).toZeroSumMeanPayoff (target n m k)).IsSimpleArena := by
  unfold toZeroSumMeanPayoff
  rw [absorbTarget_eq_of_dirac]
  · exact (isSimpleArena φ i hi).toMeanPayoff _
  · intro s hs a
    obtain rfl : s = .top := by simpa [target] using hs
    exact trans_top φ a

private theorem lowerValue_at_original_bound (N : ℕ) (hN : (game φ k).IsAbsorbedWithin N)
    (C₁ C₂ : Set (HistoryStrategy Bool (IRSig n m))) :
    (game φ k).lowerValue (target n m k) N C₁ C₂ =
      (irGame φ k).lowerValue (irTarget n m k) (depth (IRState.start : IRState n m k)) C₁ C₂ := by
  have hs (σ : HistoryProfile 2 Bool (IRSig n m)) :
      (game φ k).reachProb (target n m k) N σ =
        (irGame φ k).reachProb (irTarget n m k) (depth (IRState.start : IRState n m k)) σ := by
    rw [← reachProb_stable _ _ σ _ _ hN, reachProb_eq_original φ, Nat.add_comm,
      reachProb_stable _ _ σ _ _ (irGame_absorbed φ)]
  simp only [ReachabilityGame.lowerValue, hs]

theorem theorem_3_5_simple : Statements.theorem_3_5_simple_stmt := by
  intro H n m k _ _ φ hk
  dsimp only
  let m' := LowerBoundPadding.dyadicSize m
  let ψ : DNF n m' := LowerBoundPadding.padVariables φ
  have hm' : 1 ≤ m' := NeZero.one_le
  have hl := IrredundantInput.irLower_cast m'
  have hu := IrredundantInput.irUpper_cast m'
  obtain ⟨hl₀, hlu, hu₁⟩ := Sec4.irredundant_threshold_bounds m' hm'
  rw [← hl] at hl₀ hlu
  rw [← hu] at hlu hu₁
  refine ⟨by exact_mod_cast hl₀, by exact_mod_cast hlu, by exact_mod_cast hu₁,
    isSimpleArena ψ _ rfl, isSimpleArena_toZeroSumMeanPayoff ψ _ rfl,
    (game ψ k).toZeroSumMeanPayoff_isZeroSum _, ⟨_, absorbed ψ⟩, ?_⟩
  intro N hN
  refine ⟨H.lowerValue_eq_upperValue _ _ _ _ _ _, ?_⟩
  intro C hC
  change C ∈ irClasses n m' at hC
  have hpos (h : Positive φ k) :
      (game ψ k).lowerValue (target n m' k) N C C = (IrredundantInput.irUpper m' : ℝ) := by
    rw [lowerValue_at_original_bound ψ N hN, hu]
    exact Sec4.lowerValue_pos ((LowerBoundPadding.padVariables_positive φ k).2 h)
      hC hC _ (Sec4.irGame_absorbed ψ)
  have hneg (h : ¬ Positive φ k) :
      (game ψ k).lowerValue (target n m' k) N C C ≤ (IrredundantInput.irLower m' : ℝ) := by
    rw [lowerValue_at_original_bound ψ N hN, hl, Sec4.l_eq m' hm']
    exact Sec4.lowerValue_neg (fun hp => h ((LowerBoundPadding.padVariables_positive φ k).1 hp))
      hC hC _
  refine ⟨hpos, hneg, fun x hx => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  exact ⟨fun h => by linarith [hpos h], fun h => by linarith [hneg h]⟩

section Encoding

open FOR.ExFOR IrredundantInput

private theorem gameFin_trans_target (s : Fin (Fintype.card (State n m k)))
    (hs : s ∈ targetFin n m k) (a : Fin 2 → Fin 2) :
    (gameFin φ k).trans s a = Distr.dirac ((gameFin φ k).sig₀, s) := by
  unfold targetFin at hs
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hs
  obtain rfl : s = .top := by simpa [target] using hs
  apply Distr.ext
  intro o
  rw [gameFin, relabel_trans, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
    trans_top φ]
  simp [ReachabilityGame.relabel, Distr.dirac, Function.comp_def, Prod.ext_iff,
    Equiv.symm_apply_eq, funext_iff]

private theorem rowMass (s : State n m k) (a : Fin 2 → Bool) :
    (table φ k).rowMass s a = (rowLength s : ℚ) * (rowCoeff s).number.value := by
  change ∑ _ : Fin (rowLength s), (rowCoeff s).number.value = _
  simp

private theorem exact_coeff_pow (i : ℕ) :
    (uniformCoeff (2 ^ i)).number.value = 1 / (2 : ℚ) ^ i := by
  rw [uniformCoeff_value, Nat.size_pow, zpow_neg, zpow_natCast, pow_succ]
  field_simp

/-- Every row has mass exactly one when the variable count is dyadic. -/
theorem rowMass_exact (i : ℕ) (hi : m = 2 ^ i) (s : State n m k) (a : Fin 2 → Bool) :
    (table φ k).rowMass s a = 1 := by
  rw [rowMass]
  cases s with
  | start =>
    simp only [rowLength, rowCoeff]
    rw [card_draw i hi, exact_coeff_pow]
    push_cast
    field_simp
  | _ => simp [rowLength, rowCoeff]

private theorem normalises : (table φ k).Normalises (game φ k) := by
  intro s a o
  cases s with
  | start =>
    rw [trans_start]
    exact uniformImage_eq_normalised (fun q => (initial q : State n m k).emit)
      _ (uniformCoeff_value_pos _) o
  | _ =>
    simp only [RowTable.rowMass, table, rowCoeff, rowLength, rowOutcome, oneCoeff_value]
    rw [trans_det φ (by simp)]
    simp only [Distr.dirac]
    split_ifs with h <;> simp [h, eq_comm]
    all_goals exact (Finset.card_pos.mpr ⟨⟨0, by simp⟩, Finset.mem_univ _⟩).ne

theorem input_valid (i : ℕ) (hi : m = 2 ^ i) : (input φ k).Valid := by
  apply ReachabilityInput.ofTable_valid
  · intro s a j
    cases s <;> simp [rowCoeff, uniformCoeff, oneCoeff, size_two]
  · intro s a
    rw [rowMass_exact φ i hi]
    norm_num
  · intro s a
    cases s with
    | start => exact fun _ _ h => initial_injective (congrArg Prod.snd h)
    | _ =>
      intro j j' _
      have hj := j.isLt
      have hj' := j'.isLt
      simp only [table, rowLength] at hj hj'
      apply Fin.ext
      omega

theorem input_hasANR (i : ℕ) (hi : m = 2 ^ i) : (input φ k).HasANR := by
  apply ReachabilityInput.ofTable_hasANR
  intro s a
  rw [rowMass_exact φ i hi]
  have hS : 0 < Fintype.card (State n m k) := Fintype.card_pos_iff.mpr ⟨.start⟩
  have hSig : 0 < Fintype.card (IRSig n m) := Fintype.card_pos_iff.mpr ⟨.neutral⟩
  exact uclose_two_of_mem_Icc (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by norm_num) (by norm_num)

theorem input_represents : (input φ k).Represents (gameFin φ k) :=
  ReachabilityInput.ofTable_represents _ _ _ _ _ _ _ rfl rfl (normalises φ)

theorem card_table_le : Fintype.card (table φ k).Index ≤
    8 * m ^ 2 * Fintype.card (State n m k) := by
  have hm := NeZero.pos m
  have hlen (s : State n m k) : rowLength s ≤ 2 * m ^ 2 := by
    have hsq : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    cases s <;> simp only [rowLength] <;> nlinarith
  rw [RowTable.card_index]
  calc
    _ ≤ ∑ _s : State n m k, ∑ _a : Fin 2 → Bool, 2 * m ^ 2 :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun _ _ => hlen s
    _ = _ := by simp [Finset.sum_const]; ring

theorem inputSize_le_poly (hk : k ≤ n) :
    (input φ k).inputSize (targetFin n m k) (irLower m) (irUpper m) ≤
      120000 * (n + m + 1) ^ 12 := by
  let X := n + m + 1
  let S := Fintype.card (State n m k)
  let L := Fintype.card (IRSig n m)
  let E := Fintype.card (table φ k).Index
  have hm : m ≤ X := by dsimp [X]; omega
  have hx : 1 ≤ X := by dsimp [X]; omega
  have h2 : X ≤ X ^ 2 := by simpa using Nat.pow_le_pow_right hx (show 1 ≤ 2 by decide)
  have h5 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hx (by decide)
  have h7 : X ^ 5 ≤ X ^ 7 := Nat.pow_le_pow_right hx (by decide)
  have h12 : X ^ 7 ≤ X ^ 12 := Nat.pow_le_pow_right hx (by decide)
  have hS : S ≤ 80 * X ^ 5 := card_state_le_poly hk
  have hL : L ≤ X := card_irSig_le
  have hE : E ≤ 640 * X ^ 7 := by
    calc
      E ≤ 8 * m ^ 2 * S := card_table_le φ
      _ ≤ 8 * X ^ 2 * (80 * X ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) hS
      _ = _ := by ring
  have hcoeff (s : State n m k) : (rowCoeff s).bitSize ≤ 5 + 2 * m ^ 2 := by
    have h := (size_le_self' _).trans (size_le_self' (m * (2 * m)))
    have he : m * (2 * m) = 2 * m ^ 2 := by ring
    rw [he] at h
    cases s <;> simp [rowCoeff, uniformCoeff, oneCoeff, ANRCoeff.bitSize, size_two, he] <;> omega
  have hentry (t : Fin E) : ((input φ k).entry t).coeff.bitSize ≤ 5 + 2 * m ^ 2 :=
    hcoeff ((Fintype.equivFin (table φ k).Index).symm t).1.1
  have hrow (t : Fin E) :
      1 + 2 * (1 + S.size) + 2 * (2 + 2 + L.size) +
        ((input φ k).entry t).coeff.bitSize ≤ 184 * X ^ 5 := by
    have hs := size_le_self' S
    have hl := size_le_self' L
    have hp : m ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hm _
    have := hentry t
    omega
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ (fun t _ => hrow t)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hprod : E * (184 * X ^ 5) ≤ 117760 * X ^ 12 := by
    calc
      _ ≤ (640 * X ^ 7) * (184 * X ^ 5) := Nat.mul_le_mul_right _ hE
      _ = _ := by ring
  have hbitsl := bitSize_irLower_le (m := m)
  have hbitsu := bitSize_irUpper_le (m := m)
  have hsizeS := size_le_self' S
  have hsizeL := size_le_self' L
  have hT : (targetFin n m k).card = 1 := by simp [targetFin, target]
  have hprec : (input φ k).precision = 2 := rfl
  simp only [ReachabilityInput.inputSize, ReachabilityInput.gameSize, ReachabilityInput.targetSize,
    List.sum_ofFn, hT, hprec, size_two]
  change 1 + 2 + S + 2 + L + E + 2 + (1 + S.size) + 2 * (1 + L.size) +
    (∑ t : Fin E, (1 + 2 * (1 + S.size) + 2 * (2 + 2 + L.size) +
      ((input φ k).entry t).coeff.bitSize)) + (1 + 1 * (1 + S.size)) +
    (InputNumber.binary (irLower m)).bitSize + (InputNumber.binary (irUpper m)).bitSize ≤
    120000 * X ^ 12
  omega

theorem theorem_3_5_simple_encoded : Statements.theorem_3_5_simple_encoded_stmt := by
  refine ⟨120000 * 2 ^ 12, 12, ?_⟩
  intro n m k _ _ φ hk
  dsimp only
  let m' := LowerBoundPadding.dyadicSize m
  let ψ : DNF n m' := LowerBoundPadding.padVariables φ
  have hpow : m' = 2 ^ Nat.clog 2 m := rfl
  have hd : m' < 2 * m := LowerBoundPadding.dyadicSize_lt_twice (NeZero.pos m)
  have hsize : n + m' + 1 ≤ 2 * (n + m + 1) := by omega
  have hbound :=
    (inputSize_le_poly (φ := ψ) hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 12))
  rw [mul_pow, ← mul_assoc] at hbound
  have hm' : 1 ≤ m' := NeZero.one_le
  obtain ⟨hl, hlu, hu⟩ := Sec4.irredundant_threshold_bounds m' hm'
  rw [← irLower_cast] at hl hlu
  rw [← irUpper_cast] at hlu hu
  have hrel (N : ℕ) :
      (gameFin ψ k).IsAbsorbedWithin N ↔ (game ψ k).IsAbsorbedWithin N :=
    isAbsorbedWithin_relabel _ _ _ _ N
  have hsimple : (gameFin ψ k).IsSimpleArena := (isSimpleArena ψ _ hpow).relabel _ _ _
  have hreward : ((gameFin ψ k).toZeroSumMeanPayoff (targetFin n m' k)).IsSimpleArena := by
    unfold toZeroSumMeanPayoff
    rw [absorbTarget_eq_of_dirac _ _ (gameFin_trans_target ψ)]
    exact hsimple.toMeanPayoff _
  refine ⟨hbound, input_valid ψ _ hpow, input_hasANR ψ _ hpow, input_represents ψ,
    by exact_mod_cast hl, by exact_mod_cast hlu, by exact_mod_cast hu, hsimple, hreward,
    (gameFin ψ k).toZeroSumMeanPayoff_isZeroSum _, ⟨_, (hrel _).2 (absorbed ψ)⟩, ?_⟩
  intro N hN
  have hdecision (C : Set (HistoryStrategy Bool (IRSig n m')))
      (C' : Set (HistoryStrategy (Fin 2) (Fin (Fintype.card (IRSig n m')))))
      (hC : C ∈ irClasses n m')
      (himage : pullStrategy finTwoEquiv.symm (irSigEquiv n m') '' C' = C) :
      let V := (gameFin ψ k).lowerValue (targetFin n m' k) N C' C'
      ¬ ((irLower m' : ℝ) < V ∧ V < (irUpper m' : ℝ)) ∧
        ((irUpper m' : ℝ) ≤ V ↔ Positive φ k) := by
    have hvalue : (gameFin ψ k).lowerValue (targetFin n m' k) N C' C' =
        (game ψ k).lowerValue (target n m' k) N C C :=
      lowerValue_relabel _ _ _ _ _ _ _ _ _ _ himage himage
    dsimp only
    rw [hvalue, lowerValue_at_original_bound ψ N ((hrel N).mp hN), irLower_cast, irUpper_cast]
    obtain ⟨hp, hh⟩ := Sec4.promise_decision ψ hC _ (irGame_absorbed ψ)
    exact ⟨hp, hh.trans (LowerBoundPadding.padVariables_positive φ k)⟩
  refine ⟨hdecision HistoryStrategy.memoryless _ (by simp [irClasses])
    (pullStrategy_image_memoryless _ _), fun H => ?_⟩
  refine ⟨H.lowerValue_eq_upperValue _ _ _ _ _ _, hdecision Set.univ Set.univ (by simp [irClasses]) ?_⟩
  rw [Set.image_univ, Set.range_eq_univ]
  intro σ
  refine ⟨pullStrategy finTwoEquiv (irSigEquiv n m').symm σ, ?_⟩
  funext h s
  ext a
  simp [pullStrategy, pullDistr, mapPast, List.map_map, Function.comp_def, Prod.map]

end Encoding

end FMS.SimpleIrredundant

end
