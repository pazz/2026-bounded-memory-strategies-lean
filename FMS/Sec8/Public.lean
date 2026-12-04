module

public import FMS.Sec8.Observed
public import FMS.Statements.Sec8.Public

/-!
# §8 public memory: bounded deviations suffice (Lemma 8.1)

Proof of `lemma_8_1_stmt`. Fix player `i` and the other players' stationary rows on
`(x, m)`. A deviation of `i` in the public-mode game is a policy of the response MDP
`ObservedGame.response`, and the two play laws agree (`ObservedGame.playLaw_response`). In the
MDP:

* the expected pathwise mean payoff of any policy is at most Puterman's expected average
  (Fatou, `expected_mean_le_expectedAverage`);
* `Hypotheses.FiniteAverageMDP` gives a deterministic stationary policy `d` that is optimal for
  the expected average;
* for a stationary policy the two criteria agree (`expected_mean_stationary`, from the ergodic
  theorem of `FMS/Sec2/Ergodic.lean`).

So every deviation is dominated by the Dirac rows of `d`, which are public rows
(`exists_dirac_response`). Ordinary regret is then regret against `publicDeviations b`.
-/

@[expose] public section

namespace FMS.Sec8

open FMS.Statements FMS.ObservedGame

open Classical in
/-- **Deterministic stationary best responses.** Against stationary rows of the other players,
every behavioural deviation of player `i` is dominated, for the expected mean payoff from `x`,
by a deterministic stationary deviation. -/
theorem exists_dirac_response (hP : Hypotheses.FiniteAverageMDP) {k : ℕ} {X L : Type}
    {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
    (G : ObservedGame k X A L) (P : Stationary X A) (i : Fin k) [Nonempty (A i)]
    (r : L → ℝ) (x : X) :
    ∃ d : X → A i, ∀ q : Policy X A L i,
      G.expected (Function.update (stationaryProfile P) i q) x (meanObjective r) ≤
        G.expected (Function.update (stationaryProfile P) i fun _ y => Distr.dirac (d y)) x
          (meanObjective r) := by
  obtain ⟨d, hd⟩ := hP.optimal X (A i) (((j : Fin k) → A j) × L) (G.response P i)
    (fun lab => r lab.2)
  refine ⟨d, fun q => ?_⟩
  rw [← G.expected_response i P q x r, ← G.expected_response i P _ x r]
  calc (G.response P i).expected (respPolicy i q) x (meanObjective fun lab => r lab.2)
      ≤ (G.response P i).expectedAverage (respPolicy i q) x (fun lab => r lab.2) :=
        (G.response P i).expected_mean_le_expectedAverage _ x _
    _ ≤ (G.response P i).expectedAverage (stationaryProfile fun _ s => Distr.dirac (d s)) x
          (fun lab => r lab.2) := hd x _
    _ = (G.response P i).expected (stationaryProfile fun _ s => Distr.dirac (d s)) x
          (meanObjective fun lab => r lab.2) :=
        ((G.response P i).expected_mean_stationary _ x _).symm
    _ = _ := rfl

open Classical in
/-- Dirac public rows for player `i`, keeping the other players' rows. -/
noncomputable def diracRows {k : ℕ} {X : Type*} {A : Fin k → Type*} [Fintype X]
    [∀ i, Fintype (A i)] {b : Fin k → ℕ} (p : PublicRows X A b) (i : Fin k)
    (d : X × Modes b → A i × Fin (b i)) : PublicRows X A b where
  act := Function.update p.act i fun x m => Distr.dirac (d (x, m)).1
  up := Function.update p.up i fun x m _ => Distr.dirac (d (x, m)).2

open Classical in
theorem diracRows_paired {k : ℕ} {X : Type*} {A : Fin k → Type*} [Fintype X]
    [∀ i, Fintype (A i)] {b : Fin k → ℕ} (p : PublicRows X A b) (i : Fin k)
    (d : X × Modes b → A i × Fin (b i)) (y : X × Modes b) :
    (diracRows p i d).paired i y = Distr.dirac (d y) := by
  obtain ⟨x, m⟩ := y
  simp only [PublicRows.paired, diracRows, Function.update_self, Distr.mix_dirac]
  convert Distr.image_dirac (d (x, m)).2 (fun z => ((d (x, m)).1, z))

/-- A deterministic stationary deviation of player `i` is a public deviation. -/
theorem dirac_mem_publicDeviations {k : ℕ} {X L : Type*} {A : Fin k → Type*} [Fintype X]
    [∀ i, Fintype (A i)] {b : Fin k → ℕ} (p : PublicRows X A b) (i : Fin k)
    (d : X × Modes b → A i × Fin (b i)) :
    (fun (_ : Past (X × Modes b) (fun j => A j × Fin (b j)) L) y =>
      (open Classical in Distr.dirac (d y))) ∈ publicDeviations (L := L) b i :=
  ⟨diracRows p i d, funext fun _ => funext fun y => (diracRows_paired p i d y).symm⟩

theorem lemma_8_1 : lemma_8_1_stmt := by
  intro hP k X L A _ _ _ G reward b initial p ε
  constructor
  · intro h i m hm q _
    exact h i m hm q (Set.mem_univ _)
  · intro h i m hm q _
    have : Nonempty (A i × Fin (b i)) :=
      ⟨(Classical.choice (FMS.Sec8.Traj.nonempty_of_distr (p.act i G.start initial)), m)⟩
    obtain ⟨d, hd⟩ := exists_dirac_response hP (G.withPublicModes b initial) p.paired i
      (reward i) (G.start, Function.update initial i m)
    refine (hd q).trans ?_
    convert h i m hm _ (dirac_mem_publicDeviations p i d)

end FMS.Sec8

end
