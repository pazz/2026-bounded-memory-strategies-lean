module

public import FMS.Defs.MeanPayoff
public import FMS.Defs.Strategy

/-!
# The Markov chain induced by a finite-memory profile

Paper, Section 6, "Step 2: Evaluating the induced Markov chain", first snapshot:

> The states of the induced Markov chain are triples `(v, 𝐦, 𝐬)` of a game state, a memory
> vector, and a signal vector. […]
> `J_𝐱(𝐦,𝐬;𝐚,𝐦') = ∏_h q^{𝐬[h],𝐦[h],h}_{𝐚[h]} · b^{𝐬[h],𝐦[h],𝐚[h],h}_{𝐦'[h]}` […]
> `p_{X,Y,1} = ∑_{𝐚 ∈ A^k} ∑_{𝐫 ∈ C^k} J_𝐱(𝐦,𝐬;𝐚,𝐦') Δ(v,𝐚)(𝐫,𝐬',v')`,
> `d_{X,Y,1} = 1`,
> `r_{X,Y,1} p_{X,Y,1} = ∑_{𝐚 ∈ A^k} ∑_{𝐫 ∈ C^k} 𝐫[i] J_𝐱(𝐦,𝐬;𝐚,𝐦') Δ(v,𝐚)(𝐫,𝐬',v')`
> […] `p_{X,Y,1} = 0 ⟹ r_{X,Y,1} = 0`

for `X = (v,𝐦,𝐬)`, `Y = (v',𝐦',𝐬')`, and Definition 7.1, where
the same product is written `J_σ(𝐦,𝐬;𝐚,𝐦')` with `σ_act` and `σ_up` in place of the
variables `q` and `b`.

## Semantics of a finite-memory profile

The paper defines the outcome `𝔼^σ_{s₀,𝐬₀}[𝒪ⱼ]` of a profile through the probability measure
on plays (Section 2) and the objective `LMP(ρ) = liminf (1/N) ∑ 𝐜ᵢ[j]`. This
formalisation does **not** construct that play measure. Instead, **the outcome of a
finite-memory profile for player `j` is defined as the expected mean payoff, from the initial
triple `(s₀, 𝐦₀, 𝐬₀)`, of the induced chain with player `j`'s conditional expected rewards**
(`FMS.Game.payoff`). This is how §6 and §7 evaluate profiles. Its agreement with the play-measure
definition (which also uses that replacing random rewards by their conditional means on each
edge does not change the expected mean payoff, see the proof of Lemma 7.14, and
that under finite memory the averages converge almost surely, see the "Objectives" paragraph of
§2) is a bridge result (`play_payoff_eq_payoff` in `FMS/Sec2/PlayReward.lean`; see
`FMS.Hypotheses`), not an assumption that any theorem takes.

## Design choices

* The state type `InducedState σ` is `S × (∀ j, (σ j).Mem) × (Fin k → Sig)` (the paper's
  `(v, 𝐦, 𝐬)`), as a type synonym carrying the discrete σ-algebra, so that the measure-theoretic
  part of `FMS.Defs.MeanPayoff` applies without measurability assumptions on the game.
* One chain per player: `inducedChain σ j` has the transition matrix `p` above, rewards
  `r = (∑ 𝐫[j] J Δ) / p` (which is `0` when `p = 0`, as in the paper, by Lean's `x / 0 = 0`)
  and durations `1` on edges and `0` off the support (§6 writes `d_{X,Y,1} = 1`; the zero
  off the support is the dummy-value convention of §5, so that
  `MarkovChain.LabelsVanishOffSupport` holds for induced chains).
* **Implementations, not strategies.** Profiles here are profiles of memory
  implementations. Two different implementations of the same history strategy are different
  profiles, and in `FMS.Game.IsEpsNashWrt` the condition `σ' i = σ i` compares implementations
  (including their memory types). Statements saying that a profile agrees with `σ` except for
  player `j` should build it as `Function.update σ j τ`.
* **Zero-sum outcomes.** In a zero-sum game (`FMS.Game.IsZeroSum`),
  `payoff σ 1 = -payoff σ 0` is not true by definition: `payoff` is the expectation of a
  liminf, and `liminf (-x) = -limsup x`. It follows from the almost-sure convergence of the
  averages. Statements about zero-sum games should use player `0`'s payoff only,
  as `FMS.Game.EpsAchievesWrt` does.
-/

@[expose] public section

namespace FMS

open MeasureTheory

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- States of the chain induced by `σ`: triples `(v, 𝐦, 𝐬)` of a game state, a memory vector
and a signal vector. -/
def InducedState (_G : Game k S A Sig) (σ : FMProfile k A Sig) : Type _ :=
  S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig)

instance : Fintype (G.InducedState σ) :=
  inferInstanceAs (Fintype (S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig)))

instance [DecidableEq S] [DecidableEq Sig] : DecidableEq (G.InducedState σ) :=
  inferInstanceAs (DecidableEq (S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig)))

/-- The discrete σ-algebra on induced states. -/
instance : MeasurableSpace (G.InducedState σ) := ⊤

instance : MeasurableSingletonClass (G.InducedState σ) := ⟨fun _ => trivial⟩

/-- The initial induced state `(s₀, 𝐦₀, 𝐬₀)`, with `𝐦₀[j]` the initial mode of `σ[j]`. -/
def initState : G.InducedState σ := (G.s₀, fun j => (σ j).m₀, G.sig₀)

/-- `J_σ(𝐦,𝐬;𝐚,𝐦')`: the probability that, in memory modes `𝐦` with current signals `𝐬`, the
players jointly pick the action vector `𝐚` and update their memory vector to `𝐦'`. -/
noncomputable def jointProb (σ : FMProfile k A Sig) (m : (j : Fin k) → (σ j).Mem)
    (s : Fin k → Sig) (a : Fin k → A) (m' : (j : Fin k) → (σ j).Mem) : ℝ :=
  ∏ j, (σ j).act (m j) (s j) (a j) * (σ j).up (m j) (s j) (a j) (m' j)

omit [Fintype Sig] in
theorem jointProb_nonneg (m : (j : Fin k) → (σ j).Mem) (s : Fin k → Sig) (a : Fin k → A)
    (m' : (j : Fin k) → (σ j).Mem) : 0 ≤ jointProb σ m s a m' :=
  Finset.prod_nonneg fun j _ => mul_nonneg ((σ j).act _ _ |>.nonneg _) ((σ j).up _ _ _ |>.nonneg _)

omit [Fintype Sig] in
theorem sum_jointProb (m : (j : Fin k) → (σ j).Mem) (s : Fin k → Sig) :
    ∑ a, ∑ m', jointProb σ m s a m' = 1 := by
  unfold jointProb
  have h1 : ∀ a : Fin k → A, ∑ m' : (j : Fin k) → (σ j).Mem,
      ∏ j, (σ j).act (m j) (s j) (a j) * (σ j).up (m j) (s j) (a j) (m' j)
        = ∏ j, (σ j).act (m j) (s j) (a j) := by
    intro a
    rw [← Fintype.prod_sum (fun j (y : (σ j).Mem) =>
      (σ j).act (m j) (s j) (a j) * (σ j).up (m j) (s j) (a j) y)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ((σ j).up _ _ _).sum_eq_one, mul_one]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j (x : A) => (σ j).act (m j) (s j) x)]
  exact Finset.prod_eq_one fun j _ => ((σ j).act _ _).sum_eq_one

/-- Transition probability of the induced chain from `X = (v,𝐦,𝐬)` to `Y = (v',𝐦',𝐬')`:
`∑_𝐚 ∑_𝐫 J_σ(𝐦,𝐬;𝐚,𝐦') Δ(v,𝐚)(𝐫,𝐬',v')`. -/
noncomputable def inducedProb (X Y : G.InducedState σ) : ℝ :=
  ∑ a : Fin k → A, ∑ c : Fin k → G.rewards,
    jointProb σ X.2.1 X.2.2 a Y.2.1 * G.trans X.1 a (c, Y.2.2, Y.1)

/-- Player `j`'s reward mass on the induced edge `X → Y`:
`∑_𝐚 ∑_𝐫 𝐫[j] J_σ(𝐦,𝐬;𝐚,𝐦') Δ(v,𝐚)(𝐫,𝐬',v')`. -/
noncomputable def inducedRewardMass (j : Fin k) (X Y : G.InducedState σ) : ℝ :=
  ∑ a : Fin k → A, ∑ c : Fin k → G.rewards,
    ((c j : ℚ) : ℝ) * jointProb σ X.2.1 X.2.2 a Y.2.1 * G.trans X.1 a (c, Y.2.2, Y.1)

theorem inducedProb_nonneg (X Y : G.InducedState σ) : 0 ≤ G.inducedProb σ X Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ _).nonneg _)

theorem inducedProb_row_sum (X : G.InducedState σ) : ∑ Y, G.inducedProb σ X Y = 1 := by
  obtain ⟨v, m, s⟩ := X
  -- the total mass of `Δ(v,𝐚)`, summed in the order next state, signals, rewards
  have hΔ : ∀ a : Fin k → A,
      ∑ v' : S, ∑ s' : Fin k → Sig, ∑ c : Fin k → G.rewards, G.trans v a (c, s', v') = 1 := by
    intro a
    let e : (Fin k → G.rewards) × (Fin k → Sig) × S ≃ S × (Fin k → Sig) × (Fin k → G.rewards) :=
      ⟨fun o => (o.2.2, o.2.1, o.1), fun o => (o.2.2, o.2.1, o.1), fun _ => rfl, fun _ => rfl⟩
    calc ∑ v' : S, ∑ s' : Fin k → Sig, ∑ c : Fin k → G.rewards, G.trans v a (c, s', v')
        = ∑ o : S × (Fin k → Sig) × (Fin k → G.rewards), G.trans v a (o.2.2, o.2.1, o.1) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ o, G.trans v a o := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = 1 := (G.trans v a).sum_eq_one
  have hY : ∀ a : Fin k → A,
      ∑ Y : G.InducedState σ, ∑ c : Fin k → G.rewards,
        jointProb σ m s a Y.2.1 * G.trans v a (c, Y.2.2, Y.1)
        = ∑ m' : (j : Fin k) → (σ j).Mem, jointProb σ m s a m' := by
    intro a
    change ∑ Y : S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig), _ = _
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [hΔ a, mul_one]
  unfold inducedProb
  rw [Finset.sum_comm]
  simp only [hY]
  exact sum_jointProb σ m s

variable [DecidableEq S] [DecidableEq Sig]

/-- The Markov chain induced by the profile `σ`, with player `j`'s rewards: transition
probabilities `inducedProb`, rewards the conditional expectation `inducedRewardMass / inducedProb`
of player `j`'s reward on the edge (`0` on absent edges), and all durations `1`. -/
noncomputable def inducedChain (j : Fin k) : MarkovChain (G.InducedState σ) where
  P := G.inducedProb σ
  r X Y := G.inducedRewardMass σ j X Y / G.inducedProb σ X Y
  d X Y := if 0 < G.inducedProb σ X Y then 1 else 0
  P_nonneg := G.inducedProb_nonneg σ
  P_row_sum := G.inducedProb_row_sum σ
  d_pos X Y h := by simp [h]

/-- The induced chain follows the paper's convention that rewards and durations on absent
edges are zero (opening of §5). -/
theorem inducedChain_labelsVanishOffSupport (j : Fin k) :
    (G.inducedChain σ j).LabelsVanishOffSupport := by
  intro X Y h
  change G.inducedProb σ X Y = 0 at h
  simp [inducedChain, h]

/-- On edges, the induced chain has duration `1` (`d_{X,Y,1} = 1` in §6). -/
theorem inducedChain_d_of_pos (j : Fin k) {X Y : G.InducedState σ}
    (h : 0 < G.inducedProb σ X Y) : (G.inducedChain σ j).d X Y = 1 := by
  simp [inducedChain, h]

/-- The outcome `𝔼^σ_{s₀,𝐬₀}[𝒪ⱼ]` of the finite-memory profile `σ` for player `j` under the
mean-payoff objective: the expected mean payoff of `inducedChain σ j` from `initState σ`.
(This is the definition of the semantics; see the module docstring.) -/
noncomputable def payoff (j : Fin k) : ℝ :=
  (G.inducedChain σ j).expectedMPR (G.initState σ)

end Game

end FMS

end
