module

public import FMS.Hypotheses
public import FMS.Defs.Applications.QuitInput
public import FMS.Statements.Sec8.Public

/-!
# Quitting games: the encoded game is the quitting game (Corollary 8.5)

The frozen search statement `corollary_8_5_stmt` (`PublicComplexity.lean`) runs the
search of Corollary 8.2 on the encoded game `quitInput r` and states its guarantee for the
represented game `qgame` (public-observation model `qgame.asObserved`, mean-payoff objectives,
rows on encoded observations). The frozen witness `corollary_8_5_witness_stmt`
(`Public.lean`) speaks about the paper's quitting game `QuitRewards.game` with the quitting
payoff `QuitRewards.objective`. This file states the bridge between the two: ordinary
`ε`-Nash equilibria in `PBSB(𝐛)` coincide, so that the search's guarantee is a guarantee for
the paper's quitting game.

This file imports the statement file `FMS/Statements/Sec8/Public.lean` for the helper
`forgetModes`, so that the quitting payoff is read exactly as in the frozen witness statement
(the same layering as `FMS/Statements/Sec4/Complete.lean`).
-/

@[expose] public section

namespace FMS.Statements

open FMS.ObservedGame FMS.FOR.ExFOR

/-- **Corollary 8.5**, bridge from the encoded quitting game to the quitting game.
Published text (the model, in Section 8.2, and the corollary):

```tex
In a quitting game \cite{SV2001,SV2003}, each player chooses Continue
or Stop at the sole non-absorbing state. The first non-empty set $S$ of
players choosing Stop determines the absorbing payoff vector $r_S$.
Continuing forever has payoff zero. We view this as a mean-payoff game
with one absorbing state for each non-empty stop set $S$, whose self-loop
has reward $r_S$, and reward zero at the non-absorbing state. Its mean
payoff equals the quitting payoff on every play.
\citeauthor{SV2001} \cite[Theorem~1.2]{SV2001} show the existence of
$\eps$-equilibria that are stationary or ``cyclic'', in which the
players' behaviour repeats after finitely many stages. Such an
equilibrium can be implemented with public memory that advances
deterministically, one mode per stage of the cycle, and so can be
computed using Corollary 8.2.

\begin{corollary}
For every fixed $k\geq1$, given a $k$-player quitting game with
$r_{\{i\}}^i=1$ and $r_S^i\leq1$ if $i\in S$, and $\eps>0$,
an ordinary $\eps$-Nash equilibrium in $\PBSB{(B,\ldots,B)}$
can be computed in \FNPNP, for some bound $B$ polynomial in the input length.
Rewards and $\eps$ are rational, with numerators and positive
denominators encoded in unary and signs given separately.
\end{corollary}
```

and the last step of the proof: "We can now apply Corollary 8.2 with unary bound $B$."

The paper applies Corollary 8.2 to the quitting game itself; Corollary 8.2 takes an encoded
mean-payoff game, so the frozen `corollary_8_5_stmt` runs on `quitInput r`. This
statement is the identification implicit in "apply Corollary 8.2": an ordinary `ε`-NE in
`PBSB(𝐛)` of the represented mean-payoff game is the same thing as an ordinary `ε`-NE in
`PBSB(𝐛)` of the quitting game.

Reading choices.
* **The two games.** Left: `qgame` with `(quitInput r).Represents qgame` (states and signals
  `Fin (2^k)`, actions `Fin 2`), in its public-observation model `qgame.asObserved` (state =
  game state and signal vector), with the mean-payoff objective of player `i`
  `meanObjective` of label component `i`, exactly the output side of `corollary_8_5_stmt`.
  Right: the paper's quitting game `QuitRewards.game` (state = stop set, `∅` the live state,
  action `true` = Stop), with player `i`'s payoff `QuitRewards.objective` of the real casts of
  `r` read on the original component of the expanded trace (`forgetModes`), exactly as in the
  frozen `corollary_8_5_witness_stmt`.
* **Rows.** Rows `p` on the encoded observations are translated to rows `p'` on stop sets by
  reading `p` at the observation that the encoded game shows in stop set `S`: the state
  `code S` (the indicator vector of `S` as a number, `QuitInput.code`) and every player's
  signal `code S` (in `quitInput r` every player observes the new state, and the initial signal
  is the code of `∅`). Actions are translated by `1 ↔ true` (Stop), `0 ↔ false` (Continue):
  the action row is pushed forward along `a ↦ (a = 1)`, and the update row after Bool action
  `a` is that after Fin action `if a then 1 else 0`. Modes and bounds are unchanged, so `p'`
  is in `PBSB(𝐛)` whenever `p` is. Rows of `p` at observations that do not encode a stop set
  are never used (no such observation is reachable), which is why the claim can be an
  equivalence.
* **Claim.** For every bound vector `𝐛`, initial public modes, rows `p` and real `ε`: `p` is
  an ordinary `ε`-NE of the expanded encoded game iff `p'` is one of the expanded quitting game.
  Ordinary means every behavioural deviation (`fun _ => Set.univ`) with the deviator's own
  initial mode, as in the other frozen Section 8 statements. With `corollary_8_5_stmt` (whose outputs
  are `q.paired` for `q : PublicRows`), every output of the search translates to an ordinary
  `ε`-NE of `QuitRewards.game` in `PBSB(B,…,B)`.
* **Premises.** Only `(quitInput r).Represents qgame`. The normalisation
  `QuitRewards.IsNormalized`, `1 ≤ k` and `0 < ε` are not needed for the identification and are
  not assumed; dropping them only strengthens the statement. No external result is used. -/
def corollary_8_5_bridge_stmt : Prop :=
  ∀ (k : ℕ) (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ)
    (qgame : Game k (Fin (2 ^ k)) (Fin 2) (Fin (2 ^ k))),
    (quitInput r).Represents qgame →
    ∀ (b : Fin k → ℕ) (initial : Modes b)
      (p : PublicRows (Fin (2 ^ k) × (Fin k → Fin (2 ^ k))) (fun _ : Fin k => Fin 2) b)
      (ε : ℝ),
      let code : Finset (Fin k) → Fin (2 ^ k) := fun S =>
        QuitInput.code fun i => if i ∈ S then 1 else 0
      let obs : Finset (Fin k) → Fin (2 ^ k) × (Fin k → Fin (2 ^ k)) := fun S =>
        (code S, fun _ => code S)
      let p' : PublicRows (Finset (Fin k)) (fun _ : Fin k => Bool) b :=
        ⟨fun i S m => (p.act i (obs S) m).image fun a : Fin 2 => decide (a = 1),
          fun i S m a => p.up i (obs S) m (if a then 1 else 0)⟩
      (qgame.asObserved.IsPublicEpsNash b initial (fun _ => Set.univ)
          (fun i => meanObjective fun w : Fin k → qgame.rewards => ((w i : ℚ) : ℝ))
          ε p.paired ↔
        (QuitRewards.game (k := k)).IsPublicEpsNash b initial (fun _ => Set.univ)
          (fun i ω => QuitRewards.objective (fun s j => (r s j : ℝ)) i (forgetModes ω))
          ε p'.paired)

end FMS.Statements

end
