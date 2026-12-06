module

public import FMS.Defs.ExFOR
public import FMS.Defs.ExFORWitness
public import FMS.Defs.FORClear
public import FMS.Defs.HistoryStrategy

/-!
# Section 6: FO(ℝ) expressibility

Lemmas 6.1, 6.3, 6.4 and 6.5 (Example 6.2 is not a claim), and the unnumbered input-constant
system of the paragraph "Encoding the input constants succinctly" in Section 6.2.

The constructions are those of `FMS/Defs/ExFOR*.lean`, whose module docstrings record the
design decisions. Conventions used in every statement below:

* The game is given as encoded input `G : GameInput k states actions signals rewards entries`
  (numbered alphabets, explicit sparse outcome table with ANR coefficients). `G.Valid` is the
  positive-row-sum class, which contains the ANR tables of Section 2 (it omits the
  closeness-to-one condition), so a statement over `G.Valid` implies the paper's. The semantic
  game is any `game : Game k (Fin states) (Fin actions) (Fin signals)` with `G.Represents game`.
* `|𝕊| = signals`, `|A| = actions`, `𝐛[i] = b i`. Strategies do not depend on the player
  index, so `Strat_i` is `strat signals (b i) actions`. The paper's initial mode `1` is index
  `0 : Fin (b i)`. The paper's player 1 is `0 : Fin k`.
* `𝔼^σ[𝒪_i]` is `game.payoff σ i`. `ε`-NE / `ε`-achieving wrt `𝓑(𝐛)` are
  `Game.IsEpsNashBounded` / `Game.EpsAchievesWrt (boundedProfiles b)` (`FMS/Defs/Solution.lean`).
* Mathlib has no complexity classes, so "polynomial size" is an explicit bound
  `size ≤ C * (n + 1) ^ e` with `FOR.QFMatrix.size` / `FOR.Formula.size` and the encoded input
  size `GameInput.inputSize` (unary memory bounds, binary numbers). For "fixed `k`" the
  constants `C e` are quantified after `k` and before everything else.
* If some `b i = 0`, `𝓑ᵢ(𝐛)` is empty (an implementation has an initial mode), so both decision
  problems are false; the sentences are then `∃⁰∀⁰ false`. The paper assumes positive bounds
  ($\vec{b}\in\mathbb Z_+^k$); the equivalences of Lemma 6.4 need no premise on `b`.
-/

@[expose] public section

namespace FMS

namespace Statements

open FMS.FOR FMS.FOR.ExFOR

/-- **Lemma 6.1**, correspondence for one player:

```tex
For any $k$-player game $G$ and $i\le k$,
one can construct a polynomial-size $\FOR$ formula $\text{Strat}_i(\vec{x_i})$,
with
$|\vec{x_i}|=\card{\signals}\cdot\vec b[i]\cdot
\card{\actions}\cdot(1+\vec b[i])$
variables,
such that satisfying assignments of $\vec{x_i}$ correspond to
$\vec b[i]$-mode implementations (with initial mode $1$) of strategies
in $\BSP{i}{\vec b}$ for player~$i$. Different implementations may
describe the same strategy on all observable histories.
```

Here `s = |𝕊|`, `b = 𝐛[i]`, `a = |A|` and `Strat_i = strat s b a` (`FMS/Defs/ExFORStrategy.lean`).
The claim is stated in four parts:

1. the number of variables;
2. satisfying assignments are exactly the encodings `encodeStrategy act up` of `b`-mode
   tables (`act : M × 𝕊 → 𝒟(A)`, `up : M × 𝕊 × A → 𝒟(M)` with `M = Fin b`), and there is one
   only if `b ≥ 1` (an implementation needs an initial mode);
3. the decoded implementation `decodeStrategy x h` has memory `Fin b`, so lies in `𝓑ᵢ(𝐛)`,
   its initial mode is index `0` (the paper's mode 1), and re-encoding its tables gives `x`;
4. every strategy in `𝓑ᵢ(𝐛)` is reached: `τ ∈ 𝓑ᵢ(𝐛)` iff it has a labelling `InitialLabel τ b`
   of its modes into `Fin b` putting its initial mode at index 0, and for every such
   labelling the padded encoding `encodePadded τ label` satisfies `Strat_i` and decodes to an
   implementation of the same strategy, i.e. with the same behavioural representative
   `FMStrategy.toHistoryStrategy` on all personal histories. (This is the paper's "pad a
   strategy using fewer than `𝐛[i]` modes with unused modes"; the last sentence of the lemma,
   that the correspondence is not injective on strategies, is a remark, not a claim.)

The polynomial size is `lemma_6_1_size_stmt`; the profile version is
`lemma_6_1_profile_stmt`. -/
def lemma_6_1_stmt : Prop :=
  ∀ s b a : ℕ,
    stratWidth s b a = s * b * a * (1 + b) ∧
    (∀ x : Fin (stratWidth s b a) → ℝ,
      (strat s b a).realize x ↔
        ∃ (_ : 0 < b) (act : Fin b → Fin s → Distr (Fin a))
          (up : Fin b → Fin s → Fin a → Distr (Fin b)), x = encodeStrategy act up) ∧
    (∀ (x : Fin (stratWidth s b a) → ℝ) (h : (strat s b a).realize x),
      decodeStrategy x h ∈ boundedStrategies b ∧
      ((decodeStrategy x h).m₀ : Fin b).val = 0 ∧
      encodeStrategy (b := b) (decodeStrategy x h).act (decodeStrategy x h).up = x) ∧
    (∀ τ : FMStrategy (Fin a) (Fin s), τ ∈ boundedStrategies b ↔ Nonempty (InitialLabel τ b)) ∧
    (∀ (τ : FMStrategy (Fin a) (Fin s)) (label : InitialLabel τ b),
      ∃ h : (strat s b a).realize (encodePadded τ label),
        (decodeStrategy _ h).toHistoryStrategy = τ.toHistoryStrategy)

/-- **Lemma 6.1**, profile version used in Steps 2 and 3 of Section 6. Section 6.1 encodes
strategies "(and thus strategy profiles in $\BSB{\vec{b}}$)"; the lemma (quoted in full at
`lemma_6_1_stmt`) states:

```tex
such that satisfying assignments of $\vec{x_i}$ correspond to
$\vec b[i]$-mode implementations (with initial mode $1$) of strategies
in $\BSP{i}{\vec b}$ for player~$i$.
```

For a profile, `stratProfile s a b` is the conjunction of the `Strat_i` on the players' blocks
of a joint valuation (`profileIndex`). Its satisfying assignments decode to profiles in `𝓑(𝐛)`
(`decodeProfileAssignment`), and every profile `σ ∈ 𝓑(𝐛)` has a satisfying encoding
`encodeBoundedProfile σ hσ` whose decoding implements, player by player, the same strategies
(same `FMStrategy.toHistoryStrategy`). -/
def lemma_6_1_profile_stmt : Prop :=
  ∀ (k s a : ℕ) (b : Fin k → ℕ),
    (∀ x : Fin (profileWidth s a b) → ℝ,
      (stratProfile s a b).realize x ↔
        ∀ i, (strat s (b i) a).realize (fun j => x (profileIndex b ⟨i, j⟩))) ∧
    (∀ (x : Fin (profileWidth s a b) → ℝ) (hx : (stratProfile s a b).realize x),
      decodeProfileAssignment x hx ∈ boundedProfiles b) ∧
    (∀ (σ : FMProfile k (Fin a) (Fin s)) (hσ : σ ∈ boundedProfiles b),
      ∃ h : (stratProfile s a b).realize (encodeBoundedProfile σ hσ),
        ∀ i, (decodeProfileAssignment _ h i).toHistoryStrategy = (σ i).toHistoryStrategy)

/-- **Lemma 6.1**, size part:

```tex
one can construct a polynomial-size $\FOR$ formula $\text{Strat}_i(\vec{x_i})$,
```

With `s = |𝕊|`, `b = 𝐛[i]` (unary in the input) and `a = |A|`: one polynomial bound, uniform in
`s b a`, on the size (`FOR.QFMatrix.size`) of `strat s b a`. -/
def lemma_6_1_size_stmt : Prop :=
  ∃ C e : ℕ, ∀ s b a : ℕ, (strat s b a).size ≤ C * (s + b + a + 1) ^ e

/-- Section 6.2, **input constants** (unnumbered paragraph "Encoding the input constants
succinctly"; the unique solution is also claimed in Lemma 6.3):

```tex
For each game state $v$, joint action $\vec a$, and outcome $o=(\vec r,\vec s',v')$,
let $\tilde\delta_{v,\vec a,o}$ be the coefficient for $o$ in the ANR of the
transition distribution $\Delta(v,\vec a)$ (see Section 2).
The transition probability is the coefficient
divided by the positive row sum:
$\Delta(v,\vec a)(o)=\tilde\delta_{v,\vec a,o}/\sum_{o'}\tilde\delta_{v,\vec a,o'}$.
We encode the numerical input data once, using a quantifier-free system
of equations $\mathcal C_G(\vec c)$, and use the same variables $\vec c$
in every payoff calculation. In particular, the variable $\delta_{v,\vec a,o}$
in $\vec c$ for this transition probability is constrained by
\[
 \delta_{v,\vec a,o}\sum_{o'}\tilde\delta_{v,\vec a,o'}=\tilde\delta_{v,\vec a,o}.
\]
We likewise include a variable in $\vec c$ for each succinctly encoded
reward $\vec r[i]$, constrained to equal that reward. In the following encodings,
$\Delta(v,\vec a)(o)$ and $\vec r[i]$ denote
these variables.
A zero coefficient is fixed by $\tilde\delta_{v,\vec a,o}=0$. For a positive
coefficient $\tilde\delta_{v,\vec a,o}=f2^{-e}$, we introduce the powers
$h_0=1/2$, $h_{\ell+1}=h_\ell^2$ up to the binary length of
$e$ and a chain of products selecting $h_\ell$ for each set bit
of $e$, and set $\tilde\delta_{v,\vec a,o}$ to $f$ times the final product.
A negative exponent uses $h_0=2$ instead. The same construction
handles a succinctly encoded input threshold or $\epsilon$ when needed.
Every equation, and hence $\mathcal C_G$,
has a unique solution in its newly introduced variables.
```

`𝒞_G` is `G.constantMatrix numbers`, where `numbers` are the extra succinct inputs (`θ, ε` in
Step 3, `decisionNumbers`). For valid input: it has exactly one solution; in it the
normalised-probability coordinate of each table entry `t` is `G.probability t` (coefficient
over row sum), the raw coefficient coordinate is the coefficient's value `f·2^{-e}`, the
reward coordinate of each alphabet reward and each extra coordinate hold their values; and
all its equations have degree at most `2`. The polynomial size ("polynomially many variables,
equations and coefficient bits even if `|e|` is exponentially large") is
`exFO_constants_size_stmt`. -/
def exFO_constants_stmt : Prop :=
  ∀ (k states actions signals rewards entries extra : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (numbers : Fin extra → InputNumber),
    G.Valid →
      (∃! c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c) ∧
      (∀ c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c →
        (∀ t, c (G.probIndex numbers t) = (G.probability t : ℝ)) ∧
        (∀ t, c (G.coeffIndex numbers t) = ((G.entry t).coeff.number.value : ℝ)) ∧
        (∀ r, c (G.rewardIndex numbers r) = ((G.reward r).value : ℝ)) ∧
        (∀ i, c (G.extraIndex numbers i) = ((numbers i).value : ℝ))) ∧
      (G.constantMatrix numbers).degree ≤ 2

/-- Section 6.2, **input constants**, size part (unnumbered; last sentence of the paragraph
"Encoding the input constants succinctly"):

```tex
Note that there are polynomially many variables, equations
and coefficient bits even if $|e|$ is exponentially large.
```

One polynomial bound in the encoded input size, uniform in all parameters, on the number of
variables (`constantWidth`) and the size of `𝒞_G` (which charges every equation, monomial and
coefficient bit). The memory bounds play no role here; `inputSize` is taken at `b = 0`. -/
def exFO_constants_size_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (k states actions signals rewards entries extra : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (numbers : Fin extra → InputNumber),
      G.constantWidth numbers ≤ C * (G.inputSize (fun _ => 0) numbers + 1) ^ e ∧
      (G.constantMatrix numbers).size ≤ C * (G.inputSize (fun _ => 0) numbers + 1) ^ e

/-- **Lemma 6.3**, correctness part:

```tex
For any $k$-player game $G$ and player $i$, one can construct a
quantifier-free formula
\[
 \Phi_i(\vec{x}_1,\dots,\vec{x}_k,y,\vec{w};\vec{c})
\]
and a quantifier-free formula $\mathcal C_G(\vec c)$ of polynomial size
in the input and $N$, such that $\mathcal C_G$ has a unique solution
$\vec c_G$ and, whenever $\text{Strat}_j(\vec x_j)$ holds for every $j$,
with corresponding profile $\sigma$ as in Lemma 6.1,
\[
 \exists\vec w\,
 \Phi_i(\vec{x}_1,\dots,\vec{x}_k,y,\vec w;\vec c_G)
 \quad\Longleftrightarrow\quad
 y=\ExpOf{\sigma}{}{\obj_i}.
\]
The number of variables and polynomial constraints is polynomial
in the input length and $N$, and
their degrees are bounded by a function of $k$.
Consequently the existential $\FOR$ formula
\[
 \text{Val}_i(\vec x_1,\dots,\vec x_k,y)\eqdef
 \exists\vec c\,\exists\vec w\,\bigl(\mathcal C_G(\vec c)\wedge
 \Phi_i(\vec x_1,\dots,\vec x_k,y,\vec w;\vec c)\bigr)
\]
holds if and only if $y=\ExpOf{\sigma}{}{\obj_i}$.
```

`Φ_i` is `G.payoffMatrix numbers b hb i` on the coordinate blocks `(x, y, w, c)`
(`G.payoffAssignment`), `𝒞_G` is `G.constantMatrix numbers`, `Val_i` is
`G.valueFormula numbers b hb i` with free variables `(x, y)`, and `σ` is
`decodeProfileAssignment x hx`. The premise `hb : ∀ j, 0 < b j` (needed to build `Φ_i`, whose
initial chain state uses mode `0`) is implied by `Strat_j(x⃗_j)` for every `j`. The extra
succinct inputs `numbers` are arbitrary (the same `𝒞` is shared with Step 3). The
equivalence is stated for every solution `c` of `𝒞_G`; together with `∃!` this is the
statement at `c⃗_G`. Only `y = game.payoff σ i` is claimed, not that the snapshots are the
induced chain (first-snapshot durations are `1` off the support, as in the paper). The size
and degree part is `lemma_6_3_size_stmt`. -/
def lemma_6_3_stmt : Prop :=
  ∀ (k states actions signals rewards entries extra : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (numbers : Fin extra → InputNumber),
    G.Valid → G.Represents game →
      (∃! c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c) ∧
      ∀ (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
        (x : Fin (profileWidth signals actions b) → ℝ)
        (hx : (stratProfile signals actions b).realize x) (y : ℝ),
        (∀ c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c →
          ((∃ w, (G.payoffMatrix numbers b hb i).realize (G.payoffAssignment numbers b x y w c))
            ↔ y = game.payoff (decodeProfileAssignment x hx) i)) ∧
        ((G.valueFormula numbers b hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
          y = game.payoff (decodeProfileAssignment x hx) i)

/-- **Lemma 6.3**, size and degree part (the lemma is quoted in full at `lemma_6_3_stmt`):

```tex
and a quantifier-free formula $\mathcal C_G(\vec c)$ of polynomial size
in the input and $N$,
```

```tex
The number of variables and polynomial constraints is polynomial
in the input length and $N$, and
their degrees are bounded by a function of $k$.
```

`N = |S| · |𝕊|^k · ∏ 𝐛[i]` is `GameInput.stateCount b`; the input length is
`G.inputSize b numbers`. For each `k` there are `C e` with: the number of variables of `Φ_i`
(`payoffWidth`, which includes `x⃗, y, w⃗, c⃗`) and the sizes of `𝒞_G`, `Φ_i` and `Val_i` are at
most `C * (inputSize + N + 1) ^ e`; the size charges every constraint. The degree of `Φ_i` is at
most `max 3 (2k+2)` (`2k+2` at the initial snapshot, `3` for the merged labels and final
values, as in the paragraphs "Setting the initial values" and "Correctness and size" of
Section 6.2) and that of `𝒞_G` at most `2` (`exFO_constants_stmt`). -/
def lemma_6_3_size_stmt : Prop :=
  ∀ k : ℕ, ∃ C e : ℕ,
    ∀ (states actions signals rewards entries extra : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (numbers : Fin extra → InputNumber) (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k),
      let n := G.inputSize b numbers +
        GameInput.stateCount (states := states) (signals := signals) b
      G.payoffWidth numbers b ≤ C * (n + 1) ^ e ∧
      (G.constantMatrix numbers).size ≤ C * (n + 1) ^ e ∧
      (G.payoffMatrix numbers b hb i).size ≤ C * (n + 1) ^ e ∧
      (G.valueFormula numbers b hb i).size ≤ C * (n + 1) ^ e ∧
      (G.payoffMatrix numbers b hb i).degree ≤ max 3 (2 * k + 2)

/-- **Lemma 6.4**, correctness of the `ε`-Nash sentence:

```tex
For fixed $k$, given a $k$-player game, unary memory bounds $\vec b$,
a binary-encoded $\theta$, and $\epsilon\ge0$, one can construct polynomial-size $\FOR$ sentences for the existence
of a strategy that $\epsilon$-achieves $\theta$ and of an
$\epsilon$-Nash equilibrium with respect to $\BSB{\vec b}$,
respectively. Each has an existential block followed by a universal
block, polynomially many variables and constraints, bounded
polynomial degree, and integer coefficients of
polynomial bit length.
```

The sentence is `G.nashSentence b θ ε`, the prenexed form of the `ε`-Nash display of
Section 6.3 (Step 3): the universal blocks of the `k` deviation clauses are joined into one
block and the conjuncts moved under it (sound since every `Fin w → ℝ` is inhabited).
It holds iff some finite-memory profile is an `ε`-NE wrt `𝓑(𝐛)`. The game is any semantic game
represented by the valid input. No premise `2 ≤ k` and none on `b` (if some `b i = 0` both
sides are false). Size: `lemma_6_4_size_stmt`; prefix and degree: `lemma_6_4_depth_stmt`. -/
def lemma_6_4_nash_stmt : Prop :=
  ∀ (k states actions signals rewards entries : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (b : Fin k → ℕ) (θ ε : InputNumber),
    G.Valid → G.Represents game → 0 ≤ ε.value →
      (Sentence.realize (G.nashSentence b θ ε) ↔
        ∃ σ : FMProfile k (Fin actions) (Fin signals),
          game.IsEpsNashBounded b (ε.value : ℝ) σ)

/-- **Lemma 6.4**, correctness of the threshold sentence (the lemma is quoted in full at
`lemma_6_4_nash_stmt`):

```tex
one can construct polynomial-size $\FOR$ sentences for the existence
of a strategy that $\epsilon$-achieves $\theta$
```

in the two-player zero-sum case of Section 6.3 (Step 3). The sentence is
`G.thresholdSentence b θ ε`, the prenexed form of the threshold display of Step 3 (the
conjuncts moved under the universal block). It holds iff some finite-memory strategy of
player 1 (`0 : Fin 2`) `ε`-achieves `θ` wrt `𝓑(𝐛)` (`EpsAchievesWrt`, which also requires an
admissible opponent). `game.IsZeroSum` is the paper's hypothesis (the sentence does not use
it). -/
def lemma_6_4_achieve_stmt : Prop :=
  ∀ (states actions signals rewards entries : ℕ)
    (G : GameInput 2 states actions signals rewards entries)
    (game : Game 2 (Fin states) (Fin actions) (Fin signals))
    (b : Fin 2 → ℕ) (θ ε : InputNumber),
    G.Valid → G.Represents game → game.IsZeroSum → 0 ≤ ε.value →
      (Sentence.realize (G.thresholdSentence b θ ε) ↔
        ∃ τ : FMStrategy (Fin actions) (Fin signals),
          game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ)

/-- **Lemma 6.4**, size and integer-coefficient part:

```tex
For fixed $k$, given a $k$-player game, unary memory bounds $\vec b$,
a binary-encoded $\theta$, and $\epsilon\ge0$, one can construct polynomial-size $\FOR$ sentences for the existence
of a strategy that $\epsilon$-achieves $\theta$ and of an
$\epsilon$-Nash equilibrium with respect to $\BSB{\vec b}$,
respectively. Each has an existential block followed by a universal
block, polynomially many variables and constraints, bounded
polynomial degree, and integer coefficients of
polynomial bit length.
```

The bound `B = C * (n + 1) ^ e` is in the encoded input size
`n = G.inputSize b (decisionNumbers θ ε)` (game, unary `𝐛`, binary `θ, ε`). For the Nash
sentence `C e` depend only on the fixed `k`; the threshold sentence is for `k = 2`.

* `p.size ≤ B`: the sentence `p` as constructed (rational coefficients) has polynomial size;
  `Formula.size` charges every bound variable, constraint, monomial and coefficient bit.
* "integer coefficients of polynomial bit length": `pInt = p.clearDenominators` multiplies
  both sides of each comparison by the product of their denominators (`FMS/Defs/FORClear.lean`).
  It is equivalent to `p` (`Sentence.realize_clearDenominators`, proved in `Defs`) and has
  the same written prefix (`Formula.prefixBlocks_clearDenominators`). `pInt` has polynomial
  size, integer coefficients on both sides of every comparison (`integerCoefficients`), and
  `pInt.matrixBounds B (max 3 (2k+2)) B`: at most `B` comparisons, matrix degree at most
  `max 3 (2k+2)` (the ceiling of `lemma_6_4_depth_stmt`, a function of the fixed `k`), and
  for every comparison the collected coefficients of the difference of its sides are integers
  of at most `B` bits including sign. -/
def lemma_6_4_size_stmt : Prop :=
  (∀ k : ℕ, ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (θ ε : InputNumber),
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      let p := G.nashSentence b θ ε
      let pInt := p.clearDenominators
      p.size ≤ B ∧ pInt.size ≤ B ∧ pInt.integerCoefficients ∧
        pInt.matrixBounds B (max 3 (2 * k + 2)) B) ∧
  (∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      let p := G.thresholdSentence b θ ε
      let pInt := p.clearDenominators
      p.size ≤ B ∧ pInt.size ≤ B ∧ pInt.integerCoefficients ∧
        pInt.matrixBounds B (max 3 (2 * 2 + 2)) B)

/-- **Lemma 6.4**, prefix and degree part (the lemma is quoted in full at
`lemma_6_4_nash_stmt`):

```tex
Each has an existential block followed by a universal
block, polynomially many variables and constraints, bounded
polynomial degree,
```

Each sentence is `existsForall M` (one existential block of width `eW`, then one universal
block of width `uW`, then the quantifier-free matrix `M`), so its alternation depth is at most
`2`; the matrix degree is at most `max 3 (2k+2)` (a function of the fixed `k`). When all
memory bounds are positive (and, for the Nash sentence, `k ≥ 1`) both blocks are nonempty, as
Lemma 6.5 requires of its blocks. -/
def lemma_6_4_depth_stmt : Prop :=
  (∀ (k states actions signals rewards entries : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (θ ε : InputNumber),
    (G.nashSentence b θ ε).altDepth ≤ 2 ∧
    ∃ (eW uW : ℕ) (M : QFMatrix (eW + uW)),
      G.nashSentence b θ ε = existsForall M ∧ M.degree ≤ max 3 (2 * k + 2) ∧
      (0 < k → (∀ i, 0 < b i) → 1 ≤ eW ∧ 1 ≤ uW)) ∧
  (∀ (states actions signals rewards entries : ℕ)
    (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber),
    (G.thresholdSentence b θ ε).altDepth ≤ 2 ∧
    ∃ (eW uW : ℕ) (M : QFMatrix (eW + uW)),
      G.thresholdSentence b θ ε = existsForall M ∧ M.degree ≤ max 3 (2 * 2 + 2) ∧
      ((∀ i, 0 < b i) → 1 ≤ eW ∧ 1 ≤ uW))

/-- **Lemma 6.5**:

```tex
Consider a true \FOR\ sentence
\[
  \exists\vec x^1\,\forall\vec x^2\,\exists\vec x^3\cdots Q_\omega\vec x^\omega.\;
  \varphi(\vec x^1,\vec x^2,\dots,\vec x^\omega),
\]
with alternating, non-empty quantifier blocks, where $\vec x^\ell=(x^\ell_1,\dots,x^\ell_{n_\ell})$ for each $\ell\le\omega$,
and $\varphi$ consists of Boolean combinations over
$s$ polynomial inequalities,
where each polynomial is of degree at most $d$, has integer coefficients and the bit-size of each coefficient is at most $\tau$.
Then there exists $\vec x'=(x_1',\dots,x_{n_1}')$ such that
\[
  \forall\vec x^2\,\exists\vec x^3\cdots Q_\omega\vec x^\omega.\;
  \varphi(\vec x',\vec x^2,\dots,\vec x^\omega)
\]
holds and such that, for each $i\le n_1$, either
$2^{-\tau (2d)^{\prod_{\ell=1}^\omega O(n_\ell)}}\leq |x_i'|\leq 2^{\tau (2d)^{\prod_{\ell=1}^\omega O(n_\ell)}}$ or $x_i'=0$.
```

The sentence is `.block .ex n₁ body`; its written blocks (`prefixBlocks`) alternate (adjacent
kinds differ) and are nonempty (`1 ≤ n_ℓ`, as in the paper's "non-empty quantifier blocks",
so that the product in the exponent does not vanish). `matrixBounds s d τ`: at most `s`
comparisons, syntactic degree at most `d`, and each comparison is an integer sign test whose
collected coefficients have at most `τ` bits including sign. The `O(n_ℓ)` is a uniform
constant `C` (`C * n_ℓ`), and `d` is raised to at least `2` as in the proof: the exponent is
`witnessExponent C d τ blocks = τ * (2 * max 2 d) ^ ∏_ℓ (C * n_ℓ)`. As in the paper, the bound
does not depend on `s`. -/
def lemma_6_5_stmt : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n₁ s d τ : ℕ) (body : Formula (0 + n₁)),
      let p : Sentence := .block .ex n₁ body
      (∀ q ∈ p.prefixBlocks, 1 ≤ q.2) →
      p.prefixBlocks.IsChain (fun q q' => q.1 ≠ q'.1) →
      p.matrixBounds s d τ →
      Sentence.realize p →
      ∃ x : Fin n₁ → ℝ,
        body.realize (Fin.append Fin.elim0 x) ∧
        ∀ i, x i = 0 ∨
          ((2 : ℝ) ^ (-(witnessExponent C d τ p.prefixBlocks : ℤ)) ≤ |x i| ∧
            |x i| ≤ (2 : ℝ) ^ (witnessExponent C d τ p.prefixBlocks))

end Statements

end FMS

end
