module

public import FMS.Defs.ANR

/-!
# Proposition 7.7 and Lemma 7.8: floating-point closeness and ANRs

Proposition 7.7 (cited in the paper from `[FMB2013]`, Lemmas 1–4) and Lemma 7.8 (cited from
`[FMB2013]`, Lemmas 5 and 6). The definitions are those of `FMS/Defs/Floats.lean` and
`FMS/Defs/ANR.lean`.

Conventions:

* `ℚ(u)` is `UFloat u` (read through `UFloat.toReal`); "`x` is `(u,i)`-close to `y`" is
  `UClose u i x y`, which also records that `x, y ≥ 0` (the paper defines closeness for
  non-negative reals only) and `2 ≤ u`.
* **Domain `2 ≤ u`.** The paper's closeness `rdist(x,x') ≤ (1-2^{-u+1})^{-i}-1` is
  undefined at `u = 1`, and `ℚ(0) = {0}`. The published Proposition 7.7(1) assumes an integer
  `u ≥ 2`; `UClose` requires `2 ≤ u`, and the existence claims below assume `2 ≤ u`. Nothing
  in Section 7 uses smaller `u`.
* The rounded operations `⊕ᵘ, ⊗ᵘ, ⊘ᵘ` ("rounding down the result of the corresponding
  arithmetic operation to the nearest value in `ℚ(u)`", Section 7.3) are the
  relations `UFloat.RoundedAdd/Mul/Div a b c` ("`c` is the result"); the claims about their
  results are stated for every `c` satisfying the relation. The iterated sum `⊕ᵘ_{j=1…m}` is
  `UFloat.RoundedSum UFloat.RoundsDown` on `List.ofFn a` (right-associated; the paper fixes no
  association).
-/

@[expose] public section

namespace FMS

namespace Statements

/-- **Proposition 7.7(1)** (cited in the paper from `[FMB2013]`, Lemmas 1–4).

```tex
For every $x\in\nnreals$ and integer $u\ge2$ there exists $x'\in\+Q(u)$ that is $(u,1)$-close to $x$.
```

The hypothesis `2 ≤ u` is the published "integer $u\ge2$". -/
def proposition_7_7_1_stmt : Prop :=
  ∀ (u : ℕ) (x : ℝ), 2 ≤ u → 0 ≤ x →
    ∃ x' : UFloat u, UClose u 1 x'.toReal x

/-- **Proposition 7.7(2)**.

```tex
If $x$ is $(u,i)$-close to $y$ and $y$ is $(u,j)$-close to $z$, then
$x$ is $(u,i+j)$-close to $z$.
``` -/
def proposition_7_7_2_stmt : Prop :=
  ∀ (u i j : ℕ) (x y z : ℝ), UClose u i x y → UClose u j y z → UClose u (i + j) x z

/-- **Proposition 7.7(3)**.

```tex
Let $x$, $\tilde{x}$, $y$, $\tilde{y}$ be non-negative numbers
such that $x$ is $(u,i)$-close to $\tilde{x}$ and $y$ is
$(u,j)$-close to $\tilde{y}$.
Then, $x+y$ is $(u,\text{max}(i,j))$-close to $\tilde{x}+\tilde{y}$,
$xy$ is $(u,i+j)$-close to $\tilde{x}\tilde{y}$, and
$x/y$ is $(u,i+j)$-close to $\tilde{x}/\tilde{y}$, provided
$y,\tilde{y}>0$.
```

Non-negativity is part of `UClose`. -/
def proposition_7_7_3_stmt : Prop :=
  ∀ (u i j : ℕ) (x x' y y' : ℝ), UClose u i x x' → UClose u j y y' →
    UClose u (max i j) (x + y) (x' + y') ∧
    UClose u (i + j) (x * y) (x' * y') ∧
    (0 < y → 0 < y' → UClose u (i + j) (x / y) (x' / y'))

/-- **Proposition 7.7(4)**.

```tex
If $x'\in \+Q(u)$ is $(u,i)$-close to $x$ and
$y'\in \+Q(u)$ is $(u,j)$-close to $y$, then
$x'\oplus^uy'$ is $(u,\max(i,j)+1)$-close to $x+y$;
if $y,y'>0$, $x'\oslash^uy'$ is $(u,i+j+1)$-close to $x/y$;
and
$x'\otimes^uy'$ is $(u,i+j+1)$-close to $xy$.
```

`x' = a`, `y' = b` (closeness is symmetric, so "`a` close to `x`" is written
`UClose u i x a.toReal`), and `c` is the rounded result. `y' > 0` is part of
`UFloat.RoundedDiv`. -/
def proposition_7_7_4_stmt : Prop :=
  ∀ (u i j : ℕ) (x y : ℝ) (a b c : UFloat u),
    UClose u i x a.toReal → UClose u j y b.toReal →
    (UFloat.RoundedAdd a b c → UClose u (max i j + 1) (x + y) c.toReal) ∧
    (0 < y → UFloat.RoundedDiv a b c → UClose u (i + j + 1) (x / y) c.toReal) ∧
    (UFloat.RoundedMul a b c → UClose u (i + j + 1) (x * y) c.toReal)

/-- **Lemma 7.8(1)** (cited in the paper from `[FMB2013]`, Lemmas 5 and 6).

```tex
For any probability distribution $q=(q_1,q_2,\ldots,q_m)$
there exist
$(p_1,p_2,\ldots,p_m)\in\+P(u)$ so that for all $i$,
$q_i$ and $p_i$ are $(u,2m+2)$-close.
```

`𝒫(u)` on `{1,…,m}` is `ANR.distributions (X := Fin m) u`. The hypothesis `2 ≤ u` makes
explicit the paper's standing range of `u` (Proposition 7.7(1)); `𝒫(0)` is empty and
closeness is undefined at `u = 1`. -/
def lemma_7_8_1_stmt : Prop :=
  ∀ (u m : ℕ) (q : Distr (Fin m)), 2 ≤ u →
    ∃ p ∈ ANR.distributions (X := Fin m) u, ∀ i, UClose u (2 * m + 2) (q i) (p i)

/-- **Lemma 7.8(2)**.

```tex
Suppose that
$a_1,a_2,\ldots,a_m\in\+Q(u)$ with $\sum_{j=1}^m a_j>0$, and
for all $i=1\ldots m$ let
$p'_i=a_i\oslash^u\bigoplus^u_{j=1\ldots m} a_j$
and
$p_i=p'_i / \sum_{j=1\ldots m} p'_j$.
Then
$(p'_1,p'_2,\ldots,p'_m)$ is an \ANR\ of
$(p_1,p_2,\ldots,p_m)\in\+P(u)$.
```

`s` is the rounded sum `⨁ᵘ_j a_j` and `b i = p'_i`. The conclusion: there is an ANR with
coefficients exactly `b`, and the distribution it represents is `p_i = p'_i / ∑_j p'_j`.
The published hypothesis `\sum_j a_j > 0` is `0 < UFloat.coeffSum a`; `2 ≤ u` is the
paper's standing range of `u`. -/
def lemma_7_8_2_stmt : Prop :=
  ∀ (u m : ℕ) (a b : Fin m → UFloat u) (s : UFloat u), 2 ≤ u →
    0 < UFloat.coeffSum a →
    UFloat.RoundedSum UFloat.RoundsDown (List.ofFn a) s →
    (∀ i, UFloat.RoundedDiv (a i) s (b i)) →
    ∃ row : ANR u (Fin m), row.coeff = b ∧
      ∀ i, row.toDistr i = (b i).toReal / ∑ j, (b j).toReal

end Statements

end FMS

end
