# A left weak cover whose staircase numerators do not interlace

[Question on SymCat](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture) · [Discussion of left versus right](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-7307647170)

In one-line notation take

```text
w = [29,28,27,26,25,24,23,19,18,20,22,21,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]
g = [29,28,27,26,25,24,23,20,18,19,22,21,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]
```

Left multiplication by $s_{19}$ exchanges the values 19 and 20, at positions 8 and 10. The inversion count increases from 398 to 399.

Write $\delta=(n-1,\ldots,0)$ and use the Demazure operator
$\pi_i F=(x_i F-x_{i+1}s_i F)/(x_i-x_{i+1})$. For a reduced expression of $w$, the rightmost operator acts first. Let $P_w(k)=(\pi_w x^{k\delta})(1,\ldots,1)$ and set

$$
H_w(t)=(1-t)^{d+1}\sum_{k\ge0} P_w(k)t^k,\qquad d=\deg P_w.
$$

| Polynomial | Degree | Distinct negative roots | Smallest root divided by $10^{113}$ |
| --- | ---: | ---: | --- |
| $H_w$ | 397 | 397 | $(-1.230926,-1.230925)$ |
| $H_g$ | 398 | 398 | $(-1.230766,-1.230765)$ |

The lower-degree polynomial has the smaller first root. Interlacing would require the opposite weak inequality. In the combined list, only the first two roots are out of alternating order. Both polynomials satisfy the [individual real-rootedness conjecture](https://arxiv.org/pdf/2608.15100v1#page=23).

Appending fixed points leaves both polynomials unchanged. Indeed, the extra factors in the staircase monomial are symmetric in the original 29 variables and evaluate to 1. This gives examples for every $n\ge29$. The calculation does not establish a minimum rank.

## Two exact checks

From this directory, with Python 3.9 or later and the standard library, run

```sh
python3 -B certificate/diff.py
python3 -B certificate/outer.py
```

1. [diff.py](certificate/diff.py) computes the obstruction from just three nonzero leading coefficients of each numerator. The integer `gap_numerator` is positive.
2. [outer.py](certificate/outer.py) calls [full.py](certificate/full.py) to recover both polynomials from the permutations and verify the [dyadic endpoints](evidence/roots29.json) by integer arithmetic. The 796 endpoints give 795 disjoint open intervals. Exactly one polynomial changes sign in each, accounting for all roots by degree. The check goes from zero to the left, so the exceptional positions are 794 and 795. The final check isolates the two extreme roots in the narrower intervals in the table.

## How to compute the coefficients

Put $A_w(m)=(-1)^d P_w(-m-1)$, with $d=\ell(w)$ here. The calculation below also checks the degrees directly. Let $z_i=x_i^{-1}$, $Y_i=1-z_i$ and define a linear functional on Laurent monomials by

$$
L(x^\alpha)=\prod_{i<j}\frac{\alpha_i-\alpha_j+j-i}{j-i}.
$$

Multiplication by $Y_i$ takes a backward difference in $\alpha_i$. Applying the $n-1$ differences in $\alpha_1$ removes all factors involving that entry, since the leading coefficient is $1/(n-1)!$. Continuing gives $L(Y^\delta F)=F(1,\ldots,1)$.

Also $L(\pi_i F)=L(F)$. Indeed $\pi_i F-F$ is $x_{i+1}$ times a symmetric divided difference, and $L(x_{i+1}s_i G)=-L(x_{i+1}G)$ by a Vandermonde swap. As symmetric factors pass through $\pi_i$, applying this identity on either side gives $L((\pi_i F)G)=L(F\pi_i G)$.

Let $v=w_0w$ for the longest permutation $w_0$ and $J_v=\pi_{w^{-1}}Y^\delta$. Moving all the operators across shows $P_w(k)=L(x^{k\delta}J_v)$. Write $(-1)^{\ell(v)}J_v=\sum_\beta c_\beta z^\beta$. Substitution gives

$$
A_w(m)=\sum_\beta c_\beta\prod_{i<j}\frac{m(j-i)+\beta_i-\beta_j}{j-i}.
$$

To compute $J_v$, use the Lehmer code $c_i=\#\{j>i:v_j<v_i\}$. At a right descent of $v$ the adjacent digits change from $(p,q)$ to $(q,p-1)$ and $J_{vs_i}=\pi_iJ_v$. For a weakly decreasing code, $J_v=Y^c$. To prove this, raise the first digit in the leftmost equal adjacent pair by one until the code is $\delta$, where the formula holds. Undo each step using $\pi_i(Y_i^{p+1}Y_{i+1}^p)=Y_i^pY_{i+1}^p$. For a general code the program first swaps right ascents to reach a weakly decreasing code, then reverses the steps.

Finally, if $H_w=\sum h_j t^j$, binomial inversion gives $A_w(m)=\sum_j h_j\binom{m+j}{d}$. Here $A_w(0)=0$ and $A_w(1)>0$. The top three nonzero coefficients are

$$
A_w(1),\quad A_w(2)-(d+1)A_w(1),\quad
A_w(3)-(d+1)A_w(2)+\binom{d+1}{2}A_w(1).
$$

By Viète's formulas the sum of squared roots is
$S_w=(A_w(2)/A_w(1))^2-2A_w(3)/A_w(1)+d+1$.
Under interlacing each negative root of $H_w$ can be matched to the root of $H_g$ immediately to its left in the alternating list, and each nonnegative one to the right. These matches are disjoint and weakly increase absolute value. The first check gives $S_w>S_g$.
The second recovers all coefficients from
$t^d H_w(1/t)=(1-t)^{d+1}\sum_{m\ge0}A_w(m)t^m$.

## Lean 4

Start with [the finite definitions](lean/FiniteKey/Definitions.lean). The statement [Staircase.every_rank_simple](lean/Combined/FiniteRoots.lean) includes the two permutations, the left cover, the full root counts and order, and failure of interlacing. Lean indices start at 0. The decimal brackets above are checked separately in Python. [Staircase.every_rank](lean/FiniteKey/Family.lean) gives a second family, indecomposable in every rank from 29 on, without the simple-root assertion for that entire family.

The [combined entry point](lean/Combined.lean) has 284 local modules. [CheckCombined.lean](lean/CheckCombined.lean) prints theorem statements and axiom dependencies. With Elan installed, use the pinned Lean 4.29.1 and Mathlib revisions.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Combined
lake env lean -j1 -DwarningAsError=true CheckCombined.lean
```

The two main declarations `Staircase.every_rank_simple` and `Staircase.not_left_interlacing` depend only on `propext`, `Classical.choice` and `Quot.sound`. No Python output is trusted by Lean. Research, computations, formalization and writing assisted by OpenAI Codex.
