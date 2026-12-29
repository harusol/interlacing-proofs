# Edgewise subdivision preserves strong interlacing for every r ≥ 2

This answers [Athanasiadis and Wagner, Question 6.2](https://arxiv.org/pdf/2404.12989v2#page=16) affirmatively. The case $r=2$ is their Proposition 6.1. Here is a proof using only weak interlacing.

The [matrix proof](sections.md) gives a second argument using the same refinement matrix as in [Question 6.3](../subdivision/). The [Lean formalization](lean/) follows that approach. The argument below uses partial fractions.

## A paired section lemma

Write $p\preceq q$ if their roots alternate weakly in increasing order, starting with a root of $p$ for equal degrees and of $q$ when its degree is one larger, ending with a root of $q$ in both cases. We use nonzero real-rooted polynomials with nonnegative coefficients. Constants are allowed. For $r\ge2$ and $s\ge1$ put

$$
B(z)=1+z+\cdots+z^{r-1},\qquad
T_i h=\sum_{k\ge0}[z^{rk+i}]B(z)^s h(z)\,x^k,\quad 0\le i<r.
$$

If $p\preceq q$, set $P_i=T_i p$ and $Q_i=T_i q$. Then every pair in the following order interleaves.

$$
P_{r-1},Q_{r-1},P_{r-2},Q_{r-2},\ldots,P_0,Q_0.
$$

For a single input this is [Zhang, Corollary 3.4](https://arxiv.org/pdf/1806.08165#page=7). Zero roots are allowed by replacing factors $z$ by $z+\varepsilon$ and taking a limit. Degrees do not drop, since the top $r$ consecutive coefficients of the product with $B^s$ are positive. We also use [Wagner's lemma](https://www.symmetricfunctions.com/realRootedInterlacing.htm#wagnerLemma) on positive sums and the equivalence of $f\preceq g$ with $g\preceq xf$.

For the mixed pairs, cancel common factors in $p/q$. The remaining poles are simple by alternation, and each residue is positive since the reduced numerator and the derivative of the reduced denominator have the same sign there. Thus

$$
p=a q+\sum_c b_c\,q/(z+c),\qquad a\ge0,\quad b_c>0,\quad c\ge0.
$$

For one summand put $R_i=T_i(q/(z+c))$ and $R_{-1}=xR_{r-1}$. We have $Q_j=cR_j+R_{j-1}$, including at $j=0$. The single list $R_{r-1},\ldots,R_0$ remains interleaving after appending $R_{-1}$ by Wagner's lemma. It follows that $R_i\preceq Q_j$ for $i\ge j$, and $Q_j\preceq R_i$ for $i<j$. These comparisons also hold with $Q_i$ in place of $R_i$. Sum over the expansion of $p$ with $Q_j$ fixed to obtain the claimed order.

## Application to uniform triangulations

For the restriction to an original simplex on $m$ vertices, let $h_m$ denote its triangulated $h$-polynomial and write $\theta_m$ for $h_m$ minus the triangulated boundary polynomial, computed in the boundary's own dimension. Assume the strong interlacing property in [§6](https://arxiv.org/pdf/2404.12989v2#page=15). Thus $h_m$ is real-rooted for $2\le m<n$. For $2\le m\le n$, either $\theta_m=0$ or it has nonnegative coefficients, degree $m-1$, and $h_{m-1}\preceq\theta_m$.

By [Athanasiadis, Theorem 6.1(b)](https://arxiv.org/pdf/2003.13372#page=18), applied at each size, $h_{m-1}\preceq h_m$, including for $m=n$. Since the triangulated boundary is a sphere, its $h$-polynomial has degree $m-1$ and leading coefficient one. Hence $\deg h_m=m-1$.

Use primes for the edgewise subdivision. Fix $m$ and take $s=m-1$, $p=h_{m-1}$ and $q=h_m$. The [edgewise transformation, equation (9)](https://arxiv.org/pdf/2003.13372#page=8) uses one extra factor of $B$ for the simplex compared with its boundary. Taking residue zero after multiplying by that factor gives

$$
h'_{m-1}=P_0,\qquad h'_m=Q_0+x\sum_{j=1}^{r-1}Q_j,\qquad
\theta'_m=T_0\theta_m+x\sum_{j=1}^{r-1}Q_j.
$$

The lemma gives $P_0\preceq Q_0$ and $Q_j\preceq P_0$ for $j>0$, so $P_0\preceq xQ_j$. Apply it once more with $q=\theta_m$ when this polynomial is nonzero. Positive sums now give both $P_0\preceq h'_m$ and $P_0\preceq\theta'_m$.

All summands have nonnegative coefficients. The product $B^{m-1}h_m$ has degree $r(m-1)$ and positive coefficient one below the top, so $xQ_{r-1}$ has degree $m-1$. No term of $\theta'_m$ has larger degree. This proves every required condition, with $h'_1=1$.

## Exact tests

Run `python3 -B check.py` with Python 3.9 or later. The 69 test cases use 63 distinct pairs of coefficient lists. Signed polynomial remainders check 23,805 section comparisons and 1,845 further strict comparisons of unequal orders. The script also checks 40 iterated simplex cases. These finite checks supplement the proof above.

Maintained by [harusol](https://github.com/harusol) with assistance from OpenAI Codex in the research, computations, formalization and writing.
