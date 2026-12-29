# A matrix proof of the paired section lemma

This note connects the [full interlacing argument](../subdivision/) to [Question 6.2 of Athanasiadis and Wagner](https://arxiv.org/pdf/2404.12989v2#page=16). It gives an alternative to the [partial fraction argument](README.md). All interlacing here is weak, allowing common roots.

## Retaining every residue

Let $P=(p_0,\ldots,p_{q-1})^\top$ be a nonempty column of real polynomials. Use $L(P)_{qu+j,k}=[z^{k-u}]p_j$ for $u,k\in\mathbb Z$ and $0\le j<q$, taking coefficients of negative powers to be zero. A column is fully interlacing if every finite ordered minor of $L(P)$ is nonnegative.

For integers $r\ge1$, $s\ge0$, put $B=1+z+\cdots+z^{r-1}$ and $b_\ell=[z^\ell]B^s$. Write
$$
T_a p=\sum_{k\ge 0}[z^{rk+a}](B^s p)\,x^k,\qquad 0\le a<r .
$$

**Lemma.** If $P$ is fully interlacing, the column $G$ formed by stacking $T_{r-1}P,T_{r-2}P,\ldots,T_0P$ in that order is fully interlacing. The input order within each group is unchanged.

**Proof.** For $0\le d<r$ the group at position $d$ uses residue $a=r-1-d$. Consequently
$$
\begin{aligned}
 L(G)_{rqu+qd+j,k}
 &= [z^{r(k-u)+r-1-d}]B^s p_j\\
 &=\sum_{\ell\in\mathbb Z} L(P)_{q(ru+d)+j,\ell}\,b_{rk+r-1-\ell}.
\end{aligned}
$$
This gives $L(G)=L(P)D$ with $D_{\ell k}=b_{rk+r-1-\ell}$. The [refinement argument](../subdivision/README.md#63-two-tn-matrices-from-knot-insertion) proves total nonnegativity of $M_{vi}=b_{v-ri}$ for $s\ge1$. For $s=0$ its columns are coordinate vectors in increasing index order. Since $D_{\ell k}=M_{r-1-\ell,-k}$, reversing both index orders preserves the sign of every minor. Each finite set of rows of $L(P)$ has finite support. Ordinary Cauchy–Binet therefore proves the lemma.

[Lean proof of the lemma](../subdivision/lean/proofs/AllSections.lean) · [Refinement mask](../subdivision/lean/proofs/TNProductMask.lean)

## Application to the question

For two nonzero polynomials with nonnegative coefficients, write $p\preceq q$ for the ordered weak interlacing in [§2.3 of Athanasiadis and Wagner](https://arxiv.org/pdf/2404.12989v2#page=4). By their Hurwitz criterion and Hermite–Biehler equivalence this is precisely total nonnegativity of $L((p,q)^\top)$. The lemma and [their Proposition 3.2](https://arxiv.org/pdf/2404.12989v2#page=5) now give pairwise interlacing in the order
$$
 T_{r-1}p,\ T_{r-1}q,\ \ldots,\ T_0p,\ T_0q .
$$
When $s\ge1$, $B^s$ has positive coefficients in degrees $0,\ldots,r-1$. Thus every section of a nonzero polynomial with nonnegative coefficients is nonzero.

Suppose the input triangulation has the strong interlacing property. For $2\le m\le n$ write $h_m$ for the polynomial of the triangulated simplex on $m$ vertices and $\theta_m$ for the difference from its triangulated boundary polynomial in the boundary's own dimension. Set $s=m-1$, $p=h_{m-1}$ and $q=h_m$. The strong hypotheses restrict to every such $m$, so [Athanasiadis, Theorem 6.1(b)](https://arxiv.org/pdf/2003.13372#page=18) gives $p\preceq q$, including at $m=n$. If $\theta_m\ne0$ the hypotheses give $p\preceq\theta_m$ as well.

Write $P_0=T_0p$ and $Q_j=T_jq$. For the subdivided polynomials, [equation (9)](https://arxiv.org/pdf/2003.13372#page=8) uses one extra factor of $B$ on the simplex compared to its boundary. Consequently
$$
 h'_{m-1}=P_0,\quad h'_m=Q_0+x\sum_{j=1}^{r-1}Q_j,\quad
 \theta'_m=T_0\theta_m+x\sum_{j=1}^{r-1}Q_j .
$$
We have $P_0\preceq Q_0$ and $Q_j\preceq P_0$ for $j>0$. The latter means $P_0\preceq xQ_j$ by appending a root at zero. If $\theta_m\ne0$, the same lemma gives $P_0\preceq T_0\theta_m$. Omit that term if it vanishes. Closure under positive sums with a common interlacer, recalled just after Theorem 6.1 in Athanasiadis, gives both desired interlacings.

All coefficients are nonnegative. The boundary polynomial has degree $m-1$ and leading coefficient one. Adding $\theta_m$ shows that $\deg q=m-1$. For $r\ge2$, $B^{m-1}q$ has degree $r(m-1)$ and positive coefficient one below the top. Hence $xQ_{r-1}$ has degree $m-1$, and no term of $\theta'_m$ exceeds that degree. Together with $h'_1=1$ this gives the strong interlacing property.

## How the proof works in Lean

The [general lemma](../subdivision/lean/proofs/AllSections.lean) keeps all residues. For the application it suffices to keep particular pairs of rows. The [Lean proof of 6.2](lean/) implements that selection directly, using the same refinement mask and the classical Hurwitz matrix indexed by natural numbers.

Write $H(p,q)_{i,k}=[z^{2k-i}](q(z^2)+z p(z^2))$. Define $U_d f$ by taking residue zero of $z^d B^s f$. This is written as `T r s d f` in Lean. Thus $U_0 f=T_0 f$ and $U_d f=xT_{r-d}f$ for $0<d<r$. For each $0\le d<r$,
$$
 H(U_0 p,U_d q)_{i,k}=\sum_{\ell\ge0} H(p,q)_{\phi_d(i),\ell}\, b_{rk-\ell},
 \qquad
 \phi_d(2u)=2(ru+d),\quad \phi_d(2u+1)=2r(u+1)-1.
$$
An even row of $H(p,q)$ takes coefficients of $q$ starting at column $u$, and an odd row takes coefficients of $p$ starting at column $u+1$. Extracting these coefficients gives the two formulas. The next even row has index $2r(u+1)+2d$. The inequalities $0\le d<r$ therefore make $\phi_d$ strictly increasing, including at the wrap from an odd row to the next even row. This is [shifted_tn](lean/proofs/EdgeKernel.lean). The [Hurwitz criterion](lean/proofs/EdgeBridge.lean) converts the matrix conclusion back into a statement about roots.

The formal proof also derives the needed consecutive simplex comparison from the subdivision identities. In the [recurrence](https://arxiv.org/pdf/2003.13372#page=20), moving from column $i$ to column $j>i$ changes $U+V$ into $U+xV$, where $V$ sums the entries crossed. [EdgeRows](lean/proofs/EdgeRows.lean) proves $V\preceq U$ when $U$ is nonzero and handles the vanishing case separately. [EdgeReflect](lean/proofs/EdgeReflect.lean) obtains the last-column comparison by reflecting the Hurwitz polynomial. This makes the argument work with repeated roots and when the original boundary difference vanishes.

[Verification instructions and assumptions](lean/) · [Research summary](../RESULTS.md)
