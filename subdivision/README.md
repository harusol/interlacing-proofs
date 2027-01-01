# Full interlacing for uniform triangulations

[Athanasiadis and Wagner, §6, Questions 6.3 and 6.4](https://arxiv.org/pdf/2404.12989v2#page=17)

* **6.3. Yes.** Colored barycentric subdivision is fully interlacing for every positive number of colors. The argument factors the infinite coefficient matrix using two refinements of a cardinal spline.
* **6.4, second part. No.** A uniform triangulation of a tetrahedron satisfies the strong interlacing property and has a Lace minor of determinant $-232$. This disproves the proposed implication.
* **6.4, first part at size four.** For a uniform triangulation of a tetrahedron, eight specific minors of orders two to four decide full interlacing. See [the criterion and proof](tetrahedron.md). The [general finite criterion](../finite-test/) applies in every dimension and shows that the example above first fails at order four.

[Lean 4 proofs and verification instructions](lean/) cover both main answers and both directions of the size-four criterion.

## Conventions

Use TN for a matrix all of whose finite minors are nonnegative, called TP in the question. For a column $P=(p_0,\ldots,p_{q-1})^T$ the doubly infinite matrix is

$$
\operatorname{Lace}(P)_{qu+j,k}=[x^{k-u}]p_j(x),\qquad u,k\in\mathbb Z,\quad 0\le j<q.
$$

Coefficients with negative indices are zero. Full interlacing means that Lace is TN. In dimension $n-1$, let $p_{n,j}$ be the image of $x^j$ under the linear transformation on $h$-polynomials induced by the uniform triangulation. The list has $q=n+1$ rows per block. We use [Athanasiadis, equations (8), (9) and (18)–(21)](https://arxiv.org/abs/2003.13372) for the subdivision transformations.

## 6.3. Two TN matrices from knot insertion

For nondecreasing knots of multiplicity at most $m$, the normalized spline of order $m$ on $m+1$ consecutive knots is, off the knots,

$$
N[a_0,\ldots,a_m](y)=(a_m-a_0)[a_0,\ldots,a_m]_z(z-y)_+^{m-1}.
$$

The bracket on the right is a divided difference in $z$, using derivatives at repeated knots. The truncated zeroth power is the indicator of positive argument. On the integer grid this gives, by expanding the divided difference and cancelling a polynomial of degree $m-1$,

$$
N_m(y)=N[0,1,\ldots,m](y)=\frac{1}{(m-1)!}\sum_{a=0}^m(-1)^a\binom ma(y-a)_+^{m-1}.
$$

We keep the multiplicity at each knot at most $m$ throughout the refinements.

**Insertion.** Insert $a_0<c<a_m$. Let $L,R$ be the first and last $m+1$ knots of the enlarged sorted list. The divided-difference recursion, first at distinct nodes and then by limits, gives

$$
N[a_0,\ldots,a_m]=
\frac{c-a_0}{\max(c,a_{m-1})-a_0}N[L]
+\frac{a_m-c}{a_m-\min(c,a_1)}N[R].
$$

If $c$ equals an endpoint, use the consecutive window obtained by keeping the same multiset of knots. In this case, as for insertions beyond the endpoints, the old spline remains a single consecutive window. Thus each old column contributes only to its own row or the next, with nonnegative weights. In any minor a nonzero matching of distinct columns to distinct rows has to preserve order. Each insertion matrix is TN, and so are products by Cauchy–Binet. For any finite set of columns in an infinite refinement, only knots in the finite span of their supports matter, up to an order-preserving shift of indices.

**First refinement.** For $m=n+1$ increase every integer's multiplicity to $n+1$. On $(v,v+1)$ the new splines have $n+1-k$ copies of $v$ and $k+1$ copies of $v+1$, in order $k=0,\ldots,n$. For $y=v+t$ they have values $\binom nk t^k(1-t)^{n-k}$. Indeed the confluent divided difference extracts the coefficient of $z^k$ in $(1+z-t)^n/(1+z)^{n+1-k}$, since all left endpoint terms vanish. Expand in powers of $-t$ and use $[z^k](1+z)^{k-1-j}=(-1)^k\binom jk$ for $j\ge0$. Hence the matrix of Bernstein coefficients of $N_{n+1}(y-i)$, with columns $i$ and rows $(v,k)$ in lexicographic order, is TN.

**Second refinement.** For integers $m,r\ge1$ put $B_r(z)=1+z+\cdots+z^{r-1}$ and $b_j=[z^j]B_r(z)^m$. Refine the integer grid to step $1/r$. The identity

$$
N_m(y-i)=r^{1-m}\sum_j b_j N_m(ry-ri-j)
$$

follows by expansion using $(1-z)^m B_r(z)^m=(1-z^r)^m$. Finite combinations of distinct translates have unique coefficients, by considering the first open interval of support successively. Dropping the common positive factor shows that the matrix $M_{\ell i}=b_{\ell-ri}$ is TN.

### Ordinary barycentric subdivision

Its polynomials are

$$
p_j(x)=(1-x)^{n+1}\sum_{a\ge0}a^j(a+1)^{n-j}x^a,\qquad 0\le j\le n
$$

with $0^0=1$. On $y=v+t$, the Bernstein coefficient of index $n-j$ in $n!N_{n+1}(y-i)$ is

$$
\sum_{0\le a\le \min(n+1,v-i)}(-1)^a\binom{n+1}{a}
(v-i-a)^j(v-i-a+1)^{n-j}=[x^{v-i}]p_j(x).
$$

Indeed, in each truncated power write $v-i-a+t=(1-t)(v-i-a)+t(v-i-a+1)$. Set $v=-u$ and $i=-k$. The Lace row $(u,j)$ corresponds to $(-u,n-j)$ and column $k$ to $-k$. Reversing both orders preserves the sign of every minor. The first refinement therefore proves full interlacing.

### Passing to colors

Let $P$ be any fully interlacing list of length $q$. Take $0\le a<r$, and let $G_j(x)=\sum_{k\ge0}[z^{rk+a}]B_r(z)^m p_j(z)x^k$. Coefficient convolution gives

$$
\operatorname{Lace}(G)_{qu+j,k}
=\sum_{\ell\in\mathbb Z}\operatorname{Lace}(P)_{qru+j,\ell}\,b_{rk+a-\ell}.
$$

The first factor selects rows in increasing order. The second is the second refinement with row $a-\ell$ and column $-k$, reversing both orders. Cauchy–Binet applies since every minor uses only finitely many intermediate indices. Thus $G$ is fully interlacing. For the $r$-colored barycentric subdivision, apply the $r$-fold edgewise transformation to the ordinary barycentric one, taking $a=0$ and **$m=n$**. This proves 6.3 for every $n,r\ge1$.

Keeping all residues in descending order gives a single fully interlacing column. The [matrix proof](../edgewise/sections.md) explains how this also yields the comparisons in Question 6.2. See [AllSections.lean](lean/proofs/AllSections.lean) for the simultaneous statement.

## 6.4. A negative minor across two blocks

Start with a tetrahedron on ordered vertices $0,1,2,3$.

1. Trisect each edge. In each original triangular face, cone its nine boundary segments to its center $o$.
2. In a face with vertices $A<B<C$, let $P$ be the first new point on $AB$ from $A$. Insert a point $v$ in triangle $AoP$, joining it to the three vertices. Repeat in $Aov$.
3. Cone the resulting boundary to an interior point $O$. Split the edge $OP$ at its midpoint, using $P$ on edge $01$. Split each incident tetrahedron in two.

These geometric operations agree on shared faces. Every original face of a given size has the same restriction counts. The boundary has 28 vertices, 78 edges and 52 triangles. On each of the two faces incident to $01$, only the first insertion adds a neighbor of $P$, so its boundary link is a hexagon. The last split therefore cuts six tetrahedra.

For a restriction to an original face on $m$ vertices set $h_m=\sum_{i=0}^m f_{i-1} x^i(1-x)^{m-i}$ with $f_{-1}=1$. Write $\theta_m$ for $h_m$ minus the boundary $h$-polynomial computed in its own dimension.

| $m$ | Nonempty face counts | $h_m$ | $\theta_m$ |
| --- | --- | --- | --- |
| 2 | 4, 3 | $1+2x$ | $x$ |
| 3 | 12, 24, 13 | $1+9x+3x^2$ | $2x+2x^2$ |
| 4 | 30, 113, 142, 58 | $1+26x+29x^2+2x^3$ | $x+4x^2+x^3$ |

The strong property requires real-rooted $h_2,h_3$ and, for $2\le m\le4$, each nonzero $\theta_m$ to have nonnegative coefficients, degree $m-1$ and real roots interlaced by $h_{m-1}$. Here $h_1=1$, and $-1/2$ lies between $-1$ and $0$. At the nonzero roots $-2\pm\sqrt3$ of $\theta_4$, the polynomial $h_3$ equals $-2-3x$, positive at the smaller root and negative at the larger. Since $h_3(0)=1$, the two roots lie in the required gaps.

Starting with $p_{m,0}=h_m$, apply $p_{m,j+1}-p_{m,j}=(x-1)p_{m-1,j}$ and $p_{1,1}=x$. The coefficients in ascending powers of $x$ for $m=4$ are

$$
\begin{pmatrix}
1&26&29&2&0\\
0&18&35&5&0\\
0&10&38&10&0\\
0&5&35&18&0\\
0&2&29&26&1
\end{pmatrix}.
$$

Take rows 3 through 6 and columns 1 through 4 of Lace, indexed from zero. This uses the last two rows and then the first two shifted one column to the right.

$$
\det\begin{pmatrix}
5&35&18&0\\
2&29&26&1\\
1&26&29&2\\
0&18&35&5
\end{pmatrix}=-232.
$$

This refutes the proposed implication for the infinite matrix. The minor crosses a block boundary.

## How the proofs were checked

* [Colored barycentric subdivision](lean/proofs/EulerianTN.lean) proves total nonnegativity of the full doubly infinite matrix for every positive number of colors. The [link to the subdivision formulas](lean/proofs/Question63.lean) takes equations (8) and (9) of [Athanasiadis](https://arxiv.org/pdf/2003.13372#page=8) as input.
* [The geometric counterexample](lean/proofs/CombineFinish.lean) verifies a triangulation by convex hulls, its restrictions and strong interlacing, and the negative minor of the induced transformation.
* The [size-four criterion](tetrahedron.md) is proved in both directions in [FourCriterion.lean](lean/proofs/FourCriterion.lean). Under the stated face-count hypotheses, the eight tests imply nonnegativity of every finite minor of the same infinite matrix. [FourCarriers.lean](lean/proofs/FourCarriers.lean) also recovers the original five example polynomials from the general transform.

## Finite checks

From this directory, with Python 3.9 or later on Linux or macOS, run

```sh
python3 -B tetra.py
python3 -B tetra.py --test
python3 -B knots.py
python3 -B criterion.py --test
python3 -B factor_certificate.py
```

[tetra.py](tetra.py) builds the simplices from rational coordinates, checks volumes and restrictions, and computes the transformation independently from carrier counts and row differences. [knots.py](knots.py) checks insertion against the coefficient formulas through degree 10 and eight colors. [criterion.py](criterion.py) computes the eight minors directly and compares their signs with the parameter inequalities. The symbolic check expands all 55 minors of a local matrix over an integer polynomial ring.

Related background includes [Wang, Xu and Xu on splines and Eulerian numbers](https://arxiv.org/abs/0808.2349) and [Liu and Mao on finite transformation matrices](https://arxiv.org/abs/2607.01577). Research, computations, formalization and writing assisted by OpenAI Codex and GPT-6.3 Astra via Claude Code.
