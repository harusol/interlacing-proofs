# Eight finite tests for full interlacing at size four

For a uniform triangulation of a tetrahedron, eight minors of order at most four decide full interlacing. This answers the size-four case of the first part of [Athanasiadis–Wagner, Question 6.4](https://arxiv.org/pdf/2404.12989v2#page=17). A [separate criterion](../finite-test/) works in arbitrary dimension and detects the first failing order. Both criteria assume the face data admit a geometric realization when applied to triangulations. The proof below uses a direct factorization valid at the singular join as well. No limiting step or inverse matrix is needed.

Both directions are [verified in Lean 4](lean/proofs/FourCriterion.lean). See the [verification guide](lean/) for the hypotheses and commands.

## Statement

Let $s,B,d$ be the respective numbers of interior vertices in each original edge, each original triangle and the whole tetrahedron of a uniform triangulation. Set $c=[X^2]\left(h_4-h_{\partial 4}\right)$. Put

$$
y=c-2(d-1),\quad F=2+12s+8B+2d+c,\qquad
L=(B+1)y-(6s-2)(d-1),\quad
K=(d-1)(3s^2+(2s-2)B+1)-(s+B)y.
$$

For the size-four list, the following are equivalent.

1. The bi-infinite Lace matrix is totally nonnegative (TN), meaning every finite minor with increasing row and column labels is nonnegative.
2. The eight minors specified below are nonnegative.
3. $s,B,d\ge1$, $L\ge0$ and $K\ge0$.

The same result holds algebraically for the table below with $s,B,d$ nonnegative integers, $c$ an integer and $F>0$. If $s,d\ge1$ and $B>1$ are given, just the two minors $FL(B-1)$ and $FK$ suffice. The latter reduction is [`Four.two_tests`](lean/proofs/FourCriterion.lean). No minimality of the list of eight is asserted.

## From faces to coefficients

For a triangle the boundary has $3+3s$ vertices. Euler's relation and edge incidences give $h_3=1+(3s+B)X+BX^2$. Also $h_2=1+sX$. The tetrahedron has $N=4+6s+4B+d$ vertices, with $N-d$ on its boundary sphere. This sphere has $2(N-d-2)$ triangles. If the ball has $F$ tetrahedra, incidence counting gives $2F+N-d-2$ triangles and Euler gives $N+F+(N-d-2)-1$ edges. Consequently the boundary has $h$-vector $(1,1+6s+4B,1+6s+4B,1)$ and the ball has

$$
h_4=1+fX+eX^2+dX^3,\qquad f=6s+4B+d,\quad e=1+6s+4B+c.
$$

Evaluating at one gives the value of $F$ above. For the column polynomials of the subdivision transform use $p_{m,0}=h_m$ and $p_{m,j+1}-p_{m,j}=(X-1)p_{m-1,j}$, with $p_{0,0}=1$ and $h_1=1$. The recurrence follows by writing the image of a monomial in terms of exact carrier counts. See the proofs of [the monomial preimage](lean/proofs/CombineBasis.lean) and [the general transform identities](lean/proofs/CombineRec.lean), or [Athanasiadis, §5](https://arxiv.org/abs/2003.13372).

Put $a=1+3s+3B+d$, $b=B+d$, $g=9s+4B+1+c$, $t=s+2B+d$ and $h=10s+4B+2+c$. The resulting coefficient rows are

$$
M=\begin{pmatrix}
1&f&e&d&0\\
0&a&g&b&0\\
0&t&h&t&0\\
0&b&g&a&0\\
0&d&e&f&1
\end{pmatrix}.
$$

Row $5u+j$ for $0\le j<5$ places row $j$ of $M$ starting in column $u$, zero elsewhere. All indices below start at zero and may be negative.

## Necessity

Write $[I;J]$ for an ordered minor. Define $I=(-1,0,1)$, $U=[I;0,2,3]$, $V=[I;0,1,3]$, $W=[1,2;2,3]$, $Z=[1,2;1,3]$. The eight tests are the following.

| Rows | Columns | Determinant |
|---|---|---|
| 4,5 | 1,4 | $d^2-1$ |
| 3,4 | 1,2 | $be-gd$ |
| 1,2 | 2,3 | $W$ |
| −1,0,1 | 0,2,3 | $U$ |
| −1,0,1 | 0,1,3 | $V$ |
| 2,3,6,7 | 1,2,3,4 | $W^2-Z^2$ |
| 3,4,5,6 | 1,2,3,4 | $F(B-1)L$ |
| −1,0,1,2 | 0,1,2,3 | $FK$ |

Expansion also gives

$$
U+V=F(B-1)(d-1),\quad U-V=(d+1)L,\qquad
W-Z=(s+B)(6s+c-2d)-(2s+2)(B+d).
$$

In particular $d\ge1$, $K\ge0$ and $W\ge |Z|$. If $s=0$, then $By\ge2(B+d)$ while $By\le(d-1)(1-2B)$, a contradiction. If $B=0$, nonnegativity of $U+V$ forces $d=1$, and $U=V=0$ then gives $L=c=0$. The second test becomes $-3s<0$. Thus $B\ge1$. For $B=1$ we have $U=V=0$ and $L=0$. For $B>1$, the seventh test forces $L\ge0$.

These calculations and the implication from the eight tests to the parameter bounds are proved in [General.lean](lean/proofs/General.lean) and [Eight.lean](lean/proofs/Eight.lean).

## Sufficiency, including $d=1$

Choose $x$ with

$$
y=(d-1)x,\qquad
\ell=\frac{6s-2}{B+1}\le x\le u=\frac{3s^2+(2s-2)B+1}{s+B}.
$$

For $d>1$ take $x=y/(d-1)$. For $d=1$ the bounds force $c=y=0$ and we may take $x=\ell$. Indeed $(u-\ell)(s+B)(B+1)=(s-1)(B-1)(2B+3s+1)$. Both endpoints are positive.

Consider the $5\times3$ matrix $H$ with rows $A,R,C,R^*,A^*$, where the star reverses entries, and

$$
\begin{aligned}
A&=(6s+4B+d-1-x,\ (d+1)x,\ d+1),\\
R&=(1+3s+3B+d,\ 6s-2+(d-1)x,\ B+d),\\
C&=(s+2B+d,\ 8s+(d-1)x,\ s+2B+d).
\end{aligned}
$$

**Local positivity.** Write a row as $(a',z',b')$. Every row satisfies $2a'+z'+2b'=F$. In the two outer entries the four steps are $(-p,q),(-r,t'),(-t',r),(-q,p)$ where

$$
p=3s+B-2-x,\quad q=B-1,\quad r=2s+B+1,\quad t'=s+B.
$$

We have $p\ge q\ge0$ since $(3s-1-u)(s+B)=(s+1)(B-1)$, and $r>t'>0$. The first column decreases weakly, the last increases weakly, and both are positive. The middle column begins at $(d+1)x>0$. Its first two changes are $2(p-q)$ and $2(r-t')$, followed by their negatives in reverse order. For the first two consecutive pairs only the minors in the last two columns still need checking. They are

$$
(d+1)((B+1)x-6s+2),\quad
E+(d-1)((s+B)x-2s-2),\qquad E=(s-1)(6s+2+4B).
$$

Both are nonnegative, since $(s+B)\ell-2s-2=E/(B+1)$. Reflecting and chaining ratios of positive entries gives all order-two minors.

For order three, replace the middle column by the constant $F$ using the outer columns. In the step coordinates $(p,q),(r,t'),(t',r),(q,p)$ all ordered pair determinants are nonnegative. This follows from $pt'-qr=(s+B)(u-x)\ge0$, $r>t'$ and $p\ge q\ge0$, including zero steps. Expanding along the new middle column after taking consecutive row differences shows that each three-row determinant equals $F$ times the determinant of the two consecutive sums of these steps between the selected rows. Bilinearity proves its sign. Thus $H$ is TN.

**Global factorization.** Divide the first and last rows of $H$ by $d+1$. Take one such block for each $k\in\mathbb Z$ in block diagonal order. Map the three intermediate rows for block $k$ to $(1,1,0),(0,1,0),(0,1,1)$ in columns $k+1,k+2,k+3$. This second matrix is TN. Adjacent groups repeat one row at the join. A minor using a repeated pair vanishes and otherwise no nonzero matching to distinct columns can invert their order. Its action sends $(a',z',b')$ to $(a',a'+z'+b',b')$.

Finally multiply on the left by disjoint two-row blocks $\begin{pmatrix}d&1\\1&d\end{pmatrix}$ on rows $5k+4,5k+5$, with the identity on all remaining rows. These blocks are TN even when $d=1$. To check the product let $J=(6s+4B+d-1-x)/(d+1)$, $V'=J+x+1$. Before this last multiplication a join is

$$
\begin{pmatrix}1&V'&J&0\\0&J&V'&1\end{pmatrix}.
$$

Since $dV'+J=e$ and $dJ+V'=f$, it becomes exactly $(d,e,f,1),(1,f,e,d)$. The intermediate interior rows already agree with $M$. This proves the factorization for all parameters in the stated range. Any finite minor sees only finitely many intermediate indices by the finite row supports, so ordinary Cauchy–Binet proves TN for every order.

**Independent symbolic check.** [factor_certificate.py](factor_certificate.py) substitutes $s=1+S,B=1+T,d=1+D$ and $x=(u_0\ell+v_0 u)/(u_0+v_0)$ with nonnegative parameters and $u_0+v_0>0$. It clears a common positive denominator, expands all 15, 30 and 10 local minors of orders one, two and three as integer polynomials, and checks coefficientwise nonnegativity. It also constructs $M$ independently by the recurrence and checks the product identities. Run it with `python3 -B factor_certificate.py` from this directory. The [Lean factorization](lean/proofs/TetraFactor.lean) holds on the entire integer lattice. [The infinite product argument](lean/proofs/StripGlobal.lean) and [the final sign transfer](lean/proofs/TetraFinish.lean) prove sufficiency for every minor order without a finite cutoff.

## Check on the geometric example

Run these commands from the directory containing this note. The first gives a negative minor. The second checks a singular join. The test concerns the coefficient table and makes no claim of geometric realizability.

~~~sh
python3 -B criterion.py 2 3 2 4
python3 -B criterion.py 1 1 1 0
~~~

For the counterexample the eight determinants, in table order, are $3,75,160,55,61,8700,-232,522$. Only the seventh one is negative.

At $(s,B,d,c)=(2,3,2,4)$ one gets $F=58,L=-2,K=9$. The seventh determinant is $58\cdot2\cdot(-2)=-232$. The [geometric theorem](lean/proofs/CombineFinish.lean) obtains the same determinant directly from the actual subdivision. See the [construction and the coefficient table](README.md). The example has the strong interlacing property, which the classification itself does not assume.
