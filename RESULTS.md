# Subdivisions and interlacing

Results for [Athanasiadis and Wagner, §6, Questions 6.2–6.4](https://arxiv.org/pdf/2404.12989v2#page=16) · [Journal article](https://doi.org/10.1017/S0305004126102539)

We use the numbering in arXiv v2. All root comparisons are weak. “Fully interlacing” means that every finite ordered minor of the doubly infinite Lace matrix is nonnegative.

## 6.2 · Edgewise subdivision preserves strong interlacing

The conclusion of Proposition 6.1 extends from $r=2$ to every integer $r\ge2$. For a face on $m$ vertices, the simplex transformation uses one more factor of $1+z+\cdots+z^{r-1}$ than the boundary transformation. A [common lemma](edgewise/sections.md) shows that multiplying a fully interlacing column by a power of this sum and stacking the sections in descending residue order preserves full interlacing. Applying it to pairs gives the required root comparisons. The new boundary difference is nonzero of degree $m-1$ for every $m\ge2$, even when the original difference vanishes.

[Short proof](edgewise/) · [Matrix proof](edgewise/sections.md) · [Lean theorem](edgewise/lean/proofs/Edgewise.lean)

## 6.3 · Colored barycentric subdivision is fully interlacing

This holds in every dimension for every positive number of colors. Cardinal spline refinement yields the ordinary barycentric Lace matrix after reversing both index orders. Refinement on a finer grid then gives the colored case by Cauchy–Binet. The same refinement matrix underlies the proof of 6.2.

[Proof](subdivision/README.md#63-two-tn-matrices-from-knot-insertion) · [Lean theorem](subdivision/lean/proofs/EulerianTN.lean) · [Subdivision formulas](subdivision/lean/proofs/Question63.lean)

## 6.4 · A finite criterion in every dimension

For a uniform triangulation of a simplex on $n$ vertices, take rows 1 through $2n$ and columns 1 through $n$ of the Lace matrix, using the labels of equation (2) in the preprint. For every $d$, this rectangle has all minors through order $d$ nonnegative exactly when the entire matrix does. It therefore detects the least order of failure, which is at most $n$ if a failure exists. One may test consecutive columns with arbitrary rows. Feasibility of the face numbers is assumed.

[Preprint and reproduction guide](finite-test/) · [Lean scope and checks](finite-test/S1/)

## 6.4 · Strong interlacing does not imply full interlacing

A uniform triangulation of a tetrahedron with face vector $(30,113,142,58)$ satisfies strong interlacing. In its Lace matrix, rows 3–6 and columns 1–4, counted from zero, cross a block boundary and give

$$
\det\begin{pmatrix}
5&35&18&0\\
2&29&26&1\\
1&26&29&2\\
0&18&35&5
\end{pmatrix}=-232.
$$

All 424 nonempty minors through order three in the rectangle are nonnegative. By the general criterion, the first negative minor in the infinite matrix occurs at order four. For tetrahedra, a separate eight-minor criterion suffices to decide full interlacing.

[Construction](subdivision/README.md#64-a-negative-minor-across-two-blocks) · [Eight-minor criterion](subdivision/tetrahedron.md) · [Lean counterexample](subdivision/lean/proofs/CombineFinish.lean) · [Lean criterion](subdivision/lean/proofs/FourCriterion.lean)

## Checking the results

From the repository root, run `python3 -B subdivision/tetra.py` to reconstruct the example and `python3 -B check.py` for the full Python suite. These tests are separate from Lean.

The [6.2 formalization](edgewise/lean/) starts from polynomial identities for uniform triangulations and derives the required consecutive simplex interlacing internally. For [6.3 and 6.4](subdivision/lean/), the colored transformation uses published coefficient formulas, the counterexample includes its geometric realization, and the criterion concerns the face-count formulas. The finite criterion uses Lean 4.29.1, as does the earlier subdivision project. The edgewise project uses Lean 4.36.0.

## Relation to earlier work

[Corollary 5.6 of Athanasiadis and Wagner](https://arxiv.org/pdf/2404.12989v2#page=14) treats ordinary sections of an interlacing pair. Here the geometric sum is raised to a power **before** taking sections. [Liu and Mao, Corollary 5.7](https://arxiv.org/pdf/2607.01577#page=19) controls minors through order two of the finite colored transformation matrix. Question 6.3 concerns arbitrary orders across all blocks.

Maintained by [harusol](https://github.com/harusol). OpenAI Codex assisted with the arguments, computations, formalization and writing. GPT-6.3 Astra via Claude Code also assisted with 6.3 and 6.4. Related references and corrections are welcome in the [issue tracker](https://github.com/harusol/interlacing-proofs/issues).
