# A finite test for full interlacing of uniform triangulations

**Ruiyuan Liu** · 1 January 2027 · Author’s preprint submitted to *Discrete Mathematics*. Peer review is pending.

[Read the paper (PDF)](preprint.pdf) · [LaTeX source](preprint.tex) · [Figure source](Figure_1.tex) · [Supplementary material S1](S1/) · [Lean verification record](S1/lace-window/verified.txt)

## The test

[Athanasiadis and Wagner, Question 6.4](https://arxiv.org/pdf/2404.12989v2#page=17) asks which face numbers give full interlacing. For a uniform triangulation of a simplex on $n$ vertices, the answer can be read from a single $2n$ by $n$ rectangle. The input is a feasible triangle of face numbers. Deciding whether such a triangulation exists is a separate question.

Let $p_0,\ldots,p_n$ be the images of the monomials under the subdivision transformation. Index the doubly infinite Lace matrix $A$ by

$$
A_{(n+1)u+j,k}=[x^{k-u}]p_j(x),\qquad u,k\in\mathbb Z,\quad 0\le j\le n.
$$

Take rows $1,\ldots,2n$ and columns $1,\ldots,n$ of $A$ to form $W$. **For every order bound $d$, all minors through order $d$ are nonnegative in $A$ if and only if they are nonnegative in $W$.** Thus $W$ decides full interlacing and detects the least order of a negative minor whenever one exists.

Theorem 3 explains why the test works even when minors vanish. It gives a rank condition for joining two matrices along shared rows. Corollary 7 reduces the test to consecutive columns of $W$, allowing arbitrary rows.

## Where the tetrahedron first fails

In the [earlier strongly interlacing example](../subdivision/) with face vector $(30,113,142,58)$, all 424 nonempty minors of $W$ through order three are nonnegative. Theorem 1 extends that conclusion to the entire infinite matrix. Rows 3–6 and columns 1–4 give determinant $-232$, so **the first failure is at order four**. The [eight-minor test](../subdivision/tetrahedron.md) gives a shorter yes/no test for tetrahedra.

Run these commands from the repository root with Python 3.9 or later.

```sh
python3 -B finite-test/S1/lace-window/window.py --witness
python3 -B finite-test/S1/lace-window/check_geometry.py
```

The search finds a different order-four witness first, with rows 2, 4, 5, 6 and determinant $-290$. The independent geometry check reconstructs the face counts and checks all 494 nonempty minors of $W$.

## Reproduction and scope

- [Supplementary material S1](S1/) contains the submitted files and [checksums](S1/SHA256SUMS). Its guide maps the statements to the Lean declarations and gives commands to rebuild and replay all 49 modules with Lean 4.29.1.
- Lean covers the rational matrix and face-count versions of the criterion, the consecutive-column test and the geometric example. The real-matrix argument, Proposition 2, the slope calculation, the single-block deduction and the cost analysis are in the paper. The [Python tests](S1/lace-window/test_window.py) check the implementation separately.
- To rebuild the PDF with [Tectonic](https://tectonic-typesetting.github.io/), run `sh finite-test/build.sh` from the repository root.

Section 1.1 discusses the earlier all-orders criteria announced by Tyaglov and Kushel in [2016](https://ilas2016.cs.kuleuven.be/abstract/?aid=47&akey=c94983151311b700f1f112c528b337f6) and [2025](https://www.mathnet.ru/eng/present48100). Those abstracts do not specify an equivalence for each order bound.
