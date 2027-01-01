# Interlacing proofs

[![Python checks](https://github.com/harusol/interlacing-proofs/actions/workflows/checks.yml/badge.svg)](https://github.com/harusol/interlacing-proofs/actions/workflows/checks.yml) · [中文导读](README.zh-CN.md)

**Preprint** · [A finite test for full interlacing of uniform triangulations](finite-test/) · [PDF](finite-test/preprint.pdf) · [Lean and Python supplement](finite-test/S1/)

This repository collects proofs about the roots of staircase key numerators and the effect of subdividing a simplex. See the [summary of results for Questions 6.2–6.4](RESULTS.md).

| Question | Answer | Evidence |
| --- | --- | --- |
| [Do staircase numerators interlace along every left weak cover?](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-7307647170) | **No.** A rank-29 example extends to every rank ≥ 29. | [Permutations and proof](staircase/) · [Lean theorem](staircase/lean/Combined/FiniteRoots.lean) |
| [6.3](https://arxiv.org/pdf/2404.12989v2#page=17) · Is colored barycentric subdivision fully interlacing? | **Yes** for every positive number of colors. | [Spline proof](subdivision/) · [Lean theorem](subdivision/lean/proofs/EulerianTN.lean) |
| [6.4](https://arxiv.org/pdf/2404.12989v2#page=17) · Which face numbers give full interlacing? | For a simplex on $n$ vertices, one $2n$ by $n$ submatrix suffices in every dimension, at every order bound. | [Theorem 1](finite-test/) · [Verification guide](finite-test/S1/) |
| [6.4](https://arxiv.org/pdf/2404.12989v2#page=17) · Does strong interlacing imply full interlacing? | **No.** A tetrahedral example first fails at order four. In size four, eight minors characterize full interlacing. | [Construction](subdivision/) · [Criterion](subdivision/tetrahedron.md) · [Lean statements](subdivision/lean/) |
| [6.2](https://arxiv.org/pdf/2404.12989v2#page=16) · Does edgewise subdivision preserve strong interlacing? | **Yes** for every integer $r \ge 2$. | [Short proof](edgewise/) · [Matrix proof](edgewise/sections.md) · [Lean theorem](edgewise/lean/proofs/Edgewise.lean) |

Questions 6.2–6.4 come from §6 of [Athanasiadis and Wagner, *Veronese sections and interlacing matrices of polynomials and formal power series*](https://arxiv.org/abs/2404.12989v2). The staircase question appears on [SymCat](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture).

## A counterexample in one determinant

The [triangulation](subdivision/README.md) has 30 vertices and 58 tetrahedra. It satisfies strong interlacing. Full interlacing would force every ordered minor of its Lace matrix to be nonnegative. Taking rows 3–6 and columns 1–4, indexed from zero, gives

$$
\det\begin{pmatrix}
5&35&18&0\\
2&29&26&1\\
1&26&29&2\\
0&18&35&5
\end{pmatrix}=-232.
$$

The [finite test](finite-test/) shows that every minor of order one, two or three is nonnegative in the entire infinite matrix. Run `python3 -B subdivision/tetra.py` to reconstruct the triangulation from rational coordinates and compute this determinant. [Lean checks the geometry and the obstruction](subdivision/lean/proofs/CombineFinish.lean).

## Reproduce the results

For all 11 Python checks, use Python 3.9 or later on Linux or macOS. Only the standard library is required.

```sh
git clone https://github.com/harusol/interlacing-proofs.git
cd interlacing-proofs
python3 -B check.py
```

The final line reports `All 11 Python checks passed. Lean was not run.` The workflow badge covers these checks only. The staircase and full interlacing proofs use Lean 4.29.1. The edgewise proof uses Lean 4.36.0 with a pinned revision of RealRooted.

- [Staircase Lean guide](staircase/README.md#lean-4). The two polynomials have 397 and 398 simple negative roots. The leftmost two occur in the wrong order. This leaves individual real-rootedness open and makes no claim that 29 is minimal.
- [Subdivision Lean guide](subdivision/lean/README.md). For 6.3 the formalization proves total nonnegativity for explicit polynomials. Their identification uses [published subdivision identities (8) and (9)](https://arxiv.org/pdf/2003.13372#page=8). For 6.4 the [eight-minor equivalence](subdivision/lean/proofs/FourCriterion.lean) applies to tetrahedra.
- [Finite test Lean guide](finite-test/S1/). The new proof covers the rational matrix and face-count criteria in all dimensions and the exact order of failure in the tetrahedron.
- [Edgewise Lean guide](edgewise/lean/README.md). For 6.2 the formalization starts from polynomial identities for uniform triangulations and proves preservation of strong interlacing. The [simultaneous section lemma](subdivision/lean/proofs/AllSections.lean) connects the matrix arguments for 6.2 and 6.3.

## Attribution and discussion

Maintained by [harusol](https://github.com/harusol). OpenAI Codex assisted with research, computation, formalization and writing. GPT-6.3 Astra via Claude Code also assisted with the subdivision work.

The original [proof branch](https://github.com/harusol/symmetricfunctions.com/tree/4146f73d15b5b6aea86b22cb238c4d9bc2ab2c7a) is preserved in this repository's history. The proposed SymCat edits are [#20](https://github.com/PerAlexandersson/symmetricfunctions.com/pull/20), [#21](https://github.com/PerAlexandersson/symmetricfunctions.com/pull/21) and [#22](https://github.com/PerAlexandersson/symmetricfunctions.com/pull/22).

For reproducibility, cite the relevant note and its commit. [Corrections and questions](https://github.com/harusol/interlacing-proofs/issues) are welcome.
