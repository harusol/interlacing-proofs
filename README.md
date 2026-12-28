# Interlacing questions

| Question | Result and verification |
| --- | --- |
| [Staircase key numerators on a left weak cover](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-7307647170) | [A counterexample in rank 29](staircase/), with exact integer checks and a Lean 4 proof |
| [Full interlacing for uniform triangulations](https://arxiv.org/pdf/2404.12989v2#page=17) | [A spline proof and a tetrahedral counterexample](subdivision/) with Lean 4 proofs, plus a [criterion for tetrahedra](subdivision/tetrahedron.md) |
| [Strong interlacing after edgewise subdivision](https://arxiv.org/pdf/2404.12989v2#page=16) | [Paired section proof](edgewise/) for every integer r ≥ 2 |

To obtain these files alone, run

```sh
git clone --single-branch --branch interlacing-certificates https://github.com/harusol/symmetricfunctions.com.git interlacing
```

The directories are independent. Each includes a short verification guide.
Submitted by [harusol](https://github.com/harusol) with assistance from OpenAI Codex in the research, computations, formalization and writing.
