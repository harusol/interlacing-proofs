# Lean checks for full interlacing

These files accompany the [proofs and the tetrahedron construction](../README.md) for [Athanasiadis and Wagner, §6](https://arxiv.org/pdf/2404.12989v2#page=17).

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Question 6.3 | [`Spline.Eulerian.colored_all`](proofs/EulerianTN.lean) | Every finite ordered minor of the doubly infinite Lace matrix is nonnegative, for all dimensions and all positive numbers of colors. |
| All residues together | [`Spline.allSections_tn`](proofs/AllSections.lean) | After multiplication by a power of the geometric sum, stacking sections in descending residue order preserves full interlacing. See the [connection to 6.2](../../edgewise/sections.md). |
| Identification of the polynomials | [`Spline.Eulerian.from_subdivision_formulas`](proofs/Question63.lean) | Given the coefficient forms of [equations (8) and (9)](https://arxiv.org/pdf/2003.13372#page=8), the columns of the resulting transformation equal the explicit list used by `colored_all`. |
| Question 6.4, second part | [`Combine.counterexample`](proofs/CombineFinish.lean) | A specific uniform triangulation satisfies strong interlacing and has a Lace minor of determinant $-232$. |
| Question 6.4, first part at size four | [`Four.criterion` and `Four.finite_test`](proofs/FourCriterion.lean) | Both directions of the [parameter criterion](../tetrahedron.md) and the equivalence between eight tests and all finite ordered minors. |

## Reproduce

Use Python 3.9 or newer and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
cd subdivision/lean
lake exe cache get
lake env python3 -B verify.py --replay -j 2
```

The compiler is pinned to Lean 4.29.1. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The Python script uses only the standard library. It compiles all 93 local modules in dependency order in a fresh temporary directory, prints source hashes and treats warnings as errors. The `--replay` option then asks Lean's `leanchecker` to replay each module separately. Lean and imported library declarations are trusted. With `-j 1` the script checks one module at a time.

The [local verification log](replay.txt) records the compiler version, source hashes, axiom reports and individual replays. The expected final line is `93 modules compiled and replayed`. The main theorems report only `propext`, `Classical.choice` and `Quot.sound`. No precompiled project modules are included.

## Reading the formal statements

**Colored subdivision.** [Lace](proofs/SplineLace.lean) uses integer rows and columns. [TN](proofs/SplineTN.lean) quantifies over all finite orders and all strictly increasing row and column selections. The ordinary polynomials come from the numerator of the barycentric series, with the degree bound proved in [SplineDiff.lean](proofs/SplineDiff.lean). The [colored formula](proofs/SplineColored.lean) multiplies by the $n$th power of the geometric sum and takes residue zero. The two geometric subdivision formulas themselves are taken from the literature. All positivity statements for the resulting explicit polynomials are proved here.

**Geometric counterexample.** The objects are finite lists of faces with vertices in a real affine space. The proof checks affine independence, convex-hull intersections, coverage, and the restriction to each original face. The boundary of each original simplex is represented as the union of its facets. [NextFinish.lean](proofs/NextFinish.lean) proves the geometric predicates and the restriction counts. [Strong.lean](proofs/Strong.lean) checks the root order and degrees. [CombineFinish.lean](proofs/CombineFinish.lean) computes the transformation from the actual faces and proves the negative minor in the same theorem. The [row and column maps](proofs/LaceMinor.lean) start at 3 and 1 respectively, with indices counted from zero.

**Size-four criterion.** Start with [FourCriterion.lean](proofs/FourCriterion.lean). The quantified parameters are integers $s,B,d\ge 0$ and $c$, with $2+12s+8B+2d+c>0$. They give the face-count formulas in the [note](../tetrahedron.md). The result concerns full interlacing at this size. It makes no assertion about which parameter tuples admit a geometric realization.

1. [FourColumns](proofs/FourColumns.lean) and [FourTransform](proofs/FourTransform.lean) reconstruct the carrier transform from the face counts, identify its monomial images with the coefficient table, and specify the eight minors of the same Lace matrix.
2. [Eight](proofs/Eight.lean) derives the necessary inequalities. [FiveBounds](proofs/FiveBounds.lean) chooses a rational parameter satisfying these bounds, including when $d=1$.
3. [FiveLocal](proofs/FiveLocal.lean) proves total nonnegativity of the five-by-three matrix after scaling. [StripGlobal](proofs/StripGlobal.lean) passes from a local block to the entire infinite product.
4. [TetraFactor](proofs/TetraFactor.lean) verifies the product entrywise for every integer pair. [TetraFinish](proofs/TetraFinish.lean) transports the minor inequalities from the rationals to the integers and proves both equivalences for the coefficient table.
5. [FourCarriers](proofs/FourCarriers.lean) checks sufficiency for every carrier table giving the indicated face numbers, treats $d=1$ for arbitrary positive $s,B$, and identifies the specialization $(2,3,2,4)$ with the geometric counterexample.
