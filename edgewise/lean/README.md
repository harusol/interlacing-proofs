# Lean proof of Question 6.2

[Main theorem](proofs/Edgewise.lean) · [Definitions](proofs/EdgeInput.lean) · [Matrix proof](../sections.md) · [Original question](https://arxiv.org/pdf/2404.12989v2#page=16)

`Edge.question62` proves that every integer $r\ge2$ preserves the two conditions in §6 of Athanasiadis and Wagner for the corresponding polynomial data. `Edge.both_comparisons` also proves that the transformed boundary difference is nonzero and of degree $m-1$ for every $2\le m\le n$. The comparison at $m=n$ is included.

## Reading the statement

Let $h_m$ and $b_m$ be the $h$-polynomials of a triangulated simplex on $m$ original vertices and its triangulated boundary. The boundary uses its own dimension. The monomial images of the subdivision operator are $A_{m,i}$.

- [`Edge.Strong`](proofs/EdgeInput.lean) requires splitting over the reals for $2\le m<n$. For $2\le m\le n$ it permits $h_m-b_m=0$. Otherwise it requires degree $m-1$, nonnegative coefficients and interlacing by $h_{m-1}$.
- [`RealRooted.StrictInterl`](https://github.com/PerAlexandersson/RealRooted/blob/cf3fbe1ddf547e0acad7ecd9f5a03faf2171b808/RealRooted/Basic/ProperPosition.lean#L28-L39) requires two nonzero polynomials splitting over the reals. [The sorted root comparisons](https://github.com/PerAlexandersson/RealRooted/blob/cf3fbe1ddf547e0acad7ecd9f5a03faf2171b808/RealRooted/Basic/RootLists.lean#L24-L40) are weak and count multiplicities.
- [`Edge.FaceData`](proofs/EdgeInput.lean) records polynomial identities of uniform triangulations. The point has polynomial 1, each simplex polynomial has constant coefficient 1, and its boundary sphere has monic polynomial of degree $m-1$. The difference is symmetric about $m/2$. The first and last columns and the row recurrence are [Athanasiadis, (17), (19) and (21)](https://arxiv.org/pdf/2003.13372#page=19). No root ordering is assumed in the data.
- [`Edge.from_subdivision_formulas`](proofs/Edgewise.lean) identifies the output given [equation (9)](https://arxiv.org/pdf/2003.13372#page=8) for the simplex and boundary. These geometric input facts are the interface to the literature. The project does not formalize the derivation of all these identities from simplicial geometry.

## Proof map

| Step | Files |
| --- | --- |
| Derive the consecutive simplex comparison from the recurrence, including the highest dimension | [Row update](proofs/EdgeRows.lean) · [Reflection and chain](proofs/EdgeReflect.lean) · [Induction](proofs/EdgeInput.lean) |
| Express the transformed Hurwitz matrix as a row selection followed by a totally nonnegative mask | [Indexing and product](proofs/EdgeKernel.lean) · [Hurwitz convention](proofs/EdgeHurwitz.lean) |
| Transport the comparisons back to roots and handle zero summands, degree and positivity | [Root transfer](proofs/EdgeBridge.lean) · [Sums](proofs/EdgeSum.lean) · [Degree](proofs/EdgeDegree.lean) |
| Complete the argument and check two segment examples with differences $0$ and $X$ | [Theorem](proofs/Edgewise.lean) · [Examples](proofs/EdgeExample.lean) |

The proof uses [RealRooted](https://github.com/PerAlexandersson/RealRooted/tree/cf3fbe1ddf547e0acad7ecd9f5a03faf2171b808) for Hermite–Biehler, the Hurwitz criterion, root order and common-interlacer addition. The [refinement mask](../../subdivision/lean/proofs/TNProductField.lean) is shared with the colored subdivision proof.

## Reproduce

Use the full repository checkout, Python 3.9 or newer and [Elan](https://github.com/leanprover/elan). The first build needs network access and a Mathlib cache. Run from the repository root.

```sh
cd edgewise/lean
lake exe cache get
lake build RealRooted.ClassicalHurwitzMatrix.Stability.Lace \
  RealRooted.CommonInterleaver.RootDesc RealRooted.Wagner.LeftSum \
  RealRooted.WagnerX.NonnegativeRoots
lake env python3 -B verify.py --replay -j 2
```

[Lean 4.36.0](lean-toolchain) and the [dependency revisions](lake-manifest.json) are pinned. The [verification script](verify.py) compiles 10 local modules and 13 shared modules in a fresh temporary directory. It updates a few renamed Mathlib lemmas in temporary copies of the shared Lean 4.29.1 sources. It prints the SHA-256 digest of each compiled source, checks the axiom reports of the three main statements and runs a separate Lean kernel replay for each local module. Imported dependencies are trusted. Use `-j 1` to compile and replay one file at a time.

The [local verification log](replay.txt) records the compiler version, source hashes, axiom reports and individual replays. The final line should read `23 modules compiled and replayed`. The main statements use only `propext`, `Classical.choice` and `Quot.sound`. No Python test results are used as mathematical premises.
