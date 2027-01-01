# Supplementary material S1

**A finite test for full interlacing of uniform triangulations**  
Ruiyuan Liu

This archive contains the proofs and checks for the accompanying Note. Run all commands from the extracted S1 directory unless indicated otherwise. The SHA256SUMS file covers all other delivered files, including the verification record. On macOS use `shasum -a 256 -c SHA256SUMS` before rebuilding.

## Numerical checks with Python 3.9 or later

No third-party Python packages are needed. Run with assertions enabled.

```sh
python3 -B lace-window/window.py --witness
python3 -B lace-window/test_window.py
python3 -B lace-window/check_geometry.py
python3 -B lace-window/check_solid.py
```

The first command uses the face counts of Table 1. Enumeration in lexicographic order returns rows 2, 4, 5, 6 and determinant -290. The displayed minor uses rows 3 through 6 and gives -232. Both use columns 1 through 4. The second command compares elimination against exact determinants and a size-four characterization, among other tests. See checks.txt and the four-parameter implementation in interlacing/checks/General.py.

The third command reconstructs the triangulation using exact barycentric coordinates and derives the face numbers and coefficient rows. It checks the 494 nonempty window minors and the 251 nonempty minors of the single coefficient block. Its determinant routine uses the permutation expansion and does not import the elimination implementation. It also tests the bisected segment and the trivial triangle. The fourth command checks Proposition 2 on sizes 3 to 24 using the trivial face numbers. Compare geometry.txt and solid.txt. Finite computations supplement the general proofs.

## Lean 4

Use Elan and the supplied Lean 4.29.1 toolchain file. The Lake manifest pins Mathlib to 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Standard packages and their compiled files are external dependencies.

```sh
cd interlacing
lake exe cache get
lake env python3 -B ../lace-window/verify.py --geometry -j 2
```

A full run builds and replays 49 local modules. The default without --geometry runs a smaller set that omits the geometric realization. The verifier copies the selected local sources into a new directory, treats compiler warnings as errors, runs leanchecker for each local module and records SHA-256 digests. Compare the per-module hashes with lace-window/verified.txt. Compiler messages may appear in a different order, and the platform string may differ. Only the Lean toolchain and the pinned external packages are needed in addition to the sources supplied here.

| Manuscript | Lean file and declaration | Scope |
|---|---|---|
| Theorem 1 | WindowCriterion.lean, through_iff and criterion. WindowFaces.lean, face_through and face_criterion | Rational matrix version and integer face counts. The latter assumes one empty face per restriction, nonzero top counts and Euler identities. |
| Proposition 2 | No general Lean claim | Proof in the text, finite controls in check_solid.py. |
| Theorem 3 | WindowGlue.lean, Overlap.independent and glue. WindowCut.lean, local_to_global | Matrix indexed by integers over the rationals. The kernel condition is tested on vectors supported in a set of at most d coordinates. A finite panel can be padded with zeros. |
| Lemmas 4 and 5 | WindowCorner.lean, corner. WindowSpan.lean, inside | Cofactors and interior rows for a shortest negative minor. |
| Lemma 6 and Corollary 7 | WindowBasis.lean, Data.interior. WindowColumns.lean, window_independent, face_column_through and face_column_criterion | The properties needed for the two rank steps. WindowMix.lean and WindowSolid.lean give the direct proof of the consecutive-column test. |
| Proposition 8 | WindowSharp.lean, through_three and fails_four. WindowGeometry.lean, geometric_threshold | Real geometry linked to the rational matrix. The proof computes 424 minors through order three and the order-four minor -232. |

The general real-matrix proofs, the slope argument, the deduction about the single finite block and the arithmetic cost analysis are mathematical arguments in the paper. The kernel proof does not certify the Python code, novelty, or any assertion about the contents of cited publications. The geometric sources include material from the author's [earlier public record](https://github.com/harusol/interlacing-proofs/tree/4e3e66da345967ff34df78bc350284e1bc3bd2a3/subdivision). AI assistance in the research, code and writing is described in the manuscript.
