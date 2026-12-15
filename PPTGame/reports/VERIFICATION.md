# Verification record

**PPTGame · Proof verification on 13 December 2026**

The standalone build compiled both Lean proof modules. The audit covered all 367 named declarations and their transitive axioms. See the [theorem table](CORRESPONDENCE.md), [interpretation](SEMANTICS.md), [printed statements](ELABORATED.md) and [axioms](AXIOMS.md).

## Clean reproduction

The build used a clean extraction on Windows x86-64 and one Lean worker thread. The seven inputs below were the only files in the extracted Lean directory before dependency retrieval. Stock Lake fetched nine repositories at the [pinned revisions](../lean/lake-manifest.json), including mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The build used the public mathlib cache. It compiled all project modules from source.

| SHA-256 | Input under `lean/` |
|---|---|
| `6fb7137d2e1c3d159303f299520a0aa5d77191a9ca36b29d5885211cca9d7dee` | `Audit.lean` |
| `61e21ce8d9b30aa6dd11fe357446f60bf3a2d447f5b8fb86c0edc50b13c76725` | `BoundGame.lean` |
| `eaf7820ac535347059cb794ab25207766c8a5c7b6e74c187efc0cc49c8f9c39e` | `Closure.lean` |
| `7f1d2a8b9cc2f070e2a4b8e10fc6a1043ceca9079e002aee3cf2d2681cf87f4d` | `lake-manifest.json` |
| `4c96b51e6e53c23129ae443944e761ab5a369dcef2e5f910e839bbadb4369a34` | `lakefile.toml` |
| `27e73059e3a4d568450f74e39c2f79676c4f8d41373fff15170690f124e3bacd` | `lean-toolchain` |
| `2518a566a7b2c62ceec637ff22961ee0191a4aa7a5ed7c71e701c75ec6c9532f` | `PPTGame.lean` |

The core commands in the extracted `lean` directory were

~~~sh
lake build
lake env lean Audit.lean
~~~

For the preliminary cache step I specified just the transitive needs of the sixteen direct mathlib imports. A reader may use the plain `lake exe cache get` or skip it and wait for local compilation. To match the smaller download, run this as a single line before the build.

~~~sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.Archimedean.Basic Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.Ring.Rat Mathlib.Analysis.Convex.Hull Mathlib.Analysis.Matrix.Order Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
~~~

## Results and diagnostics

The tested Lean 4.35.0 release reports target `x86_64-w64-windows-gnu`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Lake version was `5.0.0-src+eb6cafb` for Lean 4.35.0.

| Step | Result |
|---|---|
| Stock dependency resolution and mathlib cache | Exit 0. All nine Git revisions matched. 2947 publicly cached dependency objects decompressed. |
| `lake build` | Exit 0. Both `BoundGame` and `PPTGame` compiled. Lake reported completion of 2965 jobs, including dependencies. |
| `lake env lean Audit.lean` | Exit 0. All 125 explicit definitions and types and 242 theorem types matched in order, with all 367 axiom reports. Each of the preceding version's 317 printed entries retained the same declaration text and axiom set. |
| `lake env lean Closure.lean` | Exit 0. Traversal of 195 plus 384 module roots, including generated constants, found 44,017 reachable constants. Only the three standard axioms in the axiom report were present. |
| `lake env leanchecker --verbose BoundGame` | Exit 0. The checker printed `replaying BoundGame`. |
| `lake env leanchecker --verbose PPTGame` | Exit 0. The checker printed `replaying PPTGame`. |
| `lake env leanexport PPTGame --` followed by all requested names | Exit 0. A separate graph traversal from the proof terms matched every named axiom list. |
| Replays from the same exported terms | The default and paranoid Lean kernels, nanoda, lean4lean, con-leche and con-ron all returned zero. For the different declaration counting conventions and small controls see [the detailed audit](AXIOMS.md). |

The build produced exactly sixteen module-style notices, one per direct mathlib import. Thirteen occur on the rational module and three on the extension. They recommend adopting Lean's module system. No typechecking error, incomplete proof, unused simplification warning, hidden axiom or native evaluation dependency was found. Both of the existing `#print axioms` directives at the end of `BoundGame.lean` ran. The standalone audit has its own explicit requests for both endpoints.

Negative tests used modified copies of the audit output. The audit rejected an extra axiom, an omitted or duplicated result, a placeholder diagnostic and a one-unit change to the subset size in the displayed question count. The manifest parser rejected a bad checksum, a repeated filename and a parent-directory path. These are controls of the reporting tools. The proof inputs were unchanged.

The raw build logs and binary export are excluded from the distribution. The [axiom report](AXIOMS.md) describes the export, its digest, replay tools and instructions. The [inventory](DECLARATIONS.tsv) and [printed text](ELABORATED.md) allow a reader to compare new output directly against all the declarations. All 367 source anchors and the 100 selected source extracts were also checked against the final source files.

## Independent arithmetic checks

The four examples below use Python 3.12.10 with the standard library. They test implementation, orientation and normalization independently of Lean. They do not enumerate all questions, evaluate the enormous dense global matrices, or act as premises in any formal proof.

| Program | Tests and observations |
|---|---|
| [test_tiles.py](../checks/test_tiles.py) | All 81 entries of the Tiles density and transpose identities, four arrays against five product zeros, all twenty local bases and slack checks, 32 colorings, five 81-column block tests, nine basis contractions and three support-verifier examples. The repeated 014 Alice tree has residual rank 79. |
| [test_selection.py](../checks/test_selection.py) | Two 9801-leaf lists, an amplitude-versus-trace comparison, shifted and varying inputs, an accepted zero event, eight invalid inputs and a positive marginal. For each of two input pairs, summing exactly by finite recursion over 9801² = 96,059,601 output pairs gives one. |
| [classical.py](../checks/classical.py) | Exhaustive tests of all exceptional and actual inputs in two small versions, 1000 and 19,683 triples. The 8 by 8 full-sized test includes exactly the one designated loss. |
| [entry.py](../checks/entry.py) | Fifty comparisons of the formula for individual entries with the product expansion. Twelve were nonzero, nine of these off the diagonal. The entry routine uses Cramer's rule and the negative polarization to compute residuals, while the expansion uses the positive one. |

The [TeX source](../paper/paper.tex) builds with Tectonic 0.17.0. The optional [Unicode mapping](../paper/symbols.py) preserves the drawing streams and improves text extraction for mathematical symbols.

## Formal scope

* See [semantics](SEMANTICS.md), especially the zero-weight counterexample. The grouped and explicit POVMs prove the same perfect score. No equality of their distributions on accepted answers is claimed.
* Formal conclusions include a separating inequality for the closed convex hull of product densities and a singlet bound for the closure of all stated filter outputs with positive trace. The identification of operational distillation protocols with product-map sums and the general PPT theorem are discussed in §6. The results about other resources and the existential criterion in §8 are on paper.
* See [References](LITERATURE.md) and [Author contributions and AI use](CONTRIBUTIONS.md).

The [manifest](../SHA256SUMS) covers the distributed files. The reports and manifest are outside the Lean proof dependencies.
