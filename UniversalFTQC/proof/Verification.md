# Universal Fault-Tolerant Quantum Computation at Optimal Depth

**Version 1.0.0 · 1 January 2027**

The standalone Lean library combines five parts of the proof. The stock Lake build and both axiom audits passed.

## Reproduction

Use stock Lean 4.35.0, the included manifest and an initially clean directory. The first run needs access to the public dependencies. The [reader instructions](lean/README.md) include optional targeted Mathlib cache retrieval. From the `lean` directory run all three commands in order.

```sh
lake build
lake env lean Audit.lean
lake env lean BridgeAudit.lean
```

The third command checks the additional integration proofs and prints their dependencies. It is separate from the default library target. Search [the short guide](Guide.md) by result name. Inspect [the first 17 library declarations](Headlines.txt), [the full library audit](Statements.txt) and [the supplemental declarations](Bridges.txt). The source is authoritative where Lean's pretty-printer elides arguments.

## Checks performed

- All 110 modules were matched to their recorded digests. Common copies were compared byte for byte before integration. No library module was edited. The manifest pins Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency URLs and revisions matched the installed checkouts.
- An isolated source-only extraction was built with stock Lake, six Lean threads, and targeted public Mathlib dependency artifacts. All 110 library modules were built. Lake reported 3,061 jobs. The extraction started without project build products or alternate dependency paths.
- The [source hashes](lean/Sources.tsv), [theorem index](lean/Theorems.tsv) and [audit index](lean/Audit-index.tsv) were checked against the library. The 5,729 reports matched the expected names in order, including 5,260 named theorem and lemma entries and 469 other entries.
- The subsequent [supplement](lean/BridgeAudit.lean) ran on the same unchanged library. It adds nine theorem entries and two definitions. All eleven additional reports matched. The two audits together cover 5,740 entries. This is an entry count, not a count of independent results.
- Every report used a subset of `propext`, `Classical.choice` and `Quot.sound`. Of the reports, 107 used none, 83 used only `propext`, 20 used only `Quot.sound`, 143 used those two and 5,387 used all three. No placeholders or unsupported computation axioms were found.
- The build emitted [15 warnings](Warnings.txt). Six concern tactic suggestions or unused sequencing in Supply and Insertion, four concern deprecated conditional lemmas in Lowering.Wires and five concern unused simplifier arguments or section instances in Lowering.Lanes and Lowering.Rack. Both accepted audit runs were warning-free.
- All 119 original project files were compared to the tested extraction after verification. The additional proof script was matched to the successful audit input. The release preserves the exact Lean sources, toolchain, Lake configuration, dependency pins, indices and audit outputs. The reader instructions include the supplementary audit command. The [proof manifest](SHA256.txt) covers the files in this directory.

## Interpretation

The [claim guide](Guide.md) records the domains, clocks, accuracy tests and the division between formal results and additional prose. The [terminal statement](lean/BridgeAudit.lean#L202) tests circuits whose unitaries permute computational basis strings. The output domain has \(2^L\) basis strings. These permutations go beyond permutations of the \(L\) wire positions. The accompanying [ensemble statement](lean/BridgeAudit.lean#L94) retains exactly the same target distribution across competitor models.

A successful build establishes formal derivability of the displayed propositions in the pinned environment. It does not establish that an informal manuscript is faithful, that hardware constants are practical or that any priority claim is correct. No independent second kernel replay was performed.
