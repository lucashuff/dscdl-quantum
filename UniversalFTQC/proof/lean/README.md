# Universal Fault-Tolerant Quantum Computation at Optimal Depth

Standalone Lean sources for v1.0.0. The Lake package keeps its tested development version 0.1.0. Install Lean with Elan and work inside this directory. Use stock Lean 4.35.0 and the supplied Lake manifest. Mathlib is pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679. The first build needs network access for the public dependencies. Keep the manifest unchanged.

```sh
lake build
lake env lean Audit.lean
lake env lean BridgeAudit.lean
```

To speed up the first build, optionally fetch the Mathlib dependency artifacts first. In a POSIX shell run `lake exe cache get $(cat mathlib-imports.txt)`. In PowerShell use

```powershell
$modules = Get-Content mathlib-imports.txt
lake exe cache get @modules
```

The default target builds 110 modules. The first audit imports the five roots. It prints types or definitions, then dependencies on axioms. Check for errors and for axioms outside propext, Classical.choice and Quot.sound. The first eleven statements cover the following topics in order.

1. A common installed family and uniform guarantees
2. Online quantum depth with free reliable classical control
3. Exact offline depth
4. Precision dependence
5. Constant-error polynomial-depth bound
6. Reversible lookup construction
7. Numbered-wire action
8. Optimal lookup depth in the stated width regime
9. Metric entropy of reachable states and reversible permutation outputs
10. Successful output paths in the physical description model
11. Successful products in the general instrument model

Read the hypotheses and definitions together. Online bounds refer to worst-case prefix delivery. The physical simulation uses encoded boundaries and a specific bounded-weight noise model. The covering and successful-path results have separate domains and accuracy conventions. Axiom audits do not check translations into prose.

`Sources.tsv` lists source hashes. `Theorems.tsv` indexes named theorem and lemma entries. `Audit-index.tsv` lists all audit commands by entry, with line numbers in the audit and source positions where indexed.

The second audit checks the integration proofs, including the fixed-error terminal bound. Compare both outputs with [Statements.txt](../Statements.txt) and [Bridges.txt](../Bridges.txt).
