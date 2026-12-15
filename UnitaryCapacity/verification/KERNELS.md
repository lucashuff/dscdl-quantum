# Additional proof checks

Use the [stock build and audit](../lean/README.md) first. The additional checks in this note read the declarations that the elaborator sent to the kernel. A kernel can check the logical derivation.

## Reading the proof tree

[graph.tsv](graph.tsv) gives direct module imports. [proof-edges.tsv](proof-edges.tsv) gives a finer graph. A row joins two names in [the declaration index](declarations.tsv) when the first uses the second, possibly through auxiliary constants outside the index, without another indexed name in between. Edges include dependencies of types and definitions. Recursion through a structure and its constructor can give cycles. The display suppresses loops at a single name. The graph cannot measure conceptual necessity or show that an unused hypothesis can be removed.

With Python 3.10 or later, start in the top directory.

```powershell
python -I -B verification/dependencies.py
python -I -B verification/dependencies.py DiamondResult.unitary
python -I -B verification/dependencies.py DiamondResult.unitary Binary.comparison
python -I -B verification/dependencies.py Mixed.exact_capacity Pauli.theta_psd
```

The first command reports coverage for all roots and counts for a few results. One name shows the first indexed dependencies. Two names show one shortest dependency path, when present. Every source location is relative to `lean/UnitaryCapacity/`.

## Where the arguments enter

The aggregate contains more than one route to the main conclusions. The following paths are in the exported graph. Read each row from a statement to one of its dependencies. They are examples of paths, not complete proofs.

| Starting declaration | Intermediate declarations in dependency order | Reached declaration |
| --- | --- | --- |
| `DiamondResult.unitary` | `BallConverse.exponential`, `Frames.finite_criterion`, `Packing.transfer`, `Packing.sign_comparison` | `Binary.comparison` |
| `DiamondResult.unitary` | `Capacity.unitary` | `Additivity.tensor_powers` |
| `DirectMap.unitary` | `DirectMap.local_data`, `BinarySite.supply`, `BinaryStep.transition` | `BinaryArray.compare` |
| `DirectMap.unitary` | `LocalCapacity.exponential`, `Strong.exponential` | `Strong.finite` |
| `DirectProducts.unitary` | Direct edge | `LocalProducts.optimal` |
| `BoundedMixed.exact_capacity` | `BoundedMixed.supply`, `PauliSymmetry.witness`, `PauliOperational.witness` | `Pauli.theta_psd` |
| `Pauli.theta_psd` | `Pauli.range0`, `Bernstein.cover`, `Exact.finite_checks` | `Exact.sound` |
| `DirectPauli.exact_capacity` | `LocalCapacity.identify`, `Capacity.identify`, `IID.single_letter`, `IID.direct`, `IID.diagonal`, `IID.finite`, `OneShot.code` | `OneShot.selected` |

The first two paths use the binary criterion directly. The linear-map statements instead use a common site construction to handle binary and Pauli comparisons. Its binary transition is an array inequality that retains the other coordinates. Both formulations have their own inspected statements. A theorem in the same imported module need not occur in both proofs. In particular, the second strip proof `OperatorCriterion.comparison` stands independently of the measured proof used for strictness.

## Optional replay

The following examples use Lean 4.35.0 with the corresponding bundled tools, an already built package and PowerShell 7.4 or newer. Use a fresh working copy with sufficient free space. The export is several hundred megabytes. Choose a fresh output filename. Older shells may re-encode redirected bytes. Keep the export in its original UTF-8 format. Check each exit status before proceeding.

```powershell
Set-Location lean
$roots = Get-Content -Encoding utf8 ../verification/proof-roots.txt
lake env leanexport UnitaryCapacity -- @roots > ../proof.jsonl
lake env leanchecker --from-export ../proof.jsonl
python -I -B ../verification/proof_graph.py ../proof.jsonl
```

The roots file lists fully qualified names. The exporter includes the transitive proof closure, including imported standard and mathlib declarations used by these proofs. The reader checks that **every** indexed declaration is present. Changing the order of the roots, elaboration order or toolchain may change export bytes. Compare content and proof outcomes in addition to the digest.

The Python cross-check reads types and bodies, follows constructor links from each inductive declaration, and includes recursor rules. It checks for a body on each theorem, definition and opaque entry, checks all reached axiom names, then propagates those names through the reverse graph until the sets stabilize. For each indexed name it compares this set with the separate stock audit. A second propagation projects the graph to the inventory and compares the edges with the supplied table. The script assumes a well-formed export in format 3.1.0. It does no type checking. Only a proof checker validates the terms.

For Nanoda, stay in `lean/` and create the UTF-8 file `nanoda.json` there. The relative path in this configuration points to the export in the parent directory.

```json
{
  "use_stdin": false,
  "export_file_path": "../proof.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true
}
```

```powershell
lake env nanoda_bin nanoda.json
```

## Interpreting the different counts

The [replay record](replay.txt) lists the exact commands in reader-relative form, times in UTC, outcomes and executable digests on the test system. [Lean’s build configuration](https://github.com/leanprover/lean4/blob/v4.35.0/src/CMakeLists.txt#L956-L1028) identifies the bundled tools. The paranoid build is a variant of the default checker. [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/3a2407216ee84a75f9e1aead6803d0578be06ae7) supplies a separate implementation. The other bundled commands on the same file are

```powershell
lake env leanchecker-paranoid --from-export ../proof.jsonl
lake env con-leche ../proof.jsonl
lake env con-ron ../proof.jsonl
lake env lean4lean --import ../proof.jsonl
```

- The dependency graph counts 62,589 entries, including 1,124 constructors and 1,026 recursors. Its application-specific subset consists of 2,000 indexed names.
- [Con-leche](https://github.com/leanprover/con-leche/tree/67f04630d88718e81aa4d07ab64501f68f105398) and [its closely related Rust port, con-ron](https://github.com/leanprover/con-ron/tree/dd8d8218892c871276b1e569d3decbb368bba1b6) each reported 60,439 declarations. This equals the graph total less the two separate counts for constructors and recursors. Both tools reported reordering two natural-number declarations. Their shared design matters when assessing their independence.
- Lean4Lean reported 60,436. Its [import code](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Main.lean#L94-L107) adds quotient support as a unit, removing the three redundant records for `Quot.mk`, `Quot.lift` and `Quot.ind` from its replay map. Its [replay code](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Lean4Lean/Replay.lean#L173-L263) compares generated constructors and recursors with the export separately. The [stock checker](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanChecker.lean) also handles the three quotient entries separately and compares them after replay.

The six exported-proof checks all consumed the same unmodified export. Differences in accounting for generated declarations should be distinguished from the check of coverage by qualified name.

## Checking compiled modules

From `lean/`, after the stock build, run

```powershell
lake env leanchecker --verbose UnitaryCapacity
```

This operation uses the compiled modules directly. It replays the declarations of each module against that module’s own imports. Check the 213 names against the aggregate imports and include the aggregate module itself. The test run gave exactly these 214 entries. This step exercises the stock checker without the shared exporter.

The empty-environment replay and the alternative kernels examine the terms represented in the export. Their success alone cannot establish the fidelity of the exporter. The ordinary build, direct module replay, printed statements and independent axiom comparison remain distinct checks.
