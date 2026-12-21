# Verification report

**GaussianActivation v1.1.0** · Revised December 21, 2026

## Result

Both default targets built successfully in the extracted source package. The stock Lean audit returned all **5,437** checked types and **5,437** transitive axiom sets in order. The original 3,179 types and axiom sets were unchanged. The union of reported axioms was exactly `propext`, `Classical.choice` and `Quot.sound`. The project build and audit reported no warnings or errors.

The [source package](../lean/lakefile.toml) has two default targets. [GaussianActivation](../lean/GaussianActivation.lean) is the original 225-module proof, including 75 Variance modules. [GaussianActivationFull](../lean/GaussianActivationFull.lean) imports it and the new proofs. The new target adds 124 modules and a root import, bringing the total to 350. The separate [audit driver](../lean/Audit.lean) imports the full library.

## Statements and hypotheses

The [theorem guide](../CORRESPONDENCE.md) gives the precise scope and links to declaration lines. In particular,

* **Theorems 1–2.** For an arbitrary finite-mode Gaussian channel satisfying the complete positivity test, κ > 0 and E > 0, the joint quantum and private capacities are positive exactly for failure of the output-transpose test. The phase specialization gives the same capacities with the Smith–Smolin–Yard channel at the same budget. The PPT converse allows unbounded input energy. [Operator versions](../CORRESPONDENCE.md#capacities-on-hilbert-spaces) take a trace-class channel on a whole block and use its physical complement for the private test.
* **Corollaries 3–4.** The [separability criterion](../CORRESPONDENCE.md#separability-and-noise-splitting) includes arbitrary reference systems. For the QIQCOP Zoo range 1 ≤ τ ≤ y < 1 + τ, both individual capacities vanish for each factor and both joint capacities are positive at every positive budget. The [Gaussian-input comparison](../CORRESPONDENCE.md#gaussian-inputs) applies to correlated Gaussian inputs over every finite block. Its phase-insensitive hypothesis y ≥ τ ≥ 1 excludes pure loss with η ≤ 1/2.
* **Proposition 2.1.** The [characteristic proof](../CORRESPONDENCE.md#one-way-key-from-a-gaussian-ppt-state) includes both extensions, simulation for arbitrary purifications and general measurable public spaces. The [operator proof](../CORRESPONDENCE.md#normal-one-way-protocols) constructs the outcome densities and identifies the integrated trace distance. With d ≥ 1 the bound 1 − ε ≤ 1/d + δ uses separate errors and the actual transcript and purifying system. Vanishing errors force an eventual singleton in either direction. Independent uniform outputs on the sender side and a constant guess attain equality. The model has no initial secret assistance, interaction or conditioning on hidden success.
* **Section 9.** The [noise tolerance](../CORRESPONDENCE.md#added-noise) is chosen after the helper strength and the non-PPT partner. The input, readout and finite witness can be fixed before varying the added covariance. Vacuum padding handles every positive budget.
* **Appendix C.** The [three half-loss certificates and the rate proof](../CORRESPONDENCE.md#pure-loss) concern oscillator states and actual coherent information. For 1/2 ≤ κ ≤ 1 and 0 < η ≤ 1/2, a finite budget E and an achievable rate strictly above exp(−1 − 1/η − κ²(1−η²)/(2η)) / ln 2 exist. The intermediate rate in bits is compared with entropy in nats after multiplication by ln 2. Restriction to a finite input span and compression at the receiver preserve the strict inequality. Each finite letter consumes one product use.

The oscillator proof includes the multiplicity theorem for regular Weyl representations, the positive trace-class block criterion, normal operation and dilation results, number forms and spectral means. The measurement and tensor equivalences permit non-Gaussian operations. Existence results include Gaussian channel realization from the CP criterion, block tensor powers, Gaussian states at every admissible covariance and purifications. The [definitions](definitions.txt) spell out the predicates used in the selected results. See [scope](../CORRESPONDENCE.md#scope-of-the-correspondence) and Appendix D for the distinction between conclusions and alternative arguments in the paper.

## Environment and inputs

* Windows x86-64, stock Lean 4.35.0 and Lake 5.0.0, with `LEAN_NUM_THREADS=1`. Both executables came from the [pinned toolchain](../lean/lean-toolchain).
* [Mathlib and eight transitive dependencies](dependencies.tsv) are pinned in [lake-manifest.json](../lean/lake-manifest.json). The only direct Lake dependency is Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* The standalone source ZIP was extracted in an empty directory without any project build products, preinstalled dependency checkouts in the package, path overrides or patched tools. The [source manifest](../lean/SHA256SUMS) covers 358 files. The [proof input list](proof-inputs.sha256) covers 351 Lean files including the driver, three configuration and pin files, and the Mathlib import list. Its paths are relative to `lean/`.

| Input | SHA-256 |
| --- | --- |
| Standalone Lean ZIP | `ef0aecdcd44b4e40c8bb3c8f506c7458b920fb5689467c25707b05e9f3ce1f1c` |
| [Source manifest](../lean/SHA256SUMS) | `dd54eb08c3095edc7f3d0df9a20b31f26e361c1ae3c89f0a19b714563a2a7585` |
| [Proof inputs](proof-inputs.sha256) | `6f0ed6d03363bed42ec11c11e742d19101e4320db286fbdf9059f48a857d947d` |
| [Audit driver](../lean/Audit.lean) | `5f6c651529378f93413681b1c46c852f2bdadb0543df363677619a741ca4eb93` |
| [Lake manifest](../lean/lake-manifest.json) | `57d774922b9017d687ad47ca693b2f8281ec71f75bcc3d10956926533a9f26f1` |
| [Declaration index](declarations.tsv) | `ce418689ddd7b1459181bedce4b081919d69f23053030a45b3c51e5c96d58504` |
| Two-file LaTeX ZIP | `1845c4d1cd87ebff740077280b5fbaf28a789a02d002a3b8a00e00d330b8f63c` |
| Manuscript PDF | `1e7377d80b00eb423818de3c3a5c58f401575bddaf613edde4dc472301b3d29a` |

The December 21 editorial revision uses the same standalone Lean archive as the December 18 build. All 359 files in the Lean tree match the tested extraction byte for byte. The 5,437 types and axiom sets were compared again with the saved audit output. The build and audit dates below refer to that original run.

## Stock replay

The working directory is the extracted `lean/` directory. See the [PowerShell and POSIX instructions](../README.md#rebuild-the-proof). For the cache command pass the 70 names in [mathlib-imports.txt](../lean/mathlib-imports.txt) as individual arguments. The official cache supplies third-party artifacts. All local modules are supplied as source.

| Command | Start (UTC) | Finish (UTC) | Exit | Observation |
| --- | --- | --- | ---: | --- |
| `lake exe cache get` | 2026-12-18 07:18:14 | 2026-12-18 07:24:01 | 0 | All 70 direct imports and their dependencies. |
| `lake build` | 2026-12-18 07:32:53 | 2026-12-18 09:13:12 | 0 | Both default targets. The Lake graph had 3,678 jobs. |
| `lake env lean Audit.lean` | 2026-12-18 09:13:33 | 2026-12-18 09:14:31 | 0 | 5,437 printed types and 5,437 transitive axiom sets. |

The official client unpacked 3,311 cached entries. All nine dependency checkouts matched their pinned revisions. All 70 direct imports were present among 3,031 Mathlib objects before the first project module was compiled. All 350 project modules were built from source. The stock build did not rebuild Mathlib from source. All 359 files in the source ZIP matched the tested files byte for byte after the audit.

## Audit coverage

| File | Contents |
| --- | --- |
| [modules.tsv](modules.tsv) | Local modules, relative paths, SHA-256 and direct imports. |
| [declarations.tsv](declarations.tsv) | Module, line, kind and full name in audit order for 4,459 GaussianActivation and 978 Variance declarations. |
| [types.txt](types.txt) | Lean's `#check` displays in audit order, separated by blank lines. |
| [source-statements.txt](source-statements.txt) | Source statements for all 52 displays that use ⋯ for proof terms. |
| [axioms.tsv](axioms.tsv) | Alphabetized transitive axiom sets from `#print axioms`. |
| [selected-types.txt](selected-types.txt) | Types, locations and axiom sets for 1,130 declarations in guide order. |
| [definitions.txt](definitions.txt) | 385 source excerpts for the guide's definitions, abbreviations, structures and inductive types. |
| [one-way-types.txt](one-way-types.txt) | The original 26 principal OneWay entries for Proposition 2.1. |
| [extension-types.txt](extension-types.txt) | 89 selected entries from the added library, including the physical one-way results. |
| [arithmetic.md](arithmetic.md) | Three independent script runs and the relation to the Lean certificates. |

The index covers 1,313 theorems, 2,546 lemmas, 1,372 definitions, 85 abbreviations, 101 structures, 8 inductive declarations and 12 instances. It lists named public source declarations. The compiler also checks generated declarations, 38 private auxiliaries, a local measure instance and an anonymous measure instance in the finite coding dependency. The transitive queries include their use in indexed results.

Every type response and axiom report is matched to the indexed source name and driver order. Checks include missing and duplicate responses, unexpected diagnostics, type display elisions, axiom names and source locations. The audit comparison includes all 3,179 types and axiom sets from the [v1.0.0 release](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.0.0). The 225 original modules are byte-identical. The 75 finite coding files also match the internal r3a source archive with SHA-256 `90cda35b059fc7fe6edafd72c8fe36de80b28c42117490dc03d95fe952e30070`. The comparison with r3a uses its original types up to whitespace and all 978 transitive axiom sets.

| Transitive axiom set | All indexed | Added | Guide |
| --- | ---: | ---: | ---: |
| `Classical.choice, Quot.sound, propext` | 5,414 | 2,250 | 1,129 |
| `Quot.sound` | 1 | 1 | 0 |
| `Quot.sound, propext` | 4 | 1 | 0 |
| `none` | 14 | 5 | 1 |
| `propext` | 4 | 1 | 0 |

The standard type display uses ⋯ for proof terms in 23 Variance types and 29 added types. Among the latter, 23 are in the theorem guide. For example, the CP proof used to construct the optical channel in the Zoo statement and positivity proofs in the helper and loss parameters can print this way. The omitted proofs can carry implicit data, such as the matrix whose entropy is being taken. The source statements show these expressions. Read them together with the printed types for the surrounding section variables. The driver settings appear at the top of [Audit.lean](../lean/Audit.lean). The axiom queries concern the fully elaborated declarations.

## Scope and trust

The trust basis is the pinned Lean kernel, the standard foundations and the imported environment, including official cached third-party objects. The checks cover the import closure and look for proof placeholders, custom axioms, native decision procedures and foreign computational dependencies. The integer and rational calculations in the proof use kernel reduction. The arithmetic scripts and bibliography contribute no axioms or numerical assumptions. The correspondence with conventional mathematical terminology is subject to review of the definitions. The verification uses the standard Lean kernel.

## Manuscript and independent checks

The [manuscript](../manuscript/main.tex) and [style](../manuscript/qipreprint.sty) compiled with Tectonic 0.17.0+20260731. The [optional symbol mapping](../manuscript/symbols.py) with pypdf 6.21.4 supplied three missing Unicode maps. The drawing streams were unchanged. All 25 fonts are embedded and mapped. All 43 pages were rendered and reviewed in overview, with a closer check of the opening pages. A separate build from a fresh extraction of the two-file LaTeX archive reproduced the decoded page streams, rendered pages, text, 37 bookmarks, 179 named targets, 192 internal links and 52 external links to 43 distinct URLs. All 35 bibliography entries were used. The TeX logs had no unresolved references, missing characters or overfull boxes. A host Fontconfig warning did not affect the embedded fonts. URL comparison verifies the recorded targets only.

The three [arithmetic programs](arithmetic.md) ran separately with CPython 3.12.10, isolated mode and assertions enabled. All 18 rational brackets and the three photon costs agree across the manuscript, the example certificates and the two numerical scripts. Only the strict intervals in the paper are asserted as Lean results.
