# Verification report

**GaussianActivation v1.0.0** · December 16, 2026

## Result

The default target of the standalone [Lake package](../lean/lakefile.toml) built successfully. Stock Lean then checked the [audit driver](../lean/Audit.lean). All **3,179** type queries and **3,179** transitive axiom queries returned results for their indexed declarations. The transitive union was exactly `propext`, `Classical.choice` and `Quot.sound`. The project build and audit reported no errors or warnings.

[Proposition 2.1](../CORRESPONDENCE.md#one-way-key-from-a-gaussian-ppt-state) has 228 source declarations in `GaussianActivation.OneWay`. The [principal types](one-way-types.txt) include the extension on both orderings, a simulator on an arbitrary purification, the finite and general transcript inequalities, eventual singleton alphabets and the two zero rates. For independent copies of a finite-mode Gaussian PPT state the bound is **1 − ε ≤ 1/d + δ**. Here ε bounds disagreement and δ bounds the full variational distance to a uniform sender key independent of the actual transcript and purifying system. The two tolerances are separate. In particular the real sender key need not be uniform.

The formal proof accommodates every measurable public space and every positive linear register expectation with the prescribed unconditional marginal. It also proves the simulation for finite instruments and a measurable ensemble formulation. Appendix A.1 supplies the link to normal one-way protocols and half the integrated trace norm. There is no initial secret assistance or conditioning on hidden success. The result concerns one-way protocols in either direction. It gives no conclusion on interactive public communication.

The [correspondence table](../CORRESPONDENCE.md) also records the Gaussian channel theorems, their strength and energy quantifiers, both applications, the special matrix identifications, and the external interpretation. The entire earlier channel and finite coding development was included in this build and audit.

## Tested environment and inputs

* Windows x86-64, stock Lean 4.35.0 and its Lake 5.0.0, [toolchain pin](../lean/lean-toolchain). One Lean thread was used. Both executables came from the pinned toolchain.
* [Mathlib and eight transitive packages](dependencies.tsv) were obtained at the revisions in [lake-manifest.json](../lean/lake-manifest.json). The sole direct Lake dependency is Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* The standalone source ZIP was extracted into an empty directory. There were no project objects, local import redirects, patched tools or pre-existing dependency checkouts. The [source manifest](../lean/SHA256SUMS) describes the files in `lean/` other than itself. All 234 files, including that manifest, matched the tested extraction byte for byte after the audit.
* The stock cache client unpacked 3,148 already cached entries for the [48 direct Mathlib imports](../lean/mathlib-imports.txt) and their dependencies. All 48 were present among 2,868 Mathlib objects before any project module had been compiled.

| Verified input | SHA-256 |
| --- | --- |
| Standalone source ZIP containing only the `lean/` tree | `400ccca9babe80db35cb595cfe8fcec91abb03f21ae0366ccdfb69184b285320` |
| [Source manifest](../lean/SHA256SUMS) | `b26dd84b4a7966c9db4f6c33e5139dcddd36ffffdd10e8fb56e85798b2904414` |
| [230 proof and replay inputs](proof-inputs.sha256) | `b0a53b66985a2d13779f7b4ba81486abef90245ebcae690460a573483f1c1ee4` |
| [Audit.lean](../lean/Audit.lean) | `a96fdd5c768d3854bc71797ad14dc2e7b11aac12f5292c40980c307f0ecaeafe` |
| [lake-manifest.json](../lean/lake-manifest.json) | `57d774922b9017d687ad47ca693b2f8281ec71f75bcc3d10956926533a9f26f1` |
| [Declaration inventory](declarations.tsv) | `3a43be4f4cd6edaf16da4d21ae350b85d4dd44158490cdf126d001bb3ce742e3` |

## Stock replay

The working directory was the extracted `lean/` directory. The [proof input list](proof-inputs.sha256) uses relative paths from that directory. Its entries comprise 226 Lean files including the driver, three configuration and pin files, and the import list. See the [PowerShell and POSIX commands](../README.md#rebuild-the-proof). The cache command below takes each name in the import list as a separate argument. The times are the run boundaries in UTC on December 16, 2026.

| Command | Start | Finish | Exit | Observation |
| --- | --- | --- | ---: | --- |
| `lake exe cache get` | 17:48:08 | 17:53:06 | 0 | All 48 requested modules and their dependencies. |
| `lake build` | 17:53:28 | 18:53:16 | 0 | Default target. The Lake graph had 3,389 jobs. |
| `lake env lean Audit.lean` | 18:53:39 | 18:54:07 | 0 | 3,179 printed types and 3,179 transitive axiom sets. |

The default target imports `GaussianActivation`. It compiled all [225 local modules](modules.tsv) from source, without rebuilding Mathlib from source. These comprise the root, 149 GaussianActivation modules and 75 Variance modules. All 120 earlier GaussianActivation modules and all 75 Variance modules were retained byte for byte. The 29 new modules are imported through [OneWayKey.lean](../lean/GaussianActivation/OneWayKey.lean). The separate driver imports the same root.

## Evidence and audit coverage

| File | Contents |
| --- | --- |
| [modules.tsv](modules.tsv) | Local module names, paths, SHA-256 and direct imports. |
| [declarations.tsv](declarations.tsv) | Module, line, kind and full name in audit order for 2,201 GaussianActivation and 978 Variance declarations. |
| [types.txt](types.txt) | Lean's `#check` displays in audit order, separated by blank lines. |
| [axioms.tsv](axioms.tsv) | The `#print axioms` set per declaration, alphabetized, with `none` for the empty set. |
| [selected-types.txt](selected-types.txt) | Checked types, locations and axiom sets for the 439 declarations in the theorem guide in reading order. |
| [one-way-types.txt](one-way-types.txt) | The same information for 26 principal declarations of Proposition 2.1. |
| [arithmetic.md](arithmetic.md) | Results of three separate arithmetic checks. Two use different determinant methods for the half-loss examples. |

The index includes 776 theorems, 1,474 lemmas, 799 definitions, 62 abbreviations, 58 structures, 6 inductive declarations and 4 instances. It covers named public source declarations. Lean checks private auxiliaries, generated declarations, a local measure instance and the anonymous r3a measure instance as part of the source build. The transitive queries cover their use in the indexed declarations. A separate source review checked the closed import graph and found no proof placeholders, custom axioms, native decision procedures or foreign computational assumptions in the proof modules.

Every response was checked against the driver order and indexed source name. The parser checks for missing or duplicate responses, type-name mismatches, unexpected diagnostics and unapproved axiom names. All 2,951 previously indexed declarations kept their printed types and transitive axiom sets. The 75 finite coding files also match the corresponding entries in the internal r3a source archive with SHA-256 `90cda35b059fc7fe6edafd72c8fe36de80b28c42117490dc03d95fe952e30070`. Each of the 978 Variance entries matches its original r3a type up to whitespace and its full transitive axiom set.

| Transitive axiom set | All indexed | OneWay | Theorem guide |
| --- | ---: | ---: | ---: |
| `Classical.choice, Quot.sound, propext` | 3,164 | 228 | 439 |
| `Quot.sound, propext` | 3 | 0 | 0 |
| `none` | 9 | 0 | 0 |
| `propext` | 3 | 0 | 0 |

Lean's ordinary display uses ⋯ for proof arguments in 23 Variance types. None of the 439 selected displays contains this elision. The display options appear at the top of [Audit.lean](../lean/Audit.lean). The types and axiom sets concern the fully elaborated declarations.

## Scope and trust

The trust basis is the pinned Lean kernel, the standard foundations and the imported environment. The project uses the official Mathlib cache for third-party objects. This is a stock build and declaration audit. No separate kernel implementation or formal equivalence to a trace-class development is claimed.

The [scope notes](../CORRESPONDENCE.md#scope-of-interpretation-and-supporting-results) and Appendix D list the external inputs. For the state result these include the finite-mode Weyl and commutant interpretation, the passage from normal local operations to measurements, and the trace-class interpretation of classical registers. Appendix A.1 constructs the necessary densities on the separable support using scalar Radon–Nikodym derivatives and compares binary tests with the trace norm. The separate added-noise argument and Appendices B and C remain paper proofs. The bibliography and the arithmetic programs add no axioms to Lean.

## Manuscript checks

Tectonic 0.17.0+20260731 compiled the 32-page preprint from the two submission sources. The [symbol mapping step](../manuscript/symbols.py) with pypdf 6.10.0 supplied two Unicode maps without changing any drawing streams. All 24 fonts are embedded and mapped. All pages were rendered and visually reviewed. A fresh build from the extracted two-file TeX archive gave identical decoded page streams, 37 bookmarks, 187 internal links and 43 distinct external URLs. All 35 bibliography entries were cited. The log contained no missing characters, overfull boxes or unresolved references. A host Fontconfig message had no effect on the embedded fonts. URL targets were compared with the source. This check does not establish live availability.
