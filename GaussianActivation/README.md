# Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel

**Preprint · December 16, 2026 · v1.0.0**  
Lucas Huff

[Read the paper](Universal%20Superactivation%20of%20Gaussian%20Channels%20with%20the%20Smith-Smolin-Yard%20Channel.pdf) · [LaTeX source](manuscript/main.tex) · [Theorem correspondence](CORRESPONDENCE.md) · [Verification record](verification/REPORT.md)

For every fixed κ > 0, the same two-mode Gaussian PPT helper Hκ works with every finite-mode Gaussian channel N. At each positive mean photon budget per product use, the product has positive unassisted quantum capacity exactly when N fails the PPT test. The same equivalence holds for unassisted private capacity. Both capacities of a Gaussian PPT channel vanish even without an energy bound.

At κ = 1, a π phase shift on the first input identifies the helper with the original Smith–Smolin–Yard channel at unchanged cost. For the phase-insensitive strip τ > 0 and max(τ, 1−τ) ≤ y < 1+τ, **both factors individually have zero quantum and private capacities**. The product has both capacities positive at every positive budget. In general, a partner may already have positive capacity. The theorem then makes no claim about a rate increase.

[Proposition 2.1](CORRESPONDENCE.md#one-way-key-from-a-gaussian-ppt-state) treats a shared finite-mode Gaussian PPT state. Even with arbitrary collective local operations, the one-way distillable key is zero in either direction. In any block with a d-symbol sender key, disagreement ε and secrecy error δ satisfy **1 − ε ≤ 1/d + δ**. The comparison keeps the actual transcript and purifying system. The theorem allows any measurable public transcript and assumes no initial secret resource. It covers unconditional protocols with all messages going in one direction.

## Where to start

1. Read Theorems 1–2 and Corollaries 3–4. For the exact operational model, read Appendix A.1 with [Operational.lean](lean/GaussianActivation/Operational.lean). The [main proof](lean/GaussianActivation/AllStrengths.lean) and [SSY specialization](lean/GaussianActivation/SmithSmolinYard.lean) use the `GaussianActivation.Boson` capacities.
2. Inspect the [selected Lean types](verification/selected-types.txt) beside the [correspondence table](CORRESPONDENCE.md). It distinguishes the finite coding argument from the full block-code statements, and the same-budget phase identity from general symplectic changes.
3. For the state proposition see [OneWayKey.lean](lean/GaussianActivation/OneWayKey.lean), the [principal checked types](verification/one-way-types.txt) and the [one-way proof guide](CORRESPONDENCE.md#one-way-key-from-a-gaussian-ppt-state). The Lean proof constructs the extension and the simulator for an arbitrary purification. Its bound holds for all positive linear register expectations with the specified marginal. Appendix A.1 gives the physical interpretation, the reduction of normal one-way protocols to this model and the identification of variational distance with half the integrated trace norm.
4. See Appendix D for scope. The formal model uses regular matrix-valued Weyl characteristics. Its identification with oscillator operations and the covariance characterization of entanglement breaking use standard external results detailed in the paper. The Gaussian-input obstruction in Appendix B and the quantitative bounds in Appendix C are paper proofs. The exact arithmetic checks are independent of Lean.

## Verify the files

Compare the SHA-256 of the received ZIP with its adjacent `.zip.sha256` file before extracting it into a fresh directory. On systems with GNU coreutils use `sha256sum -c GaussianActivation-v1.0.0.zip.sha256` in the directory containing the archive. On Windows use `Get-FileHash -Algorithm SHA256` on the archive. Use the versioned ZIP listed as a release asset. A GitHub source snapshot covers the whole repository and has a different digest.

In the extracted directory run `sha256sum -c SHA256SUMS` or the following PowerShell snippet. The [full manifest](SHA256SUMS) covers the accompanying files, including the [source manifest](lean/SHA256SUMS). The same commands in `lean/` check its own source manifest.

```powershell
Get-Content -LiteralPath ./SHA256SUMS | ForEach-Object {
    $expected, $file = $_ -split '  ', 2
    $actual = (Get-FileHash -LiteralPath $file -Algorithm SHA256 -ErrorAction Stop).Hash
    if ($actual -ne $expected) { throw "SHA-256 mismatch for $file" }
}
```

## Rebuild the proof

Use a short extraction path on Windows. Install stock Lean **4.35.0** with its bundled Lake and Git. The [toolchain](lean/lean-toolchain), [Lake configuration](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) pin the environment. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The first run needs access to the published Git dependencies and the official Mathlib cache if they are unavailable locally. Keep the resulting dependency checkouts at the recorded revisions.

Run in **`lean/`** with both `lean` and `lake` from the pinned toolchain available on PATH. The standard commands are

```text
lake build
lake env lean Audit.lean
```

To reproduce the single-threaded build efficiently, obtain cached third-party objects first. Use one of the following command sequences from that same directory. Check each exit code before continuing.

**PowerShell**

```powershell
$env:LEAN_NUM_THREADS = '1'
$modules = Get-Content -LiteralPath ./mathlib-imports.txt
lake exe cache get @modules
lake build
lake env lean Audit.lean
```

**POSIX shell**

```sh
export LEAN_NUM_THREADS=1
lake exe cache get $(cat mathlib-imports.txt)
lake build
lake env lean Audit.lean
```

The cache command targets exactly the listed Mathlib modules and their dependencies. The 225 local modules, including the 75 finite coding dependency modules under [Variance](lean/Variance/), are supplied as source. The [root import](lean/GaussianActivation.lean) is the default build target. The [audit](lean/Audit.lean) prints the checked type and transitive axioms for each of the 3,179 declarations in the [index](verification/declarations.tsv). Compare the result with [types](verification/types.txt) and [axioms](verification/axioms.tsv). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the supplementary calculations

From the root of the full distribution use Python 3.9 or newer with its standard library and assertions enabled. The tested interpreter was CPython 3.12.10. Substitute `python3` if necessary.

```text
python -I -B arithmetic/check_identities.py
python -I -B arithmetic/check_half_loss.py
python -I -B arithmetic/canonical_half_loss.py
```

Compare the [arithmetic results](verification/arithmetic.md). The two last calculations use different coordinates, determinants and logarithm bounds. None of these programs is needed to build the proof.

## Rebuild the paper

The [LaTeX source](manuscript/main.tex) contains the bibliography. Keep [qipreprint.sty](manuscript/qipreprint.sty) beside it. In a working copy of `manuscript/`, run `tectonic main.tex`. A first run may download TeX resources.

The distributed PDF includes Unicode mappings for mathematical symbols. For the optional text extraction step, use Python 3.10 or later with pypdf 6.10.0 and run `python symbols.py main.pdf "../Universal Superactivation of Gaussian Channels with the Smith-Smolin-Yard Channel.pdf"`. Page drawing streams are unchanged. PDF metadata can vary between builds.

## Citation and notices

Lucas Huff, *Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel*, preprint, December 16, 2026, [version 1.0.0](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.0.0).

See [Author contributions and AI use](DISCLOSURE.md), [licenses and notices](NOTICE.md), [Lean source notices](lean/NOTICE.md) and [release notes](RELEASE.md).
