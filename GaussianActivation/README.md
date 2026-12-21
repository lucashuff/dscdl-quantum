# Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel

**Preprint · December 16, 2026 · Revised December 21, 2026 · v1.1.0**  
Lucas Huff

[Read the paper](Universal%20Superactivation%20of%20Gaussian%20Channels%20with%20the%20Smith-Smolin-Yard%20Channel.pdf) · [LaTeX source](manuscript/main.tex) · [Theorem correspondence](CORRESPONDENCE.md) · [Verification record](verification/REPORT.md) · [Changes from v1.0.0](CHANGELOG.md)

For every fixed κ > 0, the same two-mode Gaussian PPT helper Hκ works with every finite-mode Gaussian channel N. At each positive mean photon budget per product use, the product has positive unassisted quantum capacity exactly when N fails the PPT test. The same equivalence holds for unassisted private capacity. Both capacities of a Gaussian PPT channel vanish even without an energy bound.

At κ = 1, a π phase shift on the first input identifies the helper with the original Smith–Smolin–Yard channel at unchanged cost. For the phase-insensitive strip τ > 0 and max(τ, 1−τ) ≤ y < 1+τ, **both factors individually have zero quantum and private capacities**. The product has both capacities positive at every positive budget. In general, a partner may already have positive capacity. The theorem then makes no claim about a rate increase.

[Proposition 2.1](CORRESPONDENCE.md#one-way-key-from-a-gaussian-ppt-state) treats a shared finite-mode Gaussian PPT state. Even with arbitrary collective local operations, the one-way distillable key is zero in either direction. In any block with a d-symbol sender key, disagreement ε and secrecy error δ satisfy **1 − ε ≤ 1/d + δ**. The comparison keeps the actual transcript and purifying system. The theorem allows any measurable public transcript and assumes no initial secret resource. It covers unconditional protocols with all messages going in one direction.

## Results in this revision

* **Oscillator formulation.** Appendix A.1 identifies the operational capacities with capacities on trace-class operators. The proof treats arbitrary joint block codes, normal instruments, physical transposition, environmental measurements, the number operator, and the integrated trace distance on public registers.
* **Added noise.** For a fixed non-PPT partner, κ > 0 and a fixed positive semidefinite noise covariance, the conclusion survives a sufficiently small multiple of that covariance on the helper output. The same interval works at every positive budget. Its size may depend on the partner.
* **Gaussian inputs.** Theorem 7 covers every finite product of Gaussian PPT channels and phase-insensitive channels with y ≥ τ ≥ 1. Increasing a Gaussian input covariance in positive semidefinite order cannot increase coherent information. This quantity is nonpositive even for correlated Gaussian inputs across many uses. The additive-noise and amplifier examples answering the QIQCOP Zoo question lie in this range. Pure loss at half transmission lies outside it.
* **Pure loss.** Appendix C gives three certified half-transmission examples and, for 1/2 ≤ κ ≤ 1 and 0 < η ≤ 1/2, the strict quantum rate bound below. The supremum is over positive finite budgets. The proof achieves a rate above the right side at some such budget, which can depend on κ and η.

$$
\sup_{0<E<\infty} Q_E(\mathcal H_\kappa\otimes\mathcal L_\eta) > \frac{\exp(-1-1/\eta-\kappa^2(1-\eta^2)/(2\eta))}{\ln 2}.
$$

## Where to start

1. Read Theorems 1–2 and Corollaries 3–4. Compare the [characteristic model](lean/GaussianActivation/Operational.lean), [fixed-helper theorem](lean/GaussianActivation/AllStrengths.lean) and [Smith–Smolin–Yard specialization](lean/GaussianActivation/SmithSmolinYard.lean) with the [operator capacity](lean/GaussianActivationFull/OperatorCapacity.lean) and [product theorems](lean/GaussianActivationFull/UniversalCapacity.lean).
2. For Proposition 2.1, see the [state proof](lean/GaussianActivation/OneWayKey.lean), [principal types](verification/one-way-types.txt), [normal protocols](CORRESPONDENCE.md#normal-one-way-protocols) and [proof for every purification](lean/GaussianActivationFull/EveryPurification.lean).
3. The [theorem guide](CORRESPONDENCE.md) links statements to source lines. Compare the [selected Lean types](verification/selected-types.txt), [definition excerpts](verification/definitions.txt) and [shorter selection of new types](verification/extension-types.txt). See Appendix D for scope.
4. For the channel applications, see [added noise](CORRESPONDENCE.md#added-noise), the [Gaussian-input obstruction](CORRESPONDENCE.md#gaussian-inputs), its [combination with the Zoo solution](lean/GaussianActivationFull/ZooObstruction.lean), and the [pure-loss examples and rate](CORRESPONDENCE.md#pure-loss).

## Verify the files

Compare the SHA-256 of the received ZIP with its adjacent `.zip.sha256` file before extracting it into a fresh directory. On systems with GNU coreutils use `sha256sum -c GaussianActivation-v1.1.0.zip.sha256` in the directory containing the archive. On Windows use `Get-FileHash -Algorithm SHA256` on the archive. Use the versioned distribution ZIP. A GitHub source snapshot covers the whole repository and has a different digest.

Inside the extracted `GaussianActivation/` directory run `sha256sum -c SHA256SUMS` or the following PowerShell snippet. The [full manifest](SHA256SUMS) covers the accompanying files, including the [source manifest](lean/SHA256SUMS). The same commands in `lean/` check its own source manifest.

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

The cache command targets the 70 named Mathlib modules and their dependencies. The default targets are [GaussianActivation](lean/GaussianActivation.lean) and [GaussianActivationFull](lean/GaussianActivationFull.lean). The latter imports the former through the added modules. All 350 local modules are included as source, including 75 [Variance modules](lean/Variance/) for finite coding. The standalone Lean ZIP contains this same `lean/` tree.

The [audit driver](lean/Audit.lean) imports the full library. It prints the type and transitive axioms for each of the 5,437 declarations in the [index](verification/declarations.tsv). Compare the results in order with the [types](verification/types.txt) and [axiom sets](verification/axioms.tsv). For displays containing ⋯, read the [corresponding source statements](verification/source-statements.txt) alongside the printed types. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the supplementary calculations

From the root of the full distribution use Python 3.9 or newer with its standard library and assertions enabled. The tested interpreter was CPython 3.12.10. Substitute `python3` if necessary.

```text
python -I -B arithmetic/check_identities.py
python -I -B arithmetic/check_half_loss.py
python -I -B arithmetic/canonical_half_loss.py
```

Compare the [arithmetic results](verification/arithmetic.md). The last two calculations use different coordinates, determinants and logarithm bounds. None of these programs is needed to build the proof.

## Rebuild the paper

The [LaTeX source](manuscript/main.tex) contains the bibliography. Keep [qipreprint.sty](manuscript/qipreprint.sty) beside it. In a working copy of `manuscript/`, run `tectonic main.tex`. A first run may download TeX resources.

The distributed PDF includes Unicode mappings for mathematical symbols. For the optional text extraction step, use Python 3.10 or later with pypdf 6.21.4 and run `python symbols.py main.pdf "../Universal Superactivation of Gaussian Channels with the Smith-Smolin-Yard Channel.pdf"`. Page drawing streams are unchanged. PDF metadata can vary between builds.

## Citation and notices

Lucas Huff, *Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel*, preprint, December 16, 2026, revised December 21, 2026, v1.1.0. See also the [original version 1.0.0](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.0.0).

See [Author contributions and AI use](DISCLOSURE.md), [licenses and notices](NOTICE.md), [Lean source notices](lean/NOTICE.md) and [release notes](RELEASE.md).
