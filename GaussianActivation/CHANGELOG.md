# Changes from GaussianActivation v1.0.0

**December 21, 2026 · v1.1.0**

The [original preprint](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.0.0) appeared on December 16, 2026. The revision retains its title, author, statements of the main results and all 225 original Lean modules. The new library adds 124 modules and a root import. The combined declaration index grows from 3,179 to 5,437.

* **Introduction.** Section 1.1 gives an additive-noise example and an amplifier example and points to the scope of the Lean proofs in Appendix D.
* **Appendix A.1 and the corollaries.** Added the oscillator representation, trace-class correspondence, physical operations, transposition, energy test and noise-splitting characterization. The one-way proof now includes normal instruments, all purifications and the integrated trace norm on measurable public registers.
* **Section 9.** Added a path of physical gains at the PPT boundary and a finite readout proof of stability under small added displacement noise for each fixed partner.
* **Appendix B.** Proved the Gaussian-input comparison by a real quadratic estimate and successive rank-one determinant updates. The proof covers singular limits and correlated inputs.
* **Appendix C.** Added exact half-loss certificates for the three tabulated states. The rate proof follows the entropy estimate through spectral truncation, receiver compression and finite-dimensional coding to a strict lower bound in qubits per product use.
* **Reproduction.** Expanded the [theorem guide](CORRESPONDENCE.md), [audit](lean/Audit.lean) and [verification report](verification/REPORT.md). The Lean and Mathlib pins and all three independent Python calculations are unchanged.
