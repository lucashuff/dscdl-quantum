# Quantum information preprints

Lucas Huff · Preprints and accompanying Lean proofs

## [Universal Fault-Tolerant Quantum Computation at Optimal Depth](https://github.com/lucashuff/dscdl-quantum/releases/download/UniversalFTQC-v1.0.0/UniversalFTQC-v1.0.0.pdf)

How much quantum depth does fault tolerance cost when each logical layer arrives only after the previous one finishes? On a fixed graph of bounded degree, constant space overhead requires logarithmic depth overhead in the worst case. Logarithmic space overhead brings the depth overhead down to a constant. The construction tolerates coherent adversarial faults of bounded weight at each step. It allows long links and assumes encoded input, a fixed ideal decoder and instantaneous reliable classical control.

Theorems A–C give the optimal online tradeoff. Theorem E and Corollary F★ give lower bounds when only the final channel matters. [Appendix B](https://github.com/lucashuff/dscdl-quantum/releases/download/UniversalFTQC-v1.0.0/UniversalFTQC-v1.0.0.pdf#page=67) describes the formal proofs and the additional arguments in the paper.

[Hexagon 2701.00809v1](https://hexagonmath.org/2701.00809v1) · [Release v1.0.0](https://github.com/lucashuff/dscdl-quantum/releases/tag/UniversalFTQC-v1.0.0) · [Proof package](https://github.com/lucashuff/dscdl-quantum/tree/UniversalFTQC-v1.0.0/UniversalFTQC) · [Theorem guide](https://github.com/lucashuff/dscdl-quantum/blob/UniversalFTQC-v1.0.0/UniversalFTQC/Claims.md) · [Verification](https://github.com/lucashuff/dscdl-quantum/blob/UniversalFTQC-v1.0.0/UniversalFTQC/proof/Verification.md) · [Contributions and AI use](https://github.com/lucashuff/dscdl-quantum/blob/UniversalFTQC-v1.0.0/UniversalFTQC/Universal-FTQC.tex#L2440)

## [Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel](https://github.com/lucashuff/dscdl-quantum/releases/download/GaussianActivation-v1.1.0/GaussianActivation-v1.1.0.pdf)

The Smith–Smolin–Yard channel has zero quantum capacity. Paired with any finite-mode Gaussian channel, it gives positive quantum and private capacities at every positive mean photon budget exactly when the partner fails the positive partial transpose test. Corollary 4 gives two families of partners with zero capacity of their own, answering the [finite-energy superactivation question](https://qiqc-op.com/problem/op_7388956ad5c7eb27/) for additive noise and amplification.

Version 1.1.0 extends the Lean proofs to trace-class oscillator channels and includes the Gaussian-input obstruction, stability under added noise and quantitative pure-loss bounds. The [original v1.0.0 release](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.0.0) remains available.

[Hexagon 2612.05787v1](https://hexagonmath.org/2612.05787v1) · [Release v1.1.0](https://github.com/lucashuff/dscdl-quantum/releases/tag/GaussianActivation-v1.1.0) · [Proof package](https://github.com/lucashuff/dscdl-quantum/tree/GaussianActivation-v1.1.0/GaussianActivation) · [Theorem guide](https://github.com/lucashuff/dscdl-quantum/blob/GaussianActivation-v1.1.0/GaussianActivation/CORRESPONDENCE.md) · [Verification](https://github.com/lucashuff/dscdl-quantum/blob/GaussianActivation-v1.1.0/GaussianActivation/verification/REPORT.md) · [Contributions and AI use](https://github.com/lucashuff/dscdl-quantum/blob/GaussianActivation-v1.1.0/GaussianActivation/DISCLOSURE.md)

## [Quantum Pseudo-Telepathy with Bound Entanglement](https://github.com/lucashuff/dscdl-quantum/releases/download/PPTGame-v1.0.1/PPTGame-v1.0.1.pdf)

Two players each choose a position from a list. They win if the positions differ. In this finite game, every classical strategy risks a collision, even with shared randomness. Players sharing 964 copies of the two-qutrit Tiles state can avoid every collision without communication or filtering.

[Hexagon 2612.02235v1](https://hexagonmath.org/2612.02235v1) · [Release v1.0.1](https://github.com/lucashuff/dscdl-quantum/releases/tag/PPTGame-v1.0.1) · [Proof package](PPTGame/) · [Theorem guide](PPTGame/reports/CORRESPONDENCE.md) · [Verification](PPTGame/reports/VERIFICATION.md) · [Contributions and AI use](PPTGame/reports/CONTRIBUTIONS.md)

## [Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise](https://github.com/lucashuff/dscdl-quantum/releases/download/UnitaryCapacity-v1.0.1/UnitaryCapacity-v1.0.1.pdf)

For total Pauli error probability $0 \le p \le 1/200$, the unassisted quantum capacity is $1-h_2(p)-p\log_2 3$ qubits per channel use, where $h_2$ is the binary entropy.

[Release v1.0.1](https://github.com/lucashuff/dscdl-quantum/releases/tag/UnitaryCapacity-v1.0.1) · [Proof package](UnitaryCapacity/) · [Theorem guide](UnitaryCapacity/CORRESPONDENCE.md) · [Verification](UnitaryCapacity/verification/REPORT.md) · [Contributions and AI use](UnitaryCapacity/DISCLOSURE.md)

## Checking a release

Each release includes the paper, a proof package, its SHA-256 checksum and an OpenTimestamps receipt. Use the ZIP named for the paper and version. GitHub's automatically generated source archives contain a repository snapshot and have different hashes.

The theorem guides identify the mathematical statements checked in Lean. The verification reports cover the builds and axiom audits. For licensing and third-party notices, see [UniversalFTQC](UniversalFTQC/NOTICE.md), [GaussianActivation](GaussianActivation/NOTICE.md), [PPTGame](PPTGame/NOTICE.md) and [UnitaryCapacity](UnitaryCapacity/NOTICE.md).
