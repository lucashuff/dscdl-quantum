[README.md](https://github.com/user-attachments/files/36358828/README.md)
# Quantum information preprints

Lucas Huff · Preprints and accompanying Lean proofs

## [Quantum Pseudo-Telepathy with Bound Entanglement](https://github.com/lucashuff/dscdl-quantum/releases/download/PPTGame-v1.0.1/PPTGame-v1.0.1.pdf)

Two players each choose a position from a list. They win if the positions differ. In this finite game, every classical strategy risks a collision, even with shared randomness. Players sharing 964 copies of the two-qutrit Tiles state can avoid every collision without communication or filtering.

[Release v1.0.1](https://github.com/lucashuff/dscdl-quantum/releases/tag/PPTGame-v1.0.1) · [Proof package](PPTGame/) · [Theorem guide](PPTGame/reports/CORRESPONDENCE.md) · [Verification](PPTGame/reports/VERIFICATION.md) · [Contributions and AI use](PPTGame/reports/CONTRIBUTIONS.md)

## [Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise](https://github.com/lucashuff/dscdl-quantum/releases/download/UnitaryCapacity-v1.0.1/UnitaryCapacity-v1.0.1.pdf)

For total Pauli error probability $0 \le p \le 1/200$, the unassisted quantum capacity is $1-h_2(p)-p\log_2 3$ qubits per channel use, where $h_2$ is the binary entropy.

[Release v1.0.1](https://github.com/lucashuff/dscdl-quantum/releases/tag/UnitaryCapacity-v1.0.1) · [Proof package](UnitaryCapacity/) · [Theorem guide](UnitaryCapacity/CORRESPONDENCE.md) · [Verification](UnitaryCapacity/verification/REPORT.md) · [Contributions and AI use](UnitaryCapacity/DISCLOSURE.md)

## Checking a release

Each release includes the paper, a proof package, its SHA-256 checksum and an OpenTimestamps receipt. Use the ZIP named for the paper and version. GitHub's automatically generated source archives contain a repository snapshot and have different hashes.

The theorem guides identify the mathematical statements checked in Lean. The verification reports cover the builds and axiom audits. For licensing and third-party notices, see [PPTGame](PPTGame/NOTICE.md) and [UnitaryCapacity](UnitaryCapacity/NOTICE.md).
