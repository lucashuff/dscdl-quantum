# Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise

**Preprint and Lean proofs · v1.0.1**

For the qubit depolarizing channel, the hashing bound gives the exact unassisted quantum capacity through **1/200 total Pauli error**, equivalent to **1/150 random replacement probability**. For qubit Pauli channels with each nonidentity probability at most 1/600, the capacity is 1 − H₂(p) qubits per use, where p is the vector of the four Pauli probabilities.

In every dimension d ≥ 2, a channel within half-diamond distance 1/(10¹⁰ d¹⁴) of a unitary conjugation has capacity equal to the maximum coherent information at one use. The maximizer is unique, has full rank and can depend on the noise.

The capacities add across finite products of qualifying channels of either kind. At each fixed positive rate gap above the evaluated capacity, entanglement fidelity decays exponentially for unrestricted encoders and decoders. The appendix also gives explicit estimates on both sides of the sum of the local rates for known, varying lists of bounded local dimension.

## Included materials

- [Manuscript](Exact%20Quantum%20Capacity%20of%20the%20Qubit%20Depolarizing%20Channel%20at%20Low%20Noise.pdf) with [complete TeX sources](manuscript/main.tex) and references
- [Pinned Lean project](lean/README.md), with the finite comparison, rational path, single-use evaluation, direct coding and converse proofs
- [Exact matrix data and replay](certificate/README.md), including separate integer checks of every ordered sign pair
- [Theorem correspondence](CORRESPONDENCE.md), [build and axiom report](verification/REPORT.md) and [dependency queries](verification/KERNELS.md)
- [Author contributions and AI use](DISCLOSURE.md), [notices](NOTICE.md) and [file digests](SHA256SUMS)

From the extracted `lean` directory, use the pinned Lean and Lake with Git available. The first build retrieves public dependencies.

```text
lake build
lake env lean Audit.lean
```

Read the printed statements alongside their axioms. The finite path certificate, the conditional criterion at a fixed reference and the operational conclusions are separate results. The verification report explains how they are linked.
