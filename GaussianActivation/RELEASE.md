# Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel

**Lucas Huff · Preprint and Lean proofs · v1.1.0**

A single two-mode Gaussian PPT helper works for every finite-mode Gaussian partner. For every fixed κ > 0 and every positive mean photon budget, the joint quantum and private capacities are positive exactly when the partner fails the PPT test. At κ = 1 an input phase gives the original Smith–Smolin–Yard channel at the same cost. The conclusion concerns positivity. It gives no general rate improvement for a partner already able to transmit.

**QIQCOP Zoo.** For additive displacement noise with 1 ≤ y < 2 and amplification with 1 < τ ≤ y < 1 + τ, each factor has both capacities zero. Using them together gives both capacities positive at every positive budget. Theorem 7 proves that even correlated Gaussian inputs over any finite number of uses have nonpositive coherent information in these examples.

**Shared states.** A finite-mode Gaussian PPT state has zero one-way distillable secret key in either direction, allowing collective non-Gaussian operations and arbitrary measurable public transcripts. With a d-symbol sender key, disagreement ε and secrecy error δ satisfy 1 − ε ≤ 1/d + δ. The bound includes the actual transcript and any purification. Interactive discussion is outside the statement.

**Additional proofs.** The revision connects the characteristic-function model to trace-class oscillator channels and proves the physical energy and secrecy tests. For a fixed non-PPT partner the joint positivity result persists under sufficiently small added Gaussian noise on the helper. For pure loss there are three strict half-transmission examples and a quantitative rate theorem. For 1/2 ≤ κ ≤ 1 and 0 < η ≤ 1/2 the supremum over positive finite budgets exceeds exp(−1 − 1/η − κ²(1−η²)/(2η)) / ln 2 qubits per product use.

**Lean coverage.** The checked statements include the universal theorem for both capacities, the Zoo examples, and the two directions of Proposition 2.1. The added library proves the oscillator identification, the noise tolerance, Theorem 7 on finite products, all three half-loss intervals and the strict rate bound. The Python calculations are separate cross-checks.

The [paper](Universal%20Superactivation%20of%20Gaussian%20Channels%20with%20the%20Smith-Smolin-Yard%20Channel.pdf), [changes](CHANGELOG.md), [theorem guide](CORRESPONDENCE.md) and [verification report](verification/REPORT.md) give the statements, assumptions and scope. The proof package contains 350 modules and a driver for 5,437 declarations. See the [reproduction instructions](README.md) for the official Mathlib cache and pinned toolchain. From the package root run

~~~sh
cd lean
lake build
lake env lean Audit.lean
~~~

[Author contributions and AI use](DISCLOSURE.md) · [Licenses and notices](NOTICE.md)
