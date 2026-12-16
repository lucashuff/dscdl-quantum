# Universal Superactivation of Gaussian Channels with the Smith–Smolin–Yard Channel

**Preprint and Lean proofs · v1.0.0**

The original Smith–Smolin–Yard channel has zero quantum and private capacities. Paired with a finite-mode Gaussian channel, it permits both kinds of unassisted communication exactly when the partner fails the PPT test. This holds at every positive mean photon budget. Examples include additive noise and amplification with both individual capacities zero.

The result determines when the joint capacities are positive. It gives no general rate improvement for a partner already able to transmit. For pure loss the paper gives a quantitative lower bound over finite budgets.

The [paper](Universal%20Superactivation%20of%20Gaussian%20Channels%20with%20the%20Smith-Smolin-Yard%20Channel.pdf) also proves that a shared finite-mode Gaussian PPT state has zero one-way distillable secret key in either direction. The Lean proof of Proposition 2.1 covers arbitrary purifications and measurable public transcripts. It gives the finite-block error inequality and both zero rates. Interactive discussion is outside its scope.

Appendix A.1 gives the oscillator interpretation and relates normal one-way operations to the register and trace-distance tests. This interpretation, the sensitivity argument in §9 and Appendices B and C remain paper arguments. The [theorem guide](CORRESPONDENCE.md) and [verification report](verification/REPORT.md) identify the checked statements and their assumptions.

Use the [reproduction instructions](README.md) with the pinned toolchain. From the package root run

~~~sh
cd lean
lake build
lake env lean Audit.lean
~~~

[Author contributions and AI use](DISCLOSURE.md) · [Licenses and notices](NOTICE.md)
