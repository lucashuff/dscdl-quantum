# Quantum Pseudo-Telepathy with Bound Entanglement

Two players can win a finite nonlocal game with certainty using a bound entangled state. Every classical strategy loses with positive probability, even with shared randomness.

The strategy uses 964 copies of the two-qutrit Tiles state. The state is unchanged by either partial transpose. With independent uniform questions, the optimal classical loss is exactly 1/N², where N is the number of questions per player. The gap is extremely small. The construction establishes existence and gives a sufficient copy count.

The [paper](paper/Quantum%20Pseudo-Telepathy%20with%20Bound%20Entanglement.pdf) gives the full argument. The [Lean project](lean/) proves the perfect strategy and exact classical optimum. Section 6 explains the operational interpretation of the distillation obstruction. Section 8 gives separate paper proofs for other states. See the [theorem table](reports/CORRESPONDENCE.md), [verification report](reports/VERIFICATION.md) and [Author contributions and AI use](reports/CONTRIBUTIONS.md).

From the root of the extracted package, run the following commands with the pinned toolchain.

~~~sh
cd lean
lake build
lake env lean Audit.lean
~~~
