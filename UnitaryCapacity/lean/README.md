# UnitaryCapacity

This is an independent Lean project. Work from the directory containing this README, `lean-toolchain`, `lakefile.toml` and `Audit.lean`.

Use stock Lean and Lake from `leanprover/lean4:v4.35.0`. Git is needed to fetch dependencies. With elan on PATH the toolchain file selects the pinned version. A first build without installed dependencies uses the network for the public dependency revisions and may require substantial disk space. The pinned mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the supplied manifest. Do not update the pins during verification.

```powershell
lake build
lake env lean Audit.lean
```

The default `UnitaryCapacity` library target includes all source modules and a root module importing them explicitly. A particular module can be requested as, for example, `lake build UnitaryCapacity.Binary` or `lake build UnitaryCapacity.Pauli`. The first build of the four Bernstein interval modules takes longer than the scalar lemmas. They use kernel reduction over integers. Normal verification does not run Python, a numerical solver, a preprocessor or a custom extension.

`Audit.lean` uses `#check` and `#print axioms`. Inspect the actual printed types and axiom lists, in addition to checking the process exit code. The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. An empty axiom list also passes. Reject any placeholder, new axiom, missing target, or unexpected diagnostic. The inventory in `../verification/declarations.tsv` lists file, source line, declaration kind and qualified name. The scope of the claimed results is recorded in the verification report.

## Conventions

All matrices in the channel statements are finite and complex. A Kraus family is accompanied by a separate trace-preservation equation. The signal hypotheses are matrix positive semidefiniteness and trace one. Product matrix indices are dependent functions assigning a local index at each site. Channel entropy uses the real continuous functional calculus on the finite spectrum, with logarithms in nats. In relative entropy applications the second state is positive definite on the indicated support. No totalized logarithm value at zero for the second argument is used as an infinite relative entropy.

`FiniteTest.exact_test` reduces the half-diamond test to all complex matrices on a signal and an equal-size reference. `FiniteTest.sufficient` gives an alternative test with a single normalized Bell input, at the correspondingly smaller trace-distance threshold. It takes positivity of the unnormalized Choi matrix and the trace-preservation equation as its channel assumptions.

In the certificate, the Pauli masks encode negative signs in order X, Y, Z. The integer node denominator is 10^10, the endpoint denominator 4000 and the bias denominator 10^6. The positivity decision is sound for complex Hermitian matrices, including zero pivots with zero row and column. See the manuscript certificate appendix for all normalizations and the sign reduction.

## Starting points

The ordinary `lake build` above compiles all of these modules. To ask for one target at a time, the corresponding commands are

```text
lake build UnitaryCapacity.Binary
lake build UnitaryCapacity.OperatorCriterion
lake build UnitaryCapacity.Pauli
lake build UnitaryCapacity.Additivity
lake build UnitaryCapacity.DirectMap
lake build UnitaryCapacity.DirectProducts
lake build UnitaryCapacity.DirectPauli
lake build UnitaryCapacity.Mixed
```

Individual targets help isolate the proof dependencies. Run the full build before the full audit. A member of `SignalRates.rates` is a rate attained in the limit by a sequence of codes. The decoder and encoder in that definition range over all complex linear maps meeting the displayed Choi and trace equations. The receiver and purifying register in `PurifiedInfo.information` refer to a single input state. This separation of definitions lets readers check where each inequality between an operational quantity and a single-use entropy expression enters.

## Optional data comparison

From the parent directory run the following with Python 3.10 or newer.

```powershell
python -I -B verification/check_table.py
python -I -B verification/check_lean_data.py
```

These two scripts compare manuscript and Lean literals to the independently parsed rational data. They are not inputs to the proof checker. See `../certificate/README.md` for the exhaustive second computation.
