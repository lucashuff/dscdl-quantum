# Verification report

## Findings

The 213 source modules and their aggregate compiled in a clean extraction with stock Lean and Lake 4.35.0. The build completed 3,370 jobs. Both the build and the separate audit exited successfully without warnings. The actual proof inputs are identified by the ordered SHA-256 digest `889d5b6c2195bbe7ab84064cf3301f516f72781938586de7dda10707342b8f7b`. See [the build record](build.txt) for its construction. The proof-only extraction and this package carry the same 215 Lean sources, three configuration files and declaration index. The aggregate is an explicit default Lake target.

The audit checked **2,000 named declarations**. The inventory contains 1,495 theorems, 414 definitions, 42 abbreviations, one structure, its constructor and 47 projections. Compiler-generated auxiliary terms and imported results are traced as dependencies. They are outside the count of public mathematical names. The following are the exact transitive axiom sets from the audit.

| Set | Declarations |
| --- | ---: |
| Empty | 54 |
| `propext` | 82 |
| `propext`, `Quot.sound` | 18 |
| `propext`, `Quot.sound`, `Classical.choice` | 1,846 |

The [exported proof graph](KERNELS.md) reaches all 2,000 names from 144 roots. Across 62,589 declarations, including dependencies, it yields the same axiom set for every audited name. The default Lean kernel checked the exported terms from an empty environment. Nanoda independently accepted the same export with unexpected axioms forbidden. Both checkers accepted an unchanged prefix and failed on a separate copy with a deliberately invalid proof. The [replay record](replay.txt) lists the six complete exported-proof checks and separates the deliberate failures from them. A further stock replay checked all 213 compiled modules and their aggregate against their own imports.

The Lean project proves the main channel and coding results. There is no unproved coding, additivity, optimizer or entropy premise standing in for the conclusions. The hypothesis in the fixed-reference criterion is discharged separately in each application. The proof uses no numerical optimizer, sampled inequality or external certificate oracle.

| Scope | Status on the enclosed source | Main entry points |
| --- | --- | --- |
| A. Binary comparison and operators | Formal proof on any finite sign cube, local and product Gram domination, inverse cost and entropy comparison. The general criterion is an implication with explicit frame, reference and stationarity hypotheses. | `Binary.comparison`, `Packing.transfer`, `Frames.finite_criterion`, `Strip.fixed_null`, `OperatorCriterion.comparison`, `Criterion.product` |
| B. Pauli matrix path | Exact integer proof of positive semidefiniteness on the four closed segments. The Lean proof reduces sign pairs by a proved symmetry. The included direct integer replay covers all pairs. The transition, physical domination and application to codes are separate. | `Exact.sound`, `Pauli.theta_psd`, `Corners.box`, `PauliOperational.witness`, `PauliOperational.exact_capacity` |
| C. Coherent information | Unconditional implications from the channel and distance or probability hypotheses. They hold on all finite powers and for arbitrary states on the joint space. The tensor product of the local maximizing states is the unique joint maximizer. | `Additivity.tensor_powers`, `Additivity.heterogeneous`, `LocalProducts.optimal`, `SingleSite.powers`, `DirectProducts.unitary`, `Mixed.exact_capacity` |
| D. Unassisted communication | Transmission, preparation and decoding are included. Finite-dimensional direct coding and the exponential converse above a fixed gap are proved. No general converse at an unevaluated capacity is required. | `OneShot.selected`, `IID.single_letter`, `Strong.exponential`, `DirectMap.unitary`, `DirectPauli.exact_capacity`, `DiamondResult.unitary`, `PauliOperational.exponential`, `GenerationCapacity.equal`, `Sequences.codes` |

All names in this report are under `UnitaryCapacity`. Use the [correspondence guide](../CORRESPONDENCE.md), [declaration index](declarations.tsv), [printed types](types.txt) and [axiom lists](axioms.txt) to check the statements. For a concrete reading with no channel hypotheses, see `Endpoint.depolarizing`. The standard scalar case has its own statement `Point.unitary`. The additional explicit estimates for known lists with bounded local dimensions use `BoundedMixed.estimates` and `Shrinking.window`.

## What the claims mean

- `Choi.kraus` derives finite Kraus representation for linear maps that preserve positivity on all amplifications and preserve trace. `DiamondResult.unitary` starts with such a map on a finite complex matrix space and a two-sided unitary. Its half distance is defined by the supremum of the amplified trace norm on the trace-norm unit ball, divided by two. The norm test has the equivalent adjoint description proved in `Primal.distance`.
- Rates in Lean are in nats, unless explicitly divided by log 2. `Q₁` is a supremum over positive semidefinite, trace-one matrices. The optimizer proofs include attainment. Undefined logarithms of singular reference densities play no role. The complementary support is reduced for each channel.
- The code fidelity is the overlap with the normalized maximally entangled projector. The encoding and decoding maps are arbitrary trace-preserving completely positive maps. The fixed-length condition `feasible` uses a lower bound on this fidelity. It is equivalent to the Choi formulation by `Primal.feasible_iff`. The predicates for generation and transmission have the same achievable rates, including endpoints. The converse requires a gap in log message dimension at least proportional to the number of uses.
- In the alternate linear-map formulation `ParallelMap.parallel` evaluates independent channels on matrix units. `PurifiedInfo.information` uses the entropy difference for the vectorized square root. `SignalRates.rates` quantifies over a sequence of pairs of CPTP maps. The conclusion of `DirectMap.unitary` contains the whole rate set and the strict comparison on every tensor power. `DirectProducts.unitary` compares to a tensor of local maximizing states, including when the dimensions differ. `DirectPauli.exact_capacity` assumes the displayed action of the Pauli mixture directly.
- The private-information applications are formal results about regularized information expressions. Their identification with operational private and rectangular complement capacities uses the standard external coding theorems cited in the manuscript. The main transmission and generation results use no such identification. The alternative pinching proof, the trace-power variant of the receiver inequality, the geometric illustration, discussion of published work and historical statements are prose. The proof package includes both the measured strip argument and a separate two-strip proof of the operator inequality. The optimizer proof uses a scalar quadratic estimate for stationarity.

## Reading the limits

- At a faithful reference the comparison bounds relative entropy with that reference fixed. Stationarity cancels the linear term. Neither local concavity at an optimizer nor separate estimates for each block length suffice for the product result. The optimizer proof compresses each channel's complementary support separately. It never assumes a common minimal environment or a lower bound on a nonzero complementary eigenvalue across the neighborhood.
- The two distance tests in `FiniteTest.exact_test` and `FiniteTest.sufficient` have different quantifiers. The first retains all complex matrices on the doubled input, and the second uses a normalized Bell test with a smaller threshold. The ball and the Pauli box are sufficient regions. In the isotropic specialization the endpoint is 1/200 total Pauli error or 1/150 probability of replacement.
- The exponential statement first fixes a gap in nats per use, then chooses a positive exponent before quantifying over sufficiently long blocks, message dimensions and codes. For a noiseless channel on d ≥ 2 symbols, `Edge.sharp` and `Edge.excess` give maximum transmission fidelity (dⁿ/(dⁿ + 1))² and generation overlap dⁿ/(dⁿ + 1) at K = dⁿ + 1. Both approach one despite strict excess at every length. The shrinking-gap estimates impose additional conditions.
- `Mixed.exact_capacity` uses Pauli sites centered at the identity. `BoundedMixed.exact_capacity` permits a separate Pauli center at every such site. `BoundedMixed.estimates` bounds finite codes on a nonempty list with an upper bound on local dimensions. The list is known and a code can depend on it. These results say nothing about an arbitrary additional channel.
- `MixedGain.estimates` controls the total receiver deviation. A uniform estimate on the original input of the same form is obstructed by `NearTies.parity_gap`. For the private information conclusions see `PrivateBall.unitary` and the distinctions in the correspondence guide.

## Arithmetic and external computation

The Pauli proof includes the integer data and the reduction to coefficient tests on closed intervals. All positivity decisions used in Lean are proved there. The [matrix data and separate verifiers](../certificate/README.md) account for 328 leaves and 2,952 accepted coefficient matrices, including 56 zero upper endpoints. There are 160 other matrix records. The eight rank-one terminal blocks follow by construction. The [diagnostic controls](CONTROLS.md) are distinct from the proof. In particular the high-noise example compares one input to hashing outside the theorem's range and makes no comparison with the optimized single-use value.

## Reproduction

See [the standalone project](../lean/README.md) for the ordinary reader commands, [build evidence](build.txt) for versions, exact pins, command summaries and target output, [replay instructions](KERNELS.md) and [replay results](replay.txt) for the transitive proof closure. The reader package contains no compiled artifacts. The supplied archive manifest binds the manuscript, data, verification reports and the complete proof input tree.
