# Theorem correspondence

**Universal Fault-Tolerant Quantum Computation at Optimal Depth**  
Version 1.0.0 · 1 January 2027

[Manuscript](pdf/Universal-FTQC.pdf) · [Source](Universal-FTQC.tex) · [Citations](Citations.md) · [Verification report](proof/Verification.md) · [Proof guide](proof/Guide.md)

At physical width Θ(Lr) the worst-case online depth is Θ(d b). The construction fixes one processor for each pair L, r. The lower bounds quantify separately over processors satisfying the indicated hypotheses. The [physical model](pdf/Universal-FTQC.pdf#page=2) allows long links, encoded input, a fixed decoder and instantaneous reliable classical control.

With binary logarithms use λ = 1 + ⌊log L⌋, b = ⌈λ/r⌉ and a(C) = 4(C+1)² + 5. Put K_S = min(dL log L, 2^L) and K_R = min(dL log L, L2^L). Fixed-error terminal simulation, physical path weight and the continuous-instrument bound all allow zero error. The two-sided covering law assumes strictly positive error.

## Five contributions to the formal proof

| Project | Formal content |
|---|---|
| 1 · Flagship | Same processor for the online and terminal upper bounds. The exact converses use their own hypotheses. |
| 2 · Lookup | Elementary implementation of an XOR table on numbered wires, including restoration and matching depth. |
| 3 · Outputs | Normalization, Choi comparison, finite records and successful weight on long paths. |
| 4 · Entropy | The layer count, hard logical families, mixed centers and both saturation laws. |
| 5 · Paths | Continuous instruments, positive-weight success and the bound on operations along a path. |

The [integration proofs](proof/lean/BridgeAudit.lean) supply the trace-distance version of F, fix common witnesses for G and H, and prove F★. The last step uses a complete physical program with every branch accepted. The same distribution may have different exceptional sets for different competitors.

## Statement and proof locations

| Result | Hypotheses and conclusion | Proof | Declarations |
|---|---|---|---|
| **A** [§1.1, p. 2](pdf/Universal-FTQC.pdf#page=2) | One installation per pair L, r before the program or horizon. N between Lr/C and CLr. For every legal adaptive tree the depth is at most C(1+d)b. Initial and per-layer faults satisfy pC ≤ N. Exact public prefix maps with finite references. | §§3–14 | [`FTQC.Flagship.Unified.installed`](proof/lean/FTQCParallel/Unified.lean#L21) · [`FTQC.Flagship.optimal_parallel`](proof/lean/FTQCParallel/Private.lean#L301) |
| **A.1** [§1.1, p. 3](pdf/Universal-FTQC.pdf#page=3) | Each prefix admits a trace-preserving channel on memory and a finite label of the physical history, factored from the ideal logical map. Reset baths stay inaccessible. | §14 | [`FTQC.Joint.PrivateAt.all_records`](proof/lean/FTQCParallel/Joint.lean#L589) |
| **B** [§2.1, p. 4](pdf/Universal-FTQC.pdf#page=4) | At the first noiseless request, D ≥ 1 and Lλ ≤ 10a(C)ND. Hardware and interface fixed. | §2.1 | [`FTQC.Flagship.Converse.lower_all`](proof/lean/FTQCParallel/Private.lean#L231) |
| **C** [§2.2, p. 5](pdf/Universal-FTQC.pdf#page=5) | For each d, a live path of length t ≥ d has dLλ ≤ 10a(C)Nt. Among 2d requests in identical pairs, d requests can be charged on one path. | §2.2 | [`FTQC.Flagship.Converse.Online.all_depths`](proof/lean/FTQCParallel/Online.lean#L525) · [`FTQC.Flagship.Converse.Online.identity_pairs`](proof/lean/FTQCParallel/Online.lean#L540) · [`FTQC.Flagship.Converse.Online.optimal_online`](proof/lean/FTQCParallel/Online.lean#L571) |
| **D** [§2.3, p. 6](pdf/Universal-FTQC.pdf#page=6) | At most binomial(t+d,d) · 2^(a(C)Nt) words have any live path of length at most t. The internal stops are counted. | §2.3 | [`FTQC.Flagship.Converse.Online.rare_short`](proof/lean/FTQCParallel/Online.lean#L710) |
| **E** [§15, p. 54](pdf/Universal-FTQC.pdf#page=54) | A fresh program per target, fixed endpoints, averaged exact final channel. For L ≥ 32 and d ≥ 1, dLλ ≤ 50a(C)Nt. No upper limit on d. | §15 | [`FTQC.Flagship.Converse.Offline.all_depths`](proof/lean/FTQCParallel/Offline.lean#L741) · [`FTQC.Flagship.Converse.Offline.rare_short`](proof/lean/FTQCParallel/Offline.lean#L768) |
| **F** [§16, p. 56](pdf/Universal-FTQC.pdf#page=56) | Trace error ≤ 1/16 on normalized Choi states, L ≥ 1024, 1 ≤ d ≤ 2^⌊L/8⌋. Then dLλ ≤ 32768a(C)Nt. Complete decoding discharges the trace premise. | §16 | [`FTQC.Flagship.Converse.Precision.exponential`](proof/lean/FTQCParallel/Precision.lean#L886) · [`FTQC.Flagship.Converse.Precision.polynomial`](proof/lean/FTQCParallel/Precision.lean#L915) · [`FTQC.Outputs.F_close`](proof/lean/FTQCParallel/Outputs/Decoded.lean#L113) · [`FTQC.Monograph.decoded_complete`](proof/lean/BridgeAudit.lean#L44) · [`FTQC.Monograph.trace_exponential`](proof/lean/BridgeAudit.lean#L61) |
| **G, covering** [§17, p. 58](pdf/Universal-FTQC.pdf#page=58) | Mixed centers, fixed 0 < ε < 1. For large L uniformly in d ≥ 1, the log covering numbers have orders K_S for zero-input states of depth ≤ d+1 and K_R for permutation Choi outputs of depth ≤ d. | §§17–19 | [`FTQCParallel.Entropy.saturation_laws`](proof/lean/FTQCParallel/Entropy.lean#L43) · [`FTQCParallel.Entropy.States`](proof/lean/FTQCParallel/Entropy/Classes.lean#L15) · [`FTQCParallel.Entropy.Permutations`](proof/lean/FTQCParallel/Entropy/Classes.lean#L19) |
| **Lookup** [§18, p. 61](pdf/Universal-FTQC.pdf#page=61) | Arbitrary n-to-w bit XOR with five restored borrowed bits. Depth ≤ 2^26 w 2^n/(n⌊log n⌋) for n ≥ 1024 and w ≥ 1. Worst-case order matches for w = O(n) in the finite logical library. | §18 | [`FTQC.Lowering.lookup`](proof/lean/FTQCParallel/Lowering/Lookup.lean#L22) · [`FTQC.Lowering.numberTable`](proof/lean/FTQCParallel/Lowering/Table.lean#L111) · [`FTQC.Lowering.optimalFive`](proof/lean/FTQCParallel/Lowering/Optimal.lean#L96) |
| **G, physical** [§20, p. 63](pdf/Universal-FTQC.pdf#page=63) | Fixed finite local menu. Outside a fraction 2^−Ω(K), conditional weight ≥ (1−ε)/(1+ε) on paths with Nt > cK for every accurate positive-success program. Here K is the relevant scale. | §20 | [`FTQC.Outputs.physical_G`](proof/lean/FTQCParallel/Outputs.lean#L36) · [`FTQC.Outputs.PhysicalLaw`](proof/lean/FTQCParallel/Outputs/Rates.lean#L40) · [`FTQC.Outputs.MenuLaw`](proof/lean/FTQCParallel/Outputs/Rates.lean#L52) |
| **F★** [§20.1, p. 64](pdf/Universal-FTQC.pdf#page=64) | Fixed 0 ≤ ε < 1 and all sufficiently large L. For every d ≥ 1, coverage of basis permutations implies min(dL⌊log L⌋, L2^L) ≤ Bε a(C)Nt. The lower bound still applies to a compiler for every unitary list. | §20.1 | [`FTQC.Monograph.PermutationCoverage`](proof/lean/BridgeAudit.lean#L160) · [`FTQC.Monograph.accurate_of_final`](proof/lean/BridgeAudit.lean#L134) · [`FTQC.Monograph.cover_member`](proof/lean/BridgeAudit.lean#L166) · [`FTQC.Monograph.depth_of_share`](proof/lean/BridgeAudit.lean#L189) · [`FTQC.Monograph.trace_saturation`](proof/lean/BridgeAudit.lean#L202) |
| **H** [§20.2, p. 64](pdf/Universal-FTQC.pdf#page=64) | Continuous local instruments on polynomially many sites. For the same target distributions, g log(2+Lg) = Ω(K), where g is the largest operation count on a successful positive-weight path. At polynomial d this yields g = Ω(dL). | §20.2 | [`FTQC.Instruments.corollaryH`](proof/lean/FTQCParallel/Instruments.lean#L17) · [`FTQC.Instruments.Guarantee`](proof/lean/FTQCParallel/Instruments/Real.lean#L55) · [`FTQC.Monograph.same_ensembles`](proof/lean/BridgeAudit.lean#L94) |

## Physical construction

[Installation.Simulates](proof/lean/FTQCParallel.lean#L1643) specifies the fault slots and the quantifiers over public histories and finite references.

| Construction | Declaration |
|---|---|
| [§10.1, p. 38](pdf/Universal-FTQC.pdf#page=38) · Preparation of a linear image | [`FTQC.Physical.Bay.service`](proof/lean/FTQCParallel/Service.lean#L424) |
| [§10.2, p. 40](pdf/Universal-FTQC.pdf#page=40) · The joint register | [`FTQC.Physical.WordBlock.joint`](proof/lean/FTQCParallel/Registers.lean#L273) |
| [§10.3, p. 40](pdf/Universal-FTQC.pdf#page=40) · Widths of the scalar registers | [`FTQC.Walking.Setting.Catalogue.eight`](proof/lean/FTQCParallel/Profiles.lean#L732) |
| [§10.4, p. 41](pdf/Universal-FTQC.pdf#page=41) · Trilinear forms on the physical words | [`FTQC.Walking.Setting.Assembly.erase`](proof/lean/FTQCParallel/Interactions.lean#L937) |
| [§10.5, p. 42](pdf/Universal-FTQC.pdf#page=42) · A bounded-degree graph for the signs | [`FTQC.Walking.Setting.Assembly.circuit`](proof/lean/FTQCParallel/Tables.lean#L500) |
| [§11.1, p. 43](pdf/Universal-FTQC.pdf#page=43) · Coherent feedback | [`FTQC.Physical.Ports.feedback`](proof/lean/FTQCParallel/Feedback.lean#L126) |
| [§11.2, p. 44](pdf/Universal-FTQC.pdf#page=44) · Product evaluation with noisy readout | [`FTQC.Walking.Setting.Assembly.keepProduct`](proof/lean/FTQCParallel/Survivor.lean#L691) |
| [§11.3, p. 45](pdf/Universal-FTQC.pdf#page=45) · Erasure of the product register | [`FTQC.Walking.Setting.Assembly.triple`](proof/lean/FTQCParallel/Cubic.lean#L312) |
| [§11.4, p. 45](pdf/Universal-FTQC.pdf#page=45) · Binary data and the carrier on a common fibre | [`FTQC.Walking.Setting.installedRegisters`](proof/lean/FTQCParallel/Cubic.lean#L1095) |
| [§11.5, p. 46](pdf/Universal-FTQC.pdf#page=46) · Displacement and controlled addition | [`FTQC.Physical.Bay.translatedSums`](proof/lean/FTQCParallel/Displacement.lean#L472) |
| [§12.1, p. 46](pdf/Universal-FTQC.pdf#page=46) · The enlarged fibre | [`FTQC.Flagship.Room.rectangle`](proof/lean/FTQCParallel/FibreRoom.lean#L182) |
| [§12.2, p. 47](pdf/Universal-FTQC.pdf#page=47) · Placement on numbered qubits | [`FTQC.Physical.Operations.plant`](proof/lean/FTQCParallel/Mounting.lean#L908) |
| [§12.3, p. 48](pdf/Universal-FTQC.pdf#page=48) · Uniform choice of constants | [`FTQC.Walking.Setting.supported`](proof/lean/FTQCParallel/Mounting.lean#L1125) |
| [§13.1, p. 48](pdf/Universal-FTQC.pdf#page=48) · Coherent alternatives | [`FTQC.Physical.Phase.supply`](proof/lean/FTQCParallel/Unresolved.lean#L571) |
| [§13.2, p. 49](pdf/Universal-FTQC.pdf#page=49) · Phase comparisons | [`FTQC.Physical.Phase.complete`](proof/lean/FTQCParallel/Controls.lean#L338) |
| [§13.3, p. 50](pdf/Universal-FTQC.pdf#page=50) · Perturbations of the raw measurement | [`FTQC.Physical.Pump.supply`](proof/lean/FTQCParallel/Controls.lean#L776) |
| [§13.4, p. 50](pdf/Universal-FTQC.pdf#page=50) · Realization on the carrier | [`FTQC.Walking.Setting.raw`](proof/lean/FTQCParallel/Intake.lean#L273) |
| [§14.1, p. 51](pdf/Universal-FTQC.pdf#page=51) · The joint channel | [`FTQC.Joint.PrivateAt.all_records`](proof/lean/FTQCParallel/Joint.lean#L589) |
| [§14.2, p. 52](pdf/Universal-FTQC.pdf#page=52) · Reset of one register of a pair | [`FTQC.Physical.Bay.private_reset`](proof/lean/FTQCParallel/Bath.lean#L257) |
| [§14.3, p. 53](pdf/Universal-FTQC.pdf#page=53) · Proof of Theorems A and A.1 | [`FTQC.Walking.Setting.private_optimal`](proof/lean/FTQCParallel/Private.lean#L146) |

## Arguments in the manuscript

- The adaptive parity example and the tail estimates deduced from the counts in D and E are consequences proved in the text.
- The four-wire example and decreasing-error bound in §15.1 are separate from the exact result E. The comparison with broader interfaces in §16 allows a different cost model.
- The lookup gate count and the application of a single-target decomposition to arbitrary permutations in §18 are additional deductions. The proof of G uses XOR updates.
- [Appendix A](pdf/Universal-FTQC.pdf#page=65) assumes separate controller bounds. The depth in A is quantum depth with immediate feedback.
- [Appendix B](pdf/Universal-FTQC.pdf#page=67) specifies the scope of the formal proofs. The literature comparisons are based on the [cited texts](Citations.md).

## Verification

The [build instructions](proof/lean/README.md) and [verification report](proof/Verification.md) specify the environment and commands. The [audit index](proof/lean/Audit-index.tsv) covers the library. The [supplementary file](proof/lean/BridgeAudit.lean) gives the integration proofs.
