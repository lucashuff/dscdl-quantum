# From the theorems to the Lean proofs

**Universal Fault-Tolerant Quantum Computation at Optimal Depth**  
Version 1.0.0 · 1 January 2027

Begin with the [headline declarations](Headlines.txt), [integration statements](Bridges.txt) and [verification report](Verification.md). To reproduce the checks, see the [package instructions](lean/README.md). The [full index](lean/Audit-index.tsv) gives exact names and audit lines for the library. The [supplement](lean/BridgeAudit.lean) contains its proofs and checks together.

## The one-machine theorem

Read [`FTQC.Flagship.Unified.installed`](lean/FTQCParallel/Unified.lean#L21) all the way through the quantifiers. One absolute constant precedes the positive logical width \(L\) and space factor \(r\). For each pair a physical width \(N=\Theta(Lr)\), graph, encoding, ports, decoder and online strategy are fixed **before** the depth or logical computation. The same installation works for all finite horizons. The direct lower bounds below quantify independently over competing installations.

Let \(\lambda=1+\lfloor\log_2 L\rfloor\), \(b=\lceil\lambda/r\rceil\), and \(a(C)=4(C+1)^2+5\) for a graph degree bound \(C\). A lower bound involving \(a(C)\) is uniform once that degree bound is fixed. Width counts all available sites. The optimality statement compares width classes up to constants, with worst-case quantum depth. The upper bound includes startup \(C(1+d)b\). For \(d\ge1\), the optimal worst case is \(\Theta(db)\).

| Old label | What survives the formal check | Where to look |
|---|---|---|
| A | Every legal finite adaptive tree. Exact decoded public prefix maps, including their probabilities and arbitrary finite references. A fault at encoded input and at every physical layer with \(pC\le N\). | [`Simulates`](lean/FTQCParallel.lean#L1643), [`optimal_parallel`](lean/FTQCParallel/Private.lean#L301) |
| A.1 | The joint assertion retains a finite record label and final adversary memory. The environment channel may depend on the public prefix. The reset baths are inaccessible. | [`Joint.PrivateAt.all_records`](lean/FTQCParallel/Joint.lean#L589), [unified theorem](lean/FTQCParallel/Unified.lean#L21) |
| B | Testing the first noiseless layer already forces \(1\le t\) and \(L\lambda\le10a(C)Nt\). Matchings suffice. | [`lower_all`](lean/FTQCParallel/Private.lean#L231) |
| C | For each horizon a list forces \(t\ge d\) and \(dL\lambda\le10a(C)Nt\). Even cancelling pairs force accumulated cost online. | [`Paid`](lean/FTQCParallel/Online.lean#L495), [`all_depths` and `identity_pairs`](lean/FTQCParallel/Online.lean#L525), [`worst_depth`](lean/FTQCParallel/Online.lean#L563) |
| D | Among matching words of length \(d\), at most \(\binom{t+d}d2^{a(C)Nt}\) have even one live short execution. Include the logical cuts. | [`Online.rare_short`](lean/FTQCParallel/Online.lean#L710) |
| E | The whole list may select a fresh program. Only its averaged final noiseless channel matters. For \(L\ge32,d\ge1\), \(dL\lambda\le50a(C)Nt\). The exact result has no depth ceiling. | [`Offline.all_depths`](lean/FTQCParallel/Offline.lean#L741), [`Offline.rare_short`](lean/FTQCParallel/Offline.lean#L768) |
| F | For \(L\ge1024\), normalized Choi trace error at most \(1/16\), and \(1\le d\le 2^{\lfloor L/8\rfloor}\), \(dL\lambda\le32768a(C)Nt\). The polynomial range is a specialization. | [`Precision.exponential` and `polynomial`](lean/FTQCParallel/Precision.lean#L886), [`F_close`](lean/FTQCParallel/Outputs/Decoded.lean#L113), [`trace_exponential`](lean/BridgeAudit.lean) |
| F from G | Every fixed \(0\le\epsilon<1\), all sufficiently large widths and every positive depth. Testing just the reversible targets forces \(\min(dL\lfloor\log_2 L\rfloor,L2^L)\le B_\epsilon a(C)Nt\). | [`PermutationCoverage` and `trace_saturation`](lean/BridgeAudit.lean) |

**Why keep both accuracy statements?** The first has explicit hypotheses and constants. The second has a much longer unsaturated range at any fixed error, with an accuracy-dependent width threshold. Both charge the full program depth. For the second, the same lower bound applies to a compiler covering all unitary lists, since the tested subset is included. With \(N=\Theta(Lr)\) and \(1\le r\le\lambda\), the upper and lower orders match through \(d\le2^L/\lfloor\log_2 L\rfloor\) at large \(L\). Beyond this, the second lower bound still applies, with its minimum capped. It gives no universal upper bound at the reversible ceiling. For \(r\gg\log L\), the terminal volume bound alone does not imply \(\Omega(d)\). Online delivery still does.

### Where to check the physical assumptions

- [`Gate.allowed` and `Layer.physical`](lean/FTQCParallel.lean#L1250) fix the finite library and locality. The Clifford+T implementation has physical H, T and CX. The logical row also includes S and CCX. Exactness does not extend to arbitrary real-angle gates. The fixed graph can have long edges.
- [`Fault` and `Layer.actual`](lean/FTQCParallel.lean#L1417) place the fault after resets and gates, before computational reads. The weight bound applies to each Pauli term in every Kraus operator. Memory operators may act on arbitrary finite persistent memory, subject to channel normalization. Supports can differ. [`Program.Noise`](lean/FTQCParallel.lean#L1536) sees the past physical reports and present instruction.
- [`Strategy.step` and `cutAt`](lean/FTQCParallel.lean#L1563) expose the current request to a stateful controller. [`Installation`](lean/FTQCParallel.lean#L1595) fixes the CSS input, ports, work and decoder. Input encoding and terminal mathematical decoding are uncharged. Internal state preparation, gates, reset and recovery consume resources. The classical controller is free and reliable. There is no bound here on classical reaction time.
- [`Online.Exact`](lean/FTQCParallel/Online.lean#L157) tests every noiseless unitary list for the same strategy. [`Precision.Accept` and `Covers`](lean/FTQCParallel/Precision.lean#L107) instead quantify a program inside each terminal request. The tests use a fixed labelled interface. Reassigning the decoder for free per target is outside the comparison.

## What can remain in a single output?

| Claim | Domain and quantifiers | Proof |
|---|---|---|
| Lookup | Arbitrary Boolean tables act by exact XOR on numbered wires with restored borrowed bits. For \(n\ge1024,\ 1\le w\le Bn\), five such bits suffice for optimal worst-case depth \(\Theta_B(w2^n/(n\log n))\) in the finite library. This is a logical circuit construction. | [`lookup` and `singleTarget`](lean/FTQCParallel/Lowering/Lookup.lean#L22), [`numberTable`](lean/FTQCParallel/Lowering/Table.lean#L111), [`optimalFive`](lean/FTQCParallel/Lowering/Optimal.lean#L96) |
| G, covering | For each fixed \(0<\epsilon<1\), all sufficiently large \(L\), all \(d\ge1\). Log covering numbers at trace distance \(\epsilon\), with arbitrary mixed centers, have orders \(K_S=\min(dL\log_2 L,2^L)\) and \(K_R=\min(dL\log_2 L,L2^L)\). | [`saturation_laws`](lean/FTQCParallel/Entropy.lean#L43), [classes](lean/FTQCParallel/Entropy/Classes.lean#L15), [centers](lean/FTQCParallel/Entropy/Distance.lean#L13) |
| G, physical | The same scales bound physical site-time for typical instances of the specified ensembles. For the hard targets, among successful paths at least \((1-\epsilon)/(1+\epsilon)\) of conditional weight exceeds the stated cost threshold. A separate finite-menu record law is included. | [`physical_G`](lean/FTQCParallel/Outputs.lean#L36), [`PhysicalLaw` and `MenuLaw`](lean/FTQCParallel/Outputs/Rates.lean#L40) |
| H | Polynomially many sites, fixed local dimension and arity, arbitrary continuous local choices in finite adaptive plans, fixed source and readout. Even at arbitrarily small positive success, \(g\log_2(2+Lg)=\Omega(K)\). Thus \(g=\Omega(dL)\) over any fixed polynomial depth range. \(g\) is the maximum operation count on a successful positive-weight path. | [`corollaryH`](lean/FTQCParallel/Instruments.lean#L17), [`Guarantee`](lean/FTQCParallel/Instruments/Real.lean#L55), [success convention](lean/FTQCParallel/Instruments/Physical.lean#L33) |

States start at zero and have depth at most **\(d+1\)**. Permutation targets are normalized Choi states of reversible computational-basis permutations of depth at most **\(d\)**. Neither covering theorem identifies the ceiling of all unitaries. Typicality uses the specified finite index distribution. The installation can affect the exceptional set. It cannot affect the choice of distribution. H bounds operation count and supplies no finite-menu tick count by itself.

## What the additional checks do

[`BridgeAudit.lean`](lean/BridgeAudit.lean) uses the library without changing its modules.

1. `decoded_complete` proves that the complete physical instrument followed by the fixed decoder has total Kraus effect equal to the identity. `trace_exponential` discharges the trace-preservation premise of the trace-distance test in F.
2. `same_ensembles` obtains the actual ensembles from H and applies the depth laws to those same witnesses. Different competitors may still have different exceptional sets.
3. `accurate_of_final` identifies the normalized success mixture with the trace-one Choi output, including all hidden alternatives. `cover_member` pads each shorter permutation circuit to exactly \(d\) requests. `trace_saturation` uses a nonexceptional target and the bound on path length to give the terminal lower bound. It does not require a common online compiler.

## Scope of the formalization

Lean checks the finite statements under the hypotheses in the linked declarations. [Appendix B](../pdf/Universal-FTQC.pdf#page=67) identifies the additional arguments in the paper. These include the decreasing-error estimate for rotation words, comparisons across interface models, gate-size accounting and the application of an external single-target decomposition to general reversible permutations.
