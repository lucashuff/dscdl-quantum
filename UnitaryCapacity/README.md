# Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise

**Preprint · December 14, 2026 · v1.0.1**  
Lucas Huff

For the qubit depolarizing channel with total Pauli error p up to 1/200, the unassisted quantum capacity is exactly 1 − h₂(p) − p log₂ 3 qubits per use, where h₂ denotes binary entropy. The Lean theorem [Depolarizing.capacity_total](lean/UnitaryCapacity/Depolarizing.lean) covers the whole interval. In the same file, `Depolarizing.replacement` gives the result for random replacement probability up to 1/150.

The capacity also equals the maximum coherent information at one use throughout a neighborhood of every finite-dimensional unitary channel.

| Hypothesis | Conclusion |
| --- | --- |
| Input and output of dimension d ≥ 2 and half the diamond distance to a unitary at most 1/(10¹⁰ d¹⁴) | The capacity equals optimized coherent information at one use. The optimal input is unique and faithful. |
| A qubit Pauli channel, each of the three other error probabilities at most 1/600 after choosing a center | The capacity is 1 − H₂(p) in qubits per use. The maximizer is half the identity. |
| A finite product whose factors separately obey either hypothesis | The values add, including on all powers, with a unique maximizing product state. Joint signals and codes are unrestricted. |

Each **fixed positive gap** above the evaluated capacity gives exponential decay of entanglement fidelity. The upper bound covers arbitrary transmission codes and entanglement generation. For bounded local dimensions, the appendix gives explicit finite bounds on both sides of the sum of the single-use values. They hold even for known lists that change with block length. The code may depend on the list. The bounds imply convergence for gaps per site that go to zero more slowly than the inverse square root of the length. Pointwise strict excess alone is insufficient. A noiseless channel can transmit a message of dimension dⁿ + 1 at fidelity (dⁿ/(dⁿ + 1))², which approaches one.

The proof also controls near-optimal input states. For every finite product the total loss of coherent information, in nats, bounds the squared trace norm of the receiver's deviation from its optimum divided by 24,000. This estimate is uniform in the number of factors. On the input side, a parity constraint can keep trace distance at one half while the total loss decreases exponentially.

## Verify the mathematics

Start with stock Lean and Lake 4.35.0, Git and network access for the initial public dependency fetch. Use the included pins. From this directory run

```powershell
Set-Location lean
lake build
lake env lean Audit.lean
```

See the [proof package](lean/README.md) for details. These two commands cover the formal development. The audit prints each public mathematical declaration with its type and transitive axioms. The [type transcript](verification/types.txt), [axiom table](verification/axioms.txt), [declaration index](verification/declarations.tsv) and [import graph](verification/graph.tsv) connect each claim to the sources. A successful compilation alone leaves the interpretation of the definitions and quantifiers to be checked. The [correspondence guide](CORRESPONDENCE.md) explains those choices. The [dependency and replay guide](verification/KERNELS.md) shows how to trace a result through the proofs themselves and repeat the additional checks.

For the closest match to the channel statement, read [the single-channel theorem](lean/UnitaryCapacity/DirectMap.lean), [finite products](lean/UnitaryCapacity/DirectProducts.lean) and [the Pauli result](lean/UnitaryCapacity/DirectPauli.lean). Their conclusions use [a purification of the signal](lean/UnitaryCapacity/PurifiedInfo.lean), [channel products on matrix units](lean/UnitaryCapacity/ParallelMap.lean) and [sequences of unrestricted code maps](lean/UnitaryCapacity/SignalRates.lean). Each is related by proof to the Kraus formalism used in the estimates. [The mixed list result](lean/UnitaryCapacity/Mixed.lean) permits alternating between dimensions and channel classes.

For an independent inspection of every rational matrix, start in [certificate](certificate/README.md). The data and all verifiers run offline with the Python standard library. The optional exploratory scripts in `verification` use NumPy where indicated. Their floating-point outputs are excluded from the proof.

## Read or typeset

The [paper](Exact%20Quantum%20Capacity%20of%20the%20Qubit%20Depolarizing%20Channel%20at%20Low%20Noise.pdf) includes the bibliography. The [TeX source](manuscript/main.tex) uses the included [style file](manuscript/qipreprint.sty). In `manuscript`, run `tectonic main.tex` with a standard TeX bundle. The first build may download TeX packages.

The [vector figure in Appendix H](manuscript/incidence-figure.pdf) is ready for typesetting. To regenerate it, run `python incidence_figure.py` in `manuscript` with Python 3.10 or later and ReportLab 4.4.9. The [independent integer check](verification/incidence.py) tests the intersections, the completion and recovery after one loss.

The distributed PDF includes Unicode mappings for mathematical symbols. To apply the same optional text extraction step, use Python 3.10 or later with pypdf 6.10.0 and run `python symbols.py main.pdf "../Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise.pdf"`. This preserves the page drawing streams. Lean verification is independent of the PDF.

## Integrity and scope

The archive contains `SHA256SUMS` with paths relative to this directory. The archive's own digest is supplied separately. From this directory use `python -I -B verification/review.py` with Python 3.10 or later to check the hashes, names, graph, pins and allowed axiom lists. Optionally pass a saved transcript of your successful audit as the last argument. The script compares every printed type and axiom list, ignoring whitespace in the types. Run it before editing any tracked file. On systems with GNU coreutils the digest check alone is `sha256sum -c SHA256SUMS`.

The private-information results use regularized information expressions. Their interpretation as operational private and complementary capacities in the applications section invokes the standard coding theorems identified there. The three principal results use a direct operational proof. See [Author contributions and AI use](DISCLOSURE.md) and [notices](NOTICE.md) for the scope of this preprint.
