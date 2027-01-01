# Universal Fault-Tolerant Quantum Computation at Optimal Depth

**Lucas Huff · 1 January 2027 · Preprint v1.0.0**

[Read the paper](pdf/Universal-FTQC.pdf) · [TeX source](Universal-FTQC.tex) · [Theorems and Lean declarations](Claims.md) · [Verification](proof/Verification.md) · [Citation notes](Citations.md)

How much extra quantum depth does fault tolerance cost when the next logical layer is revealed only as the computation runs? On a fixed bounded-degree graph, constant space overhead costs logarithmic depth overhead in the worst case. With logarithmic space overhead, the depth overhead is constant.

For $L$ logical qubits, physical width $\Theta(Lr)$ and $d$ adaptive Clifford+T layers, the optimal worst-case online quantum depth is

$$
\Theta\!\left(d\left\lceil\frac{1+\lfloor\log_2 L\rfloor}{r}\right\rceil\right).
$$

The construction is exact at every public prefix under coherent adversarial faults of bounded weight per step. The graph may have long links. The model assumes encoded input, a fixed ideal decoder and instantaneous reliable classical control. The bound measures quantum layers and makes no prediction about elapsed hardware time.

## Reading guide

The online depth law is stated on [p. 1](pdf/Universal-FTQC.pdf#page=1). The converse occupies §2 and the construction occupies §§3–14. The exact and approximate terminal results are in §§15–16. The covering bounds, lookup circuit and conditional physical outputs are in §§17–20. [Corollary F★](pdf/Universal-FTQC.pdf#page=64) gives the fixed-error terminal bound through saturation. [Appendix A](pdf/Universal-FTQC.pdf#page=65) states the extra assumptions on delayed control. [Appendix B](pdf/Universal-FTQC.pdf#page=67) describes the Lean proofs, their scope and the contributions to this work.

## Reproduction

Run `pdflatex -no-shell-escape Universal-FTQC.tex` three times. The preprint style, manuscript, tables and bibliography are in the source file. A different TeX installation can change the pagination and PDF metadata.

The [verification report](proof/Verification.md), [proof guide](proof/Guide.md) and [Lean instructions](proof/lean/README.md) describe the clean build of 110 modules and both audits. The three commands from `proof/lean` are

```sh
lake build
lake env lean Audit.lean
lake env lean BridgeAudit.lean
```

The library and supplement have 5,740 audit entries. [Appendix B](pdf/Universal-FTQC.pdf#page=67) explains the scope of the Lean proofs and the author contribution statement. The release uses the same Lean inputs as the recorded stock build and audits. The release tag and the Lake package version (`0.1.0`) serve different purposes.

## Citation and files

Lucas Huff. *Universal Fault-Tolerant Quantum Computation at Optimal Depth*. Preprint, 1 January 2027. Proof package `UniversalFTQC-v1.0.0`.

The [file manifest](SHA256SUMS) covers every other file here. Check the attached release ZIP against its companion SHA-256 file and OpenTimestamps receipt. GitHub generates separate source archives for the entire repository.

[Licenses and notices](NOTICE.md)
