# Citation notes

**Universal Fault-Tolerant Quantum Computation at Optimal Depth**  
Version 1.0.0 · 1 January 2027

The [bibliography](pdf/Universal-FTQC.pdf#page=68) has 44 entries. The page links come from the citation annotations in the compiled manuscript. The source links agree with the bibliography. The comparative claims concern the indicated statements in the cited revisions.

## Quantitative comparisons

- Gay and Granha Jeronimo obtain a fixed graph and a constant adversarial fraction at near-unit width. The table on [p. 4](pdf/Universal-FTQC.pdf#page=4) compares sufficient resources for a common workload.
- Zhang and Liu's parallel theorem is O.2. Their serial theorem has a different space exponent. The comparison retains the grid and fixed-link assumptions.
- Qian's transcript count already yields the logarithmic penalty at fixed error over a growing range of depths. [Section 2](pdf/Universal-FTQC.pdf#page=4) gives the count with internal stops for exact online execution. [Sections 15–16](pdf/Universal-FTQC.pdf#page=54) and [§20.1](pdf/Universal-FTQC.pdf#page=64) treat exact and approximate terminal channels.
- The identifier for Cao, Yu and Li is a Hexagon identifier. PC-15101 is cited as a submission.

## Citation locations and uses

| No. | Source | Cited on | Relevant point |
|---|---|---|---|
| 1 | [Boykin et al.](https://arxiv.org/abs/quant-ph/9906054) | [2](pdf/Universal-FTQC.pdf#page=2) | Universality of the logical library. Circuit exactness is relative to the specified gates. |
| 2 | [Breuckmann, Golowich and Vazirani](https://arxiv.org/abs/2608.16857v2) | [2](pdf/Universal-FTQC.pdf#page=2), [3](pdf/Universal-FTQC.pdf#page=3) | Theorem 1.1. The qudit and asymptotically almost-linear corruption regime precedes the comparison at constant fraction. |
| 3 | [Gay and Granha Jeronimo](https://arxiv.org/abs/2612.29299v1) | [2](pdf/Universal-FTQC.pdf#page=2), [3](pdf/Universal-FTQC.pdf#page=3), [4](pdf/Universal-FTQC.pdf#page=4), [7](pdf/Universal-FTQC.pdf#page=7), [8](pdf/Universal-FTQC.pdf#page=8), [41](pdf/Universal-FTQC.pdf#page=41) | Theorem 12.1 and the summary after Theorem 1.2. Fixed graph, constant fraction, near-unit width, costs in Toffoli count, separate charges for nonempty reset and measurement stages. Lemma 6.7, Proposition 6.11 and §§14–16 give technical context. |
| 4 | [Gottesman](https://arxiv.org/abs/1310.2984) | [3](pdf/Universal-FTQC.pdf#page=3) | Historical constant-space-overhead theorem under stochastic noise. |
| 5 | [Yamasaki and Koashi](https://arxiv.org/abs/2207.08826) | [3](pdf/Universal-FTQC.pdf#page=3) | Time efficiency at constant space overhead. |
| 6 | [Nguyen and Pattison](https://arxiv.org/abs/2411.03632) | [3](pdf/Universal-FTQC.pdf#page=3) | Logarithmic time overhead in the stochastic line of work. |
| 7 | [Physics Commons submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/7833) | [3](pdf/Universal-FTQC.pdf#page=3) | PC-15101, submission 7833. Cited as a solution submission reporting an upper bound. Its status is identified in the text. |
| 8 | [Zhang and Liu](https://github.com/wildfew/fixed-link-qec/blob/f93441326fdc8a3c88552a15f683de4cac496894/Manuscript.md) | [4](pdf/Universal-FTQC.pdf#page=4) | Pinned Theorems O.1 and O.2 distinguish serial and parallel access. The comparison specializes the fixed-link budget to linearly many links. |
| 9 | [Han and Liu](https://arxiv.org/abs/2609.28461v2) | [4](pdf/Universal-FTQC.pdf#page=4) | Theorem 3.12 and (58). The classical clock, width condition, stochastic noise and input/output conventions matter. |
| 10 | [Cao, Yu and Li](https://hexagonmath.org/pdf/2612.11954v1) | [4](pdf/Universal-FTQC.pdf#page=4) | Hexagon v1, Theorem 4 and the adjoining minimum-capacity calculation on p. 8. Instantaneous feedback, planar geometry and stochastic assumptions. |
| 11 | [Qian](https://github.com/QingyunQian/OpenProblemHunter/blob/b072fc62df9cfe59d83c4a1e984c15ab482ab4be/problems/PC-001737/proof.md) | [4](pdf/Universal-FTQC.pdf#page=4), [56](pdf/Universal-FTQC.pdf#page=56), [58](pdf/Universal-FTQC.pdf#page=58), [63](pdf/Universal-FTQC.pdf#page=63) | PC-1737, pinned Eq. (1), the CZ construction and the transcript argument. The overlap includes growing shallow polynomial depths and free boundary frames. The doubled online lists in §2.2 can all have identity output. |
| 12 | [Choi](https://doi.org/10.1016/0024-3795(75)90075-0) | [4](pdf/Universal-FTQC.pdf#page=4) | Positive-matrix representation of completely positive maps. A rank-one Choi matrix constrains each nonzero branch. |
| 13 | [Calderbank and Shor](https://arxiv.org/abs/quant-ph/9512032) | [7](pdf/Universal-FTQC.pdf#page=7) | CSS code background, paired with Steane. |
| 14 | [Steane](https://arxiv.org/abs/quant-ph/9601029) | [7](pdf/Universal-FTQC.pdf#page=7) | Independent CSS code background. |
| 15 | [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) | [7](pdf/Universal-FTQC.pdf#page=7) | Quantum error-correction criterion. The manuscript tracks changing spaces and reports explicitly. |
| 16 | [Gottesman and Chuang](https://arxiv.org/abs/quant-ph/9908010) | [10](pdf/Universal-FTQC.pdf#page=10) | Teleportation-based gate implementation provides context for the measured trajectory. |
| 17 | [Folkertsma and Speelman](https://arxiv.org/abs/2612.02413v1) | [10](pdf/Universal-FTQC.pdf#page=10) | Comparison with a stronger fanout primitive. The hardware model in the text has bounded degree. |
| 18 | [Beneš](https://doi.org/10.1002/j.1538-7305.1964.tb04103.x) | [11](pdf/Universal-FTQC.pdf#page=11) | Rearrangeable switching networks. The fixed displacements used here require additional structure. |
| 19 | [Rungtanapirom, Stix and Vdovina](https://arxiv.org/abs/1808.03290) | [11](pdf/Universal-FTQC.pdf#page=11) | Arithmetic cubical complexes and products of trees. |
| 20 | [Gay and Granha Jeronimo, code construction](https://arxiv.org/abs/2609.20780v2) | [11](pdf/Universal-FTQC.pdf#page=11), [21](pdf/Universal-FTQC.pdf#page=21), [29](pdf/Universal-FTQC.pdf#page=29) | Theorem 4.12 and the local-to-global analysis for different directional degrees. |
| 21 | [Davidoff, Sarnak and Valette](https://math.bme.hu/~gabor/oktatas/SztoM/DavidoffSarnakValette.pdf) | [11](pdf/Universal-FTQC.pdf#page=11) | Trace and multiplicity methods. Book, London Mathematical Society Student Texts 55. |
| 22 | [Kalachev and Panteleev](https://arxiv.org/abs/2501.01411v2) | [21](pdf/Universal-FTQC.pdf#page=21) | Lemma 10 on product expansion. Cited for the local test comparison. |
| 23 | [Dinur, Lin and Vidick](https://arxiv.org/abs/2402.07476v3) | [29](pdf/Universal-FTQC.pdf#page=29) | Cubical construction and passage from local expansion to cycle and cocycle estimates. |
| 24 | [Li et al.](https://arxiv.org/abs/2612.39619v1) | [49](pdf/Universal-FTQC.pdf#page=49) | Addressable T operations in good quantum LDPC codes. |
| 25 | [Hsin and Zhu](https://arxiv.org/abs/2612.44030v1) | [49](pdf/Universal-FTQC.pdf#page=49) | Addressable transversal diagonal operations. Cited as context for the phase construction. |
| 26 | [Matsumoto and Amano](https://arxiv.org/abs/0806.3834) | [55](pdf/Universal-FTQC.pdf#page=55) | Exact single-qubit normal forms. |
| 27 | [Giles and Selinger](https://arxiv.org/abs/1312.6584) | [55](pdf/Universal-FTQC.pdf#page=55) | Normal forms and parity arguments for single-qubit Clifford+T. |
| 28 | [Li, short proofs](https://arxiv.org/abs/2205.05668) | [55](pdf/Universal-FTQC.pdf#page=55) | Section IV treats discrete universal gates. The manuscript encodes many matchings per round. |
| 29 | [Fuchs and van de Graaf](https://arxiv.org/abs/quant-ph/9712042) | [56](pdf/Universal-FTQC.pdf#page=56) | Fidelity and trace distance in the optional quantitative separation argument. |
| 30 | [Binary Reed–Muller lecture notes](https://szonyitamas.web.elte.hu/rm.pdf) | [58](pdf/Universal-FTQC.pdf#page=58) | Proposition 1.2, p. 1. Context for the elementary two-bit separation proof. |
| 31 | [Yuan, Zi and Zhang](https://arxiv.org/abs/2610.07010) | [59](pdf/Universal-FTQC.pdf#page=59) | Exact synthesis with a different set of local operations. The finite count in G uses the declared logical library. |
| 32 | [Chen et al.](https://arxiv.org/abs/2406.07478) | [60](pdf/Universal-FTQC.pdf#page=60) | Random circuit incompressibility, a different distribution from the constructed family. |
| 33 | [Li, random circuits](https://arxiv.org/abs/2609.17457) | [60](pdf/Universal-FTQC.pdf#page=60) | Context for complexity growth under a random gate process. |
| 34 | [Zhao et al.](https://arxiv.org/abs/2310.19882) | [60](pdf/Universal-FTQC.pdf#page=60) | Proof of Proposition 6 on packing with a gate budget. |
| 35 | [Barenco et al.](https://arxiv.org/abs/quant-ph/9503016) | [61](pdf/Universal-FTQC.pdf#page=61) | Borrowed workspace in reversible implementations of controlled gates. |
| 36 | [Khattar and Gidney](https://arxiv.org/abs/2407.17966) | [61](pdf/Universal-FTQC.pdf#page=61) | Conditionally clean ancillas. Context for reuse of the selected prefix. |
| 37 | [Zakablukov](https://arxiv.org/abs/1504.06876) | [62](pdf/Universal-FTQC.pdf#page=62) | Earlier depth and gate-count results without additional memory. |
| 38 | [Wu and Li](https://arxiv.org/abs/2302.06074) | [62](pdf/Universal-FTQC.pdf#page=62) | Reversible synthesis and resource tradeoffs. |
| 39 | [Nie and Zi](https://arxiv.org/abs/2607.28402) | [62](pdf/Universal-FTQC.pdf#page=62) | Theorem 1, total Boolean oracles. The comparison uses the constant-ancilla specialization of their stated upper bound. It asserts no matching lower bound on their construction. |
| 40 | [Soeken, Abdessaied and Drechsler](https://arxiv.org/abs/1407.5878) | [62](pdf/Universal-FTQC.pdf#page=62), [67](pdf/Universal-FTQC.pdf#page=67) | Corollary 1 supplies the external single-target decomposition for the paper-only consequence. |
| 41 | [Caro and Datta](https://arxiv.org/abs/2002.01490) | [64](pdf/Universal-FTQC.pdf#page=64) | Polynomial sign bounds for circuit families. The proof of H uses an independent moment estimate. |
| 42 | [Suzuki et al.](https://arxiv.org/abs/2305.15475) | [64](pdf/Universal-FTQC.pdf#page=64) | Postselection and complexity in monitored circuits. H counts operations on a successful path. |
| 43 | [de Moura and Ullrich](https://doi.org/10.1007/978-3-030-79876-5_37) | [67](pdf/Universal-FTQC.pdf#page=67) | Lean 4. The version and results of the project audits are recorded separately in the verification report. |
| 44 | [The mathlib Community](https://doi.org/10.1145/3372885.3373824) | [67](pdf/Universal-FTQC.pdf#page=67) | The Lean mathematical library. Appendix B also links to the exact commit in the project manifest. |

## Texts checked at fixed revisions

The text files for Qian and Zhang–Liu matched the archived comparison copies byte for byte. Below are the SHA-256 values of the source files consulted on 1 January 2027 UTC. The manuscripts themselves are available from the links above.

- Qian · b072fc62 · `55d9c1ca157d5346bc0fe138e6f4fdb8a32623f6becf1d78dd158adff91167d6`
- Zhang–Liu · f9344132 · `4b3a6eeab79b3758164f0af9f9e1e8b654ac25969f9da969dd98b1bff5e5f63d`
- Cao–Yu–Li · Hexagon v1 · `8202e8821de93c9d99c1d93a9e172b5058774245a20d8fe81bc5032abeca27ef`
