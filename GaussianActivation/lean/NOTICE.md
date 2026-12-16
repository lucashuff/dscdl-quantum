# GaussianActivation source notices

Lucas Huff's original Lean code is distributed under the [MIT License](LICENSE-MIT.txt). The separate Apache terms below apply to the adapted module.

The 75 modules in Variance/ are byte-identical to the dependency closure of
Variance.Transmission and Variance.Joint from Lucas Huff's finite-dimensional
operational certificate r3a. The source snapshot Lean-r3a.zip is an internal provenance record. Its SHA-256 is
90cda35b059fc7fe6edafd72c8fe36de80b28c42117490dc03d95fe952e30070.
The imported finite coding proof implements the variance criterion of Dave
Goel. The finite-channel arguments here also adapt parts of the r3a
obstruction and overlap proofs. See the manuscript and theorem map for scope.

GaussianActivation/KernelSpace.lean adapts the formal-sum pre-inner-product
construction of Mathlib.Analysis.InnerProductSpace.Reproducing, by Hampus
Nyberg and Yaël Dillies. Copyright (c) 2026 Hampus Nyberg. The adaptation
uses scalar kernels, finite submatrix tests and a direct point-vector
realization. That file is provided under the [Apache License, Version 2.0](licenses/Apache-2.0.txt).
The upstream notice is retained in the file. No changes to Mathlib itself
are needed. Other dependency sources and tools are obtained separately
under their respective licenses, at the revisions in the Lake manifest and
the Lean toolchain pin. Nothing here supersedes rights under those licenses.
