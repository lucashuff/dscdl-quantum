# Exact arithmetic checks

These checks support the manuscript independently of the Lean proof. All three programs were run under CPython 3.12.10 with `-I -B` and assertions enabled. All returned exit code 0. Their source digests are in the [manifest](../SHA256SUMS).

## Channel and comparison identities

[check_identities.py](../arithmetic/check_identities.py) verifies the first-mode phase, the transformed gain and noise blocks of Lim et al., the adjacent shift and the four limiting exponent formulas for the two values of θ used in the proof. It uses exact arithmetic, including finite interpolation grids of the indicated degrees. It also checks the strict margin (11/10)² + (1/10)² < 2(9/10)². The analytic estimates and identification of the optical coordinates are given in the paper.

## Three half-loss calculations

In Appendix C.1, η = 1/2. Each displayed photon value is the total input mean r − 3/2 + 1/(2r) for one product use. The two Python methods enclose the coherent information in bits for the same states.

| κ | ℓ | r | Photons | Strict interval, unit gain | Outward enclosure, canonical |
| --- | --- | --- | --- | --- | --- |
| 1/2 | 3/5 | 4 | 21/8 | (0.05154, 0.05156) | [0.051549572092, 0.051549572093] |
| 1/2 | 20/29 | 8 | 105/16 | (0.09068, 0.09069) | [0.090684808775, 0.090684808776] |
| 1 | 7/25 | 8 | 105/16 | (0.02231, 0.02233) | [0.022322182120, 0.022322182121] |

1. [check_half_loss.py](../arithmetic/check_half_loss.py) evaluates 6 × 6 determinant signs over a quadratic field after pulling the two outputs to unit gain. It brackets each positive root and bounds logarithms by a rational odd-power expansion with a geometric remainder.
2. [canonical_half_loss.py](../arithmetic/canonical_half_loss.py) forms the physical position and momentum output blocks separately, brackets the three positive roots of the 3 × 3 product determinant on each side and refines the brackets by bisection. Outward rational enclosures use integer square roots and 64 square-root reductions for the elementary logarithm inequalities. This implementation does not import the first.

Each method checks the supplied root brackets. Both use three disjoint positive intervals per even sextic. The sign changes account for all three positive roots. The calculated enclosures are nested strictly inside the manuscript intervals. These examples give no optimality claim and no numerical premise for the capacity theorems. The asymptotic lower bound in Appendix C.2 has its own analytic proof.

## Lean checks of the strict intervals

The [reflection factorization](../lean/GaussianActivationFull/ReflectedDeterminant.lean) reduces the unit-gain determinant to two cubics. Rational arithmetic and a sign comparison in a real quadratic field certify the 36 endpoint signs for 18 root brackets. The [interval proof](../lean/GaussianActivationFull/IsolatingIntervals.lean) identifies the spectra using continuity and the number of modes. After scaling by powers of two, the [logarithm estimates](../lean/GaussianActivationFull/LogBounds.lean) use 12 odd terms and a geometric bound on the remainder. The unit-gain Python script uses 24 terms. The [operator results](../lean/GaussianActivationFull/LossExamples.lean) include the cost and the three strict intervals in the table. The narrower enclosures in its last column are separate Python results.

The [rate proof](../lean/GaussianActivationFull/QuantitativeLoss.lean) uses a family of finite parameters, spectral projections and the finite coding theorem. It takes no script output or example value as a hypothesis.
