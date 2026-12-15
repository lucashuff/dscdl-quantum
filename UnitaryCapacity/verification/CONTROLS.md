# Numerical checks and a high-noise control

This supplement documents failure tests for the signs, normalization and precision of the comparison. The tests use no code optimization. Every one of them can be removed without changing any formal statement. Run the scripts from the package root using Python 3.10 or later. Only the last two require NumPy.

```text
python -I -B -O verification/incidence.py
python -I -B -O verification/gram.py
python -I -B -O verification/control.py
python -I -B verification/parity.py
python -I -B -O verification/damping.py
python -I -B -O verification/score.py
python -I -B verification/stress.py
python -I -B verification/direct_check.py
```

## The motivating incidence example

The short check in `incidence.py` compares the determinant of each of 84 triples of homogeneous rows with the zero-sum condition on labels. With w a primitive ninth root, the coefficients are reduced in the basis 1, w, …, w⁵ using 1 + w³ + w⁶ = 0. The check reconstructs the four parallel classes, all 36 off-diagonal survivor pairs and nine double occupations. Since all amplitudes are positive, equality of their squared moduli suffices to identify them. After tracing out each side in turn the script checks the constant complement and decoded identity channel on all 25 matrix units. This computation concerns the illustrative example in the motivation, independent of the channel bounds and the formal proof. The paper discusses the overlap with Goel, Theorem 6(i).

## Eliminating high-degree columns

The script `gram.py` starts with the sixteen four-sign masses. It reconstructs the cross moments in the order 1, x, y, xy. Label a row by a bit set A of size at most one and a column by an arbitrary set S. Nonzero local cross moments preserve the parity of each character. In the product this makes the full moment matrix block diagonal according to the symmetric difference of A and S. Within a block, S is determined by A, so each block has just m+1 rows.

For m from zero through eight the script eliminates all coefficients with two or more column bits by exact rational Schur complements. It tests every entry of the remaining matrix against the formula in the manuscript. At m=8, corresponding to a qutrit, this retains 81 coefficients out of 2,304. Across all nine tests the script checks 15,333 entries and 4,097 strictly positive pivots. It also checks that the row-free singleton diagonal decreases strictly under elimination whenever m exceeds one. Discarding the higher columns before elimination would miss this correction. These finite tests use no feature decomposition. The proof for arbitrary m uses the triangular inversion in the manuscript.

## One check on a long block

Use the maximally mixed input on the +1 eigenspace of the tensor power of Z. The input dimension is 2ⁿ. The trace distance to the uniform state is exactly one half. This is a stabilized subspace with a single check. The error-coset calculation below is the one-generator case of the usual stabilizer entropy formula. See Shor and Smolin and DiVincenzo, Shor and Smolin in the manuscript bibliography. It was also a test case in the supplied research material.

Write p for the total isotropic error, a = 1−p and b = p/3. The syndrome is determined by the parity of the number of X and Y errors, with bias β = (1−4b)ⁿ. The receiver is maximally mixed within each parity sector, so its entropy in nats is n log 2 minus

    L = ((1+β) log(1+β) + (1−β) log(1−β))/2.

The complementary matrix in the error basis has an entry between two errors proportional to the expectation of their relative Pauli operator. A tensor Pauli has zero trace unless all of its labels are identities. With the indicated input, the only other operator with nonzero expectation is the full Z check, up to phase. Thus each word e pairs with e′ obtained by adding the check, interchanging I with Z and X with Y in every coordinate. The two-by-two block has diagonal entries q(e), q(e′) and off-diagonal magnitude √(q(e)q(e′)). It is positive with determinant zero and nonzero eigenvalue q(e)+q(e′) when that sum is positive. Its entropy is computed by grouping the two probabilities. Subtracting the grouped entropy from the entropy of the ungrouped error distribution gives

    T = Σ_e q(e) log(1 + q(e′)/q(e)).

Here all probabilities in the control are positive. The sum runs over ordered words, counting each word's own probability once. With i identities, z letters Z and f = n−i−z remaining positions, the paired ratio is (a/b)^(z−i). The probability of these counts is

    binom(n,i) binom(n−i,z) a^i b^z (2b)^f.

The difference between this input's coherent information and n times the hashing expression is **T−L**. This sign can be tested independently by enumerating all words at short lengths.

## A sign change outside the proven range

At p = 47/250 the hashing expression lies strictly between 0.003298 and 0.003299 nats per use. The total gain T−L is negative for length 40 and positive for length 64.

| Block length | Strict lower bound in nats | Strict upper bound in nats |
| --- | ---: | ---: |
| 40 | −1.94 × 10⁻¹² | −1.93 × 10⁻¹² |
| 64 | 2.044 × 10⁻¹⁷ | 2.045 × 10⁻¹⁷ |

`control.py` checks these comparisons with rational endpoints. For each logarithm it first writes the argument as 2ᵏ y with 1 ≤ y ≤ 2. With z = (y−1)/(y+1) the geometric series integrated from 0 to z gives

    log y = 2 Σ_{j=0}^{N−1} z^(2j+1)/(2j+1) + R,
    0 ≤ R ≤ 2 z^(2N+1) (9/8)/(2N+1).

The bound uses 0 ≤ z ≤ 1/3. The same formula at 2 gives the enclosure of log 2. The script rounds each product and division for these powers and summands outwards on the 2⁻²⁷⁰ grid, with N = 96, then sums the intervals with exact rational coefficients respecting the sign. All checks run under optimized Python as well. The reported endpoints concern a specific input compared with hashing, without any inference about the optimized single-use value at p = 47/250. This entire test is outside the Pauli box. Its arithmetic is a separate script check and is not claimed as a Lean theorem.

## A near-tie inside the range

At p = 1/200, the manuscript's parity corollary bounds the total loss by (149/150)^(2n). An independent estimate follows from log(1+x) ≤ √x for x ≥ 0, since the derivative of log(1+y²) is at most one for y ≥ 0. Consequently

    0 ≤ T ≤ Σ_e √(q(e) q(e′)) = (2√(ab)+2b)ⁿ.

Also β²/2 ≤ L ≤ β², by binary Pinsker in nats and log x ≤ x−1. The paired contribution is negligible already at moderate n. The script `parity.py` uses 155-digit decimal arithmetic for diagnostics, compares the count formula with direct enumeration through six qubits and uses these estimates at lengths through 8,192. At length 4,096 the total loss is about 7.97 × 10⁻²⁵ nats despite the fixed trace distance. The difference could disappear if computed by subtracting two machine-precision entropies.

## Nonunital qubit channel at the endpoint

The script `damping.py` works at the half-diamond radius p = 1/(10¹⁰ 2¹⁴) for d = 2. It reuses only the rational logarithm enclosure in `control.py`. For the diagonal signal with excited probability r, write f(r) = h((1−p)r) − h(pr), in nats. The manuscript proves that the optimum occurs in the open interval. Direct differentiation gives

    f′(r) = (1−p) log((1−(1−p)r)/((1−p)r)) − p log((1−pr)/(pr)),
    f″(r) = −(1−2p) / (r (1−(1−p)r) (1−pr)) < 0.

Set a = 1/2 − 7.85577 p and b = 1/2 − 7.85576 p, with the decimals interpreted as rationals. The script encloses the derivatives at a and b and obtains f′(a) > 0 > f′(b). Hence the maximizer r lies strictly between a and b. Concavity gives

    f(a) ≤ f(r) ≤ f(a) + f′(a)(b−a).

Enclosing the difference to f(1/2) in this inequality gives a strict gain between 4.597979 × 10⁻²⁷ and 4.597980 × 10⁻²⁷ nats. This example is inside the closed ball. The exact interval computations are optional diagnostics. The Lean proof of the strict gain in the specified positive interval uses only the analytical stationarity argument.

## Matrix and coding stress tests

`score.py` tests the two-marginal exponential remainder estimate on 400 sampled joint laws and step sizes, covering 26,625 cells. Each law is normalized after scaling every environmental column except the first by a common power of ten, down to 10⁻³⁰⁰⁰⁰⁰. It uses 68 digits of decimal arithmetic, so this is a numerical check. The proof takes limits neither in the smallest positive weight nor in a fixed Kraus rank.

`stress.py` probes rank loss, changes of optimizer, correlated channel inputs, the sign-path quadratic form, the receiver inverse cost and a negative control beyond hashing. The second high-noise control uses five qubits and p = 0.19, where hashing is already negative. It tests a different mechanism from the long parity check above.

`direct_check.py` enumerates finite sign ensembles in small dimensions. The code uses a rectangular polar contraction and checks the coupling, the variance estimate and the resulting fidelity inequality. The independent generation conversion includes unequal signal and message dimensions, a zero-overlap case and cases of equality. The numerical examples use fixed seeds. Floating-point roundoff and the choice of linear algebra library can change digits in the log.
