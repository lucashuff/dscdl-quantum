# Exact Pauli certificate

Run from this directory with CPython 3.10 or later. The verifier and mutation tests use only the standard library.

```text
python -B replay.py
python -B -O tests.py
python -I -B -O check_stream.py
python -I -B -O stream_tests.py
python -B replay.py --export replay-output
```

Only the last command writes data. Specify a fresh directory without an existing matrix stream. It exports every accepted matrix, in canonical compact JSON lines with LF endings. Compare its output with the supplied `matrices.jsonl` using SHA-256. No solver, random seed, tolerance or network access is required. Checks use explicit exceptions so the -O flag does not weaken them. The public parameters are fixed in the verifier. The file pauli_path.txt has four rows of 21 integers. The first is the interval's k scaled by 10^6. The remaining 20 fill the orbits after 1 and 8601/20000 and are scaled by 10^8. The manuscript defines the orbit order and the analytic criterion. The terminal rank-one blocks are exact outer products by construction.

Each exported row contains the test name, coordinates, positive multiplier as a decimal integer string, scaled Hermitian matrix, and determinants of the scaled leading principal minors in increasing order. Every matrix entry is a pair of signed integers giving its real and imaginary parts. An index d=0 in the channel or derivative tests denotes the trailing 3 by 3 matrix after checking that row and column zero vanish. Channel coordinates specify the corner mask and block. Node coordinates give the node and block. Derivative coordinates give the interval, endpoint node, and block. Bernstein coordinates give interval, two sign masks, dyadic subdivision word and Bernstein index. The empty word denotes an unsplit interval. A zero or one chooses its left or right half respectively. The final zero matrices have four zero minors and all entries individually checked.

## Independent replay

The original checker uses real 8 by 8 matrices, fraction-free elimination and dyadic de Casteljau subdivision. This replay keeps complex 4 by 4 matrices over Gaussian integers and expands each leading determinant by permutations. It represents the transposed first Pauli by changing the phase of Y, exactly. For each tested leaf it substitutes β=(lo+hi t)/(1+t) into β^6 Θ, multiplies by (1+t)^8 and computes all nine coefficient matrices by integer binomial convolution. Coefficient r is the degree-eight Bernstein control matrix multiplied by binom(8,r), before clearing the positive denominators. The coefficient-stream multiplier includes that binomial factor. The upper endpoint is covered by coefficient 8, including when it vanishes.

There are 64 channel checks, 32 nonterminal node checks, 64 derivative checks and eight explicit rank-one terminal blocks. The 4 × 64 path checks produce 88, 112, 64 and 64 leaves. The 2,952 accepted coefficient matrices comprise 2,896 positive definite matrices and 56 zero upper endpoints. The archived original count 3,160 includes 264 additional successful positive-definiteness tests on parent intervals later split. The replay stream contains only accepted leaves.

The mutation tests also verify each homogeneous polynomial conversion at nine distinct rational points on the original intervals. They exercise five deliberate failures. The tests supplement the exact proof by the polynomial identity. They do not replace it.

### Direct check of the supplied matrix stream

`check_stream.py` reads the parameter file and all 3,112 matrix records. It has no import from the generator. It reconstructs the 160 real tests with rational arithmetic, recovering the physical matrix entries by polarizing each scalar quadratic form. It verifies the leading minors by fraction-free Hermitian elimination with exact complex integer divisions. It verifies every zero endpoint entry by entry. On each prescribed leaf, the checker acts on the computational basis with the Pauli matrices and interpolates the node values at the square of each of nine explicit values of β. This independently computes β⁶Θ. The Bernstein expression built from the recorded coefficients must equal this direct matrix at all nine values. Both expressions have degree at most eight in β. The 94,464 real component comparisons prove polynomial identity by interpolation, with leaf endpoints included. This also checks the phase from the transpose of the first Y. Use a parser with arbitrary precision integers for the stream. The eight terminal node blocks have entries wᵢwⱼ for w = (1, u, u, u). Both readers construct them exactly. Their rank-one identities need no positive leading minors and have no separate rows in the stream.

`stream_tests.py` runs nine additional negative controls in memory. It checks integer types even at the zero endpoint, the scale sign, missing and repeated records, and a doubled positive matrix with correctly rescaled minors. The last change passes the positivity test but fails polynomial identity, which tests the independence of the two checks.

Input SHA-256 is `0524257f7e70561e20f5cfa7e156591882df8c36fc97e8bce666bd07d5a26eed`.

Accepted matrix stream SHA-256 is `e0a7decd2d714151b4069675c40e4b1e5cf38329d2a0776ef8898afc54c2bf8b`.
