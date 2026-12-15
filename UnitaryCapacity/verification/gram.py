"""Exact Schur complements from the binary law. Python 3.10+.
No matrices from the Lean proof or the Pauli certificate are read.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

z, a, b, d, e = map(F, ("0.59666", "0.13128", "0.13549", "0.261", "0.07599"))
zero, one = F(0), F(1)


def need(test, *details):
    if not test:
        raise ArithmeticError(details)


def local():
    # Recover the full cross moment matrix in character order 1,x,y,xy.
    g = [[zero] * 4 for _ in range(4)]
    for x, y, u, v in product((-1, 1), repeat=4):
        p = ((1+z*x*y)*(1+z*u*v) + a*x*u + b*(x*v+y*u)
             + d*y*v + e*x*y*u*v) / 16
        need(p > 0, x, y, u, v)
        for i, r in enumerate((1, x, y, x*y)):
            for j, t in enumerate((1, u, v, u*v)):
                g[i][j] += r*t*p
    need(g[0][0] == 1)
    # Cross moments preserve the XOR of the two bits at each site.
    for i, j in product(range(4), repeat=2):
        need(g[i][j] == g[j][i])
        if (i ^ j).bit_count() == 1:
            need(g[i][j] == 0)
    return g


def entry(m, row, col):
    """Independent coefficient formula for the retained Gram matrix."""
    i, s = row
    j, t = col
    if i == s and j == t:
        return (z if i else one)*(z if j else one) + (e if i and i == j else zero)
    if (i ^ s) != (j ^ t):
        return zero
    if i and s:
        return a*d-b*b if row == col else zero
    # Singleton coordinates in order (0,k), (k,0).
    f = (m-1)*z*z/(d*(e+(m-1)*z*z))
    return ((a if j else b) if i else (b if j else d)) - f*(b if i else d)*(b if j else d)


def verify(g, m):
    rowsets = [0] + [1 << k for k in range(m)]
    kept = discarded = compared = 0
    for mask in range(1 << m):
        pairs = [(i, i ^ mask) for i in rowsets]
        pairs.sort(key=lambda p: p[1].bit_count() > 1)
        r = sum(s.bit_count() <= 1 for _, s in pairs)
        kept += r
        discarded += len(pairs)-r
        # Direct tensor moment entries. Empty products equal one.
        def chars(i, s):
            return [((i >> k) & 1) + 2*((s >> k) & 1) for k in range(m)]
        basis = [chars(*p) for p in pairs]
        mat = [[prod((g[u][v] for u, v in zip(x, y)), start=one)
                for y in basis] for x in basis]
        raw = mat[0][0]
        # Eliminate higher columns by completing squares in reverse order.
        # Check the reduced entries, then eliminate the retained block too.
        for last in reversed(range(len(pairs))):
            if last+1 == r:
                for i, j in product(range(r), repeat=2):
                    x = entry(m, pairs[i], pairs[j])
                    need(mat[i][j] == x, m, mask, pairs[i], pairs[j], mat[i][j], x)
                    compared += 1
                if mask.bit_count() == 1:
                    need((raw > mat[0][0]) == (m > 1), m, mask)
            pivot = mat[last][last]
            need(pivot > 0, "pivot", m, mask, last)
            for i in range(last):
                c = mat[i][last]/pivot
                for j in range(last):
                    mat[i][j] -= c*mat[last][j]
    n = (m+1)**2
    need(kept == n and kept+discarded == (m+1)*(1 << m))
    # For entries in different blocks the tensor moment is zero and
    # Schur elimination never mixes blocks. Test the formula across them.
    cross = 0
    for i, s, j, t in product(rowsets, repeat=4):
        if i ^ s != j ^ t:
            need(entry(m, (i, s), (j, t)) == 0)
            cross += 1
    need(compared + cross == n*n)
    print("m=%d  kept=%d  discarded=%d  entries=%d  positive-pivots=%d"
          % (m, kept, discarded, n*n, kept+discarded))


if __name__ == "__main__":
    law = local()
    for sites in range(9):
        verify(law, sites)
