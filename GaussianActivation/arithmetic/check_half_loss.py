"""Reproduce the half-loss examples. Python 3.9+ standard library only.

All determinant signs are computed in Q(sqrt(5)) or Q(sqrt(2)). Logarithm enclosures
use rational series remainders. The physical identification of the
covariance matrices is a mathematical argument in the paper.
"""
from fractions import Fraction as F
from itertools import permutations
from math import lcm


def determinant_sign(environment, t, parameters):
    # Congruence scales both loss quadratures by 1/sqrt(ell).
    k, ell, side, energy = parameters
    assert ell*ell + side*side == 1 and energy >= 1
    v, w = (ell, -side, 1), (-1, 0, 1)
    if k == F(1, 2):
        rad, s = 5, (F(2, 5) if environment else F(1, 2))
    elif k == 1:
        rad, s = 2, (F(1, 2) if environment else F(1))
    else:
        raise ValueError(k)
    h = k*k
    a, b = (h/(1+h), -k/(1+h)) if environment else (0, k)
    cross = ((a, b, 0), (-b, a, 0), (0, 0, 2 / ell))

    def entry(i, j):
        r, c = i % 3, j % 3
        if i // 3 != j // 3:
            return t * (cross[r][c] if i < 3 else cross[c][r]), 0
        vec = v if i < 3 else w
        h = (1/energy-energy) * vec[r] * vec[c] / (1 + ell)
        if r != c:
            return h, 0
        if r == 2:
            return h + (energy+1) / ell, 0
        return h + energy, s

    rows = [[entry(i, j) for j in range(6)] for i in range(6)]
    scale = lcm(*(z.denominator for row in rows for pair in row for z in pair))
    rows = [[(int(scale*x), int(scale*y)) for x, y in row] for row in rows]
    u = v5 = 0
    for perm in permutations(range(6)):
        inversions = sum(perm[i] > perm[j] for i in range(6) for j in range(i+1, 6))
        x, y = (-1)**inversions, 0
        for i, j in enumerate(perm):
            r, s5 = rows[i][j]
            x, y = x*r + rad*y*s5, x*s5 + y*r
        u += x
        v5 += y
    if u*v5 >= 0:
        return (u+v5 > 0) - (u+v5 < 0)
    return (1 if u > 0 else -1) * (1 if u*u > rad*v5*v5 else -1)


def series(x):
    # log(x) for 1 <= x <= 2
    if not 1 <= x <= 2:
        raise ValueError(x)
    z = (x-1)/(x+1)
    lower = 2*sum(z**j/j for j in range(1, 48, 2))
    return lower, lower + 2*z**49/(49*(1-z*z))


lo2, hi2 = series(F(2))


def logbounds(x):
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    lo, hi = series(x)
    return lo + min(k*lo2, k*hi2), hi + max(k*lo2, k*hi2)


def entropy(t):
    x = (t-1)/2
    if x <= 0:
        raise ValueError(t)
    a, b = logbounds(x+1)
    c, d = logbounds(x)
    return ((x+1)*a-x*d)/hi2, ((x+1)*b-x*c)/lo2


def total(environment, starts, par):
    low = high = F(0)
    last = F(1)
    for i, s in enumerate(starts):
        l, h = F(s, 10**6), F(s+1, 10**6)
        sign = (-1)**i
        if l <= last or (determinant_sign(environment, l, par),
                         determinant_sign(environment, h, par)) != (sign, -sign):
            raise ArithmeticError("Bad or non-disjoint root bracket")
        last = h
        low += entropy(l)[0]
        high += entropy(h)[1]
    return low, high


def check(parameters, receiver, complement, low, high):
    blo, bhi = total(False, receiver, parameters)
    elo, ehi = total(True, complement, parameters)
    if not F(low) < blo-ehi < bhi-elo < F(high):
        raise ArithmeticError("Coherent information bound failed")
    k, ell, _, e = parameters
    print(f"kappa={k}, ell={ell}, photons={e-F(3,2)+1/(2*e)}, {low} < I_c < {high} bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check((F(1, 2), F(3, 5), F(4, 5), F(4)),
          [1291076, 5451219, 9707017], [1079816, 7383293, 9009985],
          "0.05154", "0.05156")
    check((F(1, 2), F(20, 29), F(21, 29), F(8)),
          [1373020, 8539669, 16809506], [1045098, 13408783, 15096738],
          "0.09068", "0.09069")
    check((F(1), F(7, 25), F(24, 25), F(8)),
          [2449455, 2723598, 9270779], [1133309, 7042351, 8720582],
          "0.02231", "0.02233")
