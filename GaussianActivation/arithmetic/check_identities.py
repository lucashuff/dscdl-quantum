"""Exact algebra for the channel identification and the finite-level proof.

Python 3.9+ standard library. These tests cover displayed algebraic identities.
The analytic estimates, operator interpretation and coding argument are in
the manuscript. Run without -O.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


# Interleaved position and momentum coordinates. The first input phase
# reverses both quadratures of mode 1. Its noise contribution is zero.
for q, p, u, v in product((0, 1), repeat=4):
    a, b, c, d = -q, -p, u, v
    assert (a, d, c, -b) == (-q, v, u, p)


# Check the blocks obtained after the substitution in Lim et al., Eq. (A.6).
# Work in Q[sqrt(2)] with pairs (a,b) denoting a+b*sqrt(2).
def times(x, y):
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def transpose(A):
    return tuple(zip(*A))


def mm(A, B):
    def dot2(row, col):
        p, q = [times(x, y) for x, y in zip(row, col)]
        return p[0]+q[0], p[1]+q[1]
    return tuple(tuple(dot2(r, c) for c in transpose(B)) for r in A)


def scale2(z, A):
    return tuple(tuple(times(z, x) for x in r) for r in A)


def sandwich(A, M):
    return mm(mm(A, M), transpose(A))


o, one, neg, rt, nrt = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
I = ((one, o), (o, one))
R = ((o, one), (neg, o))
Xq, Xp = ((rt, one), (neg, o)), ((nrt, one), (neg, o))
Zq, Zp = ((rt, o), (neg, neg)), ((rt, o), (one, neg))
# G0 = 2^(-1/4) * G. Test the momentum gain by
# G0^(-T) Xp (G0 Xq)^T = R, since U = (G0 Xq)^(-1).
G = ((one, o), (one, rt))
Gi = ((one, o), ((0, -F(1, 2)), (0, F(1, 2))))
assert mm(G, Gi) == I
assert mm(mm(transpose(Gi), Xp), transpose(mm(G, Xq))) == R
assert sandwich(G, mm(Zq, transpose(Zq))) == scale2((2, 0), I)
assert sandwich(transpose(Gi), mm(Zp, transpose(Zp))) == I
print("Verified the input phase and the transformed gain and noise blocks.")


# Each coordinate in the exact shift identity is polynomial of degree
# at most two separately in x, g, j/z and i. Check an interpolation grid.
for x, g, J, i in product((-2, 0, 3), repeat=4):
    A = (x-J)**2-x*x
    assert A - (x+g-J-i*g)**2 + (x-(i-1)*g)**2 == -2*(i-1)*g*J
    assert i*J + x+g-J-i*g == (i-1)*J + x-(i-1)*g
    assert i*(i-1) - 2*(i-1) == (i-1)*(i-2)


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(t, x):
    return t*x[0], t*x[1]


def rot(x):
    return x[1], -x[0]


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def sq(x):
    return dot(x, x)


# After multiplication by kappa^2 each difference is polynomial of
# degree <=4 in kappa, <=2 in each component of b and in i, <=1 in d.
# The two theta values are the actual choices in the proof.
grid = product(map(F, ("1/4", "1/2", "1", "2", "3")),
               (-2, 0, 3), (-1, 0, 2), (0, 1), (0, 1, 5), (1, 3))
for k, b1, b2, theta, i, d in grid:
    b = (b1, b2)
    B = sq(b)
    Sb = mul(k, rot(b))
    x = add(b, mul(theta, Sb))
    g = mul(1/k, rot(x))
    j = sub(g, mul(k, rot(g)))
    Y = sub(x, Sb)
    assert j == add(g, x) and dot(g, Sb) == B and dot(g, x) == 0
    lam = sq(g) - 2*dot(x, g) - d
    A = sq(sub(x, j))-sq(x)
    e = sq(sub(x, b))
    D = k*k*(1-theta)**2*B
    assert e == k*k*theta**2*B
    weight = i*lam + i*(i-1)*dot(g, j)
    first = e + weight + sq(Y) - sq(sub(Y, mul(i, g)))
    second = first + A - lam
    third = e + weight + sq(Y) - sq(sub(x, mul(i, g)))
    # Direct fourth exponent, independent of shifting the third row.
    fourth = e + weight + sq(Y) + A - sq(sub(add(x, g), add(j, mul(i, g)))) - lam
    assert first == e - i*(2*B+d)
    assert second == first - sq(x) + d
    assert third == D - i*d
    assert fourth == D + (1-i)*d

assert F(11, 10)**2 + F(1, 10)**2 < 2*F(9, 10)**2
print("Verified the shift identity, all four limiting exponents and the final margin.")
