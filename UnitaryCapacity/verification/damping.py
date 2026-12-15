"""Outward rational enclosures in the nonunital qubit example.

The channel probability here is exactly the endpoint of the qubit
unitary ball. See CONTROLS.md for the curvature and tangent estimates.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from control import check, sum_logs

p = F(1, 10**10 * 2**14)
half = F(1, 2)

def value(r):
    """Terms of h((1-p)r) - h(pr) as a linear combination of logs."""
    y, z = (1-p)*r, p*r
    return [(-y, y), (y-1, 1-y), (z, z), (1-z, 1-z)]

def slope(r):
    y, z = (1-p)*r, p*r
    return sum_logs([(1-p, (1-y)/y), (-p, (1-z)/z)])

def main():
    a = half - p*F(785577, 100000)
    b = half - p*F(785576, 100000)
    check(0 < a < b < half)
    al, ah = slope(a)
    bl, bh = slope(b)
    check(0 < al <= ah < 3*p/100000, al, ah)
    check(-3*p/100000 < bl <= bh < 0, bl, bh)
    lo, hi = sum_logs(value(a) + [(-c, x) for c, x in value(half)])
    # The maximizer lies between a and b by strict concavity.
    # Its advantage is bounded by evaluating a tangent at b.
    hi += ah*(b-a)
    check(F(4597979, 10**33) < lo <= hi < F(4597980, 10**33), lo, hi)
    check(F(123426076, 10**6)*p*p < lo <= hi < F(123426077, 10**6)*p*p)
    print("Qubit damping probability = 1 /", p.denominator)
    print("7.85576 p < 1/2 - r_opt < 7.85577 p")
    print("4.597979e-27 < capacity - coherent information at I/2 < 4.597980e-27 nats")
    print("Rational log enclosures and tangent bound passed.")

if __name__ == "__main__":
    main()
