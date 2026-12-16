"""Independent canonical-coordinate check of the three half-loss rows.

Uses rational intervals, 3 by 3 determinants of Q P - t^2 I, and the
elementary tangent bounds for ln after repeated square roots. No calls to
the other scripts. Run from this directory with Python 3.9 or later.
"""
from fractions import Fraction as F
from math import isqrt

SCALE = 1 << 232


class Interval:
    def __init__(self, x, y=None):
        self.l = F(x)
        self.u = self.l if y is None else F(y)
        if self.l > self.u:
            raise ValueError("Inconsistent endpoints")

    def __add__(self, y):
        y = box(y)
        return Interval(self.l + y.l, self.u + y.u)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.u, -self.l)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        y = box(y)
        ends = (self.l*y.l, self.u*y.u, self.l*y.u, self.u*y.l)
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.l <= 0 <= self.u:
            raise ZeroDivisionError
        return Interval(1/self.u, 1/self.l)

    def __truediv__(self, y):
        return self * box(y).reciprocal()

    def __rtruediv__(self, y):
        return y * self.reciprocal()

    def root(self):
        def floor_root(x):
            return isqrt((x.numerator * SCALE**2) // x.denominator)
        return Interval(F(floor_root(self.l), SCALE), F(1+floor_root(self.u), SCALE))

    def log(self):
        if self.l <= 0:
            raise ValueError("Logarithm domain")
        # (t-1)/t <= ln t <= t-1. Bound the logarithm at each
        # endpoint using the monotonicity of these two functions.
        t = self
        for _ in range(64):
            t = t.root()
        return (1 << 64) * Interval(1-1/t.l, t.u-1)

    def sign(self):
        if self.l > 0:
            return 1
        if self.u < 0:
            return -1
        raise ArithmeticError("Sign remained undecided")

    def decimal(self, places=12):
        unit = 10**places

        def fixed(n):
            return f"{n//unit}.{n%unit:0{places}d}"
        return "[" + fixed(self.l*unit//1) + ", " + fixed(-(-self.u*unit//1)) + "]"


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


def matrix(f):
    return [[box(f(i, j)) for j in range(3)] for i in range(3)]


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][l]*b[l][j] for l in range(3)))


def covariances(k, ell, r, environment):
    # Original physical coordinates throughout, including sqrt(ell).
    m = box(1+k*k).root()
    s = box(1-ell*ell).root()
    t = box(ell).root()
    u, v = (ell, -s, t), (-1, 0, t)
    g = ((m if environment else box(1))/k).root()
    h = box(F(1, 2)).root()
    q = [[g, 0, 0], [0, g, 0], [0, 0, h]]
    if environment:
        p = [[k*g/m, -g/m, 0], [g/m, k*g/m, 0], [0, 0, h]]
        noise = 1/k
    else:
        p = [[0, g, 0], [-g, 0, 0], [0, 0, h]]
        noise = m/k

    def out(a, w):
        V = matrix(lambda i, j: (r if i == j else 0)+(1/r-r)*w[i]*w[j]/(1+ell))
        Y = mul(mul(a, V), list(zip(*a)))
        return matrix(lambda i, j: Y[i][j]+(
            (noise if i < 2 else F(1, 2)) if i == j else 0))

    return out(q, u), out(p, v)


def detector(Q, P):
    # det(Q P - v^2 I) in canonical coordinates.
    C = mul(Q, P)

    def sign(v):
        a, b, c = C[0]
        d, e, f = C[1]
        g, h, i = C[2]
        a, e, i = a-v*v, e-v*v, i-v*v
        return (a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)).sign()
    return sign


def thermal(v):
    n = (v-1)/2
    return (1+n)*(1+n).log()-n*n.log()


def inspect_side(params, env, starts):
    sign = detector(*covariances(*params, env))
    prior = F(1)
    roots = []
    for j, u in enumerate(starts):
        l, r = F(u, 10**6), F(u+1, 10**6)
        if l <= prior or (sign(l), sign(r)) != ((-1)**j, -(-1)**j):
            raise ArithmeticError("Root bracket rejected")
        prior = r
        for _ in range(48):
            mid = (l+r)/2
            if sign(mid) == (-1)**j:
                l = mid
            else:
                r = mid
        roots.append(Interval(l, r))
    return sum(thermal(v) for v in roots)


def verify(params, starts_b, starts_c, low, high):
    B = inspect_side(params, False, starts_b)
    C = inspect_side(params, True, starts_c)
    info = (B-C)/box(2).log()
    if not F(low) < info.l <= info.u < F(high):
        raise ArithmeticError("Claimed interval rejected")
    k, ell, r = params
    print(f"kappa={k}, ell={ell}, r={r}, I_c in {info.decimal()} bits")


if __name__ == "__main__":
    verify((F(1, 2), F(3, 5), F(4)),
           (1291076, 5451219, 9707017), (1079816, 7383293, 9009985),
           "0.05154", "0.05156")
    verify((F(1, 2), F(20, 29), F(8)),
           (1373020, 8539669, 16809506), (1045098, 13408783, 15096738),
           "0.09068", "0.09069")
    verify((F(1), F(7, 25), F(8)),
           (2449455, 2723598, 9270779), (1133309, 7042351, 8720582),
           "0.02231", "0.02233")
