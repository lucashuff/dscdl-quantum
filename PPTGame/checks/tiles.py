"""Reference implementation of the separate support game (Python >=3.10).

Uses integers and fractions.Fraction throughout. No dependencies beyond the
standard library. The construction fixes a tie order, 121 good blocks and
padded answer sets. Lean proves existence without these particular choices.
A question is 241 strings of 625 bits in lexicographic order on the four
letters. An answer consists of a nonzero 121-bit mask and 241 digits in
0..80. Masks are integers with bit zero referring to the first good block.
"""

from __future__ import annotations
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm
from typing import NamedTuple

D = 3
N = D**4
BLOCKS = 241
GOOD = 121
WORDS = 5**4
ALICE = "1"
BOB = "0"
U = ((1, 0, 0), (1, -1, 0), (0, 0, 1), (0, 1, -1), (1, 1, 1))
V = U[1:4] + U[:1] + U[4:]
DOMINOES = ((0, 1), (2, 5), (7, 8), (3, 6))


def amplitude(signs):
    a = [0] * 9
    for domino, x in zip(DOMINOES, signs, strict=True):
        for i in domino:
            a[i] = x
    a[4] = -sum(a)
    return tuple(a)


S = tuple(map(amplitude, ((1, 1, 1, 1), (3, 3, -3, -3),
                          (3, -3, 3, -3), (3, -3, -3, 3))))


def unit(n, i):
    return tuple(int(i == j) for j in range(n))


def dot(x, y):
    return sum(u*v for u, v in zip(x, y, strict=True))


def tensor(x, y):
    return tuple(u*v for u in x for v in y)


def cross(a, b):
    return tuple(a[(i+1) % 3]*b[(i+2) % 3] - b[(i+1) % 3]*a[(i+2) % 3]
                 for i in range(3))


def det(a, b, c):
    return dot(a, cross(b, c))


class Twin(NamedTuple):
    word: tuple[int, ...]
    x: tuple
    y: tuple
    weight: Q


@lru_cache(maxsize=256)
def basis(side, slot, labels):
    """Raw column and its dual. Swap on row 1 for A, column 1 for B."""
    f = U if side == ALICE else V
    swap = (slot // 2 if side == ALICE else slot % 2)
    cols = tuple(f[j] for j in labels)
    d = det(*cols)
    triples = []
    for i, j in enumerate(labels):
        x = cols[i]
        y = tuple(Q(v, d) for v in cross(cols[(i+1) % 3], cols[(i+2) % 3]))
        w = Q(1, dot(x, x))
        if swap:
            x, y, w = y, x, 1/w
        triples.append(Twin((j,), x, y, w))
    return tuple(triples)


def majority(children):
    return ALICE if sum(side == ALICE for side in children) >= 3 else BOB


@lru_cache(maxsize=512)
def decide_block(c):
    if len(c) != WORDS or set(c) - {"0", "1"}:
        raise ValueError("A block must contain 625 binary digits")
    level = c
    while len(level) > 1:
        level = "".join(majority(level[i:i+5]) for i in range(0, len(level), 5))
    return level


def choose_tree(c, slot=0):
    """Bottom-up majority. A child basis may depend on the entire prefix."""
    if len(c) == 1:
        return c, None
    step = len(c)//5
    children = [choose_tree(c[j:j+step], slot+1) for j in range(0, len(c), step)]
    side = majority(s for s, _ in children)
    labels = tuple(i for i, (s, _) in enumerate(children) if s == side)[:3]
    return side, (labels, tuple(children[i][1] for i in labels))


def leaves(side, tree, slot=0):
    if tree is None:
        yield Twin((), (1,), (1,), Q(1))
        return
    labels, children = tree
    for t, child in zip(basis(side, slot, labels), children, strict=True):
        for u in leaves(side, child, slot+1):
            yield Twin(t.word + u.word, tensor(t.x, u.x), tensor(t.y, u.y),
                       t.weight * u.weight)


class Ray(NamedTuple):
    w: Q
    v: tuple[int, ...]


ZERO = Ray(Q(0), (0,)*N)
STANDARD = tuple(Ray(Q(1), unit(N, j)) for j in range(N))


def ray(w, x):
    """Represent a weighted projector with a primitive integer vector."""
    x = tuple(x)
    d = lcm(*(q.denominator for q in x))
    u = tuple(int(q*d) for q in x)
    g = gcd(*u)
    if g == 0 or w == 0:
        return Ray(Q(0), (0,)*len(x))
    return Ray(Q(w)*Q(g, d)**2, tuple(v//g for v in u))


def polar(t, sign):
    return ray(t.weight/4, (x + sign*y/t.weight
                            for x, y in zip(t.x, t.y, strict=True)))


def gram(rays):
    """Return the numerator matrix and a common denominator."""
    n = len(rays[0].v)
    a = [[0]*n for _ in range(n)]
    d = lcm(*(t.w.denominator for t in rays))
    for w, v in rays:
        z = int(w*d)
        entries = [(i, x) for i, x in enumerate(v) if x]
        for i, x in entries:
            r = a[i]
            for j, y in entries:
                r[j] += z*x*y
    return a, d


def schur(a, d):
    """Split the symmetric PSD matrix a/d into n ordered rational rays."""
    n = len(a)
    a = [row[:] for row in a]
    out = []
    for i in range(n):
        p = a[i][i]
        if p < 0 or (p == 0 and any(a[i])):
            raise ArithmeticError("Negative pivot or nonzero row at a zero pivot")
        if p == 0:
            out.append(Ray(Q(0), (0,)*n))
            continue
        v = a[i][:]
        out.append(ray(Q(1, d*p), v))
        d *= p
        g = d
        for j in range(i+1, n):
            row = a[j]
            row[i] = 0
            for k in range(i+1, n):
                row[k] = row[k]*p - v[j]*v[k]
            g = gcd(g, *row)
        a[i] = [0]*n
        if g > 1:
            d //= g
            for j in range(i+1, n):
                for k in range(i+1, n):
                    a[j][k] //= g
    return tuple(out)


@lru_cache(maxsize=64)
def block_frames(c):
    side, tree = choose_tree(c)
    pairs = tuple(leaves(side, tree))
    plus = tuple(polar(t, 1) for t in pairs)
    minus = tuple(polar(t, -1) for t in pairs)
    a, d = gram(plus)
    residual = [[GOOD*d*int(i == j) - a[i][j] for j in range(N)] for i in range(N)]
    return (tuple(Ray(w/GOOD, x) for w, x in plus),
            tuple(Ray(w/(GOOD-1), x) for w, x in minus),
            schur(residual, (GOOD-1)*d))


def question(q):
    if isinstance(q, str):
        if len(q) != BLOCKS*WORDS:
            raise ValueError("Expected 150625 bits")
        q = [q[k:k+WORDS] for k in range(0, len(q), WORDS)]
    if len(q) != BLOCKS:
        raise ValueError("Expected 241 block colorings")
    votes = [decide_block(c) for c in q]
    side = ALICE if votes.count(ALICE) >= GOOD else BOB
    good = [i for i, v in enumerate(votes) if v == side][:GOOD]
    return tuple(q), side, {k: j for j, k in enumerate(good)}


def effect(side, q, answer):
    """Return 241 rays for a tensor product effect, or None for zero."""
    mask, digits = answer
    if (side not in (ALICE, BOB) or type(mask) is not int or not 1 <= mask < 2**GOOD
        or len(digits) != BLOCKS or any(type(j) is not int or not 0 <= j < N for j in digits)):
        raise ValueError("Invalid player or answer")
    blocks, active, good = question(q)
    if active != side:
        return tuple(STANDARD[j] for j in digits) if mask == 1 else None
    result = []
    for k, j in enumerate(digits):
        if k not in good:
            r = STANDARD[j]
        else:
            selected = mask & (1 << good[k])
            table = 2 if not selected else 0 if mask.bit_count() == 1 else 1
            r = block_frames(blocks[k])[table][j]
        if r.w == 0:
            return None
        result.append(r)
    return tuple(result)


def apply_array(t, col, stride):
    a = [0]*N
    for base in range(0, N, 3*stride):
        for offset in range(base, base+stride):
            x, y, z = col[offset], col[offset+stride], col[offset+2*stride]
            for i in range(3):
                a[offset+stride*i] = t[3*i]*x + t[3*i+1]*y + t[3*i+2]*z
    return a


@lru_cache(maxsize=2048)
def block_probability(a, b):
    """Exact Born probability on four pairs via 256 amplitude contractions."""
    cols = [b.v]
    for stride in (27, 9, 3, 1):
        cols = [apply_array(t, col, stride) for col in cols for t in S]
    return a.w*b.w*Q(sum(dot(a.v, col)**2 for col in cols), 288**4)


def probability(q, r, a, b):
    x, y = effect(ALICE, q, a), effect(BOB, r, b)
    if x is None or y is None:
        return Q(0)
    ans = Q(1)
    for u, v in zip(x, y, strict=True):
        ans *= block_probability(u, v)
        if not ans:
            break
    return ans


def win(q, r, a, b):
    """Fixed verifier. Questions and answer labels are its only inputs."""
    return int(probability(q, r, a, b) > 0)


if __name__ == "__main__":
    import json, sys
    if len(sys.argv) != 2:
        sys.exit("Usage: python tiles.py query.json")
    with open(sys.argv[1], encoding="utf-8") as stream:
        sample = json.load(stream)
    print(win(sample["q"], sample["r"], sample["a"], sample["b"]))

