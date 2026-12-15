"""Exact referee and one fully specified quantum strategy for the selection game.

Python >= 3.10. No third-party dependencies. With zero-based indices, a question
is a list of 121 [block, tree] pairs in increasing block order. A tree lists
the 40 triples of a depth-four ternary tree, in breadth-first order. An answer
is an integer in range(9801) in the order (block rank, lexicographic path).
Only win() is used by the referee. probability() evaluates the separate
quantum strategy of the paper using integer matrix contractions.
"""
from __future__ import annotations
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb, prod
from typing import NamedTuple

import tiles as t

CHILDREN = tuple(combinations(range(5), 3))
QQ = comb(241, 121)*10**4840
ANSWERS = 121*81
VERTICES = 241*625


def validate(q):
    if len(q) != 121:
        raise ValueError("A question needs 121 blocks")
    out = []
    previous = -1
    for k, tree in q:
        if type(k) is not int or not previous < k <= 240:
            raise ValueError("Block indices must increase in 0..240")
        if len(tree) != 40:
            raise ValueError("A tree needs 40 triples")
        tr = tuple(map(tuple, tree))
        if any(d not in CHILDREN or not all(type(j) is int for j in d) for d in tr):
            raise ValueError("Choose three distinct letters, in increasing order, in 0..4")
        out.append((k, tr))
        previous = k
    return tuple(out)


def split_answer(a):
    if type(a) is not int or not 0 <= a < ANSWERS:
        raise ValueError("The answer must be in 0..9800")
    return divmod(a, 81)


def position(q, a):
    i, leaf = split_answer(a)
    k, tree = validate(q)[i]
    pos = 0
    word = []
    for stride in (27, 9, 3, 1):
        d = (leaf//stride) % 3
        word.append(tree[pos][d])
        pos = 3*pos+1+d
    return k, tuple(word)


def win(q, r, a, b):
    return int(position(q, a) != position(r, b))


def repeated(triple, start=0):
    """A constant question for tests, with an optional block offset."""
    return validate([(k, (triple,)*40) for k in range(start, start+121)])


def as_nested(tree, node=0):
    if node >= 40:
        return None
    return tree[node], tuple(as_nested(tree, 3*node+1+j) for j in range(3))


class Matrix(NamedTuple):
    # Row-major integer numerator, followed by a common denominator.
    entries: tuple[int, ...]
    den: int


ID = Matrix(tuple(int(i == j) for i in range(81) for j in range(81)), 1)


def projector(r, scale):
    return Matrix(tuple(x*y*r.w.numerator for x in r.v for y in r.v),
                  scale*r.w.denominator)


@lru_cache(maxsize=32)
def twins(side, tree):
    return tuple(t.leaves(side, as_nested(tree)))


@lru_cache(maxsize=64)
def residual(side, tree):
    p, d = t.gram([t.polar(b, 1) for b in twins(side, tree)])
    return Matrix(tuple(121*d*int(i == j) - p[i][j]
                        for i in range(81) for j in range(81)), 120*d)


def terms(side, q, a):
    """A sum of three signed products. The effect itself is positive."""
    i, leaf = split_answer(a)
    q = validate(q)
    k, tree = q[i]
    pair = twins(side, tree)[leaf]
    A = projector(t.polar(pair, 1), 121)
    C = projector(t.polar(pair, -1), 120)
    Ds = {j: tr for j, tr in q if j != k}
    for sign, hit, tail in ((1, A, True), (1, C, False), (-1, C, True)):
        # D before k. After k use D when tail is True and identity otherwise.
        yield sign, tuple(hit if j == k else
                          (side, Ds[j]) if j in Ds and (j < k or tail) else ID
                          for j in range(241))


# The one-pair realigned density kernel, omitting the factor 1/288.
TRANSFER = tuple(tuple(sum(x[3*i+j]*x[3*k+h] for x in t.S)
                       for j,h in product(range(3), repeat=2))
                 for i,k in product(range(3), repeat=2))


def resolve(m):
    return m if isinstance(m, Matrix) else residual(*m)


@lru_cache(maxsize=12)
def steer(m):
    """Contract Bob's 81x81 operator with four copies of the Tiles state."""
    raw, den = resolve(m)
    v = list(raw)
    for stride in (27, 9, 3, 1):
        # The chosen pair of row/column digits has the same base-three stride.
        for i in range(81):
            if (i//stride) % 3:
                continue
            for j in range(81):
                if (j//stride) % 3:
                    continue
                ix = [81*i + j + (81*h+k)*stride for h,k in product(range(3), repeat=2)]
                col = [v[z] for z in ix]
                for z, row in zip(ix, TRANSFER):
                    v[z] = t.dot(row, col)
    return Matrix(tuple(v), den*(288**4))


@lru_cache(maxsize=512)
def local(a, b):
    u, d = resolve(a)
    v, e = steer(b)
    return Q(t.dot(u, v), d*e)


def probability(q, r, a, b):
    alice = tuple(terms(t.ALICE, q, a))
    bob = tuple(terms(t.BOB, r, b))
    return sum(s*z*prod(local(x, y) for x, y in zip(E, H, strict=True))
               for s,E in alice for z,H in bob)


if __name__ == "__main__":
    import json, sys
    if len(sys.argv) != 2:
        sys.exit("Usage: python selection.py query.json")
    with open(sys.argv[1], encoding="utf-8") as stream:
        sample = json.load(stream)
    print(win(sample["q"], sample["r"], sample["a"], sample["b"]))

