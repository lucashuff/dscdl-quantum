"""Exact arithmetic and consistency tests for the selection game."""
from functools import lru_cache
from fractions import Fraction as Q
from math import prod, lcm
import selection as s
import tiles as t
from test_tiles import require


# Independently sum the 81 actual leaf effects, without using A=C+D/121.
@lru_cache(maxsize=16)
def hit(side, tr, sign):
    rays = tuple(t.polar(p, sign) for p in s.twins(side, tr))
    matrices = [s.projector(r, 121 if sign == 1 else 120) for r in rays]
    den = lcm(*(m.den for m in matrices))
    v = [0]*len(s.ID.entries)
    for m in matrices:
        factor = den//m.den
        for i, x in enumerate(m.entries):
            v[i] += factor*x
    return s.Matrix(tuple(v), den)


def edges(side, tree):
    # State 0 waits for an answer rank, state 1 uses a tail of D,
    # state 2 uses an identity tail. Accept either terminal state.
    if tree is None:
        return tuple((i, i, 1, s.ID) for i in range(3))
    D = (side, tree)
    A, C = hit(side, tree, 1), hit(side, tree, -1)
    return ((0, 0, 1, D), (0, 1, 1, A), (0, 1, -1, C), (0, 2, 1, C),
            (1, 1, 1, D), (2, 2, 1, s.ID))


def total(q, r):
    # Distributivity gives exactly the sum over 9801**2 answer pairs,
    # including cancellations in the three-term expansion of each effect.
    left, right = map(dict, (s.validate(q), s.validate(r)))
    Z = {(0, 0): Q(1)}
    for k in range(241):
        nxt = {}
        for u, a, g, E in edges(t.ALICE, left.get(k)):
            for v, b, h, H in edges(t.BOB, right.get(k)):
                if (u, v) in Z:
                    x = Z[u,v]*g*h*s.local(E, H)
                    nxt[a,b] = nxt.get((a,b), Q(0)) + x
        Z = nxt
    return sum(v for (i,j),v in Z.items() if i and j)


def marginal(q, a, r):
    result = 0
    right = dict(s.validate(r))
    for sign, E in s.terms(t.ALICE, q, a):
        Z = {0: Q(sign)}
        for k, e in enumerate(E):
            nxt = {}
            for v, j, w, H in edges(t.BOB, right.get(k)):
                if v in Z:
                    nxt[j] = nxt.get(j, Q(0)) + Z[v]*w*s.local(e, H)
            Z = nxt
        result += Z[1]+Z[2]
    direct = sum(sign*prod(s.local(e, s.ID) for e in E)
                 for sign, E in s.terms(t.ALICE, q, a))
    require(result == direct and 0 <= direct <= 1, "marginal disagrees with identity")
    return result


def invalid(q, a):
    try:
        s.position(q, a)
    except ValueError:
        return
    raise ArithmeticError("invalid question or answer accepted")


def test():
    q = s.repeated((0, 1, 4))
    r = s.repeated((0, 1, 4), 1)
    # Ordinary and highly nonuniform triples, varying within each block.
    repeat = tuple(s.CHILDREN[(i**2 + 7*i+3) % 10] for i in range(40))
    mixed = s.validate([(k, repeat) for k in range(0, 241, 2)])
    for query in (q, mixed):
        labels = set()
        for i, (k, tr) in enumerate(query):
            for j, a in enumerate(s.twins(t.ALICE, tr)):
                labels.add((k, a.word))
        require(len(labels) == 9801, "question has duplicate leaves")
        for i in (0, 60, 120):
            tr = query[i][1]
            for j in (0, 1, 17, 53, 80):
                coord = s.position(query, 81*i+j)
                require(coord in labels and coord ==
                        (query[i][0], s.twins(t.BOB, tr)[j].word), "rank indexing")
    print("Two 9801-leaf questions, with sample rank cross-checks, passed")
    require(s.local(s.ID, s.ID) == 1, "block normalization")
    a = s.twins(t.ALICE, q[0][1])
    b = s.twins(t.BOB, q[0][1])
    for i, j, u, v in [(0, 0, 1, 1), (79, 79, -1, 1), (19, 19, 1, -1),
                        (3, 3, -1, -1), (1, 63, 1, 1), (53, 16, 1, -1)]:
        p, h = t.polar(a[i], u), t.polar(b[j], v)
        via_trace = s.local(s.projector(p, 1), s.projector(h, 1))
        require(via_trace == t.block_probability(p, h), "inconsistent contractions")
        if i == j:
            require(via_trace == 0, "corner meet")
    print("Trace transfer agrees with 256-amplitude sums on six tests")
    for x,y,i,j in [(q,r,81,0), (q,r,0,81), (q,r,170,255), (q,r,9720,9703),
                    (mixed,mixed,439,439), (mixed,mixed,117,4000)]:
        p = s.probability(x,y,i,j)
        w = s.win(x,y,i,j)
        require(0 <= p <= 1 and (w or p == 0), "bad probability or positive losing event")
        require(not w or p>0, "selected winning sample expected to have positive probability")
        print("query", "varying" if x==mixed else "shifted", i,j, "payoff", w,
              "probability sign", int(p>0), "fraction bit lengths",
              p.numerator.bit_length(),p.denominator.bit_length())
    simple = s.repeated((0,1,2))
    require(s.position(simple, 2) == (0, (0,0,0,2)), "wrong first word")
    require(s.position(simple, 11) == (0, (0,1,0,2)), "wrong second word")
    require(s.probability(simple, simple, 2, 11) == 0 and s.win(simple,simple,2,11) == 1,
            "a win outside the support")
    require(s.TRANSFER[0][1] == 28 and s.TRANSFER[1][0] == -8, "transfer order")
    for z in (-1, 9801, True):
        invalid(q, z)
    for query in (q[1:], tuple(reversed(q)), q[:1]*121,
                  ((0, ((2,1,0),)*40),)+q[1:], ((0, ((1,1,2),)*40),)+q[1:]):
        invalid(query, 0)
    print("Accepted zero event 2,11 on repeated 012 and 8 invalid-input tests passed")
    # Include shifted and unselected physical blocks, a nonconstant tree,
    # and a singular residual in the answer-pair sums.
    varied = tuple((k, (repeat, q[0][1], simple[0][1])[i%3]) for i,(k,_) in enumerate(mixed))
    for x, y in ((q,r), (varied,mixed)):
        require(total(x,y) == 1, "joint probability not normalized")
    w1 = marginal(varied, 3470, q)
    w2 = marginal(varied, 3470, mixed)
    require(w1 == w2 and w1 > 0, "signaling or empty example")
    print("Two exact sums of", 9801**2, "probabilities each equal 1 (by finite recursion)")
    print("Positive Alice marginal agreed for two Bob questions and the identity")
    print("PASS. These are diagnostics. The general proof covers all questions.")


if __name__ == "__main__":
    test()

