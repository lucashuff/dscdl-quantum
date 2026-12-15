"""Independent, finite arithmetic diagnostics for tiles.py. No floating point."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import lcm
import tiles as t


def require(c, reason):
    if not c:
        raise ArithmeticError(reason)


def state_checks():
    rays = tuple(t.tensor(a, b) for a, b in zip(t.U, t.V))
    for family, norms in [(t.S, (72,)*4), (rays, (2, 2, 2, 2, 9))]:
        for i, j in product(range(len(family)), repeat=2):
            require(t.dot(family[i], family[j]) == norms[i]*(i == j), "Gram")
    require(all(t.dot(a, r) == 0 for r in rays for a in t.S), "zero")
    def rho(i, j, k, h):
        return Q(sum(a[3*i+j]*a[3*k+h] for a in t.S), 288)
    for i, j, k, h in product(range(3), repeat=4):
        e, f = 3*i+j, 3*k+h
        expected = (int(e == f) - sum(Q(a[e]*a[f], t.dot(a, a)) for a in rays))/4
        require(rho(i,j,k,h) == rho(k,j,i,h) == rho(i,h,k,j) == expected, "Tiles or PT")
    require(sum(rho(i,j,i,j) for i,j in product(range(3), repeat=2)) == 1, "trace")
    print("Tiles: two Gram matrices, 20 product zeros, 81 density and PT identities, trace 1")


def entries(rays):
    a, d = t.gram(rays)
    return [[Q(x, d) for x in row] for row in a]


def local_checks():
    n = 0
    print("labels   det U   det V     r_U^2   r_V^2")
    for tri in combinations(range(5), 3):
        dets = []
        r = []
        for side, f, slot in [(t.ALICE, t.U, 0), (t.BOB, t.V, 0)]:
            cols = [f[j] for j in tri]
            dets.append(t.det(*cols))
            require(dets[-1] != 0, "singular triple")
            sq = [Q(t.dot(a, b)**2, t.dot(a, a)*t.dot(b, b))
                  for a, b in combinations(cols, 2)]
            r.append(sum(sq))
            require(0 in sq and sum(sq) <= Q(5, 6), "Gram polynomial")
            basis = t.basis(side, slot, tri)
            for i, j in product(range(3), repeat=2):
                require(sum(a.x[i]*a.y[j] for a in basis) == int(i == j), "local dual")
            F = entries([t.ray(b.weight, b.x) for b in basis])
            G = entries([t.ray(1/b.weight, b.y) for b in basis])
            M = [[12*int(i == j)-6*F[i][j]-G[i][j] for j in range(3)] for i in range(3)]
            d = lcm(*(e.denominator for row in M for e in row))
            A = [[int(d*x) for x in row] for row in M]
            require(entries(t.schur(A, d)) == M, "three-pivot slack")
            n += 1
        print("".join(map(str, tri)), *(f"{k:7d}" for k in dets), *(f"{str(k):>7}" for k in r))
    for c in product("01", repeat=5):
        side = t.majority(c)
        f = t.U if side == t.ALICE else t.V
        require(t.det(*[x for x,b in zip(f, c) if b == side][:3]) != 0, "spanning")
    print(n, "rational slack decompositions and 32 local colorings passed")


def times(first, second):
    a, d = first
    b, e = second
    cols = tuple(zip(*b))
    return [[t.dot(x,y) for y in cols] for x in a], d*e


def adaptive_checks(c, name):
    side, tree = t.choose_tree(c)
    require(side == t.decide_block(c), "bottom-up choice")
    leaves = tuple(t.leaves(side, tree))
    require(len(leaves) == 81, "basis cardinality")
    for b in leaves:
        idx = sum(j*5**k for k,j in enumerate(reversed(b.word)))
        require(c[idx] == side and b.weight > 0, "selected leaf")
        for vec, which in ((b.x, 0), (b.y, 1)):
            f = t.U if side == t.ALICE else t.V
            for pos, label in enumerate(b.word):
                if (pos//2 if side == t.ALICE else pos%2) != which:
                    continue
                stride = 3**(3-pos)
                for i in range(81):
                    if (i//stride) % 3:
                        continue
                    col = vec[i:i+3*stride:stride]
                    require(not any(t.cross(col, f[label])), "face membership")
    plus, minus, residual = t.block_frames(c)
    F = t.gram([t.ray(b.weight, b.x) for b in leaves])
    G = t.gram([t.ray(1/b.weight, b.y) for b in leaves])
    fg, den = times(F, G)
    # For the independent dual test, clear a common denominator on each matrix.
    def scaled(rows):
        d = lcm(*(x.denominator for row in rows for x in row))
        return [[int(d*x) for x in row] for row in rows], d
    xy, denom = times(scaled(tuple(zip(*(b.x for b in leaves)))),
                      scaled(tuple(b.y for b in leaves)))
    a, b, h = map(entries, (plus, minus, residual))
    for i, j in product(range(81), repeat=2):
        z = int(i == j)
        require(xy[i][j] == denom*z and fg[i][j] == den*z, "two inverse identities")
        require(121*a[i][j]-120*b[i][j] == z, "polarization")
        require(484*a[i][j] == Q(F[0][i][j], F[1]) + Q(G[0][i][j], G[1]) + 2*z,
                "positive part")
        require(h[i][j]+b[i][j] == z and b[i][j]+h[i][j]/121 == a[i][j], "cover split")
    require(all(r.w >= 0 for r in plus+minus+residual), "PSD")
    print("81-column block", name, "on", "Alice" if side == "1" else "Bob",
          "passed, residual rank", sum(r.w != 0 for r in residual))


def queries():
    red, blue = ("1"*625,)*241, ("0"*625,)*241
    a = (1, (0,)*241)
    other = (3, (0,)*241)
    require(t.effect(t.ALICE, red, a) and t.effect(t.BOB, blue, a), "live effects")
    require(t.win(red, blue, a, a) == 0, "unblocked meeting")
    require(t.win(red, red, a, other) == 0, "padding accepted")
    p = t.probability(red, red, a, a)
    require(0 < p < 1, "no positive example")
    h = sha256((str(p.numerator)+"/"+str(p.denominator)).encode("ascii")).hexdigest()
    # Compare the factored amplitude evaluation with a one-copy prediction.
    for i,j in product(range(3), repeat=2):
        x = t.STANDARD[40*i]  # uu...u in base three
        y = t.STANDARD[40*j]
        r = Q(sum(s[3*i+j]**2 for s in t.S), 288)
        require(t.block_probability(x, y) == r**4, "Born factorization")
    print("9 basis contractions and three full-size verifier tests passed")
    print("  all red vs all blue, both answers mask 1 / zero digits: rejected, both effects nonzero")
    print("  all red vs all red, Bob mask 3: rejected, padded")
    print("  all red vs all red, both answers mask 1 / zero digits: accepted")
    print("  reduced positive probability SHA-256 (decimal numerator/denominator)", h)


if __name__ == "__main__":
    state_checks()
    local_checks()
    for bit in "10":
        adaptive_checks(bit*625, "constant "+bit)
    c = "".join(str(sha256(f"tile {i}".encode()).digest()[0] % 2) for i in range(625))
    for name, bits in [("varying", c), ("complement", c.translate(str.maketrans("10","01")))]:
        adaptive_checks(bits, name)
    hard = "".join("1" if set(w) <= {0, 1, 4} else "0"
                   for w in product(range(5), repeat=4))
    adaptive_checks(hard, "tight triple 014")
    queries()
    print("PASS. Samples do not enumerate the menu. The proof handles arbitrary colorings.")

