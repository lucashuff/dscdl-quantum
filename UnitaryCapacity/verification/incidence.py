"""Check the motivating nine-mode example using integer arithmetic only.
No part of the channel theorems depends on this example.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def require(ok, *detail):
    if not ok:
        raise ValueError(detail)

# w = exp(2 pi i / 9). Reduce polynomial coefficients by 1+w^3+w^6.
# Each input to residue is a list of (exponent, integer coefficient).
def residue(terms):
    p = [0]*9
    for e, c in terms:
        p[e % 9] += c
    return tuple(p[i]-p[6+i%3] for i in range(6))

def determinant(i, j, k):
    # Homogeneous rows (w^i, w^(2i), 1-w^(3i)).
    terms = []
    for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
        for s,x in ((1,a+2*b),(-1,2*a+b)):
            terms += [(x,s),(x+3*c,-s)]
    return residue(terms)

def complete():
    pts = tuple(range(-4,5))
    concurrent = set()
    for i,j,k in combinations(pts,3):
        zero = not any(determinant(i,j,k))
        require(zero == ((i+j+k) % 9 == 0), i,j,k)
        if zero:
            concurrent.add((i,j,k))
    require(len(concurrent)==10)
    digits = {a+3*b:(a%3,b%3) for a,b in product(range(-1,2),repeat=2)}
    require(set(digits)==set(pts))
    classes = []
    for m in range(4):
        rows = []
        for c in range(3):
            line = tuple(i for i in pts if
                         (digits[i][0] if m==3 else (digits[i][1]-m*digits[i][0])%3) == c)
            require(len(line)==3)
            rows.append(line)
        require(sorted(j for t in rows for j in t)==list(pts))
        classes.append(rows)
    all_lines = set(t for row in classes for t in row)
    require(all_lines-concurrent=={(-4,-1,2),(-2,1,4)})
    require(concurrent <= all_lines)
    pairs = Counter(p for t in all_lines for p in combinations(t,2))
    require(pairs==Counter(combinations(pts,2)))
    return pts, classes

def channel():
    pts, words = complete()
    words.append([(j,j,j) for j in pts])
    triples = [t for word in words for t in word]
    require(len(triples)==len(set(triples)))
    # Distinct-mode terms have input probability 1/3, bunched terms 1/9.
    # All amplitudes are positive. Check their squared magnitudes
    # after splitting off a particle at j, in units of 1/9.
    y = {}
    for k,word in enumerate(words):
        for t in word:
            for j,n in Counter(t).items():
                require(9*n == 3*len(word))
                pair = list(t)
                pair.remove(j)
                require((k,j) not in y)
                y[k,j] = tuple(pair)
    require(len(y)==45 and sorted(y.values())==list(combinations_with_replacement(pts,2)))
    decoder = {v:key for key,v in y.items()}
    # All 25 logical matrix units, each scaled by nine.
    for k,l in product(range(5),repeat=2):
        for i,j in product(pts,repeat=2):
            env = int(y[k,i]==y[l,j])
            require(env==int(k==l and i==j))
        decoded = Counter()
        for i in pts:
            a,r = decoder[y[k,i]]
            b,s = decoder[y[l,i]]
            if r==s:
                decoded[a,b] += 1
        require(decoded=={(k,l):9})
    print("84 determinants, 10 concurrences, 12 completed triples, 45 survivor labels")
    print("25 logical matrix units, constant complement and exact recovery")

if __name__=="__main__":
    channel()
