"""An independent entry calculation for the paper's concrete POVMs.

The API takes s=False for Alice or s=True for Bob, the same question and
answer representation as selection.py, and two length-241 strings of block
indices in 0..80. Block indices are four base-three coordinates, 00 first.
Only the tests import the matrix-based reference calculation. No dependency
on Lean. Use ordinary Python 3.10 or later.
"""
from __future__ import annotations
from functools import lru_cache
from fractions import Fraction as Q
from math import prod

# Equation (3) in its two orders, columns indexed by the five letters.
COLS = (((1,0,0),(1,-1,0),(0,0,1),(0,1,-1),(1,1,1)),
        ((1,-1,0),(0,0,1),(0,1,-1),(1,0,0),(1,1,1)))


def _digits(i):
    return tuple((i // 3**h) % 3 for h in (3,2,1,0))


def _det(x,y,z):
    a,b,c = x
    d,e,f = y
    g,h,i = z
    return a*(e*i-f*h) - d*(b*i-c*h) + g*(b*f-c*e)


@lru_cache(maxsize=2048)
def _column(s, j, triple, rank, l):
    # Cramer's rule, replacing a column by a coordinate vector.
    cols = [COLS[s][k] for k in triple]
    raw = cols[rank]
    w = Q(1,sum(u*u for u in raw))
    det = _det(*cols)
    cols[rank] = tuple(int(i==l) for i in range(3))
    dual = Q(_det(*cols),det)
    if (j in (1,3) if s else j in (2,3)):
        return dual,raw[l],1/w
    return raw[l],dual,w


def _value(s, tree, path, i):
    x,y,w = 1,1,Q(1)
    at = 0
    for j,(a,u) in enumerate(zip(path,_digits(i),strict=True)):
        f,d,l = _column(s,j,tree[at],a,u)
        x *= f
        y *= d
        w *= l
        at = 1+3*at+a
    return x,y/w,w


@lru_cache(maxsize=2048)
def _leaf(s,tree,a,i,j):
    path = _digits(a)
    x,y,w = _value(s,tree,path,i)
    p,q,_ = _value(s,tree,path,j)
    return w*(x+y)*(p+q)/4, w*(x-y)*(p-q)/4


@lru_cache(maxsize=256)
def _rest(s,tree,i,j):
    # D = I - sum C uses the negative polarization, independently of
    # selection.residual, which uses the positive polarization.
    return int(i==j)-sum(_leaf(s,tree,a,i,j)[1] for a in range(81))/120


def entry(s, q, answer, x, y):
    """One exact matrix element for a valid question. Eq. (13)."""
    if type(s) is not bool or len(q)!=121 or type(answer) is not int or not 0<=answer<9801:
        raise ValueError("invalid player, question size or answer")
    if len(x)!=241 or len(y)!=241 or any(type(i) is not int or not 0<=i<81
                                         for vec in (x,y) for i in vec):
        raise ValueError("invalid block index")
    selected = [(k,tuple(map(tuple,t))) for k,t in q]
    omitted = set(range(241)) - {k for k,_ in selected}
    if any(x[j]!=y[j] for j in omitted):
        return Q(0)
    r,a = divmod(answer,81)
    k,t = selected[r]
    p,m = _leaf(s,t,a,x[k],y[k])
    before = prod(_rest(s,t,x[h],y[h]) for h,t in selected[:r])
    after = prod(_rest(s,t,x[h],y[h]) for h,t in selected[r+1:])
    delta = int(all(x[h]==y[h] for h,_ in selected[r+1:]))
    return before*(p/121*after + m/120*(delta-after))


def test():
    import selection as g
    import tiles as t
    def component(mat,i,j):
        raw,den = g.resolve(mat)
        return Q(raw[i*81+j],den)
    tr=tuple(g.CHILDREN[(j*j + 3*j + 1) % 10] for j in range(40))
    q=g.validate([(k,tr if k%4==0 else ((0,1,4),)*40) for k in range(0,241,2)])
    tested=nonzero=off=0
    for side,s in [(t.ALICE,False),(t.BOB,True)]:
        for a in [0,80,81*61+12,81*119+40,9800]:
            terms=list(g.terms(side,q,a))
            hit = q[a//81][0]
            for change in (None,hit,0,240,1):
                x = tuple((11*k+1)%3 for k in range(241))
                y = tuple(i+int(k==change) for k,i in enumerate(x))
                actual=entry(s,q,a,x,y)
                expanded=sum(sign*prod(component(z,x[k],y[k]) for k,z in enumerate(mats))
                             for sign,mats in terms)
                if actual!=expanded or (x==y and not 0<=actual<=1):
                    raise ArithmeticError("matrix entry mismatch")
                if change==1 and actual!=0:
                    raise ArithmeticError("missing identity at an unselected block")
                tested += 1
                nonzero += actual!=0
                off += actual!=0 and x!=y
    if not off:
        raise ArithmeticError("no nonzero off-diagonal test")
    print(tested,"exact entry comparisons,",nonzero,"nonzero including",off,"off diagonal")


if __name__=="__main__":
    test()
