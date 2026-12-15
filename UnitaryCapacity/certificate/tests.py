"""Failure-injection tests for replay.py. Deliberately corrupt the in-memory data."""
from pathlib import Path
import replay as r
from fractions import Fraction as F
from math import comb
from itertools import product
from copy import deepcopy

def reject(name,fn):
    try:fn()
    except ValueError as exc:
        print(name,"rejected",str(exc)[:80])
        return
    raise AssertionError(name+" was accepted")

def test():
    H,ks,_=r.read(Path(__file__).with_name("pauli_path.txt"))
    P=r.Proof(None)
    bad=deepcopy(H)
    bad[0][0,0,0]-=F(1,10**8)
    reject("perturbed null direction",lambda:r.local(bad,ks,P))
    bad=deepcopy(H)
    bad[1][4,1,3]+=F(1,10**8)
    reject("asymmetry",lambda:r.local(bad,ks,P))
    reject("bias",lambda:r.local(H,[F(9,10)]+ks[1:],P))
    reject("derivative",lambda:r.local(H,[F(1,100)]+ks[1:],P))
    data,scale=r.power(H,3)
    poly=r.polynomial(data,0,1)
    poly[0][0][0][0]+=1
    reject("fake terminal",lambda:r.certify(P,poly,scale,3,0,1))
    # All 256 global intervals, all components, 9 distinct points for a degree-8 identity.
    tested=0
    for l in r.I:
        data,scale=r.power(H,l)
        for y,w in product(r.D,repeat=2):
            poly=r.polynomial(data,y,w)
            a,b=r.v[l:l+2]
            C=list(r.converted(poly,a,b))
            for j in range(9):
                # Integer arithmetic. Each M = c_r D^8 * (normalized Bernstein coefficient).
                n=r.lcm(a.denominator,b.denominator)
                x=((8-j)*a*n+j*b*n).numerator
                weights=[x**q*(8*n)**(8-q) for q in range(9)]
                coeff=[j**q*(8-j)**(8-q) for q in range(9)]
                for h,k,i in product(r.I,r.I,(0,1)):
                    lhs=sum(m[h][k][i]*v for m,v in zip(poly,weights))
                    rhs=sum(m[h][k][i]*v for (m,_),v in zip(C,coeff))
                    r.require(lhs==rhs,"Bernstein identity",l,y,w,j,h,k,i)
                    tested+=1
    print("Coefficient identity evaluations",tested)
if __name__=="__main__":
    test()
