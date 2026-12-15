"""Finite adversarial checks of the uniform bound (no proof input).
Arbitrary joint laws, without independence of outputs. Controlled singular limit."""
from decimal import Decimal as R,localcontext
from random import Random
def check(p):
    if not p:
        raise ArithmeticError('tilted remainder estimate failed')

rng=Random(712)
with localcontext() as c:
    c.prec=68
    c.Emin=-9999999;c.Emax=9999999
    worst=R(0); tests=0; points=0
    for d in [2,3,5,9]:
        for k in [1,2,d,d*d]:
            for a in [0,1,90,2000,300000]:
                z=[[R(rng.randrange(1,101))*(R(10)**(-(a*(j!=0)))) for j in range(k)] for i in range(d)]
                mass=sum(map(sum,z))
                w=[[v/mass for v in row] for row in z]
                p=list(map(sum,w));q=list(map(sum,zip(*w)))
                for s in map(R,['1e-13','.0001','.125','.49999999','.5']):
                    f=R(0)
                    for i in range(d):
                        for j in range(k):
                            x=(q[j].ln()-p[i].ln())
                            y=s*x
                            rem=y.exp()-1-y
                            check(rem>=-R('1e-60'))
                            check(min(p[i],q[j])*rem<=16*s*s)
                            f+=w[i][j]*rem
                            points+=1
                    ratio=f/(16*(d+k)*s*s)
                    check(ratio<=1)
                    worst=max(worst,ratio);tests+=1
    print("Two-marginal tilted remainder,",tests,"cases",points,"cells")
    print("Maximum sampled weighted bound fraction %.10g" % worst)
