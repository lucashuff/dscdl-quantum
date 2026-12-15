"""Rational cross-check of the numerical slack quoted in the manuscript."""
from fractions import Fraction as F
from decimal import Decimal,localcontext

def check(label,x,y,strict=True):
    if not (x>y if strict else x==y):raise ArithmeticError(label,x,y)
    with localcontext() as ctx:
        ctx.prec=17
        print(f"{label:25} {Decimal(x.numerator)/x.denominator} {'>' if strict else '='} {y}")
z,v,a,b,d,e,k=map(F,(".59666",".84737",".13128",".13549",".261",".07599",".57304"))
q=v*v
u=v*z
w=z*z+e
L=u**2-a
M=u-v*b
c=k*k+2*k
f=(1-q)*u*u+q*e
check("Gram determinant",a*d-b*b,F(".0159065399"),False)
check("L",L,0)
check("M-L",M-L,0)
check("1-u-k^2(1+u)",1-u-k*k*(1+u),0)
check("opposite equal",q*(1-d)-f-L,F(".279"))
check("opposite opposite",q*(1-d)+f+L-2*M,F(".000048"))
check("same opposite left",q*(1+d-a-w),0)
check("same opposite right",2*(1-u*u),0)
def P(t):
    Q=q+(1-q)*t
    return Q*(1+a+t*L)+q*d+t*(1-q*d)+u**2+q*e*(1-t)-(1+Q)*(u+v*b+t*M)
check("same equal control 0",P(0),F(".244"))
check("same equal control 1",2*P(F(1,2))-(P(0)+P(1))/2,F(".404"))
check("same equal control 2",P(1),F(".488"))
check("derivative determinant",L*(1-q*d+c*(1-q))-M*M,F(".0000247"))
check("derivative scalar",c*(1-q)*a-q*e,F(".0000152"))
check("floor diagonal",e,F(1,125))
check("z^2",z*z,e)
check("floor pair",a*d-b*b,F(1,125))
l=d*e/(z*z)
check("floor singleton x",l/2,F(1,125))
check("floor singleton y",a-b*b/d-l*b*b/(d*d),F(1,125))
check("residual ratio",F(125*544,10**5),F(68,100),False)
check("radius slack",F(1)-F(125*544,10**5),0)
p=F(1,600)
r=F(".0408249")
zp=F(".5734")
check("Pauli root",r*r,p)
check("Pauli POVM",(1-4*p)**2,3*zp*zp)
check("amplitude example",F(1,10**10*2**14),3*F(1,2*10**15))
