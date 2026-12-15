"""A rational control test for the sign of a parity-code gain.

This separate arithmetic example is outside the low-noise box. The
test is not an input to the path certificate or any Lean declaration.
No floating-point function is called. Units are natural logarithms.
"""
from fractions import Fraction as F
from math import comb

S = 1 << 270
N = 96

def check(ok,*msg):
    if not ok:
        raise ArithmeticError(*msg)

def ceil_div(a,b):
    return -((-a)//b)

def mantissa(a,b):
    """Enclose S log(a/b), 1 <= a/b <= 2, by outward integer rounding."""
    check(b<=a<=2*b and b>0,a,b)
    u,v = a-b,a+b
    # z = (a-b)/(a+b) lies in [0,1/3].
    z0,z1 = u*S//v,ceil_div(u*S,v)
    lo=hi=0
    for k in range(N):
        lo+=2*z0//(2*k+1)
        hi+=ceil_div(2*z1,2*k+1)
        z0=z0*u*u//(v*v)
        z1=ceil_div(z1*u*u,v*v)
    # 2 sum_{k>=N} z^(2k+1)/(2k+1) <= 2 z^(2N+1) (9/8)/(2N+1).
    return lo,hi+ceil_div(18*z1,8*(2*N+1))

TWO=mantissa(2,1)

def log(x):
    check(x>0,x)
    a,b=x.numerator,x.denominator
    k=a.bit_length()-b.bit_length()
    if k<0:a<<=-k
    else:b<<=k
    if a<b:
        a*=2
        k-=1
    l,h=mantissa(a,b)
    kl,kh=(k*TWO[0],k*TWO[1]) if k>=0 else (k*TWO[1],k*TWO[0])
    return F(l+kl,S),F(h+kh,S)

def sum_logs(terms):
    l=h=F(0)
    for coeff,x in terms:
        a,b=log(x)
        l+=coeff*(a if coeff>=0 else b)
        h+=coeff*(b if coeff>=0 else a)
    check(h>=l and h-l<F(1,10**67),h-l)
    return l,h

def check_gain(n):
    p=F(47,250)        # total probability, 0.188
    a,b=1-p,p/3        # probabilities of I and of each of X,Y,Z
    eta=1-4*b
    beta=eta**n
    h0,h1=sum_logs([(1,F(2)),(a,a),(p,b)])
    check(F(3298,10**6)<h0<h1<F(3299,10**6),h0,h1)
    # Collect words by count(Z)-count(I); for each X or Y position
    # there are two choices that both have probability b.
    masses=[F(0)]*(2*n+1)
    for i in range(n+1):
        for z in range(n-i+1):
            f=n-i-z
            masses[n+z-i]+=comb(n,i)*comb(n-i,z)*a**i*b**z*(2*b)**f
    check(sum(masses)==1)
    # gain = mean log(1 + paired probability / probability)
    #        minus the binary relative entropy with bias beta.
    terms=[(q,1+(a/b)**(j-n)) for j,q in enumerate(masses)]
    terms += [(-(1+bias)/2,1+bias) for bias in [beta,-beta]]
    return sum_logs(terms)

if __name__=="__main__":
    check(log(F(1))==(0,0))
    lo,hi=check_gain(40)
    check(F(-194,10**14)<lo<=hi<F(-193,10**14),lo,hi)
    lo,hi=check_gain(64)
    check(F(2044,10**20)<lo<=hi<F(2045,10**20),lo,hi)
    print("Total error 47/250, one-use hashing strictly between .003298 and .003299 nats.")
    print("Total parity coherent information minus n times hashing, in nats")
    print("n=40   strictly between -1.94e-12 and -1.93e-12")
    print("n=64   strictly between  2.044e-17 and 2.045e-17")
    print("Integer enclosures passed. No optimized one-use upper bound used.")
