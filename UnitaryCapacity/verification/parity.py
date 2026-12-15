"""Adversarial parity states. Independent numerical checks, not proof inputs.

For a single generator Z^n the receiver has two parity sectors. In the
environment the two error labels e and e+Z^n form one rank-one block.
Its entropy is the entropy of the error cosets. Count words by the
numbers of identity and Z positions to avoid enormous matrices.
"""
from decimal import Decimal as D, localcontext
from math import comb

def check(q,*details):
    if not q:
        raise ArithmeticError(details)

def receiver_loss(bias):
    if bias==1:
        return D(2).ln()
    return ((1+bias)*(1+bias).ln()+(1-bias)*(1-bias).ln())/2

def coset_gain(n,t):
    # Total isotropic error t. Count both orderings of each paired word.
    a=1-t
    b=t/3
    flips=2*b
    ratio=a/b
    w=[(1+ratio**j).ln() for j in range(-n,n+1)]
    result=mass=D(0)
    for i in range(n+1):
        for z in range(n-i+1):
            f=n-i-z
            count=comb(n,i)*comb(n-i,z)
            p=count*a**i*b**z*flips**f
            mass+=p
            result+=p*w[n+z-i]
    check(abs(mass-1)<D('1e-134'),mass)
    return result

def gap(n,t):
    eta=1-4*t/3
    q=2*((1-t)*t/3).sqrt()+2*t/3
    loss=receiver_loss(eta**n)
    gain=coset_gain(n,t)
    # log(1+x) <= sqrt(x), summed against word probabilities.
    check(0<=gain<=q**n,gain)
    check((eta**(2*n))/2<=loss<=eta**(2*n),loss)
    return loss-gain

def enumerate_small(n,t):
    # Direct enumeration in the label group, without multiplicity formulas.
    from itertools import product
    prob=[1-t,t/3,t/3,t/3]
    def entropy(row):
        return -sum(x*x.ln() for x in row if x)
    cosets={}
    y=[D(0),D(0)]
    for w in product(range(4),repeat=n):
        v=tuple(i^3 for i in w)
        p=D(1)
        for i in w:p*=prob[i]
        key=min(w,v)
        cosets[key]=cosets.get(key,D(0))+p
        y[sum(i in (1,2) for i in w)%2]+=p
    code=(n-1)*D(2).ln()+entropy(y)-entropy(cosets.values())
    return n*(D(2).ln()-entropy(prob))-code

def main():
    print("Decimal diagnostics in nats, not a bound certificate")
    t=D(1)/200
    eta=1-4*t/3
    for n in [1,2,3,4,5,6,8,12,16,24,32,48]:
        x=gap(n,t)
        if n<=6:
            check(abs(x-enumerate_small(n,t))<D("1e-129"),n)
        check(0<x<=eta**(2*n),n,x)
        print("total p=.005 n=%4d  loss %.13e  theorem bound %.13e"%(n,x,eta**(2*n)))
    q=2*((1-t)*t/3).sqrt()+2*t/3
    for n in [256,1024,4096,8192]:
        a=eta**n
        y=receiver_loss(a)
        check(0<a*a/2-q**n<=y<=a*a,n)
        print("n=%4d  receiver loss %.13e  paired term below 10^%d  bound %.13e"%
              (n,y,(q**n).adjusted()+1,a*a))
    # Outside the asserted interval a parity constraint can beat hashing.
    t=D(188)/1000
    rate=D(2).ln()+(1-t)*(1-t).ln()+t*(t/3).ln()
    check(rate>0,rate)
    nn=[2,5,10,20,40,64,80]
    results=[gap(n,t) for n in nn]
    check(abs(results[1]-enumerate_small(nn[1],t))<D("1e-129"))
    check(min(results)<0,max(results),min(results))
    for n,x in zip(nn,results):
        print("high-noise control total p=.188 n=%d  hashing minus code %.12e"%(n,x))
    print("Here hashing is positive. No comparison with the optimized single-use value is inferred.")

if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=155
        main()
