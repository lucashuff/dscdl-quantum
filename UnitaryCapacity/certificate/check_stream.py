"""Check the supplied matrix stream directly, without importing replay.

All arithmetic is exact. Evaluate the matrix polynomial directly at nine
points of *each leaf*. There is no coefficient conversion here. The
nonzero leading minors are checked by complex fraction-free elimination.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from pathlib import Path
import hashlib
import json

BASE = Path(__file__).resolve().parent
AXES = (0, 1, 2, 4)
I = range(4)
D = range(8)
V = (Q(3,4), Q(41,50), Q(177,200), Q(118,125), Q(1))
P = Q(1,600)
Z = Q(2867,5000)
U = V[0]*Z
R = Q(408249,10**7)
DEN = 32000
NODE = 10**10

def require(ok, *detail):
    if not ok:
        raise ValueError(detail)

def read_nodes():
    # The published orbit order is fixed by the 22-row manuscript table.
    keys = ("0001 0010 0111 0110 1001 1020 1010 1221 1120 1111 1110 "
            "2001 2020 2010 2221 2220 2120 2111 3001 3020 3221 3220").split()
    lines = (BASE/"pauli_path.txt").read_text(encoding="ascii").splitlines()
    require(len(lines)==4, "node count")
    nodes, constants = [], []
    for line in lines:
        k,*row = map(int,line.split())
        require(len(row)==20, "orbit count")
        constants.append(Q(k,10**6))
        table = dict(zip(keys, [1,U]+[Q(x,10**8) for x in row]))
        matrix = {}
        for d in D:
            colors = [0]+[2 if d&axis else 1 for axis in AXES[1:]]
            for i,j in product(I,I):
                a,b = sorted([colors[i],colors[j]])
                matrix[d,i,j] = Q(table[f"{d.bit_count()}{a}{b}{int(i==j)}"])
        nodes.append(matrix)
    nodes.append({(d,i,j): U**((i!=0)+(j!=0)) for d,i,j in product(D,I,I)})
    return nodes,constants

def clearing(x):
    require(x.denominator==1, "denominator",x)
    return x.numerator

def schur(entries,mins):
    # Upper-left determinants of a Hermitian matrix. At a nonzero
    # step p, (p M - vv*) / previous_pivot is an exact division.
    a = [[tuple(z) for z in row] for row in entries]
    n = len(a)
    require(len(mins)==n and all(len(r)==n for r in a), "shape")
    for i,j in product(range(n),repeat=2):
        x,y = a[i][j]
        require(type(x)==type(y)==int and a[j][i]==(x,-y), "Hermitian")
    previous = 1
    for k,want in enumerate(mins):
        p,b = a[k][k]
        require(type(want)==int and p==want and p>0 and b==0,"pivot",k,p,want)
        for i,j in product(range(k+1,n),repeat=2):
            x,y = a[i][j]
            u,v = a[i][k]
            r,s = a[k][j]
            q1,r1 = divmod(p*x-u*r+v*s,previous)
            q2,r2 = divmod(p*y-u*s-v*r,previous)
            require(r1==r2==0,"non-exact division",k)
            a[i][j] = (q1,q2)
        previous = p

def channel_form(d,t,x):
    if d==0:
        a = x[0]+Z*sum(x[1:])
        v = [t[i]*x[i] for i in range(1,4)]
        return a*a + 4*P*sum((sum(v)-w)**2 for w in v)
    axes = [i for i in I if d&AXES[i]]
    if len(axes)==1:
        i, = axes
        return 2*R*(x[i]+t[i]*x[0])**2+2*P*(x[i]-t[i]*x[0])**2
    if len(axes)==2:
        i,j = axes
        return 2*R*(t[j]*x[i]-t[i]*x[j])**2+2*P*(t[j]*x[i]+t[i]*x[j])**2
    return Q(0)

def real_inputs(check,nodes,ks):
    require(3*Z**2<(1-4*P)**2 and R**2>P,"physical constants")
    for label,d in product(D,D):
        t = [Z/(1-4*P) if label&x else Z for x in AXES]
        def entry(i,j):
            # Recover coefficients by polarizing scalar quadratic values.
            plus  = [int(i==k)+int(j==k) for k in I]
            minus = [int(i==k)-int(j==k) for k in I]
            b = (channel_form(d,t,plus)-channel_form(d,t,minus))/4
            degree = (d^AXES[i]).bit_count()+(d^AXES[j]).bit_count()
            return nodes[0][d,i,j]/V[0]**degree-b
        check("channel",(label,d),entry,d==0)
    for l,d in product(I,D):
        check("node",(l,d),lambda i,j:nodes[l][d,i,j],False)
    for l,k in enumerate(ks):
        x = V[l+1]*U
        require(0<k<1 and 3*x*x<1 and
                (1-k*k)**2*(1-2*x*x)>x*x*(1+k*k)**2,"bias",l)
        for a,d in product((l,l+1),D):
            def entry(i,j):
                deriv = (nodes[l+1][d,i,j]-nodes[l][d,i,j])/(V[l+1]**2-V[l]**2)
                common = (d^AXES[i])&(d^AXES[j])
                return deriv + (k*k+2*k)*sum(nodes[a][d-b,i,j] if d&b
                    else nodes[a][d+b,i,j] for b in AXES[1:] if common&b)
            check("derivative",(l,a,d),entry,d==0)

# Each Pauli action maps each basis column to one row and one phase.
# Phases are powers of i. Transposing the first Y adds phase 2.
def action(i,b,transposed):
    bit = b ^ int(i in (1,2))
    phase = (0,0,1+2*b+2*int(transposed),2*b)[i]
    return bit,phase

def terms(y,w):
    data = []
    for d,i,j in product(D,I,I):
        li,rj = d^AXES[i],d^AXES[j]
        degree = li.bit_count()+rj.bit_count()
        eps = 2*((li&y).bit_count()+(rj&w).bit_count())
        out = []
        for left,right in product(range(2),repeat=2):
            x,u = action(i,left,True)
            z,v = action(j,right,False)
            t = (u+v+eps)%4
            pos = 2*(4*(2*x+z)+2*left+right)+t%2
            out.append((pos,1 if t<2 else -1))
        data.append(((d,i,j),degree,out))
    return data

def direct(interval,n,modes,H):
    # n / DEN is beta. Interpolate at beta^2, then form beta^6 Theta.
    lo,hi = [clearing(x*DEN) for x in V[interval:interval+2]]
    weights = [n**(6-d)*DEN**d for d in range(7)]
    s = [0]*32
    for key,degree,out in modes:
        a = H[interval][key]
        b = H[interval+1][key]
        value = ((hi*hi-n*n)*a+(n*n-lo*lo)*b)*weights[degree]
        for pos,sign in out:
            s[pos] += value*sign
    return s, NODE*(hi*hi-lo*lo)*DEN**6

def partition(l,y,w):
    if (y^w).bit_count()==1:
        if l==0: return ("0","1")
        if l==1: return ("00","01","1")
    return ("",)

def parse_record(record,tag,key,n):
    # Never let a JSON floating point token or Boolean enter the integer
    # interpolation. This includes the all-zero endpoint and its minors.
    kind,indices,factor,entries,mins = json.loads(record)
    require(kind==tag and type(indices) is list and tuple(indices)==key and
            all(type(x) is type(y) for x,y in zip(indices,key)),
            "index",kind,indices,tag,key)
    require(type(factor) is str and factor.isascii() and factor.isdecimal(),"scale text")
    scale = int(factor)
    require(str(scale)==factor and scale>0,"scale")
    require(type(entries) is list and len(entries)==n and
            all(type(row) is list and len(row)==n for row in entries),"size",tag,key)
    require(all(type(z) is list and len(z)==2 and all(type(v) is int for v in z)
                for row in entries for z in row),"integer pair",key)
    require(type(mins) is list and len(mins)==n and
            all(type(v) is int for v in mins),"integer minors",key)
    if tag=="terminal-zero":
        require(entries==[[[0,0]]*4]*4 and mins==[0]*4, "terminal",key)
    else:
        schur(entries,mins)
    return entries,scale

def verify(source=None):
    nodes,ks = read_nodes()
    H = [{key:clearing(x*NODE) for key,x in block.items()} for block in nodes]
    if source is None:
        source = (BASE/"matrices.jsonl").read_bytes()
    stream = iter(source.splitlines())
    count = 0
    def get(tag,key,n):
        nonlocal count
        record = next(stream,None)
        require(record is not None,"missing",tag,key)
        result = parse_record(record,tag,key,n)
        count += 1
        return result

    def real_check(tag,idx,f,skip):
        if skip:
            require(all(f(0,i)==0==f(i,0) for i in I),"kernel",tag,idx)
        n = 4-int(skip)
        data,scale = get(tag,idx,n)
        for i,j in product(range(n),repeat=2):
            require([scale*f(i+skip,j+skip),0]==data[i][j],"local entry",tag,idx,i,j)
    real_inputs(real_check,nodes,ks)
    require(count==160,"local count")
    leaves = [0]*4
    for l,y,w in product(I,D,D):
        modes = terms(y,w)
        for path in partition(l,y,w):
            lo,hi = [clearing(z*DEN) for z in V[l:l+2]]
            for side in path:
                mid = clearing(Q(lo+hi,2))
                if side=="0": hi = mid
                else: lo = mid
            matrices = []
            factors = []
            for r in range(9):
                tag = "terminal-zero" if hi==DEN and y!=w and r==8 else "Bernstein"
                entries,factor = get(tag,(l,y,w,path,r),4)
                matrices.append([a for row in entries for z in row for a in z])
                factors.append(factor)
            common = lcm(*factors)
            for j in range(9):
                n = clearing(Q((8-j)*lo+j*hi,8))
                expected,den = direct(l,n,modes,H)
                coeffs = [comb(8,r)*j**r*(8-j)**(8-r)*(common//factors[r]) for r in range(9)]
                for k,vals in enumerate(zip(*matrices)):
                    total = sum(x*t for x,t in zip(vals,coeffs))
                    require(total*den==expected[k]*8**8*common,
                            "polynomial mismatch",l,y,w,path,j,k)
            leaves[l] += 1
    require(next(stream,None) is None and count==3112 and leaves==[88,112,64,64],"coverage")
    print("Verified",count,"matrix records, leaves",leaves)
    print("Direct real component equalities",sum(leaves)*9*32)
    print("Matrix stream SHA-256",hashlib.sha256(source).hexdigest())

if __name__=="__main__":
    verify()
