"""Independent Pauli-path verifier. CPython 3.10+ stdlib. Works with -O.
No NumPy, floating-point numbers, realification, or elimination routines.
Read pauli_path.txt beside this file. Use --export DIR for complete evidence.
"""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
from math import comb, lcm
from hashlib import sha256
from pathlib import Path
import argparse, json

def require(test, *args):
    if not test:
        raise ValueError(args)

D = range(8)
I = range(4)
A = (0,1,2,4)
S = A[1:]
p = F(1,600)
z = F(2867,5000)
v = tuple(map(F, ("0.75","0.82","0.885","0.944","1")))
u = z*v[0]
R = F(408249,10**7)
def key(d,i,j):
    def o(t):
        return 0 if t==0 else (2 if d&A[t] else 1)
    return (d.bit_count(), *sorted([o(i),o(j)]), i==j)

def read(path):
    blob=path.read_bytes()
    rows=[[int(x) for x in s.split()] for s in blob.decode("ascii").splitlines()]
    require(len(rows)==4 and all(len(row)==21 for row in rows),"input shape")
    keys=list(dict.fromkeys(key(*q) for q in product(D,I,I)))
    require(len(keys)==22,"orbit count")
    def node(row):
        vals=dict(zip(keys,[F(1),u]+[F(x,10**8) for x in row[1:]],strict=True))
        return {(d,i,j):vals[key(d,i,j)] for d,i,j in product(D,I,I)}
    H=[node(row) for row in rows]
    w=(1,u,u,u)
    H.append({(d,i,j):w[i]*w[j] for d,i,j in product(D,I,I)})
    return H,[F(row[0],10**6) for row in rows],sha256(blob).hexdigest()

# Pauli action |b> -> i^phase |b xor flip>. The transpose of Y is -Y.
def action(i,b,transpose=False):
    return ((b,0),(1-b,0),(1-b,1+2*b+2*transpose),(b,2*b))[i]
def pauli_tensor(i,j):
    for col in I:
        a,alpha=action(i,col//2,True)
        b,beta=action(j,col%2)
        phase=(alpha+beta)%4
        yield (2*a+b,col,phase%2,1 if phase<2 else -1)
T={(i,j):list(pauli_tensor(i,j)) for i,j in product(I,I)}

def permutations_signed(m):
    for pi in permutations(range(m)):
        yield pi,(-1)**sum(pi[i]>pi[j] for i in range(m) for j in range(i+1,m))
perm={m:list(permutations_signed(m)) for m in range(1,5)}

# Each entry is an ordered pair of integers, the real part and imaginary part.
# Test Sylvester's criterion by direct Leibniz expansion on each leading corner.
def minors(M):
    n=len(M)
    for i,j in product(range(n),repeat=2):
        a,b=M[i][j]
        require(M[j][i]==[a,-b],"not Hermitian",i,j)
    ds=[]
    for m in range(1,n+1):
        a=b=0
        for pi,sgn in perm[m]:
            x,y=sgn,0
            for i,j in enumerate(pi):
                c,d=M[i][j]
                x,y=x*c-y*d,x*d+y*c
            a,b=a+x,b+y
        require(b==0,"nonreal determinant")
        ds.append(a)
    return ds

class Proof:
    def __init__(self,folder):
        self.count=Counter()
        self.sha=sha256()
        self.f=None
        if folder:
            folder.mkdir(exist_ok=True,parents=True)
            self.f=(folder/"matrices.jsonl").open("xb")
    def record(self,tag,index,M,dets,factor):
        obj=[tag,index,str(factor),M,dets]
        line=(json.dumps(obj,separators=(',',':'))+'\n').encode('ascii')
        self.sha.update(line)
        self.count[tag]+=1
        if self.f:self.f.write(line)
    def real(self,tag,index,Fij,zero=False):
        mat=[[F(Fij(i,j)) for j in I] for i in I]
        if zero:
            require(all(mat[i][0]==mat[0][i]==0 for i in I),"nonzero kernel",tag,index)
            mat=[row[1:] for row in mat[1:]]
        den=lcm(*(x.denominator for row in mat for x in row))
        M=[[[(den*x).numerator,0] for x in row] for row in mat]
        ds=minors(M)
        require(min(ds)>0,"minor",tag,index,ds)
        self.record(tag,index,M,ds,den)

def sq(v): return v*v
def physical(d,t):
    # Construct as a positive combination of squares of linear forms.
    def vector(*pairs):
        return [dict(pairs).get(i,F(0)) for i in I]
    terms=[]
    if d==0:
        terms.append((1,(1,z,z,z)))
        for i in I[1:]:
            terms.append((4*p,[t[j] if j and j!=i else 0 for j in I]))
    if d in S:
        i=A.index(d)
        for w,s in [(R,1),(p,-1)]:
            terms.append((2*w,vector((i,1),(0,s*t[i]))))
    if d.bit_count()==2:
        i,j=[i for i in I if d&A[i]]
        for w,s in [(R,-1),(p,1)]:
            terms.append((2*w,vector((i,t[j]),(j,s*t[i]))))
    return [[sum(w*b[i]*b[j] for w,b in terms) for j in I] for i in I]
def degree(d,i,j):
    return (d^A[i]).bit_count()+(d^A[j]).bit_count()
def sign(a,y):
    return (-1)**((a&y).bit_count())
def slope(H,l):
    return {key:(H[l+1][key]-H[l][key])/(v[l+1]**2-v[l]**2) for key in H[l]}

def local(H,ks,P):
    require(0<z and 0<1-4*p and 3*z**2<(1-4*p)**2 and R>0 and R**2>p,"frame")
    for corner,d in product(D,D):
        t=[0]+[z/(1-4*p) if corner&s else z for s in S]
        B=physical(d,t)
        P.real("channel",[corner,d],lambda i,j:H[0][d,i,j]/v[0]**degree(d,i,j)-B[i][j],d==0)
    for l,d in product(I,D):
        P.real("node",[l,d],lambda i,j:H[l][d,i,j])
    for l,k in enumerate(ks):
        x=u*v[l+1]
        require(v[l]<v[l+1] and 0<k<1 and 3*x*x<1 and
                (1-k*k)**2*(1-2*x*x)>x*x*(1+k*k)**2,"bias",l)
        c=k*k+2*k
        delta=slope(H,l)
        for a,d in product((l,l+1),D):
            def entry(i,j):
                common=(d^A[i])&(d^A[j])
                return delta[d,i,j]+c*sum(H[a][d^s,i,j] for s in S if s&common)
            P.real("derivative",[l,a,d],entry,d==0)

def power(H,l):
    # Clear one common denominator across all orbit coefficients.
    rate=slope(H,l)
    data=[]
    for (d,i,j),x in rate.items():
        m=6-degree(d,i,j)
        data.append((d,i,j,m,H[l][d,i,j]-x*v[l]**2,x))
    den=lcm(*(w.denominator for row in data for w in row[-2:]))
    return [(d,i,j,m,(b*den).numerator,(s*den).numerator) for d,i,j,m,b,s in data],den

def polynomial(data,y,w):
    C=[[[[0,0] for j in I] for i in I] for r in range(9)]
    for d,i,j,m,b,s in data:
        eps=sign(d^A[i],y)*sign(d^A[j],w)
        for row,col,part,ph in T[i,j]:
            C[m][row][col][part]+=b*eps*ph
            C[m+2][row][col][part]+=s*eps*ph
    return C

def converted(C,lo,hi):
    # Homogenize directly with beta = (lo + hi*t)/(1+t).
    # Column m expands (L+H*t)^m D^(8-m) (1+t)^(8-m).
    den=lcm(lo.denominator,hi.denominator)
    L=(lo*den).numerator
    H=(hi*den).numerator
    for r in range(9):
        weights=[sum(comb(m,a)*L**(m-a)*H**a*comb(8-m,r-a)
                     for a in range(max(0,r+m-8),min(m,r)+1))*den**(8-m) for m in range(9)]
        yield [[ [sum(c*x[i][j][part] for c,x in zip(weights,C)) for part in (0,1)] for j in I] for i in I],den**8*comb(8,r)

def certify(P,C,scale,l,y,w,path=''):
    dep=len(path)
    div=2**dep
    n=int(path or "0",2)
    step=(v[l+1]-v[l])/div
    lo,hi=v[l]+step*n,v[l]+step*(n+1)
    leaf=[]
    for r,(M,fac) in enumerate(converted(C,lo,hi)):
        if hi==1 and y!=w and r==8:
            require(all(m==[0,0] for row in M for m in row),"terminal matrix",y,w)
            ds=[0]*4
            tag="terminal-zero"
        else:
            ds=minors(M)
            if min(ds)<=0:
                require(dep<2,"failed at maximum depth",l,y,w,path,r,ds)
                certify(P,C,scale,l,y,w,path+'0')
                certify(P,C,scale,l,y,w,path+'1')
                return
            tag="Bernstein"
        leaf.append((tag,[l,y,w,path,r],M,ds,fac*scale))
    P.count["leaves"]+=1
    P.count[f"depth-{dep}"]+=1
    for row in leaf:P.record(*row)

def verify(file,folder=None):
    H,ks,digest=read(file)
    print("Input SHA-256",digest)
    P=Proof(folder)
    local(H,ks,P)
    print("Local tests",dict(P.count),"+ eight rank-one terminal blocks by construction")
    for l in I:
        base=P.count.copy()
        data,scale=power(H,l)
        for y,w in product(D,repeat=2):
            certify(P,polynomial(data,y,w),scale,l,y,w)
        print("Interval",v[l],v[l+1],dict(P.count-base),flush=True)
    require(P.count["terminal-zero"]==56,"incorrect endpoint count")
    require(P.count["Bernstein"]+56==9*P.count["leaves"],"incorrect leaf count")
    if P.f:P.f.close()
    print("Accepted",dict(P.count))
    print("Matrix stream SHA-256",P.sha.hexdigest())
    return P

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--export",type=Path,help="write the accepted matrices and principal minors")
    args=ap.parse_args()
    verify(Path(__file__).with_name("pauli_path.txt"),args.export)
