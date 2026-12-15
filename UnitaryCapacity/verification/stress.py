"""Adversarial diagnostics. Requires NumPy. No theorem relies on these floats."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
from itertools import product
from decimal import Decimal as D, localcontext
from pathlib import Path
import numpy as np
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"certificate"))
import replay as path

rng=np.random.default_rng(17129)
P=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])])
dag=lambda x: x.conj().T
tn=lambda a,b:np.kron(a,b)
def normal(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def state(d,k):
    x=normal(d,k)
    y=x@dag(x)
    return y/np.trace(y)
def check(x,*msg):
    if not x: raise ArithmeticError(msg)
def S(x):
    w=np.linalg.eigvalsh((x+dag(x))/2)
    check(w.min()>-1e-11,w.min())
    w=w[w>0]
    return -w@np.log(w)
def channel(E,x):
    return (sum(e@x@dag(e) for e in E),
            np.array([[np.trace(e@x@dag(f)) for f in E] for e in E]))
def ic(E,x):
    B,C=channel(E,x)
    return S(B)-S(C)
def basis(d):
    F=[np.eye(d)/np.sqrt(d)]
    for i in range(1,d):
        diag=np.zeros(d)
        diag[:i]=1
        diag[i]=-i
        F.append(np.diag(diag)/np.sqrt(i*(i+1)))
        for j in range(i):
            A=np.zeros((d,d))
            A[i,j]=1/np.sqrt(2)
            F.extend([A+A.T,1j*(A-A.T)])
    return np.array(F)
def gram_test(E,theta):
    # Rotate to a support basis before division. Rank here is the known minimal rank.
    d=len(theta)
    s,W=np.linalg.eigh(channel(E,theta)[1])
    check(min(s)>0,min(s))
    E=np.einsum('ij,jkl->ikl',dag(W),E)
    F=basis(d)
    m=d*d-1
    z,a,b,w,e=.59666,.13128,.13549,.261,.07599
    gamma=.25/np.sqrt(m)
    Id=np.eye(d)
    R=[theta]+[f/gamma for f in F[1:]]
    A=[Id]+[gamma*(f-Id*np.trace(f@theta)) for f in F[1:]]
    dual=np.array([[np.trace(q@r) for r in R] for q in A])
    check(np.max(np.abs(dual-np.eye(m+1)))<1e-12)
    X=np.array([sum(dag(g)@f@g for g in E) for f in F]).reshape(-1,d*d)
    V=[Id]+[np.einsum('p,pjk->jk',np.linalg.solve(X.T,z*q.flatten()),F) for q in A[1:]]
    for q,Vq in zip(A[1:],V[1:]):
        check(np.linalg.norm(sum(dag(g)@Vq@g for g in E)-z*q)<1e-13)
    # Construct the maps directly. Explicit projection on sqrt(s).
    Xi=[]
    for r,t in product(R,V):
        J=np.array([[np.trace(t@g@r@dag(l)) for l in E] for g in E])
        J/=np.outer(s,s)**.25
        J-=np.diag(np.sqrt(s))*np.dot(np.diag(J),np.sqrt(s))
        Xi.append(J.flatten())
    Y=np.stack(Xi)[1:]
    K=Y@dag(Y)
    check(np.abs(K.imag).max()<1e-10,s,np.abs(K.imag).max(),np.abs(K).max())
    K=K.real
    ext=np.zeros_like(K)
    ix=lambda i,j:i*(m+1)+j-1
    t=(m-1)*z*z/(w*(e+(m-1)*z*z))
    for i in range(1,m+1):
        ext[ix(i,i),ix(i,i)]=e
        loc=[ix(0,i),ix(i,0)]
        ext[np.ix_(loc,loc)]=np.array([[w,b],[b,a]])-t*np.outer([w,b],[w,b])
        for j in range(1,m+1):
            if i!=j:ext[ix(i,j),ix(i,j)]=a*w-b*b
    return np.linalg.eigvalsh(ext-K)[0],np.linalg.eigvalsh(K)[-1],s[0]
def ball():
    # Unitary, rank jumps, several equal and highly unequal error weights,
    # a nonunital rank-two perturbation and mixtures with a random low-rank map.
    for d in [2,3,4]:
        rad=1e-10*d**(-14)
        eye=np.eye(d)
        cases=[[eye]]
        for step in (rad,rad*1e-12,rad*1e-48):
            A=eye.copy()
            A[-1,-1]=np.sqrt(1-step)
            B=np.zeros_like(eye)
            B[0,-1]=np.sqrt(step)
            cases.append([A,B])
        for k in range(1,min(d*d,6)):
            V=np.linalg.qr(normal(d*k,d))[0].reshape(k,d,d)
            cases.append([np.sqrt(1-rad)*eye]+list(np.sqrt(rad)*V))
        if d==2:
            for r in (1,1e-10,1e-38):
                t=rad/3
                cases.append([np.sqrt(1-t*(2+r))*eye,np.sqrt(t)*P[1],np.sqrt(t)*P[2],np.sqrt(t*r)*P[3]])
        out=[gram_test(E,theta) for E in cases for theta in (eye/d,(eye/d+state(d,1))/2)]
        gap,op,s=map(np.array,zip(*out))
        print("frame",d,len(out),"min D-K %.6g max K %.6g min s %.4g"%(min(gap),max(op),min(s)))
        check(min(gap)>0)
    # Resolve a small nonunital shift whose information gain is below binary64 accuracy.
    with localcontext() as ctx:
        ctx.prec=90
        g=D(1)/10**10/2**14/4
        def slope(t):
            return (1-g)*((1-(1-g)*t)/((1-g)*t)).ln()-g*((1-g*t)/(g*t)).ln()
        x=D('0.5')
        a,b=D('0.49'),x
        check(slope(a)>0>slope(b))
        for _ in range(200):
            mid=(a+b)/2
            if slope(mid)>0:a=mid
            else:b=mid
        print("amplitude damping g",g,"diagonal stationary shift %.10g"%float((a+b)/2-x))
def paulis(p):
    row=np.r_[1-sum(p),p]
    return [np.sqrt(x)*f for x,f in zip(row,P)]
def detailed(E,F,rho,h,signs,Z):
    # Evaluate the full joint test and trace functional directly.
    U=np.einsum('ab,aij,bkl->ikjl',h,Z[0],Z[1]).reshape(4,4)/64
    check(np.linalg.eigvalsh(U)[0]>0)
    inv=np.linalg.inv(U)
    cost=np.trace(inv@inv).real/4
    H=[tn(a,b) for a,b in product(E,F)]
    J=0
    for a,b in product(H,H):
        prob=np.linalg.norm(a)*np.linalg.norm(b)/4
        if prob>0:J+=abs(np.trace(rho@a@U@b))**2/prob
    return J,cost
def two_qubit():
    H,_,_=path.read(Path(__file__).resolve().parents[1]/"certificate/pauli_path.txt")
    labels=path.A
    signs=np.array([[path.sign(a,y) for a in labels] for y in path.D])
    transform=np.array([[path.sign(b,y) for b in path.D] for y in path.D])/8
    prodP=np.array([[tn(a,b) for b in P] for a in P])
    Glist=[]
    for a in path.I:
        for x in np.linspace(0.,1.,9,endpoint=False).tolist()+([1.] if a==3 else []):
            beta=(1-x)*float(path.v[a])+x*float(path.v[a+1])
            t=(beta**2-float(path.v[a])**2)/(float(path.v[a+1])**2-float(path.v[a])**2)
            mat=np.zeros((32,32))
            for (d,i,j),w in H[a].items():
                term=((1-t)*float(w)+t*float(H[a+1][d,i,j]))/beta**path.degree(d,i,j)
                mat[i*8+(d^labels[i]),j*8+(d^labels[j])]=term
            Glist.append((beta,mat))
    test=np.array([1,0,0,1j])/np.sqrt(2)
    near=np.outer(test,test.conj())
    states=[near,np.eye(4)/4,(1-1e-6)*np.eye(4)/4+1e-6*near,
            np.diag([.5,0,0,.5]),np.diag([1.,0,0,0])]
    states+=[state(4,r) for r in (1,2,3,4) for _ in range(3)]
    cases=list(product([0,1/600],repeat=3))+[rng.uniform(0,1/600,3) for _ in range(5)]
    statistics=[]
    for rho in states:
        r=np.einsum('ij,abji->ab',rho,prodP).real
        seq=[]
        for beta,G in Glist:
            W=signs*np.array([1]+[beta*float(path.u)]*3)
            h=(W@r@W.T)**(-.5)
            if not seq:h0=h
            coeff=transform@h@transform.T
            c=tn(r,coeff)
            seq.append(np.sum(c*(G@c@G.T)))
        check(abs(seq[-1]-1)<1e-11 and min(np.diff(seq))>-1e-11,seq)
        for idx,x in enumerate(cases):
            y=cases[-idx-1]
            E,F=paulis(x),paulis(y)
            Z=[]
            for ch in [x,y]:
                a=np.r_[1,float(path.z)/(1-2*(sum(ch)-np.array(ch)))]
                Z.append(np.einsum('yi,ijk->yjk',signs*a,P))
            J,cost=detailed(E,F,rho,h0,signs,Z)
            diff=ic([tn(a,b) for a,b in product(E,F)],rho)-ic(E,np.eye(2)/2)-ic(F,np.eye(2)/2)
            check(J<seq[0]+1e-11 and cost<1+1e-11 and diff<1e-11,J,seq[0],cost,diff)
            statistics.append([J-seq[0],cost-1,diff,min(np.diff(seq))])
    print("correlated two-site tests",len(statistics),"largest excesses (J-J0,cost-1,Ic-I*)",
          np.max(statistics,axis=0)[:3],"min path increment",np.min(statistics,axis=0)[3])
def outside():
    # Negative control beyond hashing, bit-repetition mixture in 5 qubits.
    # The rank-two mixture is purified by a reference qubit.
    t=.19
    E=paulis([t/3]*3)
    n=5
    y=np.zeros((2**n,2**n),complex)
    z=np.zeros((2**(n+1),2**(n+1)),complex)
    for err in product(E,repeat=n):
        a=b=np.ones(1)
        for e in err:
            a=tn(a,e[:,0]);b=tn(b,e[:,1])
        y+=(np.outer(a,a.conj())+np.outer(b,b.conj()))/2
        f=np.r_[a,b]
        z+=np.outer(f,f.conj())/2
    val=(S(y)-S(z))/np.log(2)/n
    base=ic(E,np.eye(2)/2)/np.log(2)
    check(val>0>base,val,base)
    print("negative control total error .19: 5-copy rate %.9g, hashing %.9g bits"%(val,base))

if __name__=="__main__":
    print("Numerical diagnostics only. NumPy",np.__version__)
    ball()
    two_qubit()
    outside()
