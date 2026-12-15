"""Small exhaustive sign ensembles for the direct coding appendix.
All tests here are numerical diagnostics, not proof inputs.
"""
import os
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[name]="1"
from itertools import product
import numpy as np
rng=np.random.default_rng(61369)
def rand(n,m):
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def isometry(n,m):
    return np.linalg.qr(rand(n,m))[0]
def adj(x):
    return x.conj().T
def hs2(x):
    return np.vdot(x,x).real
def positive_sqrt(x):
    p,u=np.linalg.eigh(x)
    if p.min() < -1.e-10:raise ArithmeticError("non-positive matrix")
    return (u*np.sqrt(np.maximum(0,p)))@adj(u)
def require(q,*values):
    if not q: raise ArithmeticError(values)

def examine(theta,V,P,L,K):
    d=len(theta)
    W=[P@v for v in V[:L]]
    sq=positive_sqrt(theta)
    A=[w@sq for w in W]
    R=sum(a@adj(a) for a in A)
    M=np.array([[np.vdot(a,b) for b in A] for a in A])
    m=np.trace(R).real
    b=np.linalg.eigvalsh(R)[-1]
    require(abs(m-np.trace(M))<1.e-10 and m<=1+1.e-10)
    z=np.kron(np.eye(K),M)
    r=positive_sqrt(M)
    sr=np.kron(np.eye(K),r)
    Y=[sr[:,e::L] for e in range(L)]
    mean=np.zeros_like(z,dtype=complex)
    var=norm=ctot=best=0.
    N=2**(d*K)
    for sig in product((1,-1),repeat=d*K):
        T=sq@np.array(sig).reshape((d,K))
        X=np.column_stack([w@T[:,i] for i in range(K) for w in W])
        gram=adj(X)@X
        u,_,v=np.linalg.svd(X,full_matrices=False)
        D=adj(u@v)
        C=sum(adj(w)@adj(D)@y for w,y in zip(W,Y))
        require(np.linalg.norm(C,2)<=1+1.e-10)
        require(abs(np.trace(sr@D@X)-np.vdot(C,T))<1.e-9)
        fidelity=sum(abs(np.trace(D[j::L]@w@C)/K)**2 for j in range(L) for w in W)
        require(fidelity+1.e-10 >= (hs2(C)/K)**2 and fidelity<=1+1.e-10)
        best=max(best,fidelity)
        mean+=gram/N
        norm+=hs2(T)/N
        var+=hs2(gram-z)/N
        ctot+=hs2(C)/N
    require(np.linalg.norm(mean-z)<1.e-8 and abs(norm-K)<1.e-8)
    require(var<2*K**2*hs2(R)+1.e-8)
    rhs=max(0,2*m-1-np.sqrt(2*K*L*b))
    require(ctot/K+1.e-8>=rhs and best+1.e-8>=rhs**2)
    print(f"d={d} K={K} L={L} signs={N} mass={m:.6f} variance={var:.6f} "
          f"upper={2*K**2*hs2(R):.6f} fidelity_bound={rhs**2:.6f} best_branch={best:.6f}")

for d,B,E,L,K,rankP,rankT in [
        (2,3,4,2,2,1,1),(3,2,3,3,2,2,3),(4,7,2,1,2,6,4),(5,6,1,1,2,6,5)]:
    V=np.split(isometry(B*E,d),E,axis=0)
    basis=isometry(B,rankP)
    P=basis@adj(basis)
    a=rand(d,rankT)
    theta=a@adj(a)/hs2(a) if E!=1 else np.eye(d)/d
    examine(theta,V,P,L,K)
V=isometry(8,4)
examine(np.eye(4)/4,[np.sqrt(.99)*V,.1*V],np.eye(8),1,1)
print("Diagnostics passed, including singular inputs, discarded errors and positive bounds.")

def generation(F,T):
    # Order is signal then reference, with the target dimension K.
    d,K=T.shape
    require(abs(hs2(T)-1)<1.e-10)
    require(np.linalg.norm(sum(adj(f)@f for f in F)-np.eye(d))<1.e-10)
    z=np.array([np.trace(f@T) for f in F])
    s=hs2(z)
    v=np.eye(K).flatten()/np.sqrt(K)
    obs=sum(abs(np.vdot(v,np.kron(f,np.eye(K))@T.flatten()))**2 for f in F)
    require(abs(obs-s/K)<1.e-10 and obs<1+1.e-10)
    if s<1.e-23:return
    W=sum(q.conjugate()*f for q,f in zip(z,F))/np.sqrt(s)
    C=adj(W)
    E=np.eye(K)-adj(C)@C
    sq=positive_sqrt(E)
    enc=[C]+[np.eye(d,1)@b[None,:] for b in sq]
    require(np.linalg.norm(sum(adj(e)@e for e in enc)-np.eye(K))<1.e-8)
    single=sum(abs(np.trace(f@C)/K)**2 for f in F)
    full=sum(abs(np.trace(f@e)/K)**2 for f in F for e in enc)
    require(obs**2<=single+1.e-10 and single<=full+1.e-10 and full<=1+1.e-9)
    return obs,full

cases=0
for d in (1,2,3,7):
    for K in (1,2,3,8):
        # Isometric embedding or compression with extra environment rows.
        for g in (1+(d-1)//K, d+1):
            F=np.split(isometry(K*g,d),g,axis=0)
            for T in (rand(d,K),rand(d,1)@rand(1,K),np.eye(d,K)):
                generation(F,T/np.sqrt(hs2(T)))
                cases+=1
for K in (1,2,7):
    eye=np.eye(K)
    obs,full=generation([eye],eye/np.sqrt(K))
    require(abs(obs-1)<1.e-10 and abs(full-1)<1.e-10)
    if K>1:
        require(generation([eye],np.eye(K,1)@eye[1:2]) is None)
    # Equality at dimensions above the single-dimensional input capacity.
    obs,full=generation([np.eye(K,1)],np.eye(1,K))
    require(abs(obs-1/K)<1.e-10 and abs(full-1/K**2)<1.e-10)
print(f"Generation checks passed for {cases} rectangular tests and explicit equality and zero cases.")
