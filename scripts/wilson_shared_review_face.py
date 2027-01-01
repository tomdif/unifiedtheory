"""Discretized test of the face inequality (1) of WILSON_SHARED_TRANSFER.md (binary tetrahedral group). See WILSON_SHARED_REVIEW.md."""
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[v]="3"
import numpy as np, itertools, math, sys, time
from scipy.sparse.linalg import LinearOperator, eigsh
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
# binary tetrahedral group: 24 unit quaternions, a 5-design on S^3
G=[tuple(s*(1 if i==j else 0) for j in range(4)) for i in range(4) for s in (1,-1)]
G+=[tuple(x/2 for x in s) for s in itertools.product((1,-1),repeat=4)]
G=np.array(G,float);n=24
def mul(p,q):
    a,b,c,d=np.moveaxis(p,-1,0);e,f,g,h=np.moveaxis(q,-1,0)
    return np.stack([a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e],-1)
P2=mul(G[:,None,:],G[None,:,:])
conj=G*np.array([1,-1,-1,-1])
# Re(U1U2U3U4) = <U1U2 , conj(U3U4)>
Q2=P2*np.array([1,-1,-1,-1])
T=np.einsum('abx,cdx->abcd',P2,Q2)
def setup(b,H):
    E=b*T
    for i in range(4):
        sh=[1]*4;sh[i]=n;E=E+(G@H[i]).reshape(sh)
    w=np.exp(E-E.max());w/=w.sum();return np.sqrt(w)
def run(b,H,mu,al):
    s=setup(b,H);s2=s*s
    N=[s2.sum(axis=i,keepdims=True) for i in range(4)]
    def Pi(F,i): return F-s*((F*s).sum(axis=i,keepdims=True)/N[i])
    pairs=list(itertools.combinations(range(4),2));Qs=[]
    for i,j in pairs:
        o=[k for k in range(4) if k not in (i,j)]
        m=np.transpose(s,o+[i,j]).reshape(n*n,n,n)
        A=np.zeros((n*n,n*n,2*n))
        for a in range(n):
            A[:,:,a].reshape(n*n,n,n)[:,a,:]=m[:,a,:]
            A[:,:,n+a].reshape(n*n,n,n)[:,:,a]=m[:,:,a]
        A=A[:,:,:2*n-1]
        q=np.linalg.qr(A)[0]
        Qs.append(((o+[i,j]),q))
    def Aij(F,k):
        per,q=Qs[k]
        X=np.transpose(F,per).reshape(n*n,n*n,1)
        Y=X-q@(np.transpose(q,(0,2,1))@X)
        return np.transpose(Y.reshape(n,n,n,n),np.argsort(per))
    def Hop(F): return sum(Pi(F,i) for i in range(4))
    def op(f):
        F=f.reshape((n,)*4); h=Hop(F); r=Hop(h)-mu*h
        for k in range(6): r=r-2*al*Aij(F,k)
        return (r+5*s*(s*F).sum()).ravel()
    D=n**4
    ev=eigsh(LinearOperator((D,D),matvec=op,dtype=float),k=1,which='SA',tol=1e-5,maxiter=400)[0]
    return ev[0]
b=.835;t0=time.time()
def unit(): 
    v=rng.normal(size=4);return v/np.linalg.norm(v)
tests=[("zero fields",np.zeros((4,4)))]
e0=np.array([1.,0,0,0])
for r in (1.0,2.505): tests+= [(f"aligned {r}",np.array([r*e0]*4)),(f"frustrated {r}",np.array([r*e0]*3+[-r*e0]))]
tests+=[("one zero, rest max",np.array([0*e0]+[2.505*e0]*3)),("two zero",np.array([0*e0,0*e0,2.505*e0,2.505*e0])),("alt zero",np.array([0*e0,2.505*e0,0*e0,2.505*e0]))]
for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 6):
    tests.append(("random",np.array([rng.uniform(0,2.505)*unit() for _ in range(4)])))
worst=9
for name,H in tests:
    m=run(b,H,.736,.52); worst=min(worst,m)
    print(f"{name:22s} min eig of H^2-mu H-alpha sum A = {m:.5f}  [{time.time()-t0:.0f}s]",flush=True)
print("worst",worst,"PASS" if worst>-1e-4 else "FAIL")
