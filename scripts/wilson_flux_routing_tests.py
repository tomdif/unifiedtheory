"""Exact integer path divergences, weighted routing and folded four-dimensional inverse."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_tree_current_tests import adjoint

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_flux_routing_tests.json"

def sites(shape):
    return list(product(*(range(n) for n in shape)))


def positive_edges(shape):
    for x in sites(shape):
        for j,n in enumerate(shape):
            if x[j]<n-1:
                y=list(x)
                y[j]+=1
                yield x,tuple(y)


def digital(z,y):
    m=max(abs(a-b) for a,b in zip(y,z))
    v=z
    for j in range(1,m+1):
        for i,(a,b) in enumerate(zip(z,y)):
            q=a+(2*j*(b-a)+m)//(2*m)
            if q!=v[i]:
                w=list(v)
                w[i]=q
                assert abs(w[i]-v[i])==1
                yield v,tuple(w)
                v=tuple(w)
    assert v==y


def flux(shape,rng,exact,cnt):
    L=min(shape)
    V=sites(shape)
    E=list(positive_edges(shape))
    ip={x:i for i,x in enumerate(V)}
    ie={e:i for i,e in enumerate(E)}
    n=len(V)
    d=np.int64 if exact else float
    def rot():
        if exact:
            a=np.eye(3,dtype=d)[rng.permutation(3)]
            a[0]*=int(np.linalg.det(a))
            return a
        q=rng.normal(size=4)
        return adjoint(q/np.linalg.norm(q))
    R=np.array([rot() for e in E],dtype=d)
    M=rng.integers(-1,2,(n,3,3)).astype(d)
    M=M+M.transpose(0,2,1)
    A=np.zeros((len(E),n,3,3),dtype=d)
    B=np.zeros((n,n,3,3),dtype=d)
    for z in V:
        i=ip[z]
        for y in V:
            D=M[i].copy()
            length=0
            for v,w in digital(z,y):
                if w>v:
                    j=ie[v,w]
                    A[j,i]+=D
                    D=R[j].T@D@R[j]
                else:
                    j=ie[w,v]
                    D=R[j]@D@R[j].T
                    A[j,i]-=D
                length+=1
            assert length==sum(abs(a-b) for a,b in zip(y,z))
            B[ip[y],i]=D
            cnt["digital_paths"]+=1
    W=B.copy()
    for j,(x,y) in enumerate(E):
        W[ip[x]]+=A[j]
        W[ip[y]]-=R[j].T@A[j]@R[j]
    idx=np.arange(n)
    W[idx,idx]-=n*M
    if exact:
        assert not np.any(W)
        cnt["integer_matrix_blocks"]+=n*n
    else:
        assert np.max(np.abs(W))<1.e-10
        cnt["orthogonal_matrix_blocks"]+=n*n
    A=A/n
    B=B*(L/n)
    f=rng.normal(size=(n,3))
    a=rng.normal(size=n)
    Vform=np.einsum("xi,xij,xj,x->",f,M,f,a)
    Q=np.sum(np.einsum("xyij,y->xij",B,a)**2,axis=(1,2))
    D=np.sum(f*f)/(L**2)
    for j,(x,y) in enumerate(E):
        q=np.sum(np.einsum("yij,y->ij",A[j],a)**2)
        Q[ip[x]]+=q
        Q[ip[y]]+=q
        D+=np.sum((f[ip[x]]-R[j]@f[ip[y]])**2)
    for eps in np.geomspace(0.01,1,21):
        assert abs(Vform)<=eps*D+np.sum(f**2*Q[:,None])/(2*eps)+1.e-10
        cnt["young_form_tests"]+=1
    for x in (V[0],V[n//2],V[-1]):
        g=(1+np.linalg.norm(np.array(V)-x,axis=1))**-2
        h=np.array([g[ip[u]]+g[ip[v]] for u,v in E])
        s=np.r_[g,h]
        C=np.concatenate([B,A])
        G=np.einsum("z,zxij,zyij->xy",s,C,C,optimize=True)
        assert np.isclose(a@G@a,g@Q)
        assert np.trace(G)<500*g.sum()
        vals=np.linalg.eigvalsh(G)
        assert vals[0]>-1.e-10 and vals[-1]<500
        cnt["weighted_operator_tests"]+=1


def green(shape,rng,cnt):
    L=min(shape)
    V=sites(shape)
    n=len(V)
    D=np.zeros((n,n))
    ip={x:i for i,x in enumerate(V)}
    for x,y in positive_edges(shape):
        i,j=ip[x],ip[y]
        D[i,i]+=1
        D[j,j]+=1
        D[i,j]-=1
        D[j,i]-=1
    H=D+np.eye(n)/L**2
    G=np.linalg.inv(H)
    a=np.meshgrid(*(np.arange(2*k) for k in shape),indexing="ij")
    symbol=L**(-2)+sum(2-2*np.cos(np.pi*j/k) for j,k in zip(a,shape))
    F=np.fft.ifftn(1/symbol).real
    coords=np.array(V,dtype=int)
    folded=np.zeros_like(G)
    for signs in product([1,-1],repeat=4):
        y=np.where(np.array(signs)>0,coords,-1-coords)
        folded+=F[tuple((coords[:,j,None]-y[None,:,j])%(2*shape[j]) for j in range(4))]
    assert np.max(np.abs(G-folded))<2.e-12
    assert np.min(G)>0 and np.max(abs(G.sum(axis=1)-L*L))<2.e-12
    assert np.max(abs(folded@H-np.eye(n)))<2.e-12
    cnt["folded_green_entries"]+=n*n
    for trial in range(4):
        q=np.exp(rng.uniform(-10,2,size=n))
        threshold=np.max(G@q)
        assert np.linalg.eigvalsh(threshold*H-np.diag(q))[0]>-1.e-10
        cnt["nonnegative_potentials"]+=1
    # Keeping only the identity image changes the boundary rows.
    if L>=2:
        assert np.max(abs(G[0,0]-F[(0,)*4]))>0.01
        cnt["no_reflection_controls"]+=1


def tests(cnt):
    rng=np.random.default_rng(11558)
    for exact in (True,False):
        for shape in [(1,1,1),(2,2,3),(3,4,5),(4,4,4),(5,5,5)]:
            flux(shape,rng,exact,cnt)
    for shape in [(1,1,1,1),(1,1,2,2),(2,2,2,2),(2,3,4,2),(3,3,4,5),(4,4,4,4),(4,5,6,4)]:
        green(shape,rng,cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite integer and floating point tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

