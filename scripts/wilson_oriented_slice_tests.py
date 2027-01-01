"""Weighted Fourier flags and divergence in independent tilted angles."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
import mpmath as mp


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_oriented_slice_tests.json"


def one(r,d,cnt):
    # Orthonormalize the ordinary modes by increasing absolute frequency.
    # Gram matrix is the exact Bessel formula evaluated to high precision.
    R=mp.mpf(r)
    modes=[0]+[j for i in range(1,d+2) for j in [i,-i]]
    n=len(modes)
    b=[mp.besseli(j,R)/mp.besseli(0,R) for j in range(2*d+5)]
    def gram(shift):
        return mp.matrix([[b[abs(i-j-shift)] for j in modes] for i in modes])
    L=mp.cholesky(gram(0))
    C=L.T**-1
    D=L.T*mp.diag([1j*i for i in modes])*C
    H=R*C.T*(gram(1)+gram(-1))*C/2
    assert mp.norm(C.T*gram(0)*C-mp.eye(n))<mp.mpf("1e-55")
    tol=mp.mpf("1e-50")
    for m in range(1,2*d+2):
        assert mp.norm(D[m:,:m])<tol
        t=sum(H[i,i] for i in range(m))
        assert abs(mp.norm(D[:m,m:])**2-t)<tol
        assert -tol<=t<=R*m+tol
        cnt["commutator_traces"]+=1
    for j in range(1,d+1):
        k=2*j-1
        A=D[k:k+2,k:k+2]
        B=D[max(0,k-2):k,k:k+2]
        assert mp.norm(D[:max(k-2,0),k:k+2])<tol
        assert mp.svd(A,compute_uv=False)[0] <= j+mp.sqrt(2*j*R)+tol
        assert mp.svd(B,compute_uv=False)[0] <= mp.sqrt((2*j-1)*R)+tol
        assert abs(mp.det(A)-j*j)<tol and abs(A[0,0]+A[1,1])<tol
        cnt["weighted_degree_blocks"]+=1
    # Show that a block-preserving part need not be normal.
    if r>0:
        A=D[1:3,1:3]
        assert mp.norm(A*A.H-A.H*A)>mp.mpf("1e-12")
        cnt["nonnormal_tilts"]+=1

def divergence(r,s,cnt):
    t=np.arange(384)*2*np.pi/384
    x=t[:,None]
    y=t[None,:]
    w=np.exp(r*(np.cos(x-.7)-1)+s*(np.cos(y+.4)-1))
    w=w/w.sum()
    for a in [0,1,2]:
        for k in [1,3,8]:
            F=np.cos(k*x+a*y)
            G=np.sin((k+2)*x-3*y)
            Fx=-k*np.sin(k*x+a*y)
            Fy=-a*np.sin(k*x+a*y)
            Gx=(k+2)*np.cos((k+2)*x-3*y)
            Gy=-3*np.cos((k+2)*x-3*y)
            dF=Fx-r*np.sin(x-.7)*F
            dG=Gy-s*np.sin(y+.4)*G
            lhs=np.sum(w*(dF+dG)**2)
            rhs=np.sum(w*(Fx**2+Gy**2+2*Fy*Gx+r*np.cos(x-.7)*F**2+s*np.cos(y+.4)*G**2))
            assert abs(lhs-rhs)<1.e-9
            assert abs(np.sum(w*dF*dG)-np.sum(w*Fy*Gx))<1.e-10
            if not a:
                assert abs(np.sum(w*dF*dG))<1.e-10
                cnt["ordered_batches"]+=1
            cnt["divergence_identities"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    mp.mp.dps=125
    for r in [0,.25,2,8,32,128,600,2400]:
        one(r,8,cnt)
    for r,s in [(0,0),(.02,2),(7,4),(18,40),(130,.2)]:
        divergence(r,s,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

