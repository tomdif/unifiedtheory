"""Finite Wilson Hessian matrix checks for localization, restriction and counting."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, eigvalsh
from scipy.spatial.transform import Rotation
from itertools import combinations
from wilson_spin_expansion_tests import exact, links, mul, dagger, quat

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_horizontal_spectrum_tests.json"


def skew(x):
    return np.cross(x,np.eye(3)).T


def hessian(U,S):
    d,m=U.shape[:2]
    R=Rotation.from_quat(np.roll(U,-1,axis=-1).reshape(-1,4)).as_matrix().reshape(d,m,3,3)
    H=np.zeros((3*d*m,3*d*m))
    D=np.zeros((3*d*m,3*m))
    unit=np.eye(3)
    block=lambda i,x:slice(3*(m*i+x),3*(m*i+x)+3)
    for x in range(m):
        for i in range(d):
            D[block(i,x),block(0,x)]+=unit
            D[block(i,x),block(0,S[i,x])]-=R[i,x]
        for i,j in combinations(range(d),2):
            q=mul(mul(U[i,x],U[j,S[i,x]]),dagger(mul(U[j,x],U[i,S[j,x]])))
            a=[(block(i,S[j,x]),-R[j,x]),(block(j,x),-unit),
               (block(i,x),unit),(block(j,S[i,x]),R[i,x])]
            for u,(r,M) in enumerate(a):
                for v,(s,N) in enumerate(a):
                    H[r,s]+=M.T@(unit*q[0]+np.sign(u-v)*skew(q[1:]))@N
    return H,D.T


def spectrum(cnt):
    rng=np.random.default_rng(257515)
    for d,n in ((3,3),(3,4),(4,2)):
        m=n**d
        S=links(n,d)
        x=np.indices((n,)*d).reshape(d,-1).T
        for scale in (.04,.5):
            U=quat(rng.normal(size=(d,m,3))*scale)
            H,B=hessian(U,S)
            f=rng.normal(size=(d,m,3))
            h0,b0,c0=exact(U,f,S)
            z=f.ravel()
            assert abs(z@H@z-h0)<1.e-8
            assert np.linalg.norm(B@z-b0.ravel())<1.e-10
            cnt["independent_assembled_hessians"]+=1
            V=null_space(B)
            eig=eigvalsh(V.T@H@V)
            prev=None
            for tau in (1.,2.,10.,100.):
                W=H+tau*B.T@B
                levels=eigvalsh(W)
                assert np.max(levels[:len(eig)]-eig)<1.e-9
                if prev is not None:
                    assert np.min(levels-prev)>-1.e-9
                prev=levels
                cnt["penalized_vs_horizontal_levels"]+=len(eig)
                theta=(2*np.pi/n)*np.tile(np.repeat(x[:,0],3),d)
                C=np.stack((np.cos(theta),np.sin(theta)))
                M=W*(C.T@C-1.)
                diff=sum((a*z)@W@(a*z) for a in C)-z@W@z
                correction=-.5*np.sum(W*z[:,None]*z[None,:]*
                            sum((a[:,None]-a[None,:])**2 for a in C))
                assert abs(diff-correction)<1.e-8 and abs(diff-z@M@z)<1.e-8
                cnt["localization_identities"]+=1

def modes(cnt):
    for d in (3,4):
        # Assign a periodic cutoff to transverse Fourier vectors, then
        # differentiate the antisymmetric tensor. Derivatives commute.
        rng=np.random.default_rng(d)
        n=7
        S=links(n,d)
        T=np.argsort(S,axis=1)
        A=rng.normal(size=(d,d,n**d))
        A=(A-A.transpose(1,0,2))*rng.random(size=n**d)
        v=np.stack([sum(A[i,j]-A[i,j,T[j]] for j in range(d)) for i in range(d)])
        assert np.linalg.norm(sum(v[i]-v[i,T[i]] for i in range(d)))<1e-10
        cnt["discrete_divergence_free_curl_components"]+=n**d


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    spectrum(cnt)
    modes(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

