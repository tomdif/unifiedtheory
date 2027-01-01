"""Check the projected rows and dispersion in finite positive Gaussian examples."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cylinder_rank_checks.json"


def check_paths(cnt):
    for n in (2,3,4,8,13):
        for r in (F(1,17),F(1,3),F(3,4),F(37,38)):
            cov=np.array([[r**abs(i-j) for j in range(n)] for i in range(n)],dtype=object)
            M=np.zeros((n,n),dtype=object)
            for j in range(n):
                M[j,j]=(1+(r*r if 0<j<n-1 else 0))/(1-r*r)
            for j in range(n-1):
                M[j,j+1]=M[j+1,j]=-r/(1-r*r)
            assert np.array_equal(cov@M,np.eye(n,dtype=int))
            cnt['exact_inverse_entries']+=n*n
            charge=2*(n-1)*r/(1-r*r)
            assert M.sum()/charge==(1-r)**2/(2*r)+(1-r*r)/(2*r*(n-1))
            cnt['constant_vector_ratios']+=1
            a=np.pi/(n+1)
            u=np.sin(a*np.arange(1,n+1))
            cost=2*float(r/(1-r*r))*(u[:-1]@u[1:])
            assert u@M.astype(float)@u/cost < float((1+r*r)/(2*r))/np.cos(a)-1+1e-12
            cnt['sine_ratios']+=1
            # The scalar linear modes diagonalize the Gaussian Langevin generator.
            lam=np.linalg.eigvalsh(M.astype(float))[0]
            J=float((1 if n==2 else 2)*r/(1-r*r))
            assert lam<=J*float(M.sum()/charge)+1e-11
            if n==2:
                assert abs(lam-J*float(M.sum()/charge))<1e-11
            cnt['path_linear_minima']+=1


def check_projection(cnt,rng):
    for size in (3,5,8,16):
        grid=np.arange(size)/2
        for k in range(20):
            X=rng.normal(size=(size,size))
            C=X@X.T+np.eye(size)
            Q=np.linalg.inv(C)
            # First/last are free, the middle is hidden from the projection.
            v=rng.normal(size=size)
            vis=np.arange(size)%2==0
            v[~vis]=0.
            w=C@v
            g=Q*w[None,:]
            assert np.allclose(g.sum(axis=1),v)
            h=np.zeros_like(g)
            h[vis]=np.linalg.solve(C[np.ix_(vis,vis)],(C@g)[vis])
            rest=g-h
            assert np.allclose(rest.sum(axis=1),0)
            dist=(grid[:,None]-grid)**2
            def A(B):
                return -np.sum(dist*(B.T@C@B))/2
            assert np.allclose(A(g),A(h)+(rest@grid)@C@(rest@grid))
            assert A(g)<=np.sum(dist*np.abs(Q*w[:,None]*w))/2+1e-10
            cnt['residual_projections']+=1


def ring(cnt,rng):
    # A hidden degree of freedom makes the row projection strict.
    for m in (4,5,7,13,22):
        k=np.arange(m)
        for b in (.08,.7,4.5):
            R=np.diag([b,.55*b,.9*b,.3*b])
            M=rng.normal(size=(4,4))
            H=M.T@M+.05*np.eye(4)
            U=rng.normal(size=(4,2))
            C=[]; W=[]
            for phi in 2*np.pi*k/m:
                Q=H+2*(1-np.cos(phi))*R
                cov=np.linalg.inv(Q)
                G=np.linalg.inv(U.T@cov@U)
                B=cov@U@G
                C.append(G)
                W.append(B.T@B)
            for i in k:
                for j in range(1,m//2+1):
                    beta=2*b*(1-np.cos(2*np.pi*j/m))
                    E=beta*W[i]+C[i]-(C[(i+j)%m]+C[(i-j)%m])/2
                    assert np.linalg.eigvalsh(E)[0]>=-1e-9
                    cnt['matrix_frequency_bounds']+=1
            r=.73
            M=1+r*r-2*r*np.cos(2*np.pi*k/m)
            Q=M/(1-r*r)
            for j in range(1,m//2+1):
                d=1-np.cos(2*np.pi*j/m)
                E=(np.roll(Q,j)+np.roll(Q,-j))/2-Q
                assert np.allclose(E,2*r*d*np.cos(2*np.pi*k/m)/(1-r*r))
                cnt['dispersion_equalities']+=m


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(861285)
    check_paths(cnt)
    check_projection(cnt,rng)
    ring(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite row and projection calculations only, no Wilson spectrum"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

