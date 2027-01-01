"""Check ordered coarse paths and artificial-wall kernel sums on finite grids."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations
from wilson_second_price_checks import exp, inv, qmul

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_coarse_frame_checks.json"


def shift(x,i):
    y=list(x)
    y[i]+=1
    return tuple(y)


def diag(cnt,rng,n):
    pts=list(product(range(n),repeat=4))
    G={x:exp(rng.normal(size=3)) for x in pts}
    one=np.array([1.,0.,0.,0.])
    for t in (0.,.01,.1):
        H={(x,i):qmul(qmul(G[x],exp(t*rng.normal(size=3))),inv(G[shift(x,i)]))
           for x in pts for i in range(4) if x[i]+1<n}
        def walk(dirs):
            x=(0,)*4
            y=one
            for i in dirs:
                y=qmul(y,H[x,i])
                x=shift(x,i)
            return x,y
        def word(x):
            return [i for i,a in enumerate(x) for _ in range(a)]
        R={x:walk(word(x))[1] for x in pts}
        worst=0.
        for x in pts:
            for i,j in combinations(range(4),2):
                if x[i]==n-1 or x[j]==n-1:
                    continue
                a=qmul(H[x,i],H[shift(x,i),j])
                b=qmul(H[x,j],H[shift(x,j),i])
                worst=max(worst,np.linalg.norm(a-b))
                cnt['coarse_squares']+=1
        for (x,i),edge in H.items():
            path=word(x)+[i]
            y=shift(x,i)
            defect=np.linalg.norm(qmul(R[x],edge)-R[y])
            moves=sum(x[i+1:])
            assert defect<=moves*worst+3e-13
            assert moves<=3*(n-1)
            for a in range(moves):
                j=len(path)-1-a
                path[j-1],path[j]=path[j],path[j-1]
            assert path==word(y)
            cnt['sorted_last_steps']+=1
            if not t:
                assert defect<1e-13
                cnt['flat_gauge_controls']+=1
            A=qmul(R[x],G[x])
            B=qmul(R[y],G[y])
            h=(A+B)/2
            assert np.linalg.norm(h)>.25
            h=h/np.linalg.norm(h)
            assert np.linalg.norm(h-A)<=np.linalg.norm(B-A)+1e-13


def walls(cnt):
    # Build the full table of Chebyshev distances to the test center.
    # For each shell obtain exact weighted site counts by bincount.
    for n in [4,7,12,22]:
        pts=np.indices((n,)*4).reshape(4,-1).T
        L=np.log(2*n)
        for walls in [[],[0],[0,3],[1,2,5,6],list(range(8))]:
            rho=np.full(len(pts),n,dtype=int)
            for i in walls:
                val=pts[:,i//2] if i%2 else n-1-pts[:,i//2]
                rho=np.minimum(rho,1+val)
            side=rho==1
            for i in [0,n//2,n**2//3,n**4//4,
                      np.ravel_multi_index((n//2,)*4,(n,)*4)]:
                dist=np.max(abs(pts-pts[i]),axis=1)
                K=1./(1+np.arange(n))
                a=np.bincount(dist[side],minlength=n)
                b=np.bincount(dist,weights=1./rho,minlength=n)
                assert (a@K**4)*rho[i]<200
                assert a@K**3<200*L
                assert (b@K**4)*rho[i]<200*L
                assert b@K**3<200*L**2
                cnt['artificial_wall_sums']+=4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(9125)
    for n in (2,3,5):
        diag(cnt,rng,n)
    walls(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite noncommutative order and wall sums only, no uniform estimate from sampling"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

