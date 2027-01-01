"""Exact finite exterior couplings, local score identities and conditional variance decompositions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_exchange_variation_tests.json"

def graph_tests(cnt):
    for n in [2,3,4,5]:
        E=[(j,j+1) for j in range(n-1)]
        V=range(n)
        Z=list(product(range(2),repeat=n))
        # Two parameters differing only at site zero.
        def one(z,a):
            return prod(2+(x==((a if i==0 else i)%2)) for i,x in enumerate(z))
        def factor(z,e):
            j,k=e
            return 3+int(z[j]==z[k])
        def weight(z,a):
            return one(z,a)*prod(factor(z,e) for e in E)
        def splits(z,w):
            total=0
            for bits in product(range(2),repeat=n-1):
                pieces=[factor(z,e)*factor(w,e)-9 if bit else 9 for bit,e in zip(bits,E)]
                c=prod(pieces)
                total+=c
                if c:
                    yield bits,c
            assert total==prod(factor(z,e)*factor(w,e) for e in E)
        def connected(bits,anchor):
            mask={anchor}
            for _ in V:
                for (j,k),bit in zip(E,bits):
                    if bit and (j in mask or k in mask):
                        mask.update((j,k))
            return mask
        def read(z):
            return sum((i+1)**2*t for i,t in enumerate(z))+5*prod(z)
        def splitperm(z,w,S):
            return tuple(w[j] if j in S else z[j] for j in V)
        def swap(z,w,S):
            return splitperm(z,w,S),splitperm(w,z,S)
        def piece(z,w,bits,a,d):
            return one(z,a)*one(w,d)*prod(factor(z,e)*factor(w,e)-9 if bit else 9
                                            for bit,e in zip(bits,E))
        totals=[sum(weight(z,a) for z in Z) for a in [0,1]]
        left,right=Counter(),Counter()
        cov=0
        for z,w in product(Z,repeat=2):
            for bits,c in splits(z,w):
                frozen=connected(bits,0)
                changed=set(V)-frozen
                u,v=swap(z,w,changed)
                mass=c*one(z,0)*one(w,1)
                assert piece(u,v,bits,0,1)==mass
                assert swap(u,v,changed)==(z,w)
                assert all(z[j]==v[j] for j in changed)
                left[z]+=mass
                right[v]+=mass
                cnt["different_data_swaps"]+=1
                anchor=n//2
                u,v=swap(z,w,connected(bits,anchor))
                same=c*one(z,0)*one(w,0)
                assert piece(u,v,bits,0,0)==same
                assert u[anchor]==w[anchor]
                cov+=same*z[anchor]*(read(z)-read(u))
                cnt["score_component_swaps"]+=1
                # Swapping without a frozen component need not preserve the mass.
                if piece(w,z,bits,0,1)!=mass:
                    cnt["unfrozen_failures"]+=1
        for z in Z:
            assert left[z]==weight(z,0)*totals[1]
            assert right[z]==weight(z,1)*totals[0]
            cnt["paired_marginal_atoms"]+=1
        target=sum(weight(z,0)*weight(w,0)*z[n//2]*(read(z)-read(w)) for z,w in product(Z,repeat=2))
        assert target==cov
        cnt["exact_score_covariances"]+=1
    assert cnt["unfrozen_failures"]>0


def channels(cnt):
    rng=np.random.default_rng(453525)
    for n in [2,3,5,7]:
        for _ in range(9):
            def row():
                v=[int(j) for j in rng.integers(1,15,size=n)]
                return np.array([Q(j,sum(v)) for j in v],dtype=object)
            def mean_sq(p,v):
                return sum(p*v*v)
            p=row()
            f=np.arange(n,dtype=object)**2-2
            f=f-p@f
            v=mean_sq(p,f)
            h=f.copy()
            m=p.copy()
            joint=np.diag(p)
            acc=0
            for j in range(1,10):
                K=np.vstack([row() for _ in range(n)])
                joint=joint@K
                mnext=m@K
                hnext=(h*m)@K/mnext
                assert np.array_equal(hnext,(f@joint)/mnext)
                e=mean_sq(m,h)-mean_sq(mnext,hnext)
                assert e==sum(m[x]*K[x,y]*(h[x]-hnext[y])**2 for x,y in product(range(n),repeat=2))
                assert e>=0
                acc+=e
                assert acc+mean_sq(mnext,hnext)==v
                h,m=hnext,mnext
                cnt["prefixes_exact"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    graph_tests(cnt)
    channels(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite integer and rational tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

