"""All octahedral edge ranks, all seam identifications, and the inverse count comparison."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations,product
from wilson_octahedron_tests import EDGES,rows


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_star_tail_tests.json"


def tail_count(cnt):
    counts=Counter()
    for m in range(1,1<<12):
        assign=list(range(6))
        length=0
        for r,(i,j) in enumerate(EDGES):
            if (m>>r)&1:
                a=assign[i]
                b=assign[j]
                assign=[b if k==a else k for k in assign]
                length+=1
        cost=3*(6-len(set(assign)))-length+1
        assert (cost==3 and length==1) or (length>=2 and cost>=4)
        counts[cost]+=1
    assert sum(counts.values())==4095
    assert counts=={3:12,4:9,5:96,6:201,7:616,8:885,9:1152,10:740,11:384}
    for i,n in counts.items():
        cnt["subsets_at_exponent_"+str(i)]=n


def edge(p,q):
    return tuple(sorted([p,q]))


def faces(x,n):
    def move(x,i):
        a=abs(i)-1
        return tuple((v+(1 if i>0 else -1)*(k==a))%n[k] for k,v in enumerate(x))
    def face(i,j):
        y=move(x,i)
        z=move(x,j)
        w=move(y,j)
        return frozenset([edge(x,y),edge(x,z),edge(y,w),edge(z,w)])
    return [face(i,j) for i,j in combinations([1,2,3,-1,-2,-3],2) if abs(i)!=abs(j)]


def distinct(n,cnt):
    x=(0,0,0)
    y=(1,1,0)
    A=faces(x,n)
    B=faces(y,n)
    U=set(A+B)
    assert len(U)==23 and set(A)&set(B)=={A[0]}
    occur=Counter(e for q in U for e in q)
    table=[sum(occur[e]==1 for e in q) for q in A]
    assert min(a-b for a,b in zip(table,[0,1,1,1,1,1,1,2,2,2,2,2]))>=0
    assert all(sum(occur[e]==1 for e in q)>0 for q in U if q!=A[0])
    cnt["seam_patterns"]+=1
    cnt["exclusive_faces"]+=len(U)-1

def inverse(rng,cnt):
    # Generic deterministic diagonal lower bounds and compressed matrix tests.
    for m in [2,7,12,20]:
        for k in [1,m//2,m]:
            for _ in range(12):
                a=rng.exponential(size=m)
                b=rng.normal(size=(m,m))
                M=np.diag(a)+b@b.T/m
                W=np.linalg.qr(rng.normal(size=(m,k))+1j*rng.normal(size=(m,k)))[0]
                A=W.conj().T@M@W
                U=W.conj().T@np.diag(1./a)@W
                assert min(np.linalg.eigvalsh(U-np.linalg.inv(A)))>-1.e-9
                for t in [.02,.06,.3,.8,1.,2.,4.]:
                    n=np.sum(np.linalg.eigvalsh(A)<=t)
                    assert n<=2*np.sum(abs(W[a<=2*t])**2)+1.e-11
                    cnt["compressed_counts"]+=1
                cnt["compressed_inverses"]+=1
    for _ in range(50):
        V=rng.normal(size=(12,3))
        scales=rng.uniform(.15,1.7,size=(12,1))
        s=lambda x:np.linalg.svd(rows(x),compute_uv=False)[-1]
        assert s(V*scales)<=np.max(scales)*s(V)+1.e-11
        cnt["radial_rescalings"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    tail_count(cnt)
    for n in product([3,4],repeat=3):
        distinct(n,cnt)
    inverse(np.random.default_rng(70808),cnt)
    s=json.dumps({"counts":cnt, "scope":"exact finite graph enumeration and floating-point matrix checks"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

