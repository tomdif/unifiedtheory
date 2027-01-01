"""Primitive cancellation within long ordered products with unrestricted input slots."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_chart_row_checks import grid
from wilson_second_price_checks import block, skew

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_free_slot_checks.json"


def test(cnt,rng):
    (verts,es,fs,_),D,d,_,J,P,T=grid([2]*4)
    idx={x:i for i,(x,_) in enumerate(verts)}
    # Matrix S sends vertices to the endpoint sum.
    S=np.kron(abs(D),np.eye(3))
    J3=np.kron(J,np.eye(3))
    d3=np.kron(d,np.eye(3))
    grad=np.kron(D,np.eye(3))
    bases=np.array([idx[x] for x,_ in fs])
    base=np.kron(np.eye(len(verts))[bases],np.eye(3))
    nav={e:i for i,e in enumerate(es)}
    # Local differences from the face base to each endpoint of a side
    # expressed using at most two oriented increments.
    diff=np.zeros((len(fs),len(es),len(es)))
    for f,(x,pair) in enumerate(fs):
        for j in np.flatnonzero(d[f]):
            for k in np.flatnonzero(D[j]):
                y=verts[k][0]
                z=list(x)
                for i in pair:
                    if y[i]>z[i]:
                        diff[f,j,nav[tuple(z),(i,)]]+=1
                        z[i]+=1
                assert tuple(z)==y
            assert np.array_equal(diff[f,j]@D,abs(D[j])-2*np.eye(len(verts))[idx[x]])
            cnt["exact_shifted_endpoint_differences"]+=1
    def reduced():
        psi=rng.normal(size=(len(fs),3))*.15
        a=d.T@psi
        direct=block(skew(a))@S
        L=np.einsum("fj,fjk,fab->jakb",d,diff,skew(psi)).reshape(3*len(es),-1)
        removed=d3.T@block(skew(psi))@(2*base)
        assert np.max(abs(direct-removed-L@grad))<3e-14
        assert np.max(abs(J3@removed))<1e-13
        cnt["primitive_matrix_splits"]+=1
        return J3@direct,J3@L@grad

    for length in (5,7,9,12,19):
        for free in range(4):
            retain=set(rng.choice(np.arange(1,length),free,replace=False))|{0}
            ordinary=np.eye(3*len(verts))
            modified=ordinary.copy()
            for j in range(length):
                if j in retain:
                    a=rng.normal(size=(len(es),3))*.15
                    if j==0:
                        a[1:]=0
                    assert np.linalg.norm(D.T@a)>1e-6
                    K=V=J3@block(skew(a))@S
                    cnt["retained_unconstrained_factors"]+=1
                else:
                    K,V=reduced()
                ordinary=ordinary@K
                modified=modified@V
            assert np.linalg.norm(ordinary-modified)<2e-11*np.linalg.norm(ordinary)
            assert abs(np.trace(ordinary-modified))<3e-11*np.linalg.norm(ordinary)
            cnt["ordered_cycle_traces"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt,np.random.default_rng(39435))
    s=json.dumps({"counts":cnt, "scope":"Finite open incidence, oriented product rule and ordered matrix comparisons."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

