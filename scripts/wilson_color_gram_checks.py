"""Check the six-vector inequality and the axial and diagonal odd readings."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from wilson_chart_row_checks import grid

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_color_gram_checks.json"


I=list(combinations(range(4),2))
pairs=list(combinations(range(6),2))
adj=[(i,j) for i,j in pairs if len(set(I[i])&set(I[j]))==1]


def gram(cnt,rng):
    for scale in (1,3,10,30):
        a=rng.integers(-scale,scale+1,(1500,6,3))
        b=np.array([np.eye(3,dtype=int)[np.arange(6)%3]])
        X=np.concatenate([a,b],axis=0)
        y=X@X.transpose(0,2,1)
        z=X.transpose(0,2,1)@X
        diag=np.diagonal(y,axis1=1,axis2=2)
        tr=diag.sum(axis=1)
        sig=(y*y).sum(axis=(1,2))
        assert np.array_equal(sig,(z*z).sum(axis=(1,2)))
        assert np.all(3*sig>=tr**2)
        off=sum(y[:,i,j]**2 for i,j in pairs)
        d=sum((diag[:,i]-diag[:,j])**2 for i,j in adj)
        assert np.all(tr**2<=12*(off+d))
        assert tr[-1]**2==12*(off[-1]+d[-1])
        for i,j in pairs:
            s=np.ones(6,dtype=int)
            axis=min(set(I[i])^set(I[j]))
            s[[axis in k for k in I]]=-1
            assert np.array_equal((-y[:,i,j]),s[i]*s[j]*y[:,i,j])
            cnt["odd_sign_actions"]+=len(X)
        cnt["rank_three_form_bounds"]+=len(X)
    # With six colors a nonzero identity matrix evades every test.
    a=np.eye(6,dtype=int)
    assert np.trace(a)==6
    assert all(a[i,j]==0 for i,j in pairs)
    assert all(a[i,i]==a[j,j] for i,j in adj)
    cnt["larger_color_control"]+=1


def mirrors(cnt,rng):
    (_,edges,faces,_),D,d,_,J,P,T=grid([3]*4)
    ix={e:j for j,e in enumerate(edges)}
    r={f:j for j,f in enumerate(faces)}
    center=np.ones(4,dtype=int)
    V=np.eye(4,dtype=int)
    def read(a):
        # Read the 4 incident faces after one reflection-invariant
        # finite smoothing operator in the link coordinates.
        sm=a-.025*(D@(D.T@a)+d.T@(d@a))
        b=d@sm
        return np.array([sum(b[r[tuple(center-v),p]] for v in
                     (0,V[i],V[j],V[i]+V[j])) for p in I for i,j in [p]])/4
    X=P@rng.normal(size=(len(edges),3))
    Y=read(X)
    for R in [np.diag(1-2*v) for v in V]+[V[np.argsort(
            np.where(np.arange(4)==i,j,np.where(np.arange(4)==j,i,np.arange(4))))]
                     for i,j in I]:
        Xp=np.empty_like(X)
        for l,(z,(i,)) in enumerate(edges):
            q=center+R@(np.array(z)-center)
            h=R@V[i]
            m=np.argmax(abs(h))
            Xp[ix[tuple(q+np.minimum(h,0)),(m,)]]=h[m]*X[l]
        assert np.max(abs(D.T@Xp))<2e-13
        A=np.array([[round(np.linalg.det(R[np.ix_(k,p)])) for p in I] for k in I])
        assert np.max(abs(read(Xp)-A@Y))<3e-14
        cnt["oriented_mirror_components"]+=Y.size
    for i,j in adj:
        x,k=sorted(set(I[i])^set(I[j]))
        v=V[x]-V[k]
        R=V-np.outer(v,v)
        y=Y@Y.T
        S=np.array([[round(np.linalg.det(R[np.ix_(a,b)])) for b in I] for a in I])
        b=S@y@S.T
        assert abs((b[i,i]-b[j,j])+(y[i,i]-y[j,j]))<2e-12
        cnt["diagonal_odd_controls"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(271543)
    gram(cnt,rng)
    mirrors(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"Integer color tests and finite-grid reflections in double precision."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

