"""Join small gauges on four overlapping four-dimensional boxes and compare to a known root."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_chart_row_checks import grid
from wilson_second_price_checks import exp, inv, log, qmul, rot

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_chart_assembly_checks.json"


def endpoints(D):
    return np.argmin(D,axis=1),np.argmax(D,axis=1)


def action(U,H,D):
    t,z=endpoints(D)
    return qmul(qmul(H[t],U),inv(H[z]))


def solve(U,H,D,J):
    for _ in range(30):
        A=log(action(U,H,D))
        if np.max(abs(D.T@A))<2e-13:
            return H,A
        H=qmul(exp(J@A),H)
    raise AssertionError("projected correction did not converge")


def ids(s):
    return {c:i for i,c in enumerate(s)}


def test(cnt,rng,r):
    shape=(5,5,2,2)
    group,D,d,c,J,P,T=grid(shape)
    A=P@rng.normal(size=(len(D),3))*r
    U=exp(A)
    G=exp(rng.normal(size=(len(J),3)))
    raw=action(U,inv(G),D)
    groups,S,b,_,K,_,Hodge=grid((4,4,2,2))
    indexes=list(map(ids,group))
    lift,weights,values={},{},{}
    for ix in product(range(2),repeat=2):
        def translate(g):
            return np.array([indexes[g][tuple(x+y for x,y in zip(pt,ix+(0,0))),q]
                             for pt,q in groups[g]])
        i,j,k=map(translate,range(3))
        U0=raw[j]
        g0=qmul(exp(rng.normal(size=3)),G[i])
        H,L=solve(U0,g0,S,K)
        th=Hodge.T@L
        assert np.max(abs(b.T@th-L))<1e-12
        vectors=np.zeros_like(G)
        vectors[i]=H
        lift[ix]=vectors
        values[ix]=(i,j,k,L,th)
        def hat(t,n):
            # Linear partition. Nonzero face-base weights have one
            # extra layer of links unless on a shared real wall.
            val=np.clip((t-1)/2,0.,1.)
            return val if n else 1.-val
        weights[ix]=np.array([hat(pt[0],ix[0])*hat(pt[1],ix[1]) for pt,q in group[0]])
        cnt['local_sections']+=1
    assert np.max(abs(sum(weights.values())-1))<1e-14
    def transition(i,j):
        good=(np.linalg.norm(lift[i],axis=1)>.8)&(np.linalg.norm(lift[j],axis=1)>.8)
        return qmul(lift[i][good],inv(lift[j][good]))[0]
    B,C,E,F=(0,0),(1,0),(0,1),(1,1)
    R={B:np.array([1.,0.,0.,0.]),C:transition(B,C),E:transition(B,E)}
    R[F]=qmul(R[C],transition(C,F))
    V=sum(weights[q][:,None]*qmul(R[q],lift[q]) for q in R)
    norms=np.linalg.norm(V,axis=1)
    assert norms.min()>.94
    joined=V/norms[:,None]
    init=log(action(raw,joined,D))
    theta=np.zeros((len(d),3))
    predicted=np.zeros_like(A)
    boundary=np.zeros_like(A)
    tail,z=endpoints(D)
    base=np.array([indexes[0][x,()] for x,q in group[2]])
    for q in R:
        i,j,k,L,th=values[q]
        B0=weights[q][:,None,None]*rot(qmul(joined,inv(lift[q])))
        theta[k]+=np.einsum('iab,ib->ia',B0[base[k]],th)
        predicted[j]+=np.einsum('iab,ib->ia',B0[tail[j]],L)
        for f in range(len(k)):
            for e in np.nonzero(b[f])[0]:
                boundary[j[e]]+=b[f,e]*(B0[tail[j[e]]]-B0[base[k[f]]])@th[f]
    err=init-d.T@theta
    assert np.max(abs(predicted-d.T@theta-boundary))<3e-13
    assert np.max(abs(err))<30*r
    assert np.max(abs(D.T@init))>r/10
    out,a=solve(raw,joined,D,J)
    expected=qmul(G,inv(G)) # check units before comparison
    assert np.max(abs(expected-np.array([1.,0.,0.,0.])))<1e-13
    relative=qmul(out,inv(G))
    assert np.max(abs(relative-relative[0]))<5e-11
    assert np.max(abs(a-A@rot(relative[0]).T))<5e-11
    assert np.max(abs(d.T@(T.T@a)-a))<5e-11
    cnt['recovered_links']+=len(D)
    cnt['primitive_comparisons']+=len(err)
    cnt['initial_mismatch_controls']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(241895)
    for r in (.002,.005,.012,.025):
        test(cnt,rng,r)
    s=json.dumps({"counts":cnt, "scope":"finite four-box model with known target, no stochastic lattice sample or probability estimate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

