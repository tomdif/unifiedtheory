"""Finite group tests for the conditional quaternion twist, including an invalid conditioning."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Use assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_midpoint_tests.json"
T = np.vstack((np.eye(4), -np.eye(4), .5*np.array(list(product([-1,1],repeat=4)))))
R = T[T[:,0] == .5]
IDX = {tuple(t):i for i,t in enumerate(T)}


def mul(p,q):
    a,b = p[..., :1], p[..., 1:]
    c,d = q[..., :1], q[..., 1:]
    return np.concatenate([a*c-(b*d).sum(axis=-1,keepdims=True),
                           a*d+c*b+np.cross(b,d)],axis=-1)


def conj(p):
    return p*np.array([1,-1,-1,-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    rng = np.random.default_rng(127614)
    cnt = Counter()
    mt = mul(T[:,None],T[None,:])
    left = np.array([[IDX[tuple(v)] for v in row] for row in mt])
    assert np.array_equal(np.sort(left,axis=1),np.tile(np.arange(24),(24,1)))
    f = mul(T[None,:],conj(T[:,None]))
    assert np.array_equal(f[...,0],T@T.T)
    for r in R:
        t = np.r_[1.,-r[1:]/r[0]]
        assert np.array_equal(f@t,2*f[:,left[IDX[tuple(r)]],0])
        cnt['exact_binary_twists'] += 24**2
    # rank seven PSD nonnegative H, two tested and one untested slot
    pair = np.array(list(product(range(24),repeat=2)))
    x,y = pair[:,0],pair[:,1]
    i,j=x[:,None],y[:,None]
    raw = np.exp(rng.normal(size=(24**2,24,7)))
    for b in [.2,1.,3.,7.]:
        k = np.exp(b*(f[...,0]-1))
        C = k[i,x]*k[j,y]
        assert np.linalg.eigvalsh(k)[0] > -1.e-12
        for _ in range(4):
            z = rng.normal(size=4)/2
            ell = np.exp(-b*np.sum((z-T)**2,axis=1))
            ell /= ell.max()
            joint = k*np.exp(-2*b*np.sum((z-(T[:,None]+T[None,:])/2)**2,axis=-1))
            assert np.max(abs(joint/joint.max()-ell[:,None]*ell[None,:])) < 1e-12
            cnt['midpoint_entries'] += 24**2
            comp = np.einsum("nbr,b->nr",raw,ell)
            H = comp@comp.T
            denom = (C*H).sum()
            assert abs(denom-((C@comp)*comp).sum()) < 1e-9*denom
            for _ in range(4):
                a,r = rng.choice(len(R),size=2)
                L,M = left[IDX[tuple(R[a])]],left[IDX[tuple(R[r])]]
                perm = 24*L[x]+M[y]
                assert np.array_equal(C[np.ix_(perm,perm)],C)
                tilt = -2*b*(f[...,1:]@R[a,1:])[i,x]-2*b*(f[...,1:]@R[r,1:])[j,y]
                lhs = np.exp(tilt)*C
                rhs = np.exp(2*b)*C[:,perm]
                assert np.all(lhs <= rhs*(1+1.e-12))
                assert (C[:,perm]*H).sum() <= denom*(1+1.e-12)
                assert (lhs*H).sum() <= np.exp(2*b)*denom*(1+1.e-12)
                cnt['conditional_twists'] += 1
                cnt['tilted_pair_comparisons'] += lhs.size
    # Deliberately fix two different values of the spectator on the two sides.
    # The same rank-one positive kernel H(x,r;y,s) = h(x,r) h(y,s) on all slots
    # ceases to have a symmetric compression on the tested links.
    b = 1.
    h = np.exp(6*T@T.T)
    h0 = h[:,0]
    h1 = h[:,1]
    pair_mass = np.exp(b*(f[...,0]-1))*h0[:,None]*h1[None,:]
    v = f[...,1]
    assert (pair_mass*v).sum() > .2*pair_mass.sum()
    assert (pair_mass*np.exp(.1*v)).sum() > np.exp(.005)*pair_mass.sum()
    cnt['unequal_spectator_failures_expected'] += 1
    # Enumerate detour geometry in every coordinate length up to 260.
    for m in range(2,261):
        colors = np.arange(m)%2
        if m%2:
            colors[-1] = 2
        for c in set(colors):
            test = np.flatnonzero(colors==c)
            assert np.all(colors[(test+1)%m]!=c)
            cnt['detour_origins'] += test.size
    record = {"counts":cnt,
              "warning":"finite tests and negative control, not a Wilson gap certificate"}
    s=json.dumps(record,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=='__main__':
    main()
