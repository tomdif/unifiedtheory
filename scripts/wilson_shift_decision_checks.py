"""Translations of a single thermal endpoint. Exact rational finite controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_shift_decision_checks.json"


def grid(q,h,nseed):
    rng = Random(701+19*q+23*h+511*nseed)
    idx = list(product(range(h),range(q)))
    mat = np.array([[rng.randrange(6) for _ in idx] for _ in idx],dtype=object)
    def perm(r):
        return np.array([y*q+(x+r)%q for y,x in idx])
    sym = sum(mat[np.ix_(perm(r),perm(r))] for r in range(q))
    # strictly positive entries, PSD by product, can have a null space
    Q0 = (1+sym)@(1+sym).T
    for j in range(h*q):
        Q0[j,j] += 10**nseed * (1+j//q)
    return Q0,perm


def translations(q,b,horizon,level,cnt):
    X,perm = grid(q,b,level)
    n = len(X)
    s,m = 2*horizon,horizon
    p = [np.eye(n,dtype=int).astype(object)]
    for _ in range(s):
        p.append(p[-1]@X)
    z = Q(int(np.trace(p[s])))
    mus = [p[i]*p[s-i]/z for i in range(m+1)]
    chi = []
    for r in range(q):
        t = perm(r)
        assert np.array_equal(X[np.ix_(t,t)],X)
        c = Q(int(np.trace(p[s][:,t])))/z
        chi.append(c)
        assert 0<c<=1
        for l in sorted(set([1,m//2,m-1,m])):
            a,k,g = p[l],p[s-l],p[m-l]
            kt = k[:,t]
            mu = mus[l]
            mut = mu[:,t]
            assert mu.sum()==mut.sum()==1
            assert (a*kt).sum()/z==c
            om = np.minimum(mu,mut).sum()
            om_m = np.minimum(mus[m],mus[m][:,t]).sum()
            tv = abs(mus[l]-mus[m]).sum()/2
            assert om+2*tv>=om_m and (1-om_m)**2<=1-c*c
            h = (kt>=k)
            f = (2*h-1).astype(object)
            ef = (f*mu).sum()
            op = a*(f-ef)
            d = np.trace(op@g@op.T@g)/z
            assert 0<=d<=1
            if l==m:
                assert d == 1-ef*ef
            mass = (mu*h).sum()
            assert 2*mass>=om
            v = (f*a*(kt-c*k)).sum()/z
            assert v>=om*(1-c) and v*v<=d*(1-c*c)
            assert (1-c)*om*om<=(1+c)*d
            if tv<=Q(1,32) and c>=Q(9,10):
                assert om>Q(1,2) and 1-c<=8*d
                cnt["large_overlap"]+=1
            if r and l!=m and q>2:
                dfwd = np.trace(op@g@op@g)/z
                if dfwd<0:
                    cnt["same_order_negative"]+=1
                if v*v>dfwd*(1-c*c):
                    cnt["same_order_cauchy_would_fail"]+=1
            if r and l<m and h.sum() and (kt==k).any():
                cnt["with_nonidentity_ties"]+=1
            if n<=6 and r and l!=m and horizon==4:
                # independent orientation check, raw joint law
                raw = sum(a[i,j]*g[j,u]*a[u,v]*g[v,i]*f[i,j]*f[v,u]
                          for i,j,u,v in product(range(n),repeat=4))
                assert raw/z-ef**2 == d
                cnt["direct_four_cut"]+=1
            cnt["covariance"]+=1
        assert (p[m]*p[m][:,t]).sum()/z==c
    for r,c in enumerate(chi):
        assert (chi[(r+1)%q]-c)**2<=2*(1-chi[1])
        cnt["group_steps"]+=1
    proj = sum(p[0][:,perm(r)] for r in range(q))/Q(q)
    assert np.array_equal(proj@proj,proj)
    assert sum(chi)/q==np.trace(proj@p[s])/z
    cnt["thermal_projections"]+=1

def channels(q,trial,cnt):
    rng = Random(3443+q*101+trial)
    def probability(n):
        w = np.array([rng.randrange(1,200) for i in range(n)],dtype=object)
        return w/Q(w.sum())
    def cir(x):
        return np.array([np.roll(x,i) for i in range(len(x))],dtype=object)
    def overlap(a,b):
        return np.minimum(a,b).sum()
    def tv(a,b):
        return abs(a-b).sum()/2
    w = cir(probability(q))/Q(q)
    a = cir(probability(q))
    b = cir(probability(q))
    f = a.T@w@b
    err = cir(probability(q))/Q(q)
    law = (9*f+err)/Q(10)
    for step in range(1,q):
        sh = lambda x: np.roll(x,step,axis=1)
        assert np.array_equal(sh(f),a.T@sh(w)@b)
        assert overlap(law,sh(law))>=overlap(w,sh(w))-2*tv(law,f)
        # Fractional regeneration with each density ratio >= 1/2
        tmp = np.kron(w,np.ones((2,2),dtype=object))/Q(4)
        full = np.empty_like(tmp)
        for i,j in product(range(q),repeat=2):
            v = np.reshape(probability(4),(2,2))
            full[2*i:2*i+2,2*j:2*j+2] = w[i,j]*(v/2+Q(1,8))
        fv = np.roll(full,2*step,axis=1)
        assert overlap(w,sh(w))<=2*overlap(full,fv)
        assert overlap(w,sh(w))==overlap(tmp,np.roll(tmp,2*step,axis=1))
        cnt["posteriors_and_rounding"]+=1


def checks(cnt):
    for q,b,hor,scale in product([2,3,4,5],[1,2],[4,7],[1,3,5,7]):
        translations(q,b,hor,scale,cnt)
    for q in range(2,8):
        for trial in range(12):
            channels(q,trial,cnt)
    assert cnt["same_order_negative"]>0
    assert cnt["with_nonidentity_ties"]>0
    # A non-equivariant kernel cannot be used with a shifted input for free.
    w = np.array([[Q(1,2),0],[0,Q(1,2)]],dtype=object)
    k = np.array([[1,0],[1,0]],dtype=object)
    assert not np.array_equal(np.roll(w@k,1,axis=1),np.roll(w,1,axis=1)@k)
    cnt["nonequivariant_control"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    checks(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite exact transfer and channel checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

