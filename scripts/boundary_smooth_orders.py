#!/usr/bin/env python3
"""Matched order controls and the cost of hiding an interior block.

The two simulated manifolds have standard smooth structure. No synthetic
order is labeled exotic. Only the order is supplied to statistics().
"""
from fractions import Fraction as F
import json
import math
import os
from pathlib import Path
for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from scipy.special import expit

DATA = Path(__file__).resolve().parents[1]/"data"
A = [F(1,2), F(1,2), F(0)]
B = [F(2,3), F(1,6), F(1,6)]
RADIUS = F(1,200)
EDGE = F(1,1000)
BETA = F(999,1000)
RULE = F(27,100)
SAMPLE_SIZE = 4096


def power(w, k):
    return sum(x**k for x in w)


def certificate():
    assert power(A,1) == power(B,1) == 1
    assert power(A,2) == power(B,2) == F(1,2)
    assert power(B,3)-power(A,3) == F(1,18)
    # The bump mass is integrated over two transitions of mean one half.
    mass = BETA*(1-3*EDGE)
    core = BETA*(1-4*EDGE-4*RADIUS)
    hi = 1-mass**3 + mass**3*power(A,3)
    lo = core**3*power(B,3)
    assert hi < RULE < lo
    return dict(same_second_moment=str(power(A,2)), moment_gap=str(power(B,3)-power(A,3)),
                height=float(BETA), radius=float(RADIUS), collar=float(EDGE),
                mass=float(mass), rule=float(RULE), A_upper=float(hi), B_lower=float(lo),
                gap_lower=float(core**3/18), gap_upper=float(mass**3/18))


def high_order(k):
    # Parity partition of 0,...,2^(k+1)-1, with a shift to positive weights.
    left, right = [], []
    for i in range(1 << (k+1)):
        (left if bin(i).count("1")%2 == 0 else right).append(i+1)
    assert len(left) == len(right) == 2**k
    assert all(power(left,j) == power(right,j) for j in range(k+1))
    delta = power(left,k+1)-power(right,k+1)
    assert abs(delta) == math.factorial(k+1) * 2**(k*(k+1)//2)
    return dict(k=k, sites=2**k, first_difference=k+1,
                power_gap=str(F(abs(delta),sum(left)**(k+1))))


def edge_step(t):
    y = (t >= 1).astype(float)
    idx = (t > 0) & (t < 1)
    u = t[idx]
    y[idx] = expit(1/(1-u)-1/u)
    return y


def unit(v):
    return v/np.linalg.norm(v,axis=1)[:,None]


def offsets(rng, n):
    # The target radial density relative to dtheta is proportional to
    # sin^2(theta) exp(-theta^2/(R^2-theta^2)), with uniform angular direction.
    remaining = n
    out = []
    while remaining:
        z = rng.random(3*remaining+10)**(1/3)
        r = float(RADIUS)*z
        accept = np.sinc(r/np.pi)**2*np.exp(-z*z/(1-z*z))
        picked = r[rng.random(len(z)) < accept][:remaining]
        out.append(picked)
        remaining -= len(picked)
    return np.concatenate(out)


def draw(n, w, seed):
    rng = np.random.default_rng(seed)
    t = rng.random(n)
    h = edge_step(t/float(EDGE)-1)*edge_step((1-t)/float(EDGE)-1)
    ids = np.flatnonzero(rng.random(n) < float(BETA)*h)
    loc = unit(rng.normal(size=(n,4)))
    theta = offsets(rng,len(ids))
    v = np.column_stack((np.cos(theta),np.sin(theta)[:,None]*
                         unit(rng.normal(size=(len(ids),3)))))
    angle = (2*np.pi/3)*rng.choice(3,len(ids),p=[float(q) for q in w])
    c,s = np.cos(angle),np.sin(angle)
    v[:,0],v[:,1] = c*v[:,0]-s*v[:,1],s*v[:,0]+c*v[:,1]
    loc[ids] = v
    rel = np.empty((n,n),dtype=bool)
    for first in range(0,n,256):
        ii = slice(first,first+256)
        dt = t[ii,None]-t
        rel[ii] = (dt > 0) & ((loc[ii] @ loc.T) > np.cos(dt))
    # Exchangeable input labels, independently permuted once more.
    perm = rng.permutation(n)
    return rel[np.ix_(perm,perm)]


def statistics(p):
    n = len(p)
    before,after = p.sum(axis=1,dtype=np.int64),p.sum(axis=0,dtype=np.int64)
    chains = int(before @ after)
    # Each chain of size three has exactly one middle element.
    return dict(n=n, pairs=int(before.sum())/math.comb(n,2), chains=chains,
                fraction=chains/math.comb(n,3),
                decision="B" if chains*RULE.denominator > math.comb(n,3)*RULE.numerator else "A")


def selfcheck():
    p = draw(80,A,671)
    assert not np.diag(p).any() and not (p & p.T).any()
    assert not ((p @ p) & ~p).any()
    x = p | p.T
    assert statistics(p)["chains"] == sum(
        int((x[i] & x[j]).sum()) for i,j in zip(*np.nonzero(p)))//3
    assert statistics(p) == statistics(p[::-1,::-1])


def run():
    exact = certificate()
    selfcheck()
    rows = []
    for label,w,offset in [("A",A,0),("B",B,100)]:
        for s in range(12):
            seed = 710700+offset+s
            res = statistics(draw(SAMPLE_SIZE,w,seed))
            res.update(true=label,seed=seed)
            rows.append(res)
    means = {}
    for label in ["A","B"]:
        r = [t for t in rows if t["true"] == label]
        means[label] = dict(pairs=float(np.mean([q["pairs"] for q in r])),
                            triples=float(np.mean([q["fraction"] for q in r])),
                            sd=float(np.std([q["fraction"] for q in r],ddof=1)),
                            correct=sum(q["decision"] == label for q in r))
    hidden = []
    for n in (4096,65536,1000000):
        for eps in (1.e-4,1.e-6,1.e-8):
            tv = -math.expm1(n*math.log1p(-eps))
            hidden.append(dict(n=n, block_fraction=eps, tv_upper=tv,
                               equal_prior_accuracy_upper=.5+.5*tv))
    print(json.dumps(dict(bounds=exact,observed=means),indent=2))
    return dict(exact=exact, observed=means, samples=rows, hiding=hidden,
                moment_checks=[high_order(k) for k in range(2,11)])


if __name__ == "__main__":
    (DATA/"boundary_smooth_orders.json").write_text(json.dumps(run(),indent=2,allow_nan=False)+"\n")
