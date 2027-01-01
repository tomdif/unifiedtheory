#!/usr/bin/env python3
"""Search for dual multipliers for WILSON_PRESSURE_PROGRAM.md.

Search only. The separate interval checker does not import SciPy or this
module. Run with --write to replace the witness for one integer input.
An alternative solver or a different version can give a different witness.
"""

import argparse
from itertools import combinations_with_replacement
import json
from math import exp, log1p, prod
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, linprog
from scipy.sparse import coo_matrix

DATA = Path(__file__).resolve().parents[1] / 'data'


def y(x):
    return log1p(exp(-x))


def h(r, x):
    return r*y(x)-y(r*x)


def inverse(r, value):
    if h(r, 0) < value:
        return 0.
    return brentq(lambda x: h(r,x)-value, 0., 64.)


def carry(t, s, rate, targets):
    z = rate*t
    for k in targets:
        if k > s:
            z = inverse(s/t, h(k/t,z))
    return z/t


def paths(n, seed):
    rate = {6: inverse(1.5, 1.5*log1p(seed))/4}
    clocks = {6:4}
    choice = {6:(4,0)}
    for k in range(7,n+1):
        z1 = inverse(1.5, k/4*log1p(seed))
        best = (carry(4,6,z1/4,[k,k]),4,0)
        for s in range(7,k):
            for t in range(clocks[s],s):
                val = carry(t,s,rate[s],[k]*3)
                if val > best[0]:
                    best = val,t,s
        rate[k], clocks[k], prior = best
        choice[k] = clocks[k],prior
    return rate, clocks, choice


def search(units, n, short):
    seed = units/10**8
    rates, clocks, choice = paths(n,seed)
    p, rhs, labels = {}, [], []
    coeff, ix, iy = [], [], []
    scale = 2**16

    def index(c,i):
        w = tuple(sorted((*c,i)))
        return p.setdefault(w,len(p))

    def emit(c, terms, kind, *info, upper=0., raw=False):
        row = [(index(c,i), v if raw else i*v) for i,v in terms]
        if not raw:
            row.append((index(c,999),-sum(v for j,v in row)))
        for j,v in row:
            if v:
                ix.append(j)
                iy.append(len(rhs))
                coeff.append(v)
        labels.append([kind,*c,*info])
        rhs.append(upper)

    for c in combinations_with_replacement(range(4,n+1),3):
        if c[1] < 6:
            continue
        if c[0] < 6:
            for a in range(6,n):
                emit(c,[(a,-1),(a+1,1)],'m',a,raw=True)
            for a in range(6,n-1):
                emit(c,[(a,-a),(a+1,2*(a+1)),(a+2,-(a+2))],'v',a,raw=True)
            continue

        last = c[-1]
        options = [(rates[last],clocks[last],last)]
        for k in range(6,last):
            for t in range(clocks[k],k):
                z = carry(t,k,rates[k],reversed(c))
                if z>0:
                    options.append((z,t,k))
        z,r,k = max(options)
        emit(c,[(n,-1)],'p')
        if c == (6,6,6):
            emit(c,[(4,1)],'b',upper=log1p(seed)*scale/prod(c))
        for i in range(4,n):
            d = y(z*(i+1))/y(z*i)
            if i<r:
                d = max(d,(r-i-1)/(r-i))
            emit(c,[(i,-d),(i+1,1)],'s',i,r,k)
        for i in range(4,n-1):
            emit(c,[(i,-1),(i+1,2),(i+2,-1)],'v',i)
        for i in range(4,min(r+2,n-1)):
            z0,t0,k0 = max((o for o in options if o[1]<=i),default=(0,0,0))
            if not z0:
                continue
            C = exp(-z0*i)
            for step in range(1,1+(n-i)//2):
                for q in [20,30,36,40,44,48,52,55,58,61,64,67,70,73,76,79,82]:
                    if q/100 >= exp(-z0)+.21:
                        continue
                    v = (q/100)**step
                    B = (1+C*v*v)/(2*v*(1+C*v))
                    A = (log1p(C*v)-B*log1p(C*v*v))/log1p(C)
                    emit(c,[(i,-A),(i+step,1),(i+2*step,-B)],'g',i,step,q,t0,k0)

    triple = (n,)*3
    obj = np.zeros(len(p))
    obj[index(triple,short)] = -short
    obj[index(triple,n)] = short
    mat = coo_matrix((coeff,(iy,ix)),shape=(len(rhs),len(p))).tocsr()
    bounds = [(None,None)]*len(p)
    bounds[p[(6,6,6,999)]] = (0,0)
    print(units, mat.shape, choice, flush=True)
    result = linprog(obj,A_ub=mat,b_ub=rhs,bounds=bounds,method='highs-ipm',
                     options=dict(threads=1,dual_feasibility_tolerance=1.e-9,
                                  primal_feasibility_tolerance=1.e-9,
                                  ipm_optimality_tolerance=1.e-10))
    if not result.success:
        raise ValueError(result.message)
    weights = -result.ineqlin.marginals
    witness = []
    for label,v in zip(labels,weights):
        m = round(v*10**14)
        if m>0:
            witness.append([m,*label])
    res = obj+mat.T.dot(weights)
    print('LP estimate',-result.fun*n**3/scale,'absolute residual',np.abs(res).sum(),
          'rows',len(witness),flush=True)
    return dict(seed_e8=units,n=n,t=short,paths=[choice[k] for k in range(6,n+1)],rows=witness)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('seeds', nargs='+', type=int)
    parser.add_argument('--write',action='store_true')
    opts = parser.parse_args()
    for seed in opts.seeds:
        d = search(seed,16,9)
        if opts.write:
            path = DATA/f'wilson_pressure_dual_{seed}.json'
            path.write_text(json.dumps(d,separators=(',',':')).replace('],[','],\n[')+'\n')


if __name__=='__main__':
    main()
