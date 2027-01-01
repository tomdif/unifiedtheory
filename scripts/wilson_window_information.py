#!/usr/bin/env python3
"""Enclose the conditional information budgets and test the identities on finite rings."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from flint import arb as A, ctx

ROOT = Path(__file__).resolve().parents[1]
N = 81920
DEN = 10**12


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def up(x):
    return int((x*DEN).upper().ceil().unique_fmpz())


def down(x):
    return int((x*DEN).lower().floor().unique_fmpz())


def load(name):
    return json.loads((ROOT/'data'/('wilson_'+name+'.json')).read_text())


def binary_check():
    # Independent exact checks of the division-free two-row comparison.
    tested = 0
    for j in range(21):
        r = Fraction(j,20)
        a, b = r+Fraction(1,2), Fraction(3,2)-r
        for u in range(19):
            p = Fraction(u,6)
            for v in range(19):
                q = Fraction(v,6)
                m, z = r*p+(1-r)*q, r*(1-r)*(p-q)**2
                require(z <= m*(a*(p-1)**2+b*(q-1)**2),'binary comparison')
                tested += 1
    return tested


def product(x, y):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*y)] for row in x]


def example(diag, T, w):
    # Perron eigenvalue 1 by stochasticity. The one-cut marginal need not be uniform.
    n = len(diag)
    k = [[A(diag[i][j])/100 for j in range(n)] for i in range(n)]
    for i,row in enumerate(diag):
        require(sum(row)==100 and row[i]>50 and min(row)>0,'example positivity')
        require(all(diag[j][i]==v for j,v in enumerate(row)),'example symmetry')
    mats = [None,k]
    for _ in range(2,2*T+1):
        mats.append(product(mats[-1],k))
    tr = lambda t: sum(mats[t][i][i] for i in range(n))
    z, h = tr(T), tr(2*T-2*w)
    mu = [mats[T][i][i]/z for i in range(n)]
    info, link, other, aff = (A(0) for _ in range(4))
    for i in range(n):
        for j in range(n):
            p = mats[w][i][j]*mats[T-w][i][j]/z
            q = mu[i]*mu[j]
            W = q.sqrt()*mats[w][i][j]
            pp = mats[T-w][i][j]**2/h
            info += p*(p/q).log()
            link += p*(p/W).log()
            other += p*(p/pp).log()
            aff += (p*p*q).root(3)
    trace = 2*z.log()-h.log()
    err = info-trace-2*link-other
    require(err.contains(0) and abs(err)<A(1)/10**35,'ring identity')
    require(aff**3 < (-trace).exp() and info > trace,'Holder')
    return dict(period=T, width=w, dimension=n, info_upper=up(info),
                trace_lower=down(trace), renyi_lower=down(-3*aff.log()))


def measure(T, w, residual):
    require(4 <= w <= T//2 and T <= N//2, 'clock ordering')
    beta = A(6785)/(1000*N)
    cost = 2*(-T*beta).exp().log1p()-(-2*(T-w)*beta).exp().log1p()
    require(0 < cost < A(2).log(), 'binary branch')
    bounded = 1-(-cost/3).exp()
    return dict(period=T, width=w, trace_threshold_lower=down(cost),
                info_allowance=down(cost-residual),
                bounded_allowance=down(bounded-residual/3))


def run(bits):
    ctx.prec = bits
    raw = load('window_gauge')
    require(raw['cut_side']*32==N and raw['level']==5, 'same geometry')
    edge = 0
    for row in raw['rows']:
        require(edge==row['b_low_1e3'] and row['squared_density_1e16']<=7014*10**9,
                'coverage')
        edge = row['b_high_1e3']
    require(edge==2500, 'last endpoint')
    eta = A(7014)/10**7
    alpha = 2*eta
    residual = alpha*eta.log1p()
    require(residual < A(984)/10**9,'projected mutual information')
    rows = [measure(N//2,w,residual) for w in
            [4,64,128,256,512,1024,2048,4096,8192,10240,16384,20480]]
    rows += [measure(t,64,residual) for t in [128,256,512,1024,4096,8192,16384]]
    table = {(r['period'],r['width']):r for r in rows}
    for t,w,i,f in [(40960,64,65000,21433),(40960,20480,33070,10962),
                    (1024,64,686485,204534),(128,64,687859,204899)]:
        r=table[t,w]
        require(i*10**6<r['info_allowance'] and f*10**6<r['bounded_allowance'],'display')
    require(A(64910)/10**6+residual < A(65013)/10**6*(1-A(1)/640),
            'purity version')
    thermal = load('window_thermal')
    require(thermal['spatial_side']==N and thermal['period']==N//2, 'thermal geometry')
    tests=[]
    for row in thermal['windows']:
        w = row['width']
        m = N//(2*w)
        cap = A(row['abs_log_mean_upper'])/10**8*m/(2*(m-1))
        passes = up(cap) < table[N//2,w]['info_allowance']
        require(passes == (w==64 or w>=512), 'earlier regime')
        tests.append(dict(beta=row['beta'], width=w, info_upper=up(cap),
                          sufficient=passes))
    ex = [[82,11,7],[11,85,4],[7,4,89]]
    examples = [example(ex,t,w) for t,w in [(8,1),(8,4),(19,3),(40,9)]]
    examples += [example([[99,1],[1,99]],64,8)]
    return dict(denominator=DEN, spatial_side=N, projected_upper=up(residual),
                binary_checks=binary_check(), examples=examples, windows=rows,
                earlier_thermal=tests, eta_1e7=7014, alpha_1e7=14028)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,choices=(160,256),default=160)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    data=json.dumps(run(args.bits),indent=2,sort_keys=True,allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_window_information.json').write_text(data)
    print(data,end='')
