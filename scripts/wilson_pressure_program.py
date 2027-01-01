#!/usr/bin/env python3
"""Verify positive linear combinations of spectral pressure inequalities.

Untrusted input is a JSON list of proposed rows and integer multipliers.
The linear solver and its numerical outputs are not used for verification.
See WILSON_PRESSURE_PROGRAM.md for the row derivations.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path

from wilson_swarm_bridge import A, ctx, h, inverse, plain, Y

DATA = Path(__file__).resolve().parents[1] / 'data'
RECORD = DATA / 'wilson_pressure_program.json'
if not __debug__:
    raise RuntimeError('Run without -O to retain all interval checks.')


def ceiling(x, places):
    return int((x*10**places).upper().ceil().unique_fmpz())


def verify(units, precision):
    ctx.prec = precision
    witness = json.loads((DATA/f'wilson_pressure_dual_{units}.json').read_text())
    n, t = witness['n'],witness['t']
    assert (type(n),type(t)) == (int,int) and (n,t)==(16,9)
    assert witness['seed_e8']==units and type(units) is int and 0 < units <= 1100000
    J = (A(units)/10**8).log1p()
    assert len(witness['paths'])==n-5
    clocks, rates = {}, {}
    for k,(a,s) in enumerate(witness['paths'],6):
        assert type(a) is int and type(s) is int
        if s==0:
            assert a==4
            z = inverse(A(6)/4,A(k)/4*J)
            if k>6:
                z = plain(4,6,z,[k,k])
        else:
            assert 6<=s<k and clocks[s]<=a<s
            z = plain(a,s,a*rates[s],[k]*3)
        assert 4<=a<k and z>0
        clocks[k],rates[k] = a,(z/a).lower()

    @lru_cache(None)
    def rate(c,a,k):
        assert 6<=c[0]<=c[1]<=c[2]<=n
        assert 6<=k<=c[2] and clocks[k]<=a<k
        v = plain(a,k,a*rates[k],[j for j in reversed(c) if j>k])
        assert v>0
        return (v/a).lower()

    # All F variables are densities relative to the common reference F(inf,6^3).
    bound = 4*sum(A(2).log()/i**4 for i in range(6,n)) + A(2).log()/(n*216)
    assert bound < A(1)/100 and J/(4*216) < A(1)/100
    lhs = defaultdict(lambda:A(0))
    total = A(0)
    counts = Counter()
    for m,kind,b1,b2,b3,*args in witness['rows']:
        c = (b1,b2,b3)
        assert type(m) is int and m>0
        assert all(type(i) is int for i in c+tuple(args))
        assert 4<=b1<=b2<=b3<=n and b2>=6
        counts[kind]+=1
        w = A(m)/10**14
        thermal = kind not in ('m','v')
        if thermal:
            assert b1>=6
        if kind=='b':
            assert not args and c==(6,6,6)
            row = [(4,1)]
            total+=w*J/216
        elif kind=='p':
            assert not args
            row = [(n,-1)]
        elif kind=='m':
            i, = args
            assert 6<=i<n
            row = [(i,-1),(i+1,1)]
        elif kind=='v':
            i, = args
            assert (6 if b1<6 else 4)<=i<=n-2
            row = [(i,-i),(i+1,2*(i+1)),(i+2,-(i+2))]
        elif kind=='s':
            i,a,k = args
            assert 4<=i<n
            z = rate(c,a,k)
            kappa = (Y((i+1)*z)/Y(i*z)).upper()
            if i<a:
                kappa = max(kappa,(A(a-i-1)/(a-i)).upper())
            assert 0<kappa<1
            row = [(i,-kappa),(i+1,1)]
        elif kind=='g':
            i,step,q,a,k = args
            assert 4<=a<=i and step>=1 and i+2*step<=n and 0<q<100
            C = (-i*rate(c,a,k)).exp().upper()
            v = (A(q)/100)**step
            B = (1+C*v**2)/(2*v*(1+C*v))
            H = ((C*v).log1p()-B*(C*v**2).log1p())/C.log1p()
            assert 0<C<1 and 0<B and 0<H
            row = [(i,-H),(i+step,1),(i+2*step,-B)]
        else:
            raise ValueError(kind)
        for j,value in row:
            cf = w*value
            if thermal:
                cf*=j
                lhs[c+(999,)]-=cf
            lhs[tuple(sorted((*c,j)))]+=cf
    # Any numerical residual is paid for at the proved absolute bound.
    lhs[(t,n,n,n)]-=t
    lhs[(n,n,n,n)]+=t
    err = sum(abs(v) for v in lhs.values())
    main = total*n**3
    charge = err*n**3/100
    assert charge < A(1)/10**5
    return dict(seed_e8=units, paths=witness['paths'], counts=dict(counts),
                variables=len(lhs), sources=rate.cache_info().currsize,
                seed_term_e12=ceiling(main,12), l1_residual_e15=ceiling(err,15),
                charge_e12=ceiling(charge,12), bound_e10=ceiling(main+charge,10))


def main():
    parser = ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    results = []
    for units in [1050000,1043000,1020000,923402]:
        r = verify(units,160)
        assert r==verify(units,256)
        results.append(r)
        print(units, r['bound_e10'], r['counts'], r['charge_e12'], flush=True)
    data = json.dumps(results,sort_keys=True,indent=2)+'\n'
    if args.write:
        RECORD.write_text(data)
    assert RECORD.read_text()==data


if __name__=='__main__':
    main()
