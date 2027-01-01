#!/usr/bin/env python3
"""Outward bounds for the Wilson half-shift comparison at fractional powers."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json

from flint import arb as A, ctx
import wilson_half_shift_steps as old

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
OUT = Path(__file__).resolve().parents[1]/"data/wilson_fractional_shifts.json"
SCALE, K, REPEAT = 10**8, 65536, 96
BASE, TWO = F(3, 2), F(2)
cv, up, ce, fl = old.ratio, old.up, old.ce, old.fl


@lru_cache(None)
def vertices(q):
    """Rows of the inverse transform, grouped by the number of odd axes."""
    assert 1 <= q <= 3
    rows = []
    for signs in product((-1, 1), repeat=q):
        row = []
        for h in range(q+1):
            coeff = sum(signs[j-1]*sum((-1)**i*comb(h,i)*comb(q-h,j-i)
                         for i in range(max(0,j-q+h),min(j,h)+1))
                        for j in range(1,q+1))
            row.append(coeff)
        for a in range(2**q):
            assert row[bin(a).count('1')] == sum(
                signs[bin(j).count('1')-1]*(-1)**bin(j&a).count('1')
                for j in range(1,2**q))
        rows.append(tuple(row))
    assert rows[-1] == (2**q-1,)+(-1,)*q
    return tuple(rows)


def bound(q, v, p, power):
    """Maximum of a convex function on a box, including infeasible vertices."""
    if power == 2:
        return old.w2(q,v,p)
    assert 1 < power and v >= p >= 0
    r = cv(power)
    result = A(0)
    for row in vertices(q):
        val = A(0)
        for h,k in enumerate(row):
            b = max(A(0),up((v+k*p)/2**(q+h)))
            if b > 0:
                val += comb(q,h)*2**h*(b*b.sqrt() if power == BASE else b**r)
        result = max(result, up(val))
    return result


def corners(u, f, r, next_power):
    """r is a lower bound for s/a. next_power bounds the new full clock over a."""
    assert 0 <= f <= 3 and BASE <= r <= 2 and 0 < u < 1
    v, w = u, up(u*u)
    xs, vs, marks = [up(u**cv(r))], [u], []
    for q in range(1,f+1):
        a, d = up(2*v.log1p()), up(w.log1p())
        v = up((a*cv(r/(r-1))).expm1())
        x = min(v,up(v**cv(r)))
        for _ in range(REPEAT):
            y = up(cv(1/r)*x.log1p())
            v = min(v,up((a+y).expm1()))
            p = min(v,up((d+y).expm1()))
            y = bound(q,v,p,r)
            if y >= x:
                break
            x = y
        w = old.w2(q,v,p)
        xs.append(x)
        vs.append(v)
        marks.append([ce(t) for t in (v,p,x,w)])
    if f == 3 and next_power != 2:
        w = bound(f,v,p,next_power)
    return xs,w,marks,vs


def update(us, start, next_power):
    result, detail = [A(0)]*4, {}
    rates = []
    for f,u in enumerate(us):
        if u == 0:
            continue
        r = start if f == 3 else TWO
        xs,w,marks,vs = corners(u,f,r,next_power if f == 3 else TWO)
        # Corner estimates at the input clock. D_a interpolates for a <= s.
        all_log = max(up(2**(f-j)*v.log1p()) for j,v in enumerate(vs))
        rates.append((r,up(all_log.expm1())))
        result[f] = max(result[f],w)
        detail[f] = marks
        for q in range(f):
            z = max(up(2**(f-j)*xs[j].log1p()) for j in range(q,f+1))
            result[q] = max(result[q],up(z.expm1()))
    return result,detail,rates


def schedules():
    for seed in (869917,878700,888500,970600,1050000,2000000,3000000,
                 3500000,3521400,3600000,3700000,3800000,3850000,3880000,3882000):
        yield BASE,seed,TWO
    for seed,power in ((8698000,F(8,3)),(9400000,F(13,5)),(9500000,F(66,25)),
                       (9550000,F(53,20)),(9590000,F(8,3))):
        yield TWO,seed,power
    yield F(17,10),6300000,F(113,50)
    yield F(17,10),6330000,F(34,15)


def row(r, seed, a):
    us = [A(0)]*3+[up(A(seed)/SCALE)]
    record, rates = [], {}
    local = []
    for i in range(1,17):
        us,detail,checks = update(us, r if i==1 else BASE, a if i==1 else TWO)
        assert all(0 < x < 1 for x in us)
        if i==1:
            first = detail[3]
            # At the first scale start at clock s, already covered by clipping.
            checks = [(F(1),us[0])]
        assert all(0<x<1 for _,x in checks)
        local.append(fl(min((-x.log()*cv(z)/2**(i-1)).lower()
                            for z,x in checks)))
        record.append([ce(x) for x in us])
        if i in (4,5,6,8,10,12,14,16):
            price = min((-(K*x).log()*cv(BASE if f==3 else TWO)/2**i).lower()
                        for f,x in enumerate(us))
            if price > 0:
                g = fl(price)
                assert g > 0
                for f,x in enumerate(us):
                    assert K*x < (-(A(g)/SCALE)*2**i/cv(BASE if f==3 else TWO)).exp()
                rates[str(i)] = g
    assert '16' in rates
    early = min([rates['16']]+local)
    assert early>0
    return dict(aspect_min=str(r),seed_e8=seed,new_time_min=str(a),
                first_vpxw_e12=first,stages_e12=record,rate_e8=rates,
                early_rate_e8=early,individual_e8=local)


def conversions():
    checks=[]
    for u,aspect in [(F(63,1000),F(851,500)), (F(633,10000),F(17,10)),
                     (F(959,10000),TWO),(F(955,10000),TWO),
                     (F(95,1000),TWO),(F(94,1000),TWO)]:
        purity = (1+u*u)/(1+u)**2
        assert F(1,2)<purity<1
        checks.append(dict(seed_e8=int(u*SCALE),aspect_max=str(aspect),
            purity_e8=ce(cv(purity),8),
            two_cube_e8=fl(-8*cv(purity).log()/cv(aspect**3)),
            bulk_cube_e8=fl(cv(u).log1p()/cv(aspect**3))))
    return checks


def go(bits,show=False):
    ctx.prec = bits
    old.reserve_test()
    assert old.TAIL == K
    records = []
    for r,seed,a in schedules():
        t = row(r,seed,a)
        if show:
            print(r,seed,a,t["rate_e8"]["16"],t["stages_e12"][0],flush=True)
        records.append(t)
    return dict(scope="Scalar implications using the half shifts and reflection orbits",
                vertices={str(q):vertices(q) for q in range(1,4)},
                conversions=conversions(),passes=REPEAT,tail=K,rows=records)


def main():
    par=ArgumentParser(description=__doc__)
    par.add_argument("--write",action="store_true")
    args=par.parse_args()
    result=go(160,True)
    assert result==go(256)
    body=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print("Both precisions agree", result["conversions"])


if __name__=="__main__":
    main()
