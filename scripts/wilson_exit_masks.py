"""Rigorous one-link cap probabilities and the two-box test in WILSON_EXIT_MASKS.md.

Run with python3 -B scripts/wilson_exit_masks.py. Needs python-flint.
The reconstructed faces in pivot_check are checked without gauge fixing.
"""
import argparse
from itertools import product
import json
from math import prod
from flint import arb, ctx

DIGITS = 12
GRID = 10**DIGITS


def pivot_check(lengths):
    """Check all dependencies in a recursive triangulation of periodic links."""
    dim = len(lengths)
    zero = (0,)*dim
    seen = set()
    pivots = set()
    seeds = set()

    def shift(x, i):
        y = list(x)
        y[i] = (y[i]+1) % lengths[i]
        return tuple(y)

    def reveal(x, i, pair=None):
        e = (x,i)
        assert e not in seen
        if pair is None:
            seeds.add(e)
        else:
            y,j,k = pair
            loop = {(y,j),(shift(y,j),k),(shift(y,k),j),(y,k)}
            assert loop-seen == {e} and len(loop)==4
            assert pair not in pivots
            pivots.add(pair)
        seen.add(e)

    def level(d):
        if d == 0:
            return
        t = d-1
        bottom = sorted((x+(0,)*(dim-t) for x in product(
            *(range(n) for n in lengths[:t]))), key=sum)
        def lift(x, a):
            return x[:t]+(a,)+x[t+1:]
        for a in range(lengths[t]-1):
            for x in bottom:
                reveal(lift(x,a),t)
        end = lengths[t]-1
        reveal(lift(zero,end),t)
        level(t)
        for a in range(end):
            for x in bottom:
                for i in range(t):
                    reveal(lift(x,a+1),i,(lift(x,a),i,t))
        for x in bottom[1:]:
            i = next(i for i,a in enumerate(x) if a)
            y = x[:i]+(x[i]-1,)+x[i+1:]
            reveal(lift(x,end),t,(lift(y,end),i,t))

    level(dim)
    assert len(pivots)==(dim-1)*(prod(lengths)-1)
    assert len(seeds)==prod(lengths)+dim-1
    assert len(seen)==prod(lengths)*dim
    return [list(lengths),len(pivots),len(seeds)]


def cap(h, delta):
    """Probability under exp(h Re u), including the Taylor tail."""
    c = 1-delta**2/2
    s = (1-c*c).sqrt()
    j0, j1 = c.acos(), s
    z = 2*h.bessel_i(1)/h if h else arb(1)
    w = arb(1)
    total = arb(0)
    for n in range(129):
        j2 = (s*c**(n+1)+(n+1)*j0)/(n+2)
        total += w*(j0-j2)
        j0,j1 = j1,j2
        w *= h/(n+1)
    err = abs(h).exp()*abs(w)
    p = (total*2/arb.pi()+arb(0,err))/z
    assert p > 0 and p < 1
    return p


def decimal(x):
    return f"{x//GRID}.{x%GRID:0{DIGITS}d}"


def up(x):
    return decimal(int((GRID*x).upper().ceil().unique_fmpz()))


def lower(x):
    return int(x.lower().floor().unique_fmpz())


def threshold(h, count, limit):
    lo,hi = 0,2*GRID
    while lo+1 < hi:
        mid = (lo+hi)//2
        cost = -count*cap(h,arb(mid)/GRID).log()
        if cost > limit:
            lo = mid
        else:
            assert cost < limit
            hi = mid
    return [decimal(lo),decimal(hi)]


def case(n,t,htext,eps,slack):
    h = arb(htext)
    count = 3*(n**4-1)
    short = 3*(n**3*t-1)
    v = arb(n)/t
    u = (-arb("6.785")/v).exp()
    limit = v*(1+u).log()-(1+u**v).log()
    rows = {}
    for name in ("0.001","0.1","0.25","0.5","1","1.5","1.9","1.99","1.999"):
        d = arb(name)
        p = cap(h,d)
        # The complement cap is tilted in the opposite direction.
        comp = cap(-h,(4-d*d).sqrt())
        assert (p+comp).contains(1)
        rows[name] = dict(p_upper=up(p),short_cost_floor=lower(-short*p.log()),
                          cube_cost_floor=lower(-count*p.log()))
    return dict(n=n,t=t,H=htext,cube_pivots=count,short_pivots=short,table=rows,
                odds_target=eps,quoted_allowance=slack,ceiling_upper=up(limit),
                threshold_odds=threshold(h,count,(1+arb(eps)).log()),
                threshold_allowance=threshold(h,count,arb(slack)),
                threshold_ceiling=threshold(h,count,limit))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits",type=int,default=160)
    args = parser.parse_args()
    ctx.prec = args.bits
    cases = [case(80,16,"4.92","0.0819","0.945275"),
             case(160,20,"4.92","0.1355","2.287639"),
             case(400,54,"1.26","0.1519","2.379047")]
    print(json.dumps(dict(cases=cases, triangulations=[
        pivot_check(box) for box in ((2,),(3,4),(2,4,3),(2,2,2,2),(3,5,4,6),(7,5,6,4))]),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
