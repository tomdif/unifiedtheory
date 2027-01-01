#!/usr/bin/env python3
"""Outward enclosures for the dyadic half-translation test on Wilson tori."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_half_shift_steps.json"
SCALE = 10**8
TAIL = 2**16
REPEAT = 96


def ratio(x):
    return A(x.numerator)/x.denominator


def up(x):
    return x.upper()


def ce(x, n=12):
    return int(up(x * 10**n).ceil().unique_fmpz())


def fl(x, n=8):
    return int((x * 10**n).lower().floor().unique_fmpz())


def w2(q, v, p):
    """Polynomial with nonnegative coefficients after the shift bounds."""
    m, c = 2**q, A(3)**q / 2**q
    assert 1 <= q <= 3 and 1 < c < m and m*m - 2*m + c > 0
    return up((c*v*v + 2*(m-c)*v*p + (m*m - 2*m + c)*p*p)/(m*m))


def full(u, r, f):
    """All corners with j of the f eligible sides doubled, j from 0 through f."""
    assert F(3,2) <= r <= 2 and 0 <= f <= 3 and 0 < u < 1
    t = ratio(1/r)
    v = u
    w = up(u*u)
    answers = [up(u**ratio(r))]
    marks = []
    for q in range(1, f+1):
        b = up(2*v.log1p())
        d = up(w.log1p())
        v = up((b * ratio(r/(r-1))).expm1())
        x = up(min(v, up(v**ratio(r))))
        for _ in range(REPEAT):
            y = up(t*x.log1p())
            v = min(v, up((b+y).expm1()))
            p = min(v, up((d+y).expm1()))
            w = w2(q,v,p)
            x = min(x, up(v**ratio(2-r)*w**ratio(r-1)))
        answers.append(x)
        marks.append([ce(a) for a in (v,p,x,w)])
    return answers, w, marks


def update(ux, r0):
    result = [A(0)] * 4
    detail = {}
    for f,u in enumerate(ux):
        if u == 0:
            continue
        r = r0 if f == 3 else F(2)
        x, w, marks = full(u,r,f)
        result[f] = max(result[f],w)
        detail[str(f)] = marks
        for q in range(f):
            # A length lost at this step is frozen thereafter.
            # The common clock for these cases is the old side s.
            a = max(up((2**(f-j))*x[j].log1p()) for j in range(q,f+1))
            result[q] = max(result[q],up(a.expm1()))
    return result,detail


def reserve_test():
    # Plain enlargement by at most a factor two or four in each direction.
    assert TAIL == 256**2
    for d,k in ((2,256),(4,TAIL)):
        m = (3*d)**3
        assert m * (A(m)/TAIL).exp() < k


def rows():
    for seed in (869917,878700,888500,923402,970600,1020000,1050000,1200000,
                 1500000,1800000,2000000,2500000,3000000,3150000,3160000,3200000,3300000,3400000,
                 3500000,3510000,3520000,3521400):
        yield F(3,2),seed
    for r,a in [(F(8,5),4780000), (F(5,3),5620000), (F(7,4),6540000),
                (F(9,5),7050000)]:
        yield r,a
    for seed in (4000000,5000000,6000000,7000000,8000000,8500000,8600000,
                 8690000,8698000):
        yield F(2),seed


def verify(bits):
    ctx.prec = bits
    reserve_test()
    records = []
    for r0,seed in rows():
        u = up(A(seed)/SCALE)
        ux = [A(0)]*3+[u]
        energy = {}
        first = None
        log = []
        for n in range(1,17):
            ux,detail = update(ux,r0)
            assert all(0 < a < 1 for a in ux)
            if n == 1:
                first = detail['3']
            log.append([ce(a) for a in ux])
            # Rate in units of the original spatial side, for each surviving state.
            price = min((-(TAIL*a).log()*ratio(r0 if f==3 else F(2))/2**n).lower()
                        for f,a in enumerate(ux))
            if price > 0 and n in (4,5,6,8,10,12,14,16):
                rate = fl(price)
                assert rate > 0 and A(rate)/SCALE <= price
                for f,a in enumerate(ux):
                    assert TAIL*a < (-(A(rate)/SCALE)*2**n/
                                     ratio(r0 if f==3 else F(2))).exp()
                energy[str(n)] = rate
        assert '16' in energy
        records.append(dict(ratio=str(r0), seed_e8=seed, rates_e8=energy,
                            first_pass_e12=first, iterates_e12=log))
    return dict(scope="Finite scalar steps assuming the transfer and shift inequalities",
                unit="original spatial side times the gap per tick",
                repeat=REPEAT, reserve=TAIL, rows=records)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    ans = verify(160)
    assert ans == verify(256)
    s=json.dumps(ans,indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print("s/a seed_e8  lower bounds times s in units 1e-8 at steps 5,10,16")
    for row in ans["rows"]:
        print(row["ratio"],row["seed_e8"],
              *(row["rates_e8"].get(n,"-") for n in ("5","10","16")))


if __name__ == "__main__":
    main()

