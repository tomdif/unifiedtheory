"""Directed integer bounds for the coupled Wilson corner implication.

No measured trace or estimate of the reference trajectory is an input to this
check. All fixed point numbers are integer multiples of 1/D.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt
import json


if not __debug__:
    raise RuntimeError("Do not disable the checks")

D = 10**36
HI = F(5633, 4096)


def ceil_div(a, b):
    assert b > 0
    return -((-a)//b)


def ceil8(n, den):
    # Three nested floor square roots give the floor eighth root.
    assert n >= 0 and den > 0
    y = isqrt(isqrt(isqrt(n//den)))
    y += int(y**8*den < n)
    assert y**8*den >= n and (not y or (y-1)**8*den < n)
    return y


@lru_cache(maxsize=8192)
def power(x):
    return ceil8(x**11, D**3)


def mesh():
    # Vertices of the upper envelope of lower tangents to z^(14/3).
    points = []
    last = F(0)
    for a in (F(85, 100), F(92, 100), F(97, 100), F(1)):
        x = 11*(a**14-last**14)/(14*(a**11-last**11))
        y = (14*x*a**11-11*a**14)/3
        assert 0 < x < 1 and y >= 0 and (not points or points[-1][0] < x)
        assert y == (14*x*last**11-11*last**14)/3
        points.append((x, y))
        last = a
    points.append((F(1), F(1)))
    return points


VERTICES = mesh()


def total(m):
    return sum(comb(len(m)-1, i)*x for i, x in enumerate(m))


def clock(m):
    return sum(comb(len(m)-1, i)*2**i*power(ceil_div(x, 2**i))
               for i, x in enumerate(m))


def caps(m, offset):
    return [2**(i+offset)*power(ceil_div(x, 2**(i+offset))) for i, x in enumerate(m)]


def grow(rows, q):
    # Penalty terms below use one denominator 3*D**14. The numerator
    # produced by tangent() is in units of D times this denominator.
    scale = 3*D**14
    pts = []
    for i in range(q):
        s = ceil8(max(m[i] for m in rows)*D**7, 2**i)
        if i:
            s = 935*s//1000
        pts.append((14*s**11*D**3, 11*s**14))

    def tangent(i, x, y):
        b, c = pts[i]
        return b*x-c*y

    a = [comb(q, i) for i in range(q+1)]
    out, high = [], 0
    for m in rows:
        v = total(m)
        assert len(m) == q and min(m) >= 0 and 3*v < D
        p = ceil_div(power(D+v)*(4096*D+v), 4096*D)-D
        plus, minus = caps(m, 0), [-x for x in caps(m, 1)]
        zero = [(minus[0], 1, 0)]
        for x, y in VERTICES:
            penalty0 = y.numerator*tangent(0, plus[0], m[0])//(y.denominator*scale)
            zero.append((x.numerator*plus[0], x.denominator, penalty0))

        for rest in product(*zip(plus[1:], minus[1:])):
            penalty1 = sum(comb(q-1, i)*tangent(i, z, m[i])
                           for i, z in enumerate(rest, 1))//scale
            for num, den, penalty0 in zero:
                ts = [num]+[x*den for x in rest]
                gs = [sum(ts[i:]) for i in range(q+1)]
                offset = p*den-sum(z*w for z, w in zip(gs, a))
                H = [max(0, ceil_div(z*2**q+offset, den*2**q)) for z in gs]
                x = H[0]
                const = ceil_div(sum(a[i]*H[i]**2*2**(q-i) for i in range(1, q+1)), 2**q)
                const -= (penalty0+penalty1)*D
                # R is rounded up from the smaller root. Check both endpoints.
                R = max(0, ceil_div(D-x-isqrt((D-x)**2-2*(x*x+const)), 2))
                assert R <= 12*D//1000
                assert R*R+(x+R)**2+const <= 2*D*R
                assert (D//2)**2+(x+D//2)**2+const < D*D
                high = max(high, R)
                H[0] += R
                out.append(tuple(ceil_div(z*D, D-R) for z in H))
    return out, high


@lru_cache(maxsize=None)
def step(h):
    rows = [(h,)]
    costs, totals = [], [power(h)]
    for q in range(1, 4):
        rows, R = grow(rows, q)
        assert len(rows) == 6**q * 2**(q*(q-1)//2)
        assert 2*max(map(total, rows)) < D
        costs.append(R)
        totals.append(max(map(clock, rows)))
    corners = []
    for q in range(4):
        p = D+totals[q]
        for R in costs[q:]:
            p = ceil_div(p*(1000*D+1013*R), 1000*D)
        corners.append(p-D)
    return max(corners), corners, costs


def exp_upper(z):
    x = z/128
    assert 0 <= x <= 1
    return (sum(x**j/factorial(j) for j in range(13))+2*x**13/factorial(13))**128


def evaluate(a, count):
    start = F(a)*D
    assert start.denominator == 1
    h = int(start)
    sequence = []
    for _ in range(count):
        h, corners, costs = step(h)
        if not sequence:
            first = dict(corners=corners, costs=costs)
        sequence.append(h)
    return dict(input=a, first=first, J=count, sequence=sequence)


def main():
    cases = ((".14315", 26, 3962, ".017"),
             (".143", 21, 806, ".087"),
             (".1425", 19, 426, ".169"),
             (".141", 17, 226, ".290"),
             (".14", 16, 164, ".345"),
             (".12", 13, 63, ".899"),
             (".10330", 13, 63, "1.216"),
             (".097382", 12, 46, "1.310"))
    a = F(".143")
    assert step(int(a*D))[0] < a*D
    assert 1/F(".988") < F("1.013")
    assert F(3, 2)*(1+F("1.013")*F(".012"))**3 < 2
    assert HI < F(3, 2)
    assert exp_upper(F(".24707"))*(1+a*a) < (1+a)**2
    larger = F(".14315")
    assert exp_upper(F(".24729"))*(1+larger**2) < (1+larger)**2
    rows = []
    for u, count, B, g in cases:
        row = evaluate(u, count)
        assert HI**count < B
        assert row["sequence"][-1]*exp_upper(F(g)*B) < D*a
        row.update(B=B, rate=g)
        rows.append(row)
    print(json.dumps(dict(scale=D, rows=rows, pressure_threshold=".24729",
                          scope="Exact arithmetic for finite implications. No Wilson trace evaluated."),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
