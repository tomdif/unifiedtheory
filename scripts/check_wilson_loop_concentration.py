"""Finite checks for WILSON_LOOP_CONCENTRATION.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

from flint import arb, ctx


def check_grid():
    grids = 0
    for n in (4, 8, 12, 16, 24, 32, 48, 64):
        a = arb.pi()/n
        total = sum(1/(a*k).sin()**2 for k in range(1, n))
        assert (total*3-(n*n-1)).contains(0)
        assert total < arb(n*n)/2
        for width in {max(1, n//16), (n+15)//16, n//2, n}:
            weights = [sum((2*a*k*u).cos() for u in range(width))**2 +
                       sum((2*a*k*u).sin() for u in range(width))**2
                       for k in range(n)]
            mass = (sum(weights)/width**2)**3
            assert (mass*width**3-n**3).contains(0)
            assert (mass*total*4/n**4 < arb(4*32**3)/n**2)
            grids += 1
    return grids


def check_box_differences():
    # Compare ordered boxes in three and four dimensions. Enumerate all
    # frequencies, including the time frequency when the roots lie on a cut.
    from math import prod
    from flint import acb
    cases = 0
    for n in (4, 8, 12, 16):
        roots = [acb((arb.pi()*2*k/n).cos(), (arb.pi()*2*k/n).sin()) for k in range(n)]
        inv = [0]+[1/(arb.pi()*j/n).sin()**2 for j in range(1, n//2+1)]
        temporal = [sum(inv[max(i, min(t, n-t))] for t in range(n)) for i in range(n//2+1)]
        for d in sorted({1, n//4, n//2}):
            big = 3*n//4
            narrow, wide = [[sum(x**k for k in range(side))/side for x in roots]
                            for side in (d, big)]
            for k in (3, 4):
                mass = cost = arb(0)
                for freq in product(range(n), repeat=k):
                    if not any(freq):
                        continue
                    j = max(min(i, n-i) for i in freq)
                    W = prod(narrow[i] for i in freq)-prod(wide[i] for i in freq)
                    v = (W*W.conjugate()).real
                    mass += v
                    cost += v*(temporal if k == 3 else inv)[j]
                error = mass/n**k - (arb(1)/d**k-arb(1)/big**k)
                assert error.contains(0) and abs(error) < arb("1e-36"), (n, d, k, mass, error)
                assert cost*d*d < 100*n**4
                cases += 1
    return cases


def check_transfer():
    # First rows of powers of symmetric circulant stochastic kernels.
    cases = lags = 0
    for u, v in ((F(1, 4), F(1, 4)), (F(1, 5), F(1, 10)),
                 (F(1, 30), F(1, 80)), (F(1, 8), F(1, 4))):
        assert 1-2*u-2*v >= 0 and 1-4*u >= 0
        kernel = (1-2*u-v, u, v, u)
        powers = [(F(1), F(0), F(0), F(0))]
        for _ in range(24):
            row = powers[-1]
            powers.append(tuple(sum(row[j]*kernel[(i-j) % 4] for j in range(4))
                                for i in range(4)))
        for n in range(8, 25, 2):
            z = 4*powers[n][0]
            assert z == 1+2*(1-2*u-2*v)**n+(1-4*u)**n
            for mask in range(1, 15):
                pairs = [(i, j) for i, j in product(range(4), repeat=2)
                         if ((mask >> i) ^ (mask >> j)) & 1]
                d = [sum(powers[t][(i-j) % 4]*powers[n-t][(j-i) % 4]
                         for i, j in pairs)/z for t in range(n+1)]
                assert d[0] == 0 and d == d[::-1]
                assert all(2*d[t] >= d[t-1]+d[t+1] for t in range(1, n))
                for t in range(1, n//2+1):
                    assert t*d[n//2] <= (n//2)*d[t]
                    lags += 1
                cases += 1
    return cases, lags


def check_thresholds():
    cases = 0
    for x, y, a, m in product(range(-5, 6), range(-5, 6), range(-4, 5), (1, 2, 3, 7)):
        # Average exactly over intervals with all breakpoints on this grid.
        d = F(sum((x > t) != (y > t) for t in range(a, a+m)), m)
        assert d*m == max(0, min(a+m, max(x, y))-max(a, min(x, y)))
        assert d <= min(1, F(abs(x-y), m))
        cases += 1
    return cases


def check_charges():
    cases = 0
    for x, y, t in product((F(8), F(21), F(127)), (F(1), F(3, 2), F(2)),
                           (F(1), F(2, 5), F(1, 13))):
        V, b, density = x**8, y**8, y*y*t/x
        R = x*x/(y*y)
        k4, k6, k8 = (V*density**i for i in (4, 6, 8))
        assert k4**2/(V*b*b) == k8/(b*b) == t**8
        assert R*R*k6**2/(V*b**3) == t**12/y**4
        assert y*k6/(R*b*b) == t**6/y
        cases += 1
    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    cases, lags = check_transfer()
    print(json.dumps({
        "scope": "finite identities only, no Wilson pressure or fixed-period input checked",
        "grid_bounds_arb_256": check_grid(),
        "box_differences_arb_256": check_box_differences(),
        "kernel_event_period_cases": cases,
        "lag_bounds": lags,
        "threshold_intervals": check_thresholds(),
        "charge_identities": check_charges(),
    }, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
