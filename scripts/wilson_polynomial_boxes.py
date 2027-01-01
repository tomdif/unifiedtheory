#!/usr/bin/env python3
"""Finite arithmetic and geometry checks for WILSON_POLYNOMIAL_BOXES.md."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")

AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def walls():
    """All identities before estimating the uncovered strips."""
    for size in range(3, 39):
        for periods in (1, 2, 9):
            n = size**2 + periods
            vol = n**4
            count = (n//size)**4
            rank = (3*size+1)*(size-1)**3
            missing = 3*vol+1-count*rank
            chains = 8*count*(size-2)**2*(size-1)
            loss = 3*(vol-count*size**4)+1+count*(34*size**2-64*size+33)
            assert 0 < missing-chains == loss
    return 36*3


def step(x, i, sign=1):
    return x[:i]+(x[i]+sign,)+x[i+1:]


def dist(x):
    return max(map(abs, x))


def curl(a, x, i, j):
    return a(x, i)+a(step(x, i), j)-a(step(x, j), i)-a(x, j)


def harmonic_patch(s):
    """Reproduce a nonconstant harmonic curl by a zero-boundary cutoff.

    The primitive is a polynomial in lattice coordinates, with zero divergence.
    We check its curl's adjoint divergence and the identity on every core edge
    after a tree change. All quantities are integers, including the ramp after
    multiplication by s+1. Repeating per color gives the same linear map.
    """
    r = 2*s+2

    def a(x, i):
        k, l = (i+1) % 4, (i+2) % 4
        return (i+1)*x[k]*x[l] + (2*i-1)*x[k] + 3*x[l]

    @lru_cache(None)
    def flux(x, i, j):
        return curl(a, x, i, j)

    origin = (-r,)*4

    @lru_cache(None)
    def integral(x):
        if x == origin:
            return 0
        i = max(i for i in AXES if x[i] > -r)
        y = step(x, i, -1)
        return integral(y)+a(y, i)

    def v(x, i):
        cutoff = min(s+1, max(0, 2*s+1-dist(x)))
        return cutoff*(a(x, i)-integral(step(x, i))+integral(x)) if cutoff else 0

    def core_tree(field):
        # Coordinate-ordered tree rooted at the lower core corner.
        @lru_cache(None)
        def path(x):
            if x == (-s,)*4:
                return 0
            i = max(i for i in AXES if x[i] > -s)
            y = step(x, i, -1)
            return path(y)+field(y, i)
        return lambda x, i: field(x, i)+path(x)-path(step(x, i))

    raw, cut = core_tree(a), core_tree(v)
    matched = checked = 0
    peak = total = 0
    for x in product(range(-r, r+1), repeat=4):
        for i in AXES:
            if x[i] == r:
                continue
            if dist(x) <= s and x[i] < s:
                assert cut(x, i) == (s+1)*raw(x, i)
                matched += 1
            if dist(x) == r and dist(step(x, i)) == r:
                assert v(x, i) == 0
            if dist(x) < r:
                assert sum(flux(x, i, j)-flux(step(x, j, -1), i, j)
                           for j in AXES if i != j) == 0
        for i, j in PLANES:
            if max(x[i], x[j]) == r:
                continue
            f = flux(x, i, j)
            peak = max(peak, abs(f))
            g = curl(v, x, i, j)
            if dist(x) <= s and max(x[i], x[j]) < s:
                assert g == (s+1)*f
            total += g*g
            checked += 1
    assert matched == 8*s*(2*s+1)**3 and checked == 6*(2*r)**2*(2*r+1)**2
    assert peak and total
    cost = Q(total, (s+1)**6*peak**2)
    assert cost < 10000
    return dict(core_edges=matched, faces=checked, normalized_energy=str(cost))


# Conjugation by 1, i, j, k on a common three-color array.
ROTATIONS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
POINTS = tuple(product((-1, 1), repeat=6))


def values(x):
    linear = 2*x[0] + x[1] - x[2] + 2*x[3] - x[5]
    quadratic = sum(x[j]*x[j+3] for j in range(3)) + x[0]*x[1] - x[2]*x[3]
    return linear, quadratic


def rotation_laws(power):
    """A finite synthetic tilt with simultaneous rotations of two triplets."""
    eps = Q(1, 2**power)
    averaged, base = [], []
    for x in POINTS:
        parts = [values(tuple(y*rot[j % 3] for j, y in enumerate(x))) for rot in ROTATIONS]
        assert sum(a for a, _ in parts) == 0
        q = sum(x[j]*x[j+3] for j in range(3))
        assert sum(v for _, v in parts) == 4*q
        raw = [1+eps*a+eps*eps*v for a, v in parts]
        assert min(raw) > 0
        base.append(raw[0])
        averaged.append(sum(raw)/4)
    assert sum(averaged) == sum(base) == len(POINTS)
    raw_error, error = (sum((p-1)**2 for p in law)/len(POINTS) for law in (base, averaged))
    assert error == 3*eps**4
    assert raw_error == 11*eps**2 + 5*eps**4
    return dict(epsilon=str(eps), raw_chi2=str(raw_error), averaged_chi2=str(error))


def comparison(k):
    """Product laws at fixed boundaries, then average dependent boundary data."""
    states = tuple(product((0, 1), repeat=k))
    weights = (Q(1, 7), Q(2, 7), Q(4, 7))
    rates = [[Q(1, 2) + Q((i % 3 + 1)*(w-1), 24) for i in range(k)]
             for w in range(len(weights))]

    def prod(xs):
        total = Q(1)
        for x in xs:
            total *= x
        return total

    laws = [[prod(p if bit else 1-p for bit, p in zip(x, rate))
             for x in states] for rate in rates]
    assert all(sum(law) == 1 for law in laws)
    marginal = [sum(w*p for w, p in zip(weights, values)) for values in zip(*laws)]
    assert sum(marginal) == 1
    omitted = Q(1, 2**(k+10))
    budget = cost = exceptional = Q(0)
    for i, (weight, law) in enumerate(zip(weights, laws)):
        q = [p*(1-omitted if x[0] == x[-1] else 1) for p, x in zip(law, states)]
        left = sum(p*p/u for p, u in zip(q, marginal))
        joint = Q(0)
        for j, (w, other) in enumerate(zip(weights, laws)):
            exact = sum(p*p/o for p, o in zip(law, other))
            factored = prod(1+(a-b)**2/(b*(1-b)) for a, b in zip(rates[i], rates[j]))
            assert exact == factored
            joint += w*factored
        assert left <= joint
        budget += weight*joint
        cost += weight*sum((p-u)**2/u for p, u in zip(law, marginal))
        residual = [p-r for p, r in zip(law, q)]
        err = sum(r*r/u for r, u in zip(residual, marginal))
        third = sum(p**3/u**2 for p, u in zip(law, marginal))
        assert err**2 <= sum(residual)*third
        exceptional += weight*err
    assert cost <= budget-1 and 0 < exceptional <= omitted**2*budget
    return dict(states=len(states), chi_squared=str(cost), jensen_budget=str(budget-1),
                omitted_second_moment=str(exceptional))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    record = dict(scope="Exact finite examples only. No Wilson pressure values or continuum limits.",
                  packing_identities=walls(),
                  harmonic_fields={s: harmonic_patch(s) for s in (1, 2)},
                  rotation=[rotation_laws(p) for p in (4, 5, 8, 16)],
                  comparisons={k: comparison(k) for k in (2, 3, 6)})
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_polynomial_boxes.json").write_text(result)
    print(result, end="")
