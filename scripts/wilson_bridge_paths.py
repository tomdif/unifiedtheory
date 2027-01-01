#!/usr/bin/env python3
"""Two-slice Wilson algebra, long path geometry, and projection estimates."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import exp, log, log1p
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def multiply(q, r):
    a, b, c, d = q
    x, y, z, w = r
    return np.array([a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
                     a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x])


def star(q):
    return q*np.array([1, -1, -1, -1])


def link_tilt():
    rng = np.random.default_rng(3089)

    def unit():
        v = rng.normal(size=4)
        return v/np.linalg.norm(v)

    for _ in range(80):
        left, right, d = unit(), unit(), unit()
        # Two plaquettes in each traversal direction on each slice.
        corners = [[unit(), unit(), unit()] for _ in range(8)]

        def price(a):
            v = multiply(a, d)
            f = a @ left + v @ right
            for j, (x, y, z) in enumerate(corners):
                q = a if j < 4 else v
                if j % 2:
                    q = star(q)
                f += multiply(multiply(x, q), multiply(y, z))[0]
            return f

        h = np.array([price(u) for u in np.eye(4)])
        assert np.linalg.norm(h) <= 10+1e-12
        for s in (0., 0.125, 0.5, 0.75, 1.):
            a = unit()
            assert abs(price(a)-a @ h) < 1e-12
            v = multiply(a, d)
            assert abs(a @ v-d[0]) < 1e-12
            noise = rng.normal(size=4)
            x = (1-s)*a+s*v+multiply(a, noise)*np.sqrt(s*(1-s))
            centered = multiply(star(a), x)-(1-s)*np.eye(4)[0]-s*d
            assert np.linalg.norm(centered-noise*np.sqrt(s*(1-s))) < 1e-12
    return dict(two_slice_checks=400, tilt_limit_in_units_of_b=10, tolerance="1e-12")


def geometry():
    rows = []
    for length in (2, 3, 4, 7):
        n = 3*length
        connectors = set()
        runs = set()
        paths = 0
        for site in product(range(0, n, length), repeat=3):
            for axis in range(3):
                for offsets in product(range(1, length), repeat=2):
                    paths += 1
                    point = list(site)
                    for j, off in zip((a for a in range(3) if a != axis), offsets):
                        for _ in range(off):
                            connectors.add((tuple(point), j))
                            end = point.copy()
                            end[axis] = (end[axis]+length) % n
                            connectors.add((tuple(end), j))
                            point[j] += 1
                    for _ in range(length):
                        link = (tuple(point), axis)
                        assert link not in runs
                        runs.add(link)
                        point[axis] = (point[axis]+1) % n
        assert runs.isdisjoint(connectors)
        assert paths == 3*(n//length)**3*(length-1)**2
        assert len(runs) == paths*length
        assert Q(len(runs), 3*n**3) == Q(length-1, length)**2
        rows.append(dict(side=n, spacing=length, products=paths, straight_links=len(runs)))
    return rows


def periodic():
    # A sign reading conditioned on one marked step of a positive transfer.
    # Its conditional mean is deliberately asymmetric in the two endpoints.
    tested = bands = 0
    for n, delta in product((2, 4, 7), (0.01, 0.22, 0.91)):
        i, j = np.indices((n, n))
        b = 1.0/(1+((i+3*j) % 5)) + 3*np.eye(n)
        p = b.T @ b + np.eye(n)
        p /= np.linalg.eigvalsh(p)[-1]
        lam, u = np.linalg.eigh(p)
        assert lam.min() > 0
        energy = np.log(lam[None, :]/lam[:, None])
        g = delta*(2*((2*i+j+1) % 7)/6-1)
        insertion = p*g
        power = lambda k: np.linalg.matrix_power(p, k)
        for t in (6, 7, 8, 13, 20):
            z = np.trace(power(t))
            mean = np.trace(insertion @ power(t-1))/z
            variance = 1-mean**2
            a = insertion-mean*p
            block = p @ a @ p
            cond = block/power(3)
            assert np.max(np.abs(cond+mean)) <= delta+1e-12
            v = np.sum(power(3)*power(t-3)*cond**2)/z
            assert v <= delta**2*variance+1e-12
            reflected = np.trace(block.T @ block @ power(t-6))/z
            weights = (u.T @ a @ u)**2 * lam[None, :]**(t-2)/z
            assert abs(reflected-np.sum(weights*np.exp(-2*energy))) < 1e-12
            assert -1e-12 <= reflected <= v+1e-12
            for theta in (-0.5, 0, 0.1, 0.25, 1):
                assert weights[energy <= theta].sum() <= exp(2*theta)*delta**2*variance+1e-12
                bands += 1
            tested += 1
    return dict(rings=tested, signed_band_checks=bands, tolerance="1e-12")


def constants():
    for j in range(1, 101):
        b = Q(j, 5)
        beta = 20*b/(20*b+3)
        assert 1-beta == 3/(20*b+3)
        delta = (1+beta)/(1-beta)**3-1
        assert delta == beta*(4-3*beta+beta**2)/(1-beta)**3
    for j in range(1, 17):
        eps = Q(j, 64)
        a = eps**2/(1-eps)
        assert a <= Q(1, 8)
        for k in range(64, 129):
            lam2 = Q(k, 128)
            assert lam2-a/lam2 >= Q(1, 4)
    examples = []
    for b, length in ((2, 1024), (4, 2048), (8, 4096)):
        n = 4*length
        m = 3*(n//length)**3*(length-1)**2
        beta = exp(-length*log1p(3/(20*b)))
        delta = beta*(4-3*beta+beta**2)/(1-beta)**3
        fraction = -np.expm1(m*log1p(-delta**2))
        assert 0 < fraction <= m*delta**2*(1+1e-14)
        # Use 1-(1-delta^2)^M <= M delta^2 and e^2 < 8.
        exact_beta = Q(20*b, 20*b+3)**length
        assert exact_beta < Q(1, 100)
        # For beta <= 1/100, delta <= 4 beta/(1-beta)^3 <= 5 beta.
        assert Q(4, 1)/Q(99, 100)**3 < 5
        bound = 8*m*(5*exact_beta)**2
        power = 53 if b == 2 else 54
        assert bound < Q(1, 10**power)
        examples.append(dict(b=b, side=n, spacing=length, products=m,
                             certified_below_power_of_ten=-power,
                             log10_signal_bound_at_one=round((2+log(fraction))/log(10), 6)))
    return dict(algebra_checks=100+16*65, illustrative=examples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Local algebra and estimates, no Wilson samples.",
                  tilt=link_tilt(), geometry=geometry(), constants=constants(),
                  periodic=periodic())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_bridge_paths.json").write_text(result)
    print(result, end="")
