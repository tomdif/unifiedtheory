#!/usr/bin/env python3
"""Finite checks for WILSON_COARSE_PRESSURE.md. No upstream inputs needed."""
import argparse
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")

TOL = 3e-10


def same(x, y):
    assert np.allclose(x, y, rtol=TOL, atol=TOL), (x, y)


def cost(kernel, m):
    gram = kernel.T @ kernel
    cycle = np.trace(np.linalg.matrix_power(gram, m))
    return -np.log(cycle) / m


def check_ring(weights, clock, width, counts):
    mass = weights.sum(axis=1)
    pi = mass / mass.sum()
    transition = weights / mass[:, None]
    root = np.sqrt(np.outer(pi, pi))
    transfer = weights / np.sqrt(np.outer(mass, mass))
    assert np.all(weights > 0)
    assert np.min(np.linalg.eigvalsh(transfer)) > 0
    same(transfer @ np.sqrt(pi), np.sqrt(pi))

    def power(t):
        return np.linalg.matrix_power(transition, t)

    def z(t):
        return np.trace(power(t))

    def k(t):
        return power(t) / pi[None, :]

    def edge(length, u):
        return root**2 * k(u) * k(length-u) / z(length)

    a, v = clock // 2, width // 2
    g = a - width
    p = edge(clock, a)
    same(np.sqrt(p), np.linalg.matrix_power(transfer, a) / np.sqrt(z(clock)))

    # Each strip keeps the two end cuts x,y and the central cut c.
    n = len(pi)
    x, c, y = np.indices((n, n, n)).reshape((3, -1))
    pv = power(v)
    s = pi[c] * pv[c, x] * pv[c, y]
    mxy = k(g)[np.ix_(y, x)]
    strips = np.outer(s, s) * mxy * mxy.T / z(clock)
    center = np.eye(n)[c]
    same(strips.sum(), 1)
    same(center.T @ strips @ center, p)
    embed = center * np.sqrt(s / pi[c])[:, None]
    same(embed.T @ embed, np.eye(n))
    compressed = embed.T @ np.sqrt(strips) @ embed
    local = pv @ np.sqrt(k(g)) @ pv.T
    same(compressed, root * local**2 / np.sqrt(z(clock)))
    drop = (pv @ (k(g)*np.log(k(g))) @ pv.T) / k(a) - np.log(k(a))
    assert drop.min() >= -TOL
    assert np.all(local**2 + TOL >= k(a)*np.exp(-drop))

    # Independent noisy readings with different alphabets.
    channel = np.eye(n)[(c + 2*y + x) % n]
    channel = 0.8*channel + 0.2/n
    other = np.eye(2)[(2*c + y + 3*x) % 2] * 0.7 + 0.15
    reduced = channel.T @ strips @ other
    # Forget the side cuts of a cell, then lift uniformly within each cell.
    # Here the recorded central state indexes the cell.
    uniform_lift = center / center.sum(axis=0)[None, :]
    averaged = uniform_lift @ p @ uniform_lift.T
    oscillation = np.max(np.abs(np.log(averaged / strips)))
    # Approximate recovery by a second noisy channel on the central cut.
    noise = F(1, 10000)
    almost = (1-float(noise))*center + float(noise)/n
    observed = almost.T @ strips @ almost
    eps = np.abs(observed-p).sum()
    assert 0 < eps < 0.001
    counts["strip_laws"] += 1

    for m in (2, 3, 4, 8):
        length = m*clock
        h = np.array([np.sum(edge(length, u) * np.log(k(u)))
                      for u in range(1, length)])
        assert np.all(np.diff(h, 2) >= -TOL)
        counts["entropy_second_differences"] += len(h)-2
        entropy_loss = h[g-1]-h[a-1]
        same(entropy_loss, np.sum(edge(length, a)*drop))
        assert -TOL <= entropy_loss <= 16*width/clock*np.log(z(clock//8))+TOL

        base = np.log(z(clock))-np.log(z(length))/m
        same(cost(np.sqrt(p), m), base)
        raw = cost(np.sqrt(strips), m)
        same(cost(np.sqrt(averaged), m), base)
        assert abs(raw-base) <= oscillation + TOL
        counts["bin_oscillation_bounds"] += 1
        assert base - TOL <= raw
        assert raw <= cost(compressed, m) + TOL
        assert cost(compressed, m) <= base + 2*entropy_loss + TOL
        assert cost(np.sqrt(reduced), m) <= raw + TOL
        counts["ring_costs"] += 1
        if raw > base + 1e-6:
            counts["strict_width_costs"] += 1

        estimated = cost(np.sqrt(observed), m)
        t = np.sqrt(eps)*np.exp(estimated/2)
        assert 0 < t <= 0.5
        assert base <= estimated+4*t+TOL
        counts["perturbed_channels"] += 1


def exact_rates():
    counts = Counter()
    for j in range(2, 40):
        for clock, next_clock in ((j, j+1), ((j+1)**2, (j+2)**2)):
            a = F(2*next_clock, clock)
            # Test each coefficient of the linear telescoping identity.
            for position in range(5):
                X = [F(i == position) for i in range(5)]
                multipliers = (2, 2, 2, a)
                actual = sum((X[i]-X[i+1]/s)/(2**i*clock)
                             for i, s in enumerate(multipliers))
                assert actual == X[0]/clock-X[4]/(16*next_clock)
                counts["telescoping_coefficients"] += 1
            # Convex decreasing hinge profiles, with an arbitrary linear bulk.
            for radius in (F(3, 2), F(2), (2+a)/2, a, a+1):
                def profile(t):
                    return max(radius-t, 0) - 71*t
                c2 = profile(F(1))-profile(F(2))/2
                ca = profile(F(1))-profile(a)/a
                assert 0 <= c2 <= ca <= (2-2/a)*c2
                counts["secant_examples"] += 1
    assert 100-3-80 == 17
    assert 3-1+4*3 == 14
    assert 3-5 == 14-16 == -2
    assert 2**4-1 == 15
    return dict(counts)


def run():
    counts = Counter()
    for n in (2, 3, 4):
        i, j = np.indices((n, n))
        features = 1+(3*i+j+i*j) % 7
        for strength in (1, 200, 4000):
            weights = features @ features.T + strength*np.diag(np.arange(1, n+1))
            for period in (16, 24, 32):
                for width in (2, period//4):
                    check_ring(weights, period, width, counts)
    assert counts["strict_width_costs"] > 0
    return {"scope": "Finite reversible rings and exponent arithmetic only.",
            "rings": dict(counts), "exact": exact_rates()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = json.dumps(run(), sort_keys=True, indent=2, allow_nan=False)+"\n"
    if args.write:
        path = Path(__file__).resolve().parents[1]/"data"/"wilson_coarse_pressure.json"
        path.write_text(output)
    print(output, end="")
