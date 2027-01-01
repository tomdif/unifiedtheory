#!/usr/bin/env python3
"""Reproducible controls for the causal smoothness proposal. Requires NumPy.

No exotic four-manifold is discretised. A two-sheet order with a one-way
relay is the adverse control. All tests use strict (chronological) order.
"""
import json
import math
from math import pi, sin, cos, isqrt
import numpy as np


def budget(n):
    return (8192*(n+1)**4).bit_length()


def cap(n, k):
    return max(2*k-n, 0)**2 <= 2*n*budget(n)


def lower(k, L):
    if k <= L:
        return 0
    return max(k+L-isqrt(4*k*L)-1, 0)


def upper(k, L):
    return k+L+isqrt(4*k*L)+1


def check(n, m, a, b, d):
    L = budget(n)
    lhs = lower(a, L)*lower(b, L)
    rhs = 4*m*upper(d, L)
    return dict(n=n, m=m, A=a, B=b, D=d, L=L, jump_lhs=lhs, jump_rhs=rhs,
                jump_pass=lhs <= rhs, cap_pass=cap(n, m+2))


def volume(h, r):
    """Unit round S^3, spatial volume normalized to one, time in radians."""
    if h <= r:
        return 0.
    q = h-r
    coeff = 0 if r == 0 else 1-r*cos(r)/sin(r)
    return (q*q/2 - (1-cos(q)) + coeff*(1-cos(q)) + r*(q-sin(q)))/(2*pi)


def past(t):
    return (t*t-sin(t)**2)/(2*pi)


def deterministic_bounds():
    # Integrate cap pairs numerically in (a+b, a-b). The normalized joint
    # density is (cos(a-b)-cos(a+b))/(4*pi*sin(r)).
    nodes, w = np.polynomial.legendre.leggauss(56)
    error = 0.
    for r in (0.02, 0.4, 1., 1.7, 2.9):
        for h in ((pi+r)/2, pi):
            u = ((h+r)+(h-r)*nodes[:, None])/2
            v = r*nodes[None, :]
            integrand = (h-u)*(np.cos(v)-np.cos(u))/(4*pi*sin(r))
            value = float((w @ integrand @ w)*r*(h-r)/2)
            error = max(error, abs(volume(h, r)-value))
    assert error < 1e-13
    # Test the collinear extremal case. Fixed q is the null displacement.
    rng = np.random.default_rng(413)
    maxratio = 0.
    for _ in range(50000):
        t0, t1, t2 = np.sort(rng.uniform(0, pi, 3))
        s, h = t1-t0, t2-t1
        r = rng.uniform(0, h)
        if min(s, h-r, r, t0) < 0.005:
            continue
        B = volume(h, r)
        D = volume(h+s, r+s)-B
        A = past(t1)-past(t0)
        assert D > 0 and B > 0 and A*B <= 4*past(t2)*D+1e-14
        maxratio = max(maxratio, A*B/(4*past(t2)*D))
    return dict(max_interval_quadrature_error=error, max_test_ratio=maxratio)


def lightcone_counts():
    """Paired experiments at marked probes on a round S^3 slab.

    z is the final probe at t=pi. x,y at a fixed spatial point straddle
    q, just on the outgoing null boundary of the relay. On the second
    sheet, an event precedes an event on the main sheet exactly if the
    former precedes the relay and the latter follows it. There is no
    traffic in the opposite direction. Strict transitivity follows.
    """
    rng = np.random.default_rng(12182026)
    out = []
    tp = pi/2
    r = pi/100
    tq = tp+r
    for power in (14, 16, 18, 20, 22):
        N = 2**power
        tx, ty = tq-1/N, tq+1/N
        total = np.zeros((3, 4), dtype=np.int64)
        for start in range(0, N, 65536):
            count = min(N-start, 65536)
            t = rng.uniform(0., pi, count)
            w = rng.normal(size=(count, 4))
            w /= np.linalg.norm(w, axis=1)[:, None]
            # q, x, y and z share a spatial point, a distance r from p.
            dist = np.arccos(np.clip(w[:, 0], -1., 1.))
            distp = np.arccos(np.clip(w[:, 0]*cos(r)+w[:, 1]*sin(r), -1., 1.))
            main = rng.random(count) < 0.5
            from_relay = (~main) & (t+distp < tp)
            before_z = t+dist < pi
            gain = (tx <= t+dist) & (t+dist < ty)
            later = before_z & (t-dist > ty)
            loss = before_z & (t-dist > tx) & (t-dist <= ty)
            for i, block in enumerate((before_z, gain, later, loss)):
                total[0, i] += np.count_nonzero(block)
                total[1:, i] += np.count_nonzero(main & block)
            # All remote ancestors of the relay enter the past of y and z,
            # but none enter the past of x or either probe's future.
            total[2, :2] += np.count_nonzero(from_relay)
        row = {}
        for kind, counts in zip(("round", "disconnected", "relay"), total):
            row[kind] = check(N+2, *map(int, counts))
        out.append(row)
    assert all(r["round"]["jump_pass"] and r["disconnected"]["jump_pass"] for r in out)
    assert out[-1]["relay"]["cap_pass"] and not out[-1]["relay"]["jump_pass"]
    return out


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def profiles(order):
    """All triples at all births, with one arbitrary fixed natural labelling."""
    n = order.shape[0]
    assert not np.tril(order).any()
    def bits(row):
        return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
    parents = list(map(bits, order.T))
    future = list(map(bits, order))
    triples = 0
    cap_reject = jump_reject = 0
    for z, p in enumerate(parents):
        cap_reject += int(not cap(z, popcount(p)))
        m = popcount(p)-2
        for y in np.flatnonzero(order[:, z]):
            assert not parents[y] & ~p
            b = popcount(future[y] & p)
            for x in np.flatnonzero(order[:, y]):
                triples += 1
                a = popcount(parents[y] & ~parents[x])-1
                d = popcount(future[x] & p & ~future[y])-1
                assert min(a, b, d) >= 0
                jump_reject += int(not check(z, m, a, b, d)["jump_pass"])
    return dict(n=n, triples=triples, cap_rejections=cap_reject, jump_rejections=jump_reject)


def finite_orders():
    rng = np.random.default_rng(18122026)
    n = 384
    t = np.sort(rng.random(n))*pi
    w = rng.normal(size=(n, 4))
    w /= np.linalg.norm(w, axis=1)[:, None]
    R = np.arccos(np.clip(w@w.T, -1., 1.)) < (t[None, :]-t[:, None])
    r = profiles(R)
    assert not r["cap_rejections"] and not r["jump_rejections"]
    # Independent exact checks of the natural support at large ranks.
    k = 2048
    bad = check(4*k+4, 2*k, k, k, 0)
    assert bad["cap_pass"] and not bad["jump_pass"]
    # Interleave one new minimal and an event above all minima to date.
    # At odd parent size i the new top sees (i+1)//2 ancestors. No triples.
    # A separate control uses a longer slab of the very same smooth product.
    assert all(cap(i, (i+1)//2) and cap(i, 0) for i in range(100000))
    late = rng.uniform(0., 2*pi, 100000)
    space = rng.normal(size=(len(late), 4))
    distance = np.arccos(space[:, 0]/np.linalg.norm(space, axis=1))
    k_long = int(np.count_nonzero(late+distance < 2*pi))
    assert not cap(len(late), k_long)
    return dict(round_all_triples=r, barrier_example=bad,
                long_slab_terminal=dict(n=len(late), k=k_long, passes=cap(len(late), k_long)),
                first_full_past_blocked=next(i for i in range(1,10000) if not cap(i,i)))


def contrasts():
    # Sharp conditional probability of passing every cap at contrast A.
    # Precursor cardinality ranges from 0 to n, one weight per cut.
    accum = {a: 0. for a in (1, 81)}
    rows = []
    for n in range(100000):
        k = min(n, (n + isqrt(2*n*budget(n)))//2)
        assert cap(n, k) and (k == n or not cap(n, k+1))
        for a in accum:
            accum[a] -= math.log10(1 + (n-k)/(a*(k+1)))
        if n+1 in (100, 1000, 10000, 100000):
            rows.append(dict(births=n+1, last_cap=k, log10_upper=accum.copy()))
    return rows



def clock_checks():
    """Compute counts from order only. Coordinates define the test geometry
    and the two candidate initial sets, never the measured past fractions.
    """
    rng = np.random.default_rng(202612190)
    out = []
    for n in [2048, 8192, 16384]:
        t = np.sort(pi*rng.random(n))
        w = rng.normal(size=(n, 4))
        w /= np.linalg.norm(w, axis=1)[:, None]
        level = t < pi/2
        tilted = t < pi/2+0.9*w[:, 0]
        counts = np.empty(n, dtype=np.int64)
        for first in range(0, n, 192):
            last = min(n, first+192)
            ts = t[first:last, None]-t[None, :last]
            dot = np.einsum("ik,jk->ij", w[first:last], w[:last])
            P = (ts > 0) & (dot > np.cos(ts))
            counts[first:last] = P.sum(axis=1)
            for mask in (level, tilted):
                assert not (P[mask[first:last]][:, ~mask[:last]]).any()

        def study(mask):
            # The limiting quantile at probability u is V(u*S)/S.
            k = int(mask.sum())
            obs = np.sort(counts[mask])/k
            u = (np.arange(k)+0.5)/k
            def gap(S):
                target = ((u*S)**2-np.sin(u*S)**2)/(2*pi*S)
                return float(np.max(np.abs(obs-target)))
            return dict(size=k, rank_fraction=k/n, dimensionless_S=k*pi/n,
                        sup_error_rank_time=gap(k*pi/n),
                        sup_error_fixed_slab=gap(pi),
                        ordering_fraction=float(2*counts[mask].sum()/(k*(k-1))))
        out.append(dict(n=n, level=study(level), tilted=study(tilted)))
    assert out[-1]["level"]["sup_error_rank_time"] < .02
    assert out[-1]["level"]["sup_error_fixed_slab"] > .25
    assert out[-1]["tilted"]["sup_error_rank_time"] > .04

    # Sharp partial-footprint test. h = max(pi/2 - angle, 0) is a
    # Lipschitz past cut with half the sphere at positive height.
    # Choose S so that its first-order coefficient matches exactly.
    mass = past(pi/2)
    S = mass*2**(4/3)
    layer = []
    for r in [0.1, 0.05, 0.025, 0.0125]:
        observed = mass-past(pi/2-r)
        l, u = 0., S
        for _ in range(60):
            v = (l+u)/2
            if past(v) < S*past(r)/mass:
                l = v
            else:
                u = v
        target = mass*(l+u)/(2*S)
        layer.append(dict(r=r, actual_deficit_over_r2=(r/2-observed)/r**2,
                          round_target_deficit_over_r2=(r/2-target)/r**2))
    assert abs(layer[-1]["actual_deficit_over_r2"]-1/pi) < .0001
    assert abs(layer[-1]["round_target_deficit_over_r2"]) < .001
    return dict(prefix_quantile_checks=out, partial_footprint=layer)

def main():
    result = dict(
        scope="Causal-order controls only. Marked probes are chosen in advance.",
        statistical_budget="bit_length(8192*(n+1)^4)",
        calibration=deterministic_bounds(),
        orders=finite_orders(),
        clock=clock_checks(),
        log_bounds=contrasts(),
        paired_probes=lightcone_counts())
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
