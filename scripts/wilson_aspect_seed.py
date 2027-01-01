#!/usr/bin/env python3
"""One Wilson trace criterion for all spatial aspects at least two.

Imports the scalar bridge primitives only. No numerical Wilson path or
strong-coupling estimates enter the conditional implication.
"""
import argparse
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O to retain the interval checks.")
sys.dont_write_bytecode = True

from flint import arb as A, ctx
import wilson_swarm_bridge as br
from wilson_820_replay import change


def down(x):
    return int((x*10**12).lower().floor().unique_fmpz())


def lift(C):
    # q=2, 21 <= t <= 24, 39 <= N <= 40, p=2t/N.
    u = (-C/2).exp()
    assert 2*(A(1)/20)/((A(16)/13)*(1+u)) > u**(A(10)/13)
    rows = []
    for t in (21, 24):
        w = A(40)/t
        entries = []
        for j in range(256):
            lo = 39+A(j)/256
            hi = lo+A(1)/256
            # h_{lo/t} is smaller at fixed z. Thus inverting at lo/t
            # pays at least as much as at any N/t in the interval.
            z = C*t/hi
            for _ in range(3):
                z = br.inverse(lo/t, br.h(w, z))
            entries.append(down(z*40/t))
        assert min(entries) >= 6780000000000
        rows.append(dict(t=t, scaled_parameter_min_1e12=min(entries)))
    # For n/2 <= T < 24m, lift the raw bound at n/2 directly to 48m.
    w = A(96)/39
    z = br.inverse(A(2), w*br.Y(C/2))
    for _ in range(2):
        z = br.inverse(A(2), br.h(w, z))
    assert z > A(20)/975
    return dict(lifts=rows, half_clock_parameter_1e12=down(z))


def propagate():
    t, s = 24, 40
    base = A(678)/100
    z = (base*t/s).lower()
    history = {40: (21, (base*21/40).lower())}
    pending = None
    margins, branches = [], []
    stop, end = 390, 15000
    saved = 0
    while t < end:
        nxt = t+1 if t < 1388 else min(end, t+t//50)
        k = 2*end if nxt == end else br.round_ratio(168*nxt)
        assert t < nxt <= s < k <= 2*nxt
        incoming = z
        if pending is not None:
            # A partial last change on one axis is followed by at most
            # two active axes. Recover the main bound after that step.
            incoming = min(incoming, pending)
        branch = br.plain(t, s, incoming, [2*nxt]*3)
        branches.append(down(branch/t))
        full = br.plain(t, s, z, [k]*3)
        current = full
        if 40 <= t < stop:
            for i, sides in enumerate(((s, s), (s, k), (k, k))):
                current = change(t, s, k, z if i == 0 else current,
                                 sides, history, True)
            saved += 1
        if pending is not None:
            after_two = br.plain(t, s, pending, [k, k])
            assert after_two > current
            margins.append(down(after_two-current))
        pending = (full*nxt/t).lower() if 40 <= t < stop else None
        if s < stop:
            for j in range(s+1, min(k+1, stop)):
                value = current if j == k else br.plain(t, s, z, [j]*3)
                history[j] = (t, value)
        t, s, z = nxt, k, (current*nxt/t).lower()
    assert t == end and s == 2*t and pending is None
    assert len(margins) == saved == stop-40 and min(margins) > 0
    assert min(branches)*975 > 10**12
    c, eps = A(3003)/1000, A(1)/10**6
    assert (15-c/t).exp() > 10**6
    assert c/3*(1-eps) > (1+15*eps)*(1+eps)*(1+eps**2)
    rate = z/t-c/(t-1)
    assert rate > A(1)/975 and t > 15*975
    return dict(steps=len(branches), credit_steps=saved,
                two_step_min_margin_1e12=min(margins),
                direct_rate_lower_1e12=min(branches), terminal=t,
                terminal_z_lower_1e12=down(z), tail_rate_lower_1e12=down(rate))


def aspects(C):
    loss = -2*(1-A(2)/200**2).log()
    rows = []
    for a, b in ((2, 1), (11, 5), (9, 4), (5, 2), (3, 1), (4, 1), (10, 1)):
        v = A(a)/b
        B = br.Y(C/v)
        rows.append(dict(aspect=f'{a}/{b}', log_trace_1e12=down(B),
                         fit_plus_zeta_1e12=down(B-loss), merit_1e12=down(B/v**3)))
    assert rows[1]['merit_1e12'] > rows[2]['merit_1e12'] > 4193000000
    def derivative_sign(x, cost):
        return 3*(1+x.exp())*(br.Y(x)-cost)-x
    roots = []
    for cost in (A(0), loss):
        lo, hi = A(3), C/2
        assert derivative_sign(lo, cost) > 0 and derivative_sign(hi, cost) < 0
        for _ in range(55):
            x = (lo+hi)/2
            y = derivative_sign(x, cost)
            if y > 0:
                lo = x
            else:
                assert y < 0
                hi = x
        l, h = down(C/hi), -down(-C/lo)
        assert h-l <= 2
        roots.append(dict(cost_lower_1e12=down(cost), v_min_1e12=l, v_max_1e12=h))
    return dict(examples=rows, optima=roots)


def main(bits=160):
    ctx.prec = bits
    C = A(6785)/1000
    return dict(constant_milli=6785, scale_divisor=40, gap_denominator=25,
                spatial_min=1522, **lift(C), **propagate(), **aspects(C))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--bits', type=int, choices=(160, 256), default=160)
    options = ap.parse_args()
    result = json.dumps(main(options.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if options.write:
        (Path(__file__).resolve().parents[1] / 'data/wilson_aspect_seed.json').write_text(result)
    print(result, end='')
