#!/usr/bin/env python3
"""Independent finite-clock checks for WILSON_SWARM_BRIDGE.md.

Inputs are upper bounds on U(4;5,5,5), not measured by this script.
All accepted inequalities use Arb balls or integers, including the reported
lower endpoints. Run with --write to refresh data/wilson_swarm_bridge.json.
"""

import argparse
import json
from pathlib import Path

from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError('Run without -O to retain all interval checks.')


def Y(x):
    return (-x).exp().log1p()


def h(v, x):
    return v*Y(x)-Y(v*x)


def inverse(v, rhs):
    """Return a strict lower estimate on the binary matching parameter."""
    assert v > 1 and rhs > 0
    lo, hi = A(0), A(1024)
    for _ in range(60):
        mid = (lo+hi)/2
        if h(v, mid) > rhs:
            lo = mid
        else:
            hi = mid
    assert lo > 0 and h(v, lo) > rhs
    return lo


def plain(t, s, z, targets):
    for k in targets:
        assert t < s < k
        z = inverse(A(s)/t, h(A(k)/t, z))
    return z


def ceiling(a, t, s, sides, old, rho):
    """Bound U(a) on the rotated triple, assuming U(s) < rho."""
    p, q = sides
    assert a < t < s <= p and s <= q
    z1 = plain(a, t, old, [p])
    alpha = A(a)/t
    B = (alpha*h(A(q)/a, z1)).upper()
    y = (B/(1-alpha)).upper()
    w = A(s-t)/(s-a)
    for _ in range(14):
        y = (B+alpha*((y.expm1()**w)*(rho**(1-w))).log1p()).upper()
    return y.expm1().upper()


def credit(a, u, t, s, k, rho, C, end):
    """Lower bound H_{k/s} for every matching parameter up to end."""
    assert a < u < t < s < k and 0 < rho < 1 and C > 0
    v = A(u)/t
    base = (A(t)/s*(Y(v*end)-v*Y(end))).lower()
    assert base > 0
    S = base.expm1().lower()
    d = A(s-u)/(u-a)
    # Retain the log(1+U(s)) term. Log convexity gives U(s) >= S (S/C)^d.
    for _ in range(3):
        S = (base+(A(u)/s)*(S*(S/C)**d).log1p()).expm1().lower()
    sigma, e = A(k)/s, A(k-s)/(u-a)
    cap = h(sigma, -rho.log()).lower()
    x0 = (rho**(-A(u-a)/s)).lower()
    x = C/S
    if x <= x0:
        return cap
    if not (x > x0 and sigma*d*(d+1)*x**e > (d+e)*(d+e+1)):
        return A(0)
    f = x**(-d)*(sigma-x**(-e))
    slope = x**(-d-1)*((d+e)*x**(-e)-sigma*d)
    if not (slope < 0 and f > 0 and
            f+slope*(x0-x) <= x0**(-d)*(sigma-x0**(-e))):
        return A(0)
    return min(cap, (S*f/(1+rho)).lower())


def change(t, s, k, z, sides, history):
    """Two intervals cover every possible incoming matching parameter."""
    a, old = history[t]
    u = max(a+1, min(t-1, (4*t+2)//5))
    v, w = A(s)/t, A(k)/t
    rhs = h(w, z).upper()
    best = rhs
    for den in (1200, 6000, 25000):
        rho = A(1)/den
        C = ceiling(a, t, s, sides, old, rho)
        for step in (16, 64, 256):
            end = z+A(1)/step
            gain = credit(a, u, t, s, k, rho, C, end)
            bound = max(h(w, end).upper(), (rhs-v*gain).upper())
            best = min(best, bound)
    return inverse(v, best)


def initial(seed, k):
    # The first axis uses the direct trace defect. No assumed purity.
    z1 = inverse(A(5)/4, A(k)/4*seed.log1p())
    return plain(4, 5, z1, [k, k])


def lower(x):
    return int((x*10**8).lower().floor().unique_fmpz())


def round_ratio(num):
    q, r = divmod(num, 100)
    return q+int(r > 50 or (r == 50 and q % 2 == 1))


def propagate(units, ratio, stop, terminal, offset, first=8):
    seed = A(units)/10**8
    assert first >= 6
    history = {m: (4, initial(seed, m)) for m in range(6, first+1)}
    t, s, z = 5, first, (history[first][1]*5/4).lower()
    used = clipped = 0
    direct = A(1)
    assert stop <= 139 and terminal > 140
    while t < terminal:
        k = min(round_ratio(ratio*(t+1)), t+1+offset)
        k = max(k, s+1)
        if t+1 == terminal:
            k = 2*terminal
        elif t+1 >= 140:
            # An independent branch covers every side <= 2(t+1) at this clock.
            jump = plain(t, s, z, [2*(t+1)]*3)
            direct = min(direct, (jump/t).lower())
        assert t+1 <= s < k
        if 6 <= t < stop:
            current = z
            for sides in ((s, s), (k, s), (k, k)):
                current = change(t, s, k, current, sides, history)
            # For any target with a frozen axis two full changes suffice.
            assert plain(t, s, z, [k, k]) > current
            used += 1
            if k > s+1:
                for i in range(3):
                    sides = [k]*3
                    sides[i] -= 1
                    assert plain(t, s, z, sides) > current
                clipped += 1
        else:
            current = plain(t, s, z, [k]*3)
        if s < stop:
            for m in range(s+1, k+1):
                history[m] = (t, current if m == k else plain(t, s, z, [m]*3))
        t, s, z = t+1, k, (current*(t+1)/t).lower()

    assert s == 2*t and t >= 120 and z > 15
    eps = A(1)/10**5
    reserve = A(3003)/1000
    assert (15-reserve/t).exp() > 10**5 and A(12).exp() > 10**5
    assert reserve/3*(1-eps) > (1+12*eps)*(1+eps)*(1+eps**2)
    rate = (z/t-reserve/(t-1)).lower()
    assert t*rate > 15
    return dict(seed_upper_1e8=units, ratio_percent=ratio, offset=offset, first=first,
                credit_steps=used, clipped_steps=clipped, terminal_clock=t,
                terminal_side=s, z_lower_1e8=lower(z), rate_lower_1e8=lower(rate),
                direct_from=140, direct_rate_lower_1e8=lower(direct))


def main():
    ctx.prec = 160
    data = Path(__file__).resolve().parents[1] / 'data'
    sectors = json.loads((data / 'wilson_swarm_sectors.json').read_text())
    assert sectors['denominator'] == 10**8 and sectors['beta_upper'] == '817/1000'
    assert sectors['prior_fourth_upper_1e8'] <= 272087
    assert sectors['fourth_upper_1e8'] <= 268955
    shifted = json.loads((data / 'wilson_shifted_resolvent.json').read_text())
    high = json.loads((data / 'wilson_swarm_819_sectors.json').read_text())
    assert high['denominator'] == 10**8 and high['beta_upper'] == '819/1000'
    assert high['prior_fourth_upper_1e8'] <= 283798
    assert high['fourth_upper_1e8'] <= 279159
    rows = {}
    for label, units, first, ratio, offset, num, den in (
        ('bound_810', 132606, 7, 142, 15, 1, 2),
        ('bound_813', 225415, 8, 146, 28, 1, 4),
        ('bound_814', 284326, 8, 155, 68, 87, 1000),
        ('original_817', 272087, 8, 155, 46, 1, 8),
        ('revised_817', 268955, 8, 153, 44, 27, 200),
        ('original_819', 283798, 8, 155, 68, 89, 1000),
        ('revised_819', 279159, 8, 155, 60, 13, 125),
    ):
        if label.startswith('bound_'):
            assert shifted[label]['fourth_upper_1e8'] <= units
        result = propagate(units, ratio, 72, 1800, offset, first)
        for key in ('rate_lower_1e8', 'direct_rate_lower_1e8'):
            assert result[key]*den > num*10**8
        assert num*result['terminal_clock'] > 15*den
        assert result['credit_steps'] == 66
        rows[label] = dict(result, gap=f'{num}/{den}')
    return dict(denominator=10**8, rows=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(main(), indent=2, sort_keys=True, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1] / 'data' / 'wilson_swarm_bridge.json').write_text(record)
    print(record, end='')
