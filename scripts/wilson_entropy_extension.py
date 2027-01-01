#!/usr/bin/env python3
"""Interval replay for WILSON_ENTROPY_EXTENSION.md, with no optimizer.

Run python3 -B scripts/wilson_entropy_extension.py. The 0.810 seed is
checked by the separate wilson_strong_extension.py run in the full suite.
"""
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction as F
from math import factorial
import json
import sys

from flint import arb as A, ctx
import wilson_strong_extension as prior

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")
WITNESS = prior.ROOT / 'data' / 'wilson_entropy_witnesses.json'


class TransportedCuts(prior.Cuts):
    def check(self, packet, capacity):
        # Common lambda/weight change leaves the pivot test unchanged.
        scale = F(1) if self.heat else F(122, 125)
        lifted = {k: v/prior.arb(scale) for k, v in capacity.items()}
        return scale * super().check(packet, lifted)


def characters(b, target='1.12701', pair_milli=121):
    import soup
    c = [soup.char(j, b) for j in range(14)]
    a = [soup.char(j, 3*b) for j in range(12)]
    # At j >= 12 bound all leftover factors c_j and c'_j by 1.
    assert b < 1 and 3*b/2 < 2
    tails = {}
    for p in (2, 4):
        assert (A(14)/13)**2*(3*b/28)**p < A(1)/2
        tails[p] = 2*13**2*((3*b/2)**12/factorial(13))**p
    # Test the numerator and denominator together, using a fixed Q-1.
    q = A(target)
    assert 1 < q < 2
    diff = 3*c[2]-(q-1)
    for j in range(1, 12):
        term = sum((k+1)*c[k] for k in range(abs(j-2), j+3, 2))
        term -= (q-1)*(j+1)*c[j]
        assert term > 0
        diff += (j+1)*a[j]**4*term
    assert diff+3*tails[4] < 0
    # Normalizers and L2 norm of the pair derivative.
    lo = {p: 1-sum((j+1)**2*a[j]**p*c[j] for j in range(1, 12))-tails[p]
          for p in (2, 4)}
    assert lo[2] > 0 and lo[4] > 0
    derivative = a[1]**2*((1+3*a[2]**2)/4).sqrt()+tails[2]
    for j in range(2, 12):
        derivative += (j+1)**2*a[j]**2*j*(b/2)**(j-1)/(2*factorial(j+1))
    pair = 4*derivative**2/(lo[2]*lo[4])
    assert pair < A(pair_milli)/1000
    return q, pair, {'pair_normalizer_lower': prior.down(lo[2]),
                     'full_normalizer_lower': prior.down(lo[4]),
                     'derivative_norm_upper': prior.up(derivative),
                     'pair_residual_upper': prior.up(pair),
                     'plaquette_moment': target}


def seed(witnesses):
    # Run in a new process at each endpoint. The sibling caches depend on B.
    for folder in ('memory', 'star', 'fourlink', 'sharp'):
        sys.path.insert(0, str(prior.SOURCE / folder))
    assert prior.MU == 735 and prior.ALPHA == 500 and prior.C == F(199, 1000)
    assert prior.GAMMA == F(633, 1000)
    local = prior.local(witnesses['local_duals'], endpoint=813, fine=True)
    packets = json.loads(prior.DATA.read_text())['tree_cuts']
    assert len(packets) == 5
    cuts = TransportedCuts()
    cuts.heat = True
    heat = cuts.heat_gap(packets[0])
    cuts.heat = False
    import square
    ctx.prec = 128
    b = A(813)/1000
    one = square.verify(b, A(3)/100, A(107)/100)
    ctx.prec = 128
    u, _, rho, coeff, ratio = prior.parameters(b)
    q, pair, info = characters(b)
    assert 4*u**2 < A(16)/100 and 1500*u**6 < A(1)/10
    assert one > pair and one < A(346)/1000
    c = prior.arb(prior.C)
    residual = ((1+3*c)*one+3*(1-c)*pair)/4
    assert residual < A(212)/1000
    vacuum = 1+1500*u**6
    sectors = prior.weights(u, q, rho, coeff)
    table = [cuts.flux(sectors, r, packets[1+r]) for r in range(4)]
    raw = sum(t for _, t, _, _ in table)
    _, _, v, y = table[0]
    z, alpha, d = A(708)/1000, A(432)/1000, A(805)/1000
    assert y < z*v
    square.envelope(prior.arb(prior.GAMMA), z, alpha, d)
    centered = q-4*u**2
    entry = alpha*centered+d*residual
    assert 0 < entry < centered
    fourth = (raw-375*u**4*v**3*(centered-entry))/vacuum**4
    assert 0 < fourth < A(2656)/10**6
    return dict(beta='0.813', denominator=10**8, local=local, heat=heat,
                scale='122/125', fluxes=[r[0] for r in table],
                repeated_ratio_upper=prior.up(ratio), vacuum_lower=prior.down(vacuum),
                single_upper=prior.up(one), residual_upper=prior.up(residual),
                entry_upper=prior.up(entry), normalized_raw_fourth_upper=prior.up(raw/vacuum**4),
                fourth_upper=prior.up(fourth), **info)


def previous():
    # The separate 0.810 replay certifies X,v for its own, older Q.
    ctx.prec = 128
    u, q, _, _, _ = prior.parameters(A(81)/100)
    vacuum = 1+1500*u**6
    old = json.loads(prior.DATA.read_text())['result']
    assert old['denominator'] == 10**8
    cost = A(0)
    _, pair, _ = characters(A(81)/100)
    c = prior.arb(prior.C)
    one = A(old['conditional_residual_upper'])/10**8
    assert one > pair
    residual = ((1+3*c)*one+3*(1-c)*pair)/4
    assert residual < A(212)/1000
    table = old['fluxes']
    assert [row['sectors'] for row in table] == [1, 3, 3, 1]
    assert [row['odd'] for row in table] == [0, 1, 2, 3]
    for row in table:
        x = A(row['trace_upper'])/10**8
        v = A(row['operator_upper'])/10**8
        if not row['odd']:
            centered = q-4*u**2
            entry = (432*centered+805*residual)/1000
            assert 0 < entry < centered
            x -= 375*u**4*(centered-entry)
            assert x > 0
        cost += row['sectors']*x*v**3
    fourth = cost/vacuum**4
    assert fourth < A(1584)/10**6
    return {'fourth_upper': prior.up(fourth), 'residual_upper': prior.up(residual)}


def binary(order, z):
    return order*(-z).exp().log1p()-(-order*z).exp().log1p()


def propagate(sides, seed_units, rate, terminal=120):
    ctx.prec = 160
    t, length, z = 4, 5, None
    for k in sides:
        assert isinstance(k, int) and t+1 <= length < k
        for _ in range(3):
            order = A(length)/t
            # Only the first change uses the raw fourth moment.
            if z is None:
                rhs = (A(k)/t)*(A(seed_units)/10**6).log1p()
            else:
                rhs = binary(A(k)/t, z)
            low, high = A(0), A(128)
            for _ in range(52):
                mid = (low+high)/2
                if binary(order, mid) > rhs:
                    low = mid
                else:
                    high = mid
            assert low > 0 and binary(order, low) > rhs
            z = low
        z = (z*(t+1)/t).lower()
        t, length = t+1, k
    assert (t, length) == (terminal, 2*terminal) and t >= 120
    # Check the exponential tail with a clock-dependent initial reserve.
    if rate >= F(1, 10):
        assert z > 15 and (15-A(3003)/(1000*t)).exp() > 10**5 and A(12).exp() > 10**5
        eps = A(1)/10**5
        assert (1+eps*100)*(1-eps) > (1+12*eps)*(1+eps)*(1+eps**2)
        lower = z/t-A(3003)/(1000*(t-1))
    else:
        assert rate >= F(1, 25) and z > 6
        assert (6-A(33)/(10*t)).exp() > 100 and A(5).exp() > 100
        eps = A(1)/100
        assert (1+10*eps)*(1-eps) > (1+5*eps)*(1+eps)*(1+eps**2)
        lower = z/t-A(33)/(10*(t-1))
    assert lower > prior.arb(rate)
    return {'initial_fourth_millionths': seed_units, 'terminal_clock': t,
            'terminal_parameter_lower_1e8': prior.down(z),
            'rate_lower_1e8': prior.down(lower), 'gap': str(rate)}


if __name__ == '__main__':
    data = json.loads(WITNESS.read_text())
    with redirect_stdout(StringIO()):
        out = seed(data)
    out['previous'] = previous()
    out['route_810'] = propagate(data['sides_810'], 1584, F(2, 5))
    out['route_813'] = propagate(data['sides_813'], 2656, F(1, 9))
    print(json.dumps(out, indent=2, sort_keys=True, allow_nan=False))
