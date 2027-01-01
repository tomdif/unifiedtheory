#!/usr/bin/env python3
"""Check WILSON_SHIFTED_RESOLVENT.md with rational and Arb bounds.

The full check_flux_gaps.py --wilson run also verifies both earlier input
tables, including the neutral-orbit restrictions in Cuts.flux.
"""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
import json
import sys

from flint import arb as A, ctx
import wilson_strong_extension as old
import wilson_entropy_extension as entropy

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")
DATA = old.ROOT / 'data'
CAP = 199400
C = F(CAP, 10**6)
GAMMA = F(629, 1000)


class NewCuts(old.Cuts):
    def check(self, packet, capacity):
        scale = F(1) if self.heat else F(966, 1000)
        lifted = {k: v/old.arb(scale) for k, v in capacity.items()}
        return scale*super().check(packet, lifted)


def check_814(witness):
    for folder in ('memory', 'star', 'fourlink', 'sharp'):
        sys.path.insert(0, str(old.SOURCE / folder))
    assert old.MU == 735 and old.ALPHA == 500
    local = old.local(witness['local_duals'], endpoint=814, fine=True, cap=CAP)
    packets = json.loads(old.DATA.read_text())['tree_cuts']
    assert len(packets) == 5
    for packet in packets:
        for row in packet:
            row['lambda_millionths'] *= F(4971, 5000)
    cuts = NewCuts(corr=C, gap=GAMMA)
    cuts.heat = True
    heat = cuts.heat_gap(packets[0])
    cuts.heat = False
    import square
    ctx.prec = 128
    b = A(814)/1000
    one = square.verify(b, A(3)/100, A(107)/100)
    ctx.prec = 128
    u, _, rho, coeff, ratio = old.parameters(b)
    q, pair, info = entropy.characters(b, '1.1274', 122)
    assert 4*u**2 < A(16)/100 and 1500*u**6 < A(1)/10
    assert pair < one < A(346)/1000
    c = old.arb(C)
    residual = ((1+3*c)*one+3*(1-c)*pair)/4
    assert residual < A(212)/1000
    sectors = old.weights(u, q, rho, coeff)
    rows = [cuts.flux(sectors, r, packets[r+1])[0] for r in range(4)]
    return dict(denominator=10**8, local=local, heat=heat, fluxes=rows,
                repeat_ratio_upper=old.up(ratio), single_upper=old.up(one),
                residual_upper=old.up(residual), **info)


def check_chords():
    p, q = A(975)/1000, A(2)/5
    b = (p**3-q**3)/(1/q-1/p)
    a = p+p**2+p**3
    cells = 8192
    for g in [A(629)/1000, A(633)/1000]:
        assert 1+A(".260")/g > A("1.410")

        def second(h):
            return p**3-b*(A("1.410")*h/(A(".325")*h+A(".780"))-1/p)

        def envelope(h):
            f = (1+A(".260")/g)*h/(h+A(".260"))
            return max((1-a*(f-1)).upper(), second(h).upper(), (q**3).upper())

        # The first chord equals one exactly at the left endpoint.
        assert second(g) < 1 and envelope(A(4)) < A(".1")
        for i in range(cells):
            lo = g+(4-g)*i/cells
            hi = g+(4-g)*(i+1)/cells
            assert envelope(lo) < A(".1")+A("1.28")*(1-hi/4)**2
    return cells


def check_modes():
    import soup
    ctx.prec = 128
    b = A(".814")
    end = 4*b
    cells = 4096
    constants = [355, 409, 465, 523, 783]
    slopes = [49, 40, 32, 25, 0]
    for i in range(cells):
        x = end*i/cells
        y = end*(i+1)/cells
        c2 = soup.char(2, x) if i else A(0)
        upper = 4*soup.char(1, y)**2/(1+3*c2)
        for k, l in zip(constants, slopes):
            assert upper < (k+l*x**2)/1000
    c2 = soup.char(2, end)
    assert end < 6 and 9*c2**2/(1+3*c2) < A(".4")
    mu = soup.char(1, end)
    for h, (k, l) in enumerate(zip(constants, slopes)):
        field = b**2*(4+h*(h-1)+2*h*(4-h)*mu+(4-h)*(3-h)*mu**2)
        assert (k+l*field)/1000 < A(".625")+A(".043")*h
    # Support size four or five in the remaining neutral sector.
    assert F(1, 10)+F(128, 100)*F(2, 5) < F(855, 1000)
    # From size 16 on both factors in the upper bound are decreasing.
    costs = []
    for m in range(6, 17):
        h_mean = F(1) if m == 6 else F(m//2, 2)
        cap = min(F(783, 1000), F(625, 1000)+F(43, 1000)*h_mean)
        residual = cap-F(217, 1000)*F(625, 1000)*(F(1, 4)-F(1, m))
        k = (1-GAMMA/4)/(1-GAMMA/m)
        cost = F(1, 10)+F(128, 100)*k**2*residual
        assert cost < F(855, 1000)
        costs.append(cost)
    return dict(cells=cells, nonfundamental_upper=old.up(old.arb(max(costs))))


def initial(ep, rows, residual):
    ctx.prec = 128
    u, q, _, _, _ = old.parameters(A(ep)/1000)
    if ep == 813:
        q = A("1.12701")
    if ep == 814:
        q = A("1.1274")
    qc = q-4*u**2
    cost = A(0)
    assert [r['sectors'] for r in rows] == [1, 3, 3, 1]
    assert [r['odd'] for r in rows] == [0, 1, 2, 3]
    for row in rows:
        x = A(row['trace_upper'])/10**8
        v = A(row['operator_upper'])/10**8
        if row['odd'] == 0:
            other = x-375*u**4*qc
            assert other > 0
            entry = qc/10+A("1.28")*residual
            x = A(".855")*other+375*u**4*entry
        cost += row['sectors']*x*v**3
    return cost/(1+1500*u**6)**4


def main():
    w = json.loads((DATA / 'wilson_shifted_witnesses.json').read_text())
    with redirect_stdout(StringIO()):
        new = check_814(w)
    past = json.loads(old.DATA.read_text())['result']
    current = json.loads((DATA / 'wilson_entropy_extension.json').read_text())
    assert past['denominator'] == current['denominator'] == new['denominator'] == 10**8
    out = dict(endpoint_814=new, modes=check_modes(), chord_cells=check_chords())
    for ep, table, dp, units, rate in [
            (810, past, current['previous'], 1328, F(12, 25)),
            (813, current, current, 2256, F(21, 100)),
            (814, new, new, 2850, F(1, 25))]:
        fourth = initial(ep, table['fluxes'], A(dp['residual_upper'])/10**8)
        assert 0 < fourth < A(units)/10**6, (ep, str(fourth))
        route = entropy.propagate(w[str(ep)], units, rate, terminal=140)
        out['bound_'+str(ep)] = {'fourth_upper_1e8': old.up(fourth), **route}
    print(json.dumps(out, indent=2, sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
