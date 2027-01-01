#!/usr/bin/env python3
"""Recheck the 0.819 scalar sector bounds, assuming the recorded path inputs."""

import argparse
from fractions import Fraction as F
import json

from wilson_swarm_sectors import A, DEN, ROOT, arb, character, chords, ctx, up

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

# (J, s, J1, p, q, c0, c1) in units of 10^-5.
ROWS = [
    (27330, 70584, 77992, 97116, 36581, 4896, 134178),
    (33232, 64772, 83120, 88215, 38201, 5575, 133220),
    (31170, 65749, 79109, 91035, 37776, 5392, 133479),
    (29753, 65159, 76707, 92928, 38387, 5659, 133102),
]
G = F(632, 1000)
BASE, STEP, CAP = F(629, 1000), F(43, 1000), F(786, 1000)


def check_modes(beta):
    lines = [(356, 49), (423, 38), (466, 32), (542, 23), (786, 0)]
    c2, end, cells = A(0), 4*beta, 4096
    for i in range(cells):
        x, y = end*i/cells, end*(i+1)/cells
        bound = 4*character(1, y)**2/(1+3*c2)
        assert all(bound < (a+b*x**2)/1000 for a, b in lines)
        c2 = character(2, y)
    assert end < 6 and 9*c2**2/(1+3*c2) < A(368)/1000
    mu = character(1, end)
    assert lines[-1] == (CAP*1000, 0)
    for h, (a, b) in enumerate(lines):
        field = beta**2*(4+h*(h-1)+2*h*(4-h)*mu+(4-h)*(3-h)*mu**2)
        assert (a+b*field)/1000 < arb(BASE+h*STEP)
    return cells


def multipliers():
    def k(m):
        return ((1-G/4)/(1-G/m))**2

    generic = [F(368, 1000)]
    assert BASE+4*STEP >= CAP
    for m in range(6, 17):
        h = 1 if m == 6 else F(m//2, 2)
        residual = min(CAP, BASE+h*STEP)-(1-CAP)*BASE*(F(1, 4)-F(1, m))
        generic.append(k(m)*residual)
    # Straight five, bent six, rectangular six, L-shaped six,
    # disjoint noncofacial pair, and the two simple seven-loop types.
    specific = [k(5)*(BASE+4*BASE**2)/5, k(6)*BASE*(1+CAP)/2,
                k(6)*(BASE+2*STEP/3-(1-CAP)*BASE*18/36),
                k(6)*(BASE+2*STEP/3-(1-CAP)*BASE*14/36),
                k(8)*(BASE+STEP)*(1+CAP)/2, k(7)*BASE*(15+34*CAP)/49,
                k(7)*(BASE+2*STEP/7-(1-CAP)*BASE*32/49)]
    assert max(specific) < max(generic)
    return max(generic), specific


def main():
    ctx.prec = 160
    path = ROOT / 'data/wilson_swarm_819_path.json'
    source = json.loads(path.read_text())
    assert source['beta_upper'] == '819/1000' and source['denominator'] == DEN
    assert source['mu_milli'] == 722 and source['gamma_milli'] == G*1000
    assert source['heat']['heat_gap_lower'] >= DEN*G
    assert source['characters']['plaquette_moment'] == '1.12960'
    assert source['vdisj_ncf_2plaq_pairs'] == 58500
    beta = A(819)/1000
    modes = check_modes(beta)
    u, c = character(1, beta), character(2, 4*beta)
    P, R = 1+3*c**3, 1+3*c**2
    Q = A(112960)/100000
    qc = Q-4*u**2
    star = A(source['two_link_residual_upper'])/DEN
    vacuum = source['endpoint_vacuum_lower']
    assert DEN < vacuum and A(vacuum)/DEN < 1+1500*u**6+246000*u**12
    assert qc > 0 and 4-8*u**2/qc-9000*u**6-12*246000*u**12 > 0
    generic, specific = multipliers()
    total, old, rows = F(0), F(0), []
    assert [entry['odd'] for entry in source['fluxes']] == [0, 1, 2, 3]
    for row, entry in zip(ROWS, source['fluxes']):
        r = entry['odd']
        j, s, j1, p, q, c0, c1 = [F(n, 100000) for n in row]
        assert j*DEN >= entry['loss_upper'] > 0
        prev_s = F(entry['s_star_milli'], 1000)
        assert prev_s <= s <= F(entry['s_min_lower'], DEN)
        assert j1 >= F(entry['J1_upper'], DEN)-F(112, 1000)*(s-prev_s)
        cells = chords(j, s, j1, p, q, c0, c1, gamma=G)
        fac = arb(c0+c1*generic)
        assert fac < 1
        x = A(entry['trace_upper'])/DEN
        # Each pair gives the trace budget and its sharper multiplier.
        special = [arb(c0+c1*t) for t in specific]
        groups = []
        if r == 0:
            groups = [(375*u**4*qc, arb(c0)+arb(c1)*star/qc),
                      (500*u**6*P, special[1]), (750*u**6*R, special[2]),
                      (1500*u**6*R, special[3]), (58500*(u**4*Q)**2, special[4])]
        if r == 1:
            groups = [(25*u**5*P, special[0]), (500*u**7*P, special[5]),
                      (500*u**7*P, special[6])]
        leftover = x - sum(weight for weight, _ in groups)
        assert leftover > 0 and all(0 < m < fac for _, m in groups)
        trace = up(fac*leftover + sum(weight*m for weight, m in groups))
        op = up(arb(F(entry['edge_upper'], DEN)*(1+j/G)))
        n = entry['sectors']
        assert n == (1, 3, 3, 1)[r]
        total += F(n*trace*op**3, vacuum**4)
        old += F(n*entry['effective_trace_sharpened_upper']*entry['operator_upper']**3, vacuum**4)
        rows.append(dict(odd=r, cells=cells, witness=row, trace_upper=trace, operator_upper=op))
    assert 0 < total < old <= F(source['fourth_sharpened_upper_1e8'], DEN)
    assert total <= F(279159, DEN) and source['fourth_sharpened_upper_1e8'] == 283798
    return dict(beta_upper=source['beta_upper'], denominator=DEN, sectors=rows, mode_cells=modes,
                prior_fourth_upper_1e8=up(arb(old)), fourth_upper_1e8=up(arb(total)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    data = json.dumps(main(), sort_keys=True, indent=2)+'\n'
    if parser.parse_args().write:
        (ROOT / 'data/wilson_swarm_819_sectors.json').write_text(data)
    print(data, end='')
