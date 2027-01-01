#!/usr/bin/env python3
"""Independent scalar replay and extra tangent bounds from the 0.820 path table."""
import argparse
from fractions import Fraction as F
import json
import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O to retain the exact and interval checks.")
from wilson_swarm_sectors import A, DEN, ROOT, arb, character, chords, ctx, up
import wilson_swarm_bridge as bridge

SOURCE = ROOT / 'mass_gap_swarm_20261221/route_c_crossover'
G = F(63, 100)


def clock(units, ratio=162, offset=100, extended=False):
    terminal = 3600 if extended else 1800
    direct = []
    entropy = []
    seed = A(units)/DEN
    hist = {n: (4, bridge.initial(seed, n)) for n in (6, 7)}
    t, s, z = 4, 7, hist[7][1]
    prefix = (8, 9, 11, 12, 14, 16, 17, 19)
    used = clipped = 0
    if extended:
        prefix += (21, 22, 24, 25, 27)
    while t < terminal:
        if t < 4+len(prefix):
            k = prefix[t-4]
        else:
            k = max(s+1, min(bridge.round_ratio(ratio*(t+1)), t+1+offset))
        if t+1 == terminal:
            k = 2*terminal
        if extended:
            # Before changing time, this branch already covers size 2(t+1).
            jump = bridge.plain(t, s, z, [2*(t+1)]*3)
            direct.append((t, bridge.lower(jump/t)))
            if 52 <= t+7 < 160 and t % 2 == 1:
                # U(t;2T,2T,2T) at T = t+7, before any clock advance.
                T = t+7
                assert s < 2*T
                prior = bridge.plain(t, s, z, [2*T]*3)
                cost = (A(T)/7)*(-prior-A(t)/T).exp()
                assert 0 < cost < A(29614)/10**6
                entropy.append((T, up(cost)))
        assert t+1 <= s < k
        if 6 <= t < 140:
            cur = z
            for sides in ((s, s), (k, s), (k, k)):
                cur = change(t, s, k, cur, sides, hist, extended)
            assert bridge.plain(t, s, z, [k]*2) > cur
            used += 1
            if k > s+1:
                for i in range(3):
                    assert bridge.plain(t, s, z, [k-int(i == j) for j in range(3)]) > cur
                clipped += 1
        else:
            cur = bridge.plain(t, s, z, [k]*3)
        if s < 140:
            for n in range(s+1, k+1):
                hist[n] = (t, cur if n == k else bridge.plain(t, s, z, [n]*3))
        t, s, z = t+1, k, (cur*(t+1)/t).lower()
    assert s == 2*t and z > 15
    eps, reserve = F(1, 10**6), F(3003, 1000)
    assert (15-arb(reserve)/t).exp() > 10**6
    assert reserve/3*(1-eps) > (1+15*eps)*(1+eps)*(1+eps**2)
    rate = (z/t-arb(reserve)/(t-1)).lower()
    assert rate*t > 15
    if extended:
        assert len(direct) == terminal-4 and min(v for _, v in direct) >= 6250000
        assert [T for T, _ in entropy] == list(range(52, 160, 2))
        assert 160*(-A(159)/16).exp() < A(29614)/10**6
    return dict(units_1e8=units, ratio=ratio, offset=offset, terminal=t, side=s,
                prior_clock_count=len(entropy),
                prior_information_upper_1e8=max((v for _, v in entropy), default=None),
                direct_from=direct[0][0] if extended else None,
                min_direct_rate_1e8=min((v for _, v in direct), default=None),
                clipped=clipped, credit_steps=used, z_lower_1e8=bridge.lower(z),
                rate_lower_1e8=bridge.lower(rate))


def change(t, s, k, z, sides, hist, extended):
    a, old = hist[t]
    v, w = A(s)/t, A(k)/t
    rhs = bridge.h(w, z).upper()
    best = rhs
    choice = None
    dens = (300, 1200, 6000, 25000)
    fractions = range(74, 85, 2)
    if extended:
        dens = (30, 80, 200, 500, 1200, 3000, 6000, 12000, 25000, 60000, 160000, 500000)
        fractions = range(64, 95, 2)
    for den in dens:
        rho = A(1)/den
        C = bridge.ceiling(a, t, s, sides, old, rho)
        for u in sorted({max(a+1, min(t-1, bridge.round_ratio(c*t))) for c in fractions}):
            estimate = (rhs-v*bridge.credit(a, u, t, s, k, rho, C, z)).upper()
            if estimate < best:
                best, choice = estimate, (u, rho, C)
    if choice is None:
        return bridge.inverse(v, rhs)
    u, rho, C = choice
    step = 1
    while bridge.h(w, z+A(step)/1024) > best:
        step += 1
    dz = A(step)/(1024*32)
    bound = bridge.h(w, z+32*dz).upper()
    for i in range(32):
        gain = bridge.credit(a, u, t, s, k, rho, C, z+(i+1)*dz)
        bound = max(bound, (bridge.h(w, z+i*dz)-v*gain).upper())
    return bridge.inverse(v, min(rhs, bound))


def tangents(j, s, j1):
    """Exact supporting lines in x = v/eigenvalue, then an upper hull."""
    assert j > 0 and j1 > 0 and 0 < s < 1
    W = (1-G/4)**2
    v = 1+j/G
    lines = {(F(0), F(0))}
    for d, k in ((F(1), j), (1-s, j1)):
        start = (8-k/d-G)/2
        assert G < start < 4
        grid = [F(i, 100) for i in range(400) if F(i, 100) > start]
        for t in [start]+grid:
            assert 8-k/d-2*t <= G
            f = v*t/(d*t+k)
            b = (1-t/4)*(d*t+k)**2/(2*v*k)
            a = (1-t/4)**2+b*f
            assert b > 0 and a-b*v*G/(d*G+k) <= W
            lines.add((-b, a))
    hull = []
    for m, a in sorted(lines):
        while hull:
            M, A0, prev = hull[-1]
            assert m > M
            x = (A0-a)/(m-M)
            if prev is None or x > prev:
                break
            hull.pop()
        hull.append((m, a, x if hull else None))
    assert hull[-1][:2] == (0, 0)
    # At every breakpoint x >= 1, one of the original lines suffices.
    # Between them the active line is fixed. Check x=1 separately.
    points = [(F(1), max(m+a for m, a in lines))]
    points += [(x, m*x+a) for m, a, x in hull if x is not None and x > 1]
    assert points[0][1] == W and points[-1][1] == 0
    assert all(0 <= z < W for x, z in points[1:])
    need = max((W/x**3-z)/(W-z) for x, z in points[1:])
    c0 = F(-((-need*DEN)//1), DEN)
    c1 = (1-c0)/W
    assert 0 < c0 < 1 and c1 > 0
    assert all(c0+c1*z >= 1/x**3 for x, z in points)
    return c0, c1, len(points)


def verify_modes(B, w):
    lines = list(zip(w['mode_constants'], w['mode_slopes']))
    assert lines == [(356,49),(423,38),(466,32),(542,23),(786,0)]
    c2 = A(0)
    for i in range(4096):
        x, y = 4*B*i/4096, 4*B*(i+1)/4096
        bound = 4*character(1, y)**2/(1+3*c2)
        assert all(bound < (a+b*x**2)/1000 for a, b in lines)
        c2 = character(2, y)
    assert 4*B < 6 and 9*c2**2/(1+3*c2) < A(369)/1000
    mu = character(1, 4*B)
    for h, (a, b) in enumerate(lines):
        moment = B**2*(4+h*(h-1)+2*h*(4-h)*mu+(4-h)*(3-h)*mu**2)
        assert a+b*moment < 630+43*h


def feature_data(u, P, R, Q, star, loops):
    def scale(m):
        return ((1-G/4)/(1-G/m))**2
    b, d, c = F(630,1000), F(43,1000), F(786,1000)
    e = (1-c)*b
    generic = [F(369,1000)]
    for m in range(6, 17):
        h = 1 if m == 6 else F(m//2, 2)
        generic.append(scale(m)*(min(c, b+h*d)-e*(F(1,4)-F(1,m))))
    assert b+4*d >= c and b+2*d <= c
    # Groups carry an allocated trace budget and a bound on the residual.
    qc = Q-4*u**2
    rows = [
        [(375*u**4*qc, star/qc),
         (500*u**6*P, arb(scale(6)*b*(1+c)/2)),
         (750*u**6*R, arb(scale(6)*(b+2*d/3-18*e/36))),
         (1500*u**6*R, arb(scale(6)*(b+2*d/3-14*e/36))),
         (58500*u**8*Q**2, arb(scale(8)*(b+d)*(1+c)/2)),
         (148500*P*Q*u**10, arb(scale(10)*(b+4*d/10-66*e/100))),
         (213000*R*Q*u**10, arb(scale(10)*(b+8*d/10-66*e/100))),
         (445500*R*Q*u**10, arb(scale(10)*(b+8*d/10-62*e/100))),
         (4987875*(u**4*Q)**3, arb(scale(12)*(b+d)*(1+2*c)/3))],
        [(25*u**5*P, arb(scale(5)*(b+4*b**2)/5)),
         (500*u**7*P, arb(scale(7)*b*(15+34*c)/49)),
         (500*u**7*P, arb(scale(7)*(b+2*d/7-32*e/49))),
         (6875*P*Q*u**9, arb(scale(9)*(b+4*d/9-60*e/81)))],
        [(500*P**2*u**10, arb(scale(10)*b*(1+9*c)/10))],
        []]
    assert len(loops) == 9 and sum(q['count'] for q in loops) == 25875
    for q in loops:
        assert len(q['h_vals']) == 8 and q['count'] > 0
        val = b+sum(q['h_vals'])*d/8-q['ncf']*e/64
        rows[0].append((q['count']*u**8*P, arb(scale(8)*val)))
    return rows, max(generic)


def main(bits=160):
    ctx.prec = bits
    def read(tag):
        return json.loads((SOURCE / ('wilson_b0820_'+tag+'.json')).read_text())
    src, w, gem = map(read, ('certified_result', 'witnesses', 'tight_sectors_result'))
    assert src['denominator'] == gem['denominator'] == DEN
    assert src['beta_upper'] == gem['beta_upper'] == '820/1000'
    assert src['gamma_milli'] == 630 and src['mu_milli'] == 723
    assert src['characters']['plaquette_moment'] == '1.12980'
    assert src['heat']['heat_gap_lower'] >= G*DEN
    B = A(41)/50
    verify_modes(B, w)
    u, c = character(1, B), character(2, 4*B)
    Q = A(112980)/100000
    qc = Q-4*u**2
    vacuum = src['endpoint_vacuum_lower']
    assert DEN < vacuum and A(vacuum)/DEN < 1+1500*u**6+246000*u**12
    assert qc > 0 and 4-8*u**2/qc-9000*u**6-12*246000*u**12 > 0
    groups, gen = feature_data(u, 1+3*c**3, 1+3*c**2, Q,
                               A(src['two_link_residual_upper'])/DEN, w['loops8_classes'])
    total, base, prior, rows = F(0), F(0), F(0), []
    assert len(src['fluxes']) == len(gem['sectors']) == 4
    for r, (row, ref) in enumerate(zip(src['fluxes'], gem['sectors'])):
        n = row['sectors']
        assert n == ref['sectors'] == (1,3,3,1)[r] and r == row['odd'] == ref['odd']
        x = A(row['trace_upper'])/DEN
        used = groups[r]
        rem = x-sum(t for t, _ in used)
        assert rem > 0 and all(t > 0 and 0 < g < arb(gen) for t, g in used)
        residual = arb(gen)*rem+sum(t*g for t, g in used)
        j = F(row['loss_upper'], DEN)
        s = F(row['s_min_lower'], DEN)
        prev = F(row['s_star_milli'], 1000)
        j1 = F(row['J1_upper'], DEN)-F(108,1000)*(s-prev)
        J, S, K, p, q, a, b = (F(l, 10**5) for l in ref['witness_1e5'])
        assert J >= j > 0 and prev <= S <= s and K >= j1+F(108,1000)*(s-S)
        assert chords(J, S, K, p, q, a, b, gamma=G) == 8192
        def finish(loss, c0, c1):
            assert c0+c1*gen < 1
            trace = up(arb(c0)*x+arb(c1)*residual)
            op = up(arb(F(row['edge_upper'], DEN)*(1+loss/G)))
            return trace, op, F(n*trace*op**3, vacuum**4)
        tr0, op0, contribution = finish(J, a, b)
        assert tr0 == ref['trace_upper'] and op0 == ref['operator_upper']
        base += contribution
        prior += F(n*row['effective_trace_sharpened_upper']*row['operator_upper']**3, vacuum**4)
        c0, c1, count = tangents(j, s, j1)
        trace, op, improved = finish(j, c0, c1)
        assert 0 < improved < contribution
        total += improved
        rows.append(dict(odd=r, sectors=n, points=count, c0=str(c0), c1=str(c1),
                         trace_upper=trace, operator_upper=op, replay_trace_upper=tr0,
                         replay_operator_upper=op0))
    old, original, revised = (up(arb(t)) for t in (prior, base, total))
    assert old == src['fourth_sharpened_upper_1e8'] == 305412
    assert original == gem['tight_fourth_upper_1e8'] == 301409
    old_clock, new_clock = clock(original), clock(revised, 159, 90)
    assert old_clock['rate_lower_1e8']*10000 >= gem['combined_bridge_propagation']['rate_lower_1e12']
    assert new_clock['rate_lower_1e8'] > 6000000 > old_clock['rate_lower_1e8']
    extra = clock(revised, 155, 110, extended=True)
    assert revised <= 300221 and extra['min_direct_rate_1e8'] >= 6350415
    assert extra['prior_information_upper_1e8'] <= 2961311
    assert extra['rate_lower_1e8'] >= 6266975 and extra['z_lower_1e8'] >= 22861495417
    return dict(extended_clock=extra, beta_upper='820/1000', denominator=DEN, path_recomputed=False, sectors=rows,
                prior_fourth_upper_1e8=old, replay_fourth_upper_1e8=original,
                fourth_upper_1e8=revised, replay_clock=old_clock, tangent_clock=new_clock)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--bits', type=int, choices=(160, 256), default=160)
    args = parser.parse_args()
    record = json.dumps(main(args.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        (ROOT / 'data/wilson_820_replay.json').write_text(record)
    print(record, end='')
