#!/usr/bin/env python3
"""Check the all-sector fourth moment in WILSON_SWARM_SECTORS.md.

Consumes the route C table as an input. The mixed-precision path determinant
calculation and local dual certificates are outside this standalone check.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from pathlib import Path

from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run without -O so every inequality is checked")

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "mass_gap_swarm_20261221/route_c_crossover/wilson_b0817_certified_result.json"
RECORD = ROOT / "data/wilson_swarm_sectors.json"
DEN = 10**8
GAMMA = F(643, 1000)
BASE, STEP, CAP = F(625, 1000), F(43, 1000), F(784, 1000)
HIGH = F(367, 1000)
LINES = [(360, 48), (408, 40), (464, 32), (531, 24), (784, 0)]
# J, s, J1, p, q, c0, c1 in 1/1000 and the two feature bounds in 1/10000.
ROWS = [
    (251, 705, 764, 986, 360, 114, 1259, 8461, 6250),
    (297, 648, 804, 936, 399, 65, 1328, 8372, 6040),
    (269, 658, 758, 981, 402, 65, 1328, 8372, 6040),
    (252, 653, 730, 985, 390, 112, 1262, 8458, 6242),
]


def arb(q):
    return A(q.numerator) / q.denominator


def up(x, scale=DEN):
    return int((x * scale).upper().ceil().unique_fmpz())


def character(j, x):
    return x.bessel_i(j + 1) / x.bessel_i(1)


def geometry():
    axes = range(3)
    vertices = list(product(range(5), repeat=3))

    def step(x, i):
        return tuple((x[k] + (k == i)) % 5 for k in axes)

    links = [(x, i) for x in vertices for i in axes]
    neighbors = {e: set() for e in links}
    seams = {(i, s): [] for i in axes for s in range(5)}
    for x in vertices:
        for i, j in combinations(axes, 2):
            face = frozenset(((x, i), (step(x, j), i), (x, j), (step(x, i), j)))
            for e in face:
                neighbors[e].update(face - {e})
            for a in (i, j):
                seams[a, x[a]].append(face)
    pairs = set()
    for faces in seams.values():
        assert len(faces) == 50
        pairs.update(frozenset((p, q)) for p, q in combinations(faces, 2) if p.isdisjoint(q))
    assert len(pairs) == len({p | q for p, q in pairs}) == 15375

    cycles = 0
    for i in axes:
        for x in vertices:
            if x[i] != 0:
                continue
            loop = set()
            for _ in range(5):
                loop.add((x, i))
                x = step(x, i)
            assert len(loop) == 5
            for e, f in permutations(loop, 2):
                opposite = {a for a in neighbors[e] if a[1] == i}
                assert len(opposite) == 4 and opposite.isdisjoint(loop | neighbors[f])
                assert e not in neighbors[f]
            cycles += 1
    assert cycles == 75
    return dict(same_seam_pairs=len(pairs), winding_cycles=cycles, ordered_pairs=cycles * 20)


def mode_bounds(beta):
    cells = 4096
    end = 4 * beta
    c2 = A(0)
    for i in range(cells):
        x, y = end * i / cells, end * (i + 1) / cells
        upper = 4 * character(1, y)**2 / (1 + 3 * c2)
        for k, l in LINES:
            assert upper < (k + l * x**2) / 1000
        c2 = character(2, y)
    assert end < 6 and 9 * c2**2 / (1 + 3 * c2) < arb(HIGH)
    mu = character(1, end)
    assert LINES[-1] == (1000 * CAP, 0) and HIGH <= BASE < CAP < 1
    for h, (k, l) in enumerate(LINES):
        field = beta**2 * (4 + h*(h-1) + 2*h*(4-h)*mu + (4-h)*(3-h)*mu**2)
        assert (k + l * field) / 1000 < arb(BASE + STEP * h)
    return dict(cells=cells, lines_milli=LINES, base_milli=625, step_milli=43,
                cap_milli=784, higher_degree_milli=367)


def chords(j, s, loss1, p, q, c0, c1, gamma=GAMMA):
    assert j > 0 and 0 < s < 1 and loss1 > 0 and 0 < q < p < 1
    assert 0 < c0 < 1 and c1 > 0
    g = arb(gamma)
    j, s, loss1, p, q, c0, c1 = map(arb, (j, s, loss1, p, q, c0, c1))
    norm = 1 + j / g
    a = p + p**2 + p**3
    b = (p**3 - q**3) / (1/q - 1/p)

    def second(h):
        return p**3 - b * (norm * h / ((1-s)*h + loss1) - 1/p)

    def envelope(h):
        first = 1 - a * (norm * h / (h+j) - 1)
        return max(first.upper(), second(h).upper(), (q**3).upper())

    cells = 8192
    assert second(g) < 1 and envelope(A(4)) < c0
    for i in range(cells):
        lo = g + (4-g)*i/cells
        hi = A(4) if i+1 == cells else g + (4-g)*(i+1)/cells
        assert envelope(lo) < c0 + c1 * (1 - hi/4)**2
    return cells


def features(c0, c1, ordinary, straight):
    def multiplier(m):
        return c1 * ((1 - GAMMA/4) / (1 - GAMMA/m))**2

    assert BASE + 4*STEP >= CAP  # Both factors decrease from 16 onward.
    costs = [c0 + c1 * HIGH]
    for m in range(6, 17):
        h = F(1) if m == 6 else F(m//2, 2)
        residual = min(CAP, BASE + STEP*h) - (1-CAP)*BASE*(F(1, 4) - F(1, m))
        costs.append(c0 + multiplier(m)*residual)
    cost5 = c0 + multiplier(5)*(BASE/5 + 4*BASE**2/5)
    assert max(costs) < ordinary < 1 and cost5 < straight < ordinary
    return dict(nonfund_upper=up(arb(max(costs))), straight5_upper=up(arb(cost5)))


def main():
    ctx.prec = 160
    table = json.loads(SOURCE.read_text())
    assert table['denominator'] == DEN and table['beta_upper'] == '817/1000'
    assert (table['mu_milli'], table['alpha_milli'], table['cap_millionths']) == (721, 550, 200100)
    assert table['gamma_milli'] == GAMMA*1000
    assert table['heat']['heat_gap_lower'] >= DEN*GAMMA
    corr = F(table['cap_millionths'], 10**6)
    assert 0 < table['local']['pair_upper'] <= DEN*corr
    rebate = 3 - 4*F(table['mu_milli'], 1000)
    assert rebate == F(116, 1000)
    d1, d2 = table['single_residual_upper'], table['pair_residual_upper']
    assert 0 < d2 < d1 and table['characters']['pair_residual_upper'] == d2
    assert ((1+3*corr)*d1 + 3*(1-corr)*d2)/4 <= table['two_link_residual_upper']
    dstar = A(table['two_link_residual_upper']) / DEN
    geom = geometry()
    assert table['rp_plaquette_pairs'] == geom['same_seam_pairs']
    beta = A(817) / 1000
    modes = mode_bounds(beta)
    u = character(1, beta)
    assert table['characters']['plaquette_moment'] == '1.12861'
    qc = A(112861)/100000 - 4*u**2
    p5 = 1 + 3*character(2, 4*beta)**3
    vacuum = table['endpoint_vacuum_lower']
    assert 0 < u < A(1)/5 and qc > 0 and p5 > 1
    assert DEN < vacuum and A(vacuum)/DEN < 1 + 1500*u**6 + 246000*u**12
    assert 4 - 8*u**2/qc - (9000*u**6 + 12*246000*u**12) > 0

    total, rounded, previous = A(0), F(0), F(0)
    results = []
    assert [r['odd'] for r in table['fluxes']] == [0, 1, 2, 3]
    assert len(ROWS) == len(table['fluxes'])
    for row, witness in zip(table['fluxes'], ROWS):
        r, count = row['odd'], row['sectors']
        assert count == (1, 3, 3, 1)[r]
        j, s, loss1, p, q, c0, c1 = [F(k, 1000) for k in witness[:7]]
        ordinary, straight = [F(k, 10000) for k in witness[7:]]
        assert 0 < row['loss_upper'] <= DEN*j
        sold = F(row['s_star_milli'], 1000)
        assert 0 < sold <= s <= F(row['s_min_lower'], DEN)
        assert 0 < F(row['J1_upper'], DEN) - rebate*(s-sold) <= loss1
        checks = features(c0, c1, ordinary, straight)
        checks['chord_cells'] = chords(j, s, loss1, p, q, c0, c1)
        assert row['edge_upper'] > 0 and row['trace_upper'] > 0
        v = F(row['edge_upper'], DEN) * (1 + j/GAMMA)
        x = A(row['trace_upper']) / DEN
        if r == 0:
            rest = x - 375*u**4*qc
            assert rest > 0
            effective = arb(ordinary)*rest + 375*u**4*(arb(c0)*qc + arb(c1)*dstar)
        elif r == 1:
            winding = 25*u**5*p5
            assert x > winding
            effective = arb(ordinary)*(x-winding) + arb(straight)*winding
        else:
            effective = arb(ordinary)*x
        assert effective > 0
        v_up = -((-v.numerator*DEN) // v.denominator)
        x_up = up(effective)
        total += count * arb(v)**3 * effective
        rounded += F(count * v_up**3 * x_up, vacuum**4)
        previous += F(count * row['operator_upper']**3 * row['effective_trace_upper'], vacuum**4)
        results.append(dict(odd=r, sectors=count, witness=witness, operator_upper=v_up,
                            effective_trace_upper=x_up, **checks))
    fourth = total / (A(vacuum) / DEN)**4
    assert 0 < fourth < arb(rounded)
    assert rounded <= F(268955, DEN) < previous <= F(table['fourth_upper_1e8'], DEN)
    assert up(fourth) == 268955 and table['fourth_upper_1e8'] == 272087
    return dict(denominator=DEN, beta_upper=table['beta_upper'],
                conditional_input=str(SOURCE.relative_to(ROOT)),
                gamma_milli=643, modes=modes, geometry=geom, fluxes=results,
                endpoint_vacuum_lower=vacuum, two_link_residual_upper=table['two_link_residual_upper'],
                prior_fourth_upper_1e8=table['fourth_upper_1e8'],
                fourth_before_rounding_upper_1e14=up(fourth, 10**14),
                fourth_rounded_rows_upper_1e14=up(arb(rounded), 10**14),
                fourth_upper_1e8=up(fourth))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="also replace the checked JSON record")
    args = parser.parse_args()
    output = json.dumps(main(), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.write:
        RECORD.write_text(output)
    print(output, end="")
