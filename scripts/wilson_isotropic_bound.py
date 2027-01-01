#!/usr/bin/env python3
"""Check a fourth-moment bound for ordinary isotropic SU(2) through b=161/200.

Reuses the Wilson calculation under the sibling yang_mills_mass_gap checkout.
The JSON contains proof witnesses. No optimization solver is used for replay.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from flint import arb as A, ctx

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data' / 'wilson_isotropic_bound.json'
SOURCE = ROOT.parent / 'yang_mills_mass_gap' / 'circle' / 'plaquette_gap_20261211' / 'physical'
BETA = 805
UNIT = 10**6
CAP = 197500
MU = 738
ALPHA = 500
GAMMA = F(55, 100)
C = F(CAP, UNIT)


def arb(x):
    x = F(x)
    return A(x.numerator)/x.denominator


def up(x, power=8):
    return int((x*10**power).upper().ceil().unique_fmpz())


def down(x, power=8):
    return -up(-x, power)


def local(duals):
    """Re-enclose the pair and four-spin inputs, over the entire coupling interval."""
    import gram
    import cert
    import matrices
    c = cert.c
    ctx.prec = 128
    c.B = A(BETA)/1000
    end = c.ceiling(4*c.B*c.D)
    cells = [(x, min(x+64, end)) for x in range(0, end, 64)]
    bound = max(gram.pair(BETA, a, b) for a, b in combinations_with_replacement(cells, 2))
    assert bound < arb(C)
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    end = c.ceiling(3*c.B*c.D)
    spans = [(x, min(x+170, end)) for x in range(0, end, 170)]
    count = 0
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], CAP)
        # Q <= C^2+(1-C^2)D, with an upward rounding on the millionth grid.
        v[5] = min(v[5], v[4]+(v[0]**2*(UNIT-v[4])+UNIT**2-1)//UNIT**2)
        assert any(matrices.covers(z[0], v) for z in duals)
        count += 1
    return dict(pair_upper=up(bound), pair_intervals=len(cells),
                four_spin_boxes=count, dual_count=len(duals))


def positive_pivots(matrix):
    for k, row in enumerate(matrix):
        pivot = row[k]
        assert pivot > 0
        for r in matrix[k+1:]:
            multiplier = r[k]/pivot
            for j in range(k+1, len(row)):
                r[j] -= multiplier*row[j]


class Cuts:
    """Orbits of the second edge under the stabilizer of the first unoriented edge."""
    def __init__(self):
        import lattice as l
        self.l = l
        self.e = (l.O, 0)
        self.orbit = {(x, i): l.catpair((self.e, (x, i))) for x in l.coords for i in l.J}
        self.count = Counter(self.orbit.values())
        self.keys = {self.orbit[l.targets[k][1]]: k for k in l.cutkeys}
        assert len(self.keys) == len(l.cutkeys)
        self.corner = self.orbit[l.targets[0, 1][1]]
        self.opposite = self.orbit[l.targets[0, 1, 'p'][1]]
        self.coface = {self.corner, self.opposite}
        assert {self.orbit[x] for x in l.faces[self.e]} == self.coface
        assert self.count[self.corner] == 8 and self.count[self.opposite] == 4

    def check(self, packet, capacity):
        """Verify (S5) and the summed per-edge weights after symmetry averaging."""
        l = self.l
        used = Counter()
        total = F()
        for row in packet:
            directions = row['steps']
            assert len(directions) == len(set(directions)) and set(directions) <= {1, 2, 3, 4, 5}
            # Center x plus chosen neighbors other than y. A tree on this torus.
            tree = {l.O} | {l.step(l.O, i) for i in directions}
            edges = l.boundary(tree)
            lam = F(row['lambda_millionths'], UNIT)
            weights = [F(u, UNIT) for u in row['weights_millionths']]
            assert lam > 0 and len(weights) == len(edges) and min(weights) > 0
            flags = [C if x in l.faces[self.e] else F() for x in edges]
            matrix = []
            for i, (x, w) in enumerate(zip(edges, weights)):
                used[self.orbit[x]] += w
                matrix.append([(1-lam/w)*(1-flags[i]**2) if i == j else
                               -C*int(y in l.faces[x])-flags[i]*flags[j]
                               for j, y in enumerate(edges)])
            positive_pivots(matrix)
            total += lam
        for orbit, w in used.items():
            assert arb(w/self.count[orbit]) <= capacity[orbit]
        return total

    def heat_gap(self, packet):
        caps = {k: arb(F(ALPHA, 1000)) if k in self.coface else A(1) for k in self.keys}
        lam = self.check(packet, caps)
        gap = 4*F(MU, 1000)-3+lam
        assert gap >= GAMMA
        return dict(cut_lower=down(arb(lam)), heat_gap_lower=down(arb(gap)))

    def flux(self, sectors, r, packet):
        """Common normalized bounds on d_ij for each number of odd directions."""
        costs = {k: [] for k in self.keys}
        traces = []
        edges = []
        for f, s in sectors.items():
            if sum(f) != r:
                continue
            z = s[()]
            y = max((z-s[j]).upper() for j in range(3))
            assert y > 0
            traces.append(z-int(r == 0))
            edges.append(y)
            for orbit, key in self.keys.items():
                (_, i), (_, j) = self.l.targets[key]
                w = z-s[i]-s[j]+s[key]
                costs[orbit].append(1-w/y)
        lo = {k: min(x.lower() for x in v) for k, v in costs.items()}
        hi = {k: max(x.upper() for x in v) for k, v in costs.items()}
        eta = lo[self.corner]
        assert lo[self.opposite] >= eta > 0
        caps = dict(lo)
        for k in self.coface:
            caps[k] = arb(F(ALPHA, 1000))*eta+(1+arb(C))*(lo[k]-eta)
        lam = self.check(packet, caps)
        loss = (4*(1-arb(F(MU, 1000)))*eta
                + 4*arb(C)*(2*hi[self.corner]+hi[self.opposite]-3*eta)-arb(lam))
        assert loss > 0
        x = max(t.upper() for t in traces)
        y = max(edges)
        v = y*(1+loss/arb(GAMMA))
        report = dict(odd=r, sectors=len(edges), trace_upper=up(x), edge_upper=up(y),
                      operator_upper=up(v), cut_lower=down(arb(lam)), loss_upper=up(loss),
                      corner_lower=down(eta), corner_upper=up(hi[self.corner]),
                      opposite_lower=down(lo[self.opposite]), opposite_upper=up(hi[self.opposite]))
        return report, len(edges)*x*v**3, v, y


def propagation(rows):
    """Integer version of the three successive spatial extensions per row."""
    x = F(1844, 10**6)
    t, length = 4, 5
    for m, k, a, b, c in rows:
        assert t < m and t <= length < k
        for value in (a, b, c):
            r = F(value, 100000)
            assert 0 < r < 1
            assert (1+x)**k * (1+r**length)**t < (1+r**t)**length
            x = r**t
        t, length, x = m, k, r**m
    assert (t, length) == (50, 100)
    assert 1600*x <= 1 and 81*x <= F(777, 1000)**t
    assert F(777, 1000) < F(1023, 1024)**256
    return dict(steps=len(rows), final_time=t, final_side=length,
                ratio_upper='777/1000', gap_lower='1/4')


def lean(source):
    """Build the external propagation lemmas away from both working trees."""
    modules = ['RectTrace', 'RectGrowth', 'RectTail', 'Rect75', 'Rect78', 'RectAll', 'RectThermal']
    with tempfile.TemporaryDirectory(prefix='wilson-isotropic-') as tmp:
        subprocess.run(['lake', 'env', 'bash', '-euc', """
            export LEAN_PATH="$1:$LEAN_PATH"
            build="$1"
            cd "$2"
            target="$3"
            shift 3
            for m in "$@"; do
                lean -o "$build/$m.olean" "$m.lean"
            done
            cd "$target"
            lean CheckWilsonIsotropicBound.lean
        """, '_', tmp, str((source/'fourlink').resolve()),
                        str(ROOT/'scripts'), *modules], cwd=ROOT, check=True)


def check(source, witnesses):
    # All modules are loaded once, at a single upper coupling, to keep caches local.
    for name in ('memory', 'star', 'fourlink', 'sharp'):
        assert (source/name).is_dir(), f'Missing Wilson source {source/name}'
        sys.path.insert(0, str(source/name))
    out = dict(denominator=10**8, beta_upper='161/200', local=local(witnesses['local_duals']))
    packets = witnesses['tree_cuts']
    assert len(packets) == 5
    cuts = Cuts()
    out.update(cuts.heat_gap(packets[0]))
    print('Checked local inequalities and weighted cuts', out, flush=True)

    import square
    import estimate as E
    ctx.prec = 128
    beta = A(BETA)/1000
    residual = square.verify(beta, A(3)/100, A(107)/100)
    ctx.prec = 128
    u, Q, _, _ = E.params(beta)
    sectors = E.sectors(E.compute(beta, True))
    table = [cuts.flux(sectors, r, packets[1+r]) for r in range(4)]
    out['fluxes'] = [row for row, *_ in table]
    raw = sum(z for _, z, _, _ in table)
    _, _, v, y = table[0]
    z, a, d = A(63)/100, A(325)/1000, A(925)/1000
    assert y < v*z
    square.envelope(arb(GAMMA), z, a, d)
    p = a*Q+d*residual
    assert p < Q
    fourth = raw - 375*u**4*v**3*(Q-p)
    out.update(conditional_residual_upper=up(residual), plaquette_upper=up(p),
               raw_fourth_upper=up(raw), fourth_upper=up(fourth))
    print('Fourth moment', fourth, flush=True)
    assert fourth < A(1844)/10**6
    out['propagation'] = propagation(witnesses['route_100000'])
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=SOURCE, help='Wilson physical/ directory')
    parser.add_argument('--write', action='store_true', help='refresh results, preserving proof witnesses')
    parser.add_argument('--lean', action='store_true', help='also check the rectangular proof in Lean')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O so all checks are enabled.')
    record = json.loads(DATA.read_text())
    report = check(args.source, record)
    print(json.dumps(report, indent=2))
    if args.write:
        record['result'] = report
        DATA.write_text(json.dumps(record, indent=2)+'\n')
    else:
        assert record['result'] == report
    if args.lean:
        lean(args.source)


if __name__ == '__main__':
    main()
