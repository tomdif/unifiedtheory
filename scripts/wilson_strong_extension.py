#!/usr/bin/env python3
"""Check the 1/3 gap estimate for ordinary isotropic SU(2) through b=81/100.

Use python-flint and the sibling Wilson proof. All inequalities are
rechecked from integer witnesses, including the enlarged tree boundaries.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import factorial
from pathlib import Path
import subprocess
import sys
import tempfile

from flint import arb as A, ctx

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data' / 'wilson_strong_extension.json'
SOURCE = ROOT.parent / 'yang_mills_mass_gap' / 'circle' / 'plaquette_gap_20261211' / 'physical'
BETA = 810
UNIT = 10**6
CAP = 199000
MU = 735
ALPHA = 500
GAMMA = F(633, 1000)
C = F(CAP, UNIT)


def arb(x):
    x = F(x)
    return A(x.numerator)/x.denominator


def up(x, power=8):
    return int((x*10**power).upper().ceil().unique_fmpz())


def down(x, power=8):
    return -up(-x, power)


def local(duals, *, endpoint=BETA, fine=False, cap=CAP):
    """Re-enclose the pair and four-spin inputs, over the entire coupling interval."""
    import gram
    import cert
    import matrices
    c = cert.c
    ctx.prec = 128
    c.B = A(endpoint)/1000
    end = c.ceiling(4*c.B*c.D)
    if fine and endpoint == 814:
        assert end > 512
        grid = [*range(0, 512, 32), *range(512, end, 64), end]
    elif fine:
        assert end > 640
        grid = [*range(0, 384, 8), *range(384, 640, 32), *range(640, end, 64), end]
    else:
        grid = [*range(0, end, 64), end]
    cells = list(zip(grid, grid[1:]))
    bound = max(gram.pair(endpoint, a, b) for a, b in combinations_with_replacement(cells, 2))
    assert bound < arb(F(cap, UNIT))
    for z in duals:
        assert matrices.exact(z, MU, ALPHA) < 0
    end = c.ceiling(3*c.B*c.D)
    spans = [(x, min(x+170, end)) for x in range(0, end, 170)]
    count = 0
    for box in combinations_with_replacement(spans, 4):
        v = cert.cell(box, UNIT)
        v[0] = min(v[0], cap)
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


def parameters(beta):
    """Uniform factors for single and repeated traversals on [0, beta]."""
    import soup
    u, Q, R = soup.params(beta)
    q = A(1008)/1000

    # S_j(x) = (j+1)! I_{j+1}(x) / (x/2)^(j+1) is increasing.
    def radial(j, x):
        if x.is_zero():
            return A(1)
        return factorial(j+1)*x.bessel_i(j+1)/(x/2)**(j+1)

    # 6 c_2(b) / (2 c_1(b))^2 = S_0(b) S_2(b) / S_1(b)^2.
    ratios = []
    for k in range(256):
        lo, hi = k*beta/256, (k+1)*beta/256
        ratios.append(radial(0, hi)*radial(2, hi)/radial(1, lo)**2)
    ratio_upper = max(r.upper() for r in ratios)
    assert ratio_upper < q**2
    # The crude ratio b/(4 c_1(b)) is increasing.
    assert beta/(4*u) < q*102/100
    assert F(3, 4)*F(102, 100)**3 < 1
    assert F(3, 5)*F(102, 100)*F(3, 2) < 1

    # Monotonicity after removing the common vacuum factor.
    assert 1500*u**6 < A(1)/10 and 4*u**2 < A(16)/100 and Q > 1
    rho = 2*q**2/3
    c = soup.char(2, 4*beta)
    f, P = 1+3*c, 1+3*c**3
    assert 0 < rho < 1 and 4*rho**2 > f and 4*rho**3 > R
    assert rho**2*f < R and 1 < P
    assert all(v < 1 for v in (rho**2*R, rho**3*f, 4*rho**4))
    assert 4-P < 3 and 4*rho**2-P < 3*rho**2 and 4*rho**3-P < 3*rho
    assert R-P < 3*rho**7
    return u, Q, rho, {3: P, 2: R, -2: 4*rho**3, 1: 4*rho**2, 0: A(4)}, ratio_upper


def weights(u, Q, rho, coeff):
    """Loop logarithms as in memory/estimate.py with the sharper parameter."""
    import lattice as l
    import resolvent
    import estimate
    P = coeff[3]
    corr = defaultdict(Counter)
    for ((n, m, a, k), f), row in l.enumerate_short().items():
        new = Q if n == 4 else coeff[k]*rho**m
        tail = P*rho**a + 3*rho.sqrt()**n
        change = u**n*(new-tail)/(2*n)
        for key in l.targets:
            corr[f][key] += row[key]*change
    logs = {}
    for h in l.bits:
        base = resolvent.transform(h, u, rho, True)
        aux = resolvent.transform(h, u*rho.sqrt(), A(1), False)
        logs[h] = {k: P*base[k]+3*aux[k]+sum(l.sign(h, f)*corr[f][k] for f in l.bits)
                   for k in l.targets}
        print('Checked seam signs', h, flush=True)
    sectors = estimate.sectors(logs)
    # Center only the single plaquette feature, after taking the exponential.
    for k, edges in l.targets.items():
        count = 375-4*len(edges)+int(len(edges) == 2 and edges[1] in l.faces[edges[0]])
        sectors[l.O][k] -= count*4*u**6
    return sectors


class Cuts:
    """Orbits of the second edge under the stabilizer of the first unoriented edge."""
    def __init__(self, *, corr=C, gap=GAMMA):
        import lattice as l
        self.corr, self.gap = corr, gap
        self.l = l
        self.e = (l.O, 0)
        self.orbit = {(x, i): l.catpair((self.e, (x, i))) for x in l.coords for i in l.J}
        self.count = Counter(self.orbit.values())
        # Include one representative of every remaining ordered pair orbit.
        seen = {self.orbit[l.targets[k][1]] for k in l.cutkeys}
        for j, orbit in self.orbit.items():
            if j != self.e and orbit not in seen:
                key = ('wide', *j)
                l.cutkeys.append(key)
                l.targets[key] = (self.e, j)
                seen.add(orbit)
        assert len(seen) == 44 and len(self.count) == 45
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
            tree = {tuple(x) for x in row['vertices']}
            assert len(tree) == len(row['vertices']) <= 6 and tree <= set(l.coords)
            assert l.O in tree and l.axes[0] not in tree
            internal = sum(l.step(x, 2*i) in tree for x in tree for i in l.J)
            assert internal == len(tree)-1
            reached = {l.O}
            for _ in range(len(tree)-1):
                reached |= {l.step(x, d) for x in reached for d in l.directions} & tree
            assert reached == tree
            edges = l.boundary(tree)
            lam = F(row['lambda_millionths'], UNIT)
            weights = [F(u, UNIT) for u in row['weights_millionths']]
            assert lam > 0 and len(weights) == len(edges) and min(weights) > 0
            flags = [self.corr if x in l.faces[self.e] else F() for x in edges]
            matrix = []
            for i, (x, w) in enumerate(zip(edges, weights)):
                used[self.orbit[x]] += w
                matrix.append([(1-lam/w)*(1-flags[i]**2) if i == j else
                               -self.corr*int(y in l.faces[x])-flags[i]*flags[j]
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
        assert gap >= self.gap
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
            caps[k] = arb(F(ALPHA, 1000))*eta+(1+arb(self.corr))*(lo[k]-eta)
        lam = self.check(packet, caps)
        loss = (4*(1-arb(F(MU, 1000)))*eta
                + 4*arb(self.corr)*(2*hi[self.corner]+hi[self.opposite]-3*eta)-arb(lam))
        assert loss > 0
        x = max(t.upper() for t in traces)
        y = max(edges)
        if r == 0:
            # Neutral shifted comparison in WILSON_SHIFTED_RESOLVENT.md
            assert min(lo.values()) >= A(675)/1000
            assert loss >= A(26)/100 and loss+arb(lam) <= A(82)/100
        v = y*(1+loss/arb(self.gap))
        report = dict(odd=r, sectors=len(edges), trace_upper=up(x), edge_upper=up(y),
                      operator_upper=up(v), cut_lower=down(arb(lam)), loss_upper=up(loss),
                      corner_lower=down(eta), corner_upper=up(hi[self.corner]),
                      opposite_lower=down(lo[self.opposite]), opposite_upper=up(hi[self.opposite]))
        return report, len(edges)*x*v**3, v, y


def propagation(rows):
    """Integer version of the three successive spatial extensions per row."""
    x = F(1635, 10**6)
    t, length = 4, 5
    for m, k, a, b, c in rows:
        assert t < m and t <= length < k
        for value in (a, b, c):
            r = F(value, 100000)
            assert 0 < r < 1
            assert (1+x)**k * (1+r**length)**t < (1+r**t)**length
            x = r**t
        t, length, x = m, k, r**m
    assert (t, length) == (80, 160)
    assert 1600*x <= 1 and 81*x <= F(716, 1000)**t
    assert F(716, 1000) < F(299, 300)**100
    return dict(steps=len(rows), final_time=t, final_side=length,
                ratio_upper='716/1000', gap_lower='1/3')


def lean(source):
    """Build the external propagation lemmas away from both working trees."""
    modules = ['RectTrace', 'RectGrowth', 'RectTail', 'Rect75', 'Rect78', 'RectAll', 'RectThermal']
    with tempfile.TemporaryDirectory(prefix='wilson-extension-') as tmp:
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
            lean CheckWilsonStrongExtension.lean
        """, '_', tmp, str((source/'fourlink').resolve()),
                        str(ROOT/'scripts'), *modules], cwd=ROOT, check=True)


def check(source, witnesses):
    # All modules are loaded once, at a single upper coupling, to keep caches local.
    for name in ('memory', 'star', 'fourlink', 'sharp'):
        assert (source/name).is_dir(), f'Missing Wilson source {source/name}'
        sys.path.insert(0, str(source/name))
    out = dict(denominator=10**8, beta_upper='81/100', local=local(witnesses['local_duals']))
    packets = witnesses['tree_cuts']
    assert len(packets) == 5
    cuts = Cuts()
    out.update(cuts.heat_gap(packets[0]))
    print('Checked local inequalities and weighted cuts', out, flush=True)

    import square
    ctx.prec = 128
    beta = A(BETA)/1000
    residual = square.verify(beta, A(3)/100, A(107)/100)
    ctx.prec = 128
    u, Q, rho, coeff, ratio = parameters(beta)
    vacuum = 1+1500*u**6
    sectors = weights(u, Q, rho, coeff)
    table = [cuts.flux(sectors, r, packets[1+r]) for r in range(4)]
    out['fluxes'] = [row for row, *_ in table]
    raw = sum(t for _, t, _, _ in table)
    _, _, v, y = table[0]
    z, a, d = A(708)/1000, A(432)/1000, A(805)/1000
    assert y < v*z
    square.envelope(arb(GAMMA), z, a, d)
    centered = Q-4*u**2
    p = a*centered+d*residual
    assert 0 < p < centered
    fourth = (raw - 375*u**4*v**3*(centered-p))/vacuum**4
    out.update(repeated_pair_ratio_upper=up(ratio), endpoint_vacuum_lower=down(vacuum),
               conditional_residual_upper=up(residual), centered_square_upper=up(centered),
               plaquette_upper=up(p), normalized_raw_fourth_upper=up(raw/vacuum**4),
               fourth_upper=up(fourth))
    print('Fourth moment', fourth, flush=True)
    assert fourth < A(1635)/10**6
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
