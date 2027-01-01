#!/usr/bin/env python3
"""Check translation-ribbon filling and original-weight path congestion.

All statements are deterministic. Small exhaustive boxes are not valid
StepData sizes; the scale table uses the actual L=3, J-fold roll law.
No Wilson or evolved-law estimate, or mass gap, is certified.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEP = ROOT/'scripts/probe_yang_mills_noncommuting_axis.py'
SPEC = importlib.util.spec_from_file_location('quaternions', DEP)
Q = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(Q)
ONE, mul, inv = Q.ONE, Q.mul, Q.inverse
ORDERS = list(itertools.permutations(range(4)))


def shift(x, axis, n=1):
    z = list(x); z[axis] += n
    return tuple(z)


def steps(x, y, order):
    for i in order:
        while x[i] != y[i]:
            sign = 1 if x[i] < y[i] else -1
            z = shift(x, i, sign)
            yield x, z, i, sign
            x = z
    assert x == y


def exact_congestion():
    r, length, bond = 1, 2, 1
    points = list(itertools.product(range(-r, r+1), repeat=4))
    p = {-1: .2, 0: .6, 1: .2}
    uniform = {i: 1/3 for i in range(-1, 2)}
    counts = defaultdict(lambda: np.zeros(2))
    for x in points:
        weights = np.array([math.prod(p[z] for z in x), 1/len(points)])/len(points)/24
        for y in points:
            for order in ORDERS:
                for a, b, axis, sign in steps(x, y, order):
                    if axis == bond:
                        continue
                    base = a if sign > 0 else b
                    for j in range(length):
                        counts[(shift(base, bond, j), axis)] += weights
    worst_error = 0.
    for (z, axis), direct in counts.items():
        formula = []
        for source in [p, uniform]:
            fx = sum(v for n, v in source.items() if n <= z[axis])
            fy = sum(v for n, v in uniform.items() if n <= z[axis])
            cross = fx*(1-fy)+(1-fx)*fy
            value = 0.
            for order in ORDERS:
                prior = set(order[:order.index(axis)])
                for j in range(length):
                    base = shift(z, bond, -j)
                    value += cross*math.prod((uniform if k in prior else source).get(base[k], 0.)
                                              for k in range(4) if k != axis)/24
            formula.append(value)
        error = float(np.max(np.abs(direct-formula)))
        worst_error = max(worst_error, error)
        np.testing.assert_allclose(direct, formula, atol=3e-14)
    maxes = np.max(list(counts.values()), axis=0)
    bounds = np.array([length*.6**3, length/27])
    assert np.all(maxes <= bounds+3e-14)
    return dict(radius=r, length=length, directed_paths=len(points)**2*24,
                faces=len(counts), max_formula_error=worst_error,
                weighted_and_uniform_max_congestion=maxes.tolist(),
                weighted_and_uniform_bounds=bounds.tolist(), valid_stepdata_sizes=False)


def noncommuting_filling():
    rng = np.random.default_rng(1794564)
    links = {}

    def link(x, i):
        if (x, i) not in links:
            v = rng.normal(size=3); v /= np.linalg.norm(v)
            angle = rng.uniform(-.4, .4)
            links[x, i] = np.concatenate([[math.cos(angle)], math.sin(angle)*v])
        return links[x, i]

    def edge(a, b, i, sign):
        return link(a, i) if sign > 0 else inv(link(b, i))

    def segment(x, j, length):
        q = ONE.copy()
        for n in range(length):
            q = mul(q, link(shift(x, j, n), j))
        return q

    def tile(x, i, j):
        return mul(mul(mul(link(x, i), link(shift(x, i), j)),
                       inv(link(shift(x, j), i))), inv(link(x, j)))

    max_error, cases = 0., 0
    for length in [1, 3]:
        for order in ORDERS:
            x, y = [tuple(rng.integers(-2, 3, size=4)) for _ in range(2)]
            bond = cases % 4
            aproduct, bproduct, decomposed = ONE.copy(), ONE.copy(), ONE.copy()
            filling_energy, plaquettes = 0., 0
            for a, b, i, sign in steps(x, y, order):
                av = edge(a, b, i, sign)
                bv = edge(shift(a, bond, length), shift(b, bond, length), i, sign)
                unit = mul(mul(mul(av, segment(b, bond, length)), inv(bv)),
                           inv(segment(a, bond, length)))
                conjugated = mul(mul(aproduct, unit), inv(aproduct))
                decomposed = mul(conjugated, decomposed)
                aproduct, bproduct = mul(aproduct, av), mul(bproduct, bv)
                if i == bond:
                    np.testing.assert_allclose(unit, ONE, atol=2e-14)
                    continue
                base = a if sign > 0 else b
                tile_chords = [np.linalg.norm(tile(shift(base, bond, n), i, bond)-ONE)
                               for n in range(length)]
                assert np.linalg.norm(unit-ONE) <= sum(tile_chords)+2e-14
                filling_energy += sum(c*c for c in tile_chords)
                plaquettes += length
            ribbon = mul(mul(mul(aproduct, segment(y, bond, length)), inv(bproduct)),
                         inv(segment(x, bond, length)))
            error = float(np.linalg.norm(ribbon-decomposed))
            max_error = max(max_error, error)
            assert error < 4e-14
            assert np.linalg.norm(ribbon-ONE)**2 <= plaquettes*filling_energy+3e-13
            assert plaquettes <= 8*2*length
            cases += 1
    return dict(cases=cases, max_telescoping_error=max_error,
                covers_negative_steps=True, covers_parallel_steps=True,
                valid_stepdata_sizes=False)


def scale_table():
    rows = []
    for j in [4, 16, 64, 256, 1024, 4096, 16384]:
        length, radius = 3, (j+3)*3
        p = Q.AXIS.roll_probability(length, j)
        peak = float(p.max())
        assert peak <= 3/(length*math.sqrt(j))
        q = 1/(2*radius+1)
        assert q <= peak
        # The geometric bound is in units of SUM OF SQUARED PLAQUETTE
        # CHORDS, twice the usual local Wilson plaquette-price sum.
        uniform = 8*radius*length**2*q**3
        weighted = 8*radius*length**2*peak**3
        analytic = 216*(j+3)/j**1.5
        assert weighted <= analytic*(1+1e-12)
        rows.append(dict(averaging_depth=j, block_length=length, radius=radius,
                         roll_peak=peak, uniform_ribbon_energy_coefficient=uniform,
                         weighted_ribbon_energy_coefficient=weighted,
                         weighted_peak_envelope_coefficient=analytic,
                         connector_dispersion_energy_coefficient=32*(uniform+weighted)))
    return rows


def main():
    exact, filling, scales = exact_congestion(), noncommuting_filling(), scale_table()
    deps = [DEP, ROOT/'scripts/probe_yang_mills_axis_frame.py']
    report = dict(schema_version=1, status='ribbon_congestion_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependency_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                     for p in deps},
                  lean_verified=False, mass_gap_proved=False,
                  uniform_actual_law_moment_proved=False,
                  analytic_statement='For coordinate paths in [-R,R]^4 and translation L along a coordinate axis, let Qbox be the sum of squared plaquette chords in the filled ribbons, counted once per geometric face. With a product source distribution and a product target distribution whose one-coordinate point masses are <=p, the averaged squared ribbon chord is <=8*R*L^2*p^3*Qbox. The same applies to the symmetric row average. For the original roll/uniform endpoints, p=max(roll_peak,1/(2R+1))=roll_peak, and the uniform case uses p=1/(2R+1).',
                  argument='A ribbon telescopes into conjugated one-step ribbons, including inverses for negative steps; each fills with L plaquettes, and there are <=8R steps. Squared chord is <=8RL times its sum of squared plaquette chords, with multiplicities. At a given face (i,j), i!=j, crossing the i edge has probability <=1. Each of the other three coordinates is taken from one independent endpoint and has point mass <=p. Summing its j coordinate over L strip positions costs at most Lp, so expected face multiplicity <=Lp^3. Averaging gives 8R L^2 p^3. No factor proportional to the number of faces is discarded.',
                  domain='Cover-lattice local energy, or a torus whose translated patch box embeds without overlap. In terms of local Wilson plaquette prices, multiply every displayed Qbox coefficient by 2. This controls both-minimizing-frame connector dispersion only after the analytic coupled stability argument; generic fallback and probabilistic bounds remain open.',
                  exhaustive_congestion=exact, noncommuting_filling=filling,
                  original_roll_scales=scales)
    out = ROOT/'data/yang_mills_ribbon_congestion_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], paths=exact['directed_paths'],
                          filling_cases=filling['cases'], scales=len(scales), output=str(out)), indent=2))


if __name__ == '__main__':
    main()
