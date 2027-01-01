#!/usr/bin/env python3
"""Check geometry and finite algebra supporting the cluster proof.

The Ising example checks chessboard/path bookkeeping only. It is not
a Yang--Mills approximation, a continuum test, or a mass-gap computation.
"""
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.special import logsumexp


def face_vertices(x, mu, nu, n):
    ans = []
    for a, b in itertools.product((0, 1), repeat=2):
        y = list(x)
        y[mu] = (y[mu] + a) % n
        y[nu] = (y[nu] + b) % n
        ans.append(tuple(y))
    return frozenset(ans)


def geometry_cases():
    rows = []
    for b in (2, 3, 4):
        n = 2*b
        cells = {}
        all_faces = set()
        for x in itertools.product(range(n), repeat=4):
            for mu, nu in itertools.combinations(range(4), 2):
                face = face_vertices(x, mu, nu, n)
                key = (x, mu, nu)
                all_faces.add(key)
                addresses = {tuple(v//b for v in y) for y in face}
                if len(addresses) == 1:
                    c = next(iter(addresses))
                    cells.setdefault(c, set()).add(face)
        expected = 6*(b-1)**2*b*b
        assert len(all_faces) == 6*n**4 and len(cells) == 16
        assert all(len(v) == expected for v in cells.values())
        union = set().union(*cells.values())
        assert len(union) == sum(map(len, cells.values()))
        base = cells[(0,)*4]
        for parity in itertools.product((0, 1), repeat=4):
            reflected = {frozenset(tuple((b-1-y[i]) if parity[i] else y[i]
                                         for i in range(4)) for y in face)
                         for face in base}
            assert reflected == base
        rows.append(dict(kind='Original four-dimensional internal-face inventory',
                         side=n, cell_side=b, cells=16,
                         original_faces=len(all_faces), internal_faces_per_cell=expected,
                         disjoint_internal_faces=len(union), reflected_orientations=16))
    return rows


def finite_chessboard_cases():
    # Positive semidefinite ferromagnetic transfer, with a positive field.
    # Enumerate every marked subset; the root is the actual all-minus event.
    n = 8
    spins = np.array(list(itertools.product((-1., 1.), repeat=n)))
    bad = spins == -1
    energy = .7*np.sum(1-spins*np.roll(spins, -1, axis=1), axis=1)/2
    energy += .4*np.sum(1-spins, axis=1)/2
    rows = []
    for beta in (.2, 1., 3., 8.):
        probs = np.exp(-beta*energy-logsumexp(-beta*energy))
        all_bad = float(probs[np.all(bad, axis=1)].sum())
        logq = math.log(all_bad)/n
        max_ratio = 0.
        for mask in range(1, 1 << n):
            chosen = [i for i in range(n) if (mask >> i) & 1]
            actual = float(probs[np.all(bad[:, chosen], axis=1)].sum())
            bound = math.exp(logq*len(chosen))
            max_ratio = max(max_ratio, actual/bound)
            assert actual <= bound+1e-13
        max_path_ratio = 0.
        for ell in range(2, n+1):
            event = np.zeros(len(spins), dtype=bool)
            for start in range(n):
                for direction in (-1, 1):
                    path = [(start+direction*j) % n for j in range(ell)]
                    event |= np.all(bad[:, path], axis=1)
            bound = min(1., n*2**(ell-1)*math.exp(logq*ell))
            actual = float(probs[event].sum())
            assert actual <= bound+1e-13
            max_path_ratio = max(max_path_ratio, actual/bound)
        s = np.array([-1., 1.])
        transfer = np.exp(-beta*(.7*(1-s[:, None]*s[None, :])/2
                                +.4*((1-s[:, None])+(1-s[None, :]))/4))
        assert np.linalg.eigvalsh(transfer).min() > 0
        rows.append(dict(kind='Finite Ising bookkeeping, not Yang--Mills', beta=beta,
                         states=256, marked_subsets=255, actual_chessboard_root=math.exp(logq),
                         maximum_marked_bound_ratio=max_ratio,
                         maximum_path_bound_ratio=max_path_ratio))
    return rows


def multiplicity_cases():
    rows = []
    c, s = F(99, 101), F(20, 101)
    assert c*c+s*s == 1
    for A in (2, 4, 8):
        cr, sr = F(1), F(0)
        for _ in range(A):
            cr, sr = cr*c-sr*s, sr*c+cr*s
        chord_sq = 2*(1-cr)
        price = 1-c
        unsafe, safe = 2*A*price, 2*A*A*price
        assert chord_sq > unsafe and chord_sq <= safe
        rows.append(dict(kind='Exact repeated-plaquette multiplicity correction', occurrences=A,
                         squared_holonomy_chord=str(chord_sq),
                         invalid_unweighted_ceiling=str(unsafe), safe_ceiling=str(safe)))
    return rows


def coloring_cases():
    rows = []
    for b, n in ((3, 12), (4, 16), (5, 20)):
        # A fixed unwrapped collar box with one-unit margins.
        width = b-2
        occupied = {}
        for anchor in itertools.product(range(n), repeat=4):
            color = tuple(x % b for x in anchor)
            offset = tuple((x-1) % n for x in color)
            address = tuple(((anchor[i]-offset[i]) % n)//b for i in range(4))
            key = (color, address)
            assert key not in occupied
            occupied[key] = anchor
            relative = tuple((anchor[i]-offset[i]) % b for i in range(4))
            assert relative == (1,)*4
            assert all(1 <= r and r+width <= b-1 for r in relative)
        # Distinct same-color anchors have distinct cell addresses.
        assert len(occupied) == n**4
        rows.append(dict(kind='All-anchor offset-tiling injectivity', cell_side=b,
                         torus_side=n, colors=b**4, anchors=n**4,
                         distinct_color_cell_pairs=len(occupied)))
    return rows


def activity_cases():
    rows = []
    A0 = 2208
    eta = F(1, 10**12)
    delta = eta*eta/(2*A0*A0)
    # b=16 is illustrative fixed geometry, not a claimed RG schedule entry.
    b, C = 16, 16**4
    for beta in (1e42, 1e44, 1e46):
        L = 6*math.log(beta)+4*math.log(12)+48
        logq = min(0., -beta*float(delta)+b**4*L)
        margin = math.log(8)+logq/C
        target = -float(delta)*beta/(2*C)
        assert margin <= target < 0
        rows.append(dict(kind='Fixed-geometry activity asymptotic check', beta=beta,
                         illustrative_cell_side=b, safe_energy_threshold=str(delta),
                         log_activity=logq, log_activity_over_beta=logq/beta,
                         negative_path_rate=margin,
                         continuum_spacing_or_beta_onset_inferred=False))
    # Check volume absorption and physical-cell rooting on modest synthetic
    # parameters only; no invented finite-cutoff relation for the accepted law.
    for a, beta in ((.01, 100.), (.001, 200.), (.0001, 300.)):
        r, P, delta_demo, C_demo, K = 1., 4., .5, 16, 256
        ell = math.floor(r/(2*a))
        assert ell >= r/(4*a)
        volume = 4*math.log(P/a)
        direct = volume-delta_demo*beta*ell/(2*C_demo)
        eventual = -delta_demo*r*beta/(16*C_demo*a)
        assert direct <= eventual < 0
        assert direct/K <= eventual/K < 0
        rows.append(dict(kind='Illustrative volume absorption and source rooting',
                         spacing=a, beta=beta, path_vertices=ell,
                         logarithmic_bound=direct, conservative_log_bound=eventual,
                         fixed_source_root=K,
                         physical_mass_gap_inferred=False))
    return rows


def main():
    cases = (geometry_cases()+finite_chessboard_cases()+multiplicity_cases()
             +coloring_cases()+activity_cases())
    out = dict(status='PASS', high_level_checks=len(cases),
               scope='Geometric and finite algebra checks; analytic original-law theorem in accompanying note',
               continuum_mass_gap_proved=False, cases=cases)
    root = Path(__file__).resolve().parents[1]
    target = root/'tmp/ym-chessboard-collar-clusters-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(cases), output=str(target))))


if __name__ == '__main__':
    main()
