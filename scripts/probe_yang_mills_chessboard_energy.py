#!/usr/bin/env python3
"""Diagnostics for an analytic Wilson local-energy/chessboard argument.

Checks the finite free-box elimination, SU2 one-link integral, reflected
plaquette packing, and the surviving periodic-boundary exponent. This does
not numerically integrate the Wilson law or certify the analytic argument
in Lean. In particular it supplies no bound for an RG-evolved law.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ive

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / 'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
LOWER = 8*math.exp(-.5)/(3*math.pi**3)
UPPER = (math.pi/2)**2.5


def free_box(side):
    sites = list(itertools.product(range(side), repeat=4))
    edges = {(x, j) for x in sites for j in range(4) if x[j]+1 < side}
    tree = {(x, j) for x, j in edges if all(x[i] == 0 for i in range(j))}
    retained = edges-tree
    assert len(tree) == side**4-1
    # Each retained j-link chooses the first earlier nonzero coordinate.
    # The corresponding square has two tree links and its parent j-link.
    faces = {}
    for x, j in retained:
        i = next(i for i in range(j) if x[i] > 0)
        y = list(x)
        y[i] -= 1
        y = tuple(y)
        yj = list(y)
        yj[j] += 1
        yj = tuple(yj)
        assert (y, i) in tree and (yj, i) in tree
        face = (y, i, j)
        assert face not in faces
        faces[face] = {(y, j), (x, j)}-tree
    # Descending height removes a leaf at every step. Haar invariance
    # then integrates this variable to the same one-link integral z(beta).
    incidence = {edge: set() for edge in retained}
    for face, support in faces.items():
        for edge in support:
            incidence[edge].add(face)
    count = 0
    for edge in sorted(retained, key=lambda e: sum(e[0][:e[1]]), reverse=True):
        live = incidence[edge]
        assert len(live) == 1
        face = next(iter(live))
        for other in faces.pop(face):
            incidence[other].remove(face)
        count += 1
    assert not faces
    expected = 3*side**4-4*side**3+1
    assert count == expected == len(retained)
    return dict(side=side, tree_edges=len(tree), free_retained=expected,
                periodic_extra=4*side**3, integrations=count)


def reflected_packing(width):
    # Two cells per axis suffice to check all 16 reflection signatures.
    period = 2*width
    seen = set()
    local_count = 0
    for cell in itertools.product(range(2), repeat=4):
        for i, j in itertools.combinations(range(4), 2):
            ranges = [range(width-1) if k in (i, j) else range(width)
                      for k in range(4)]
            for x in itertools.product(*ranges):
                vertices = []
                for a, b in itertools.product(range(2), repeat=2):
                    y = list(x)
                    y[i] += a
                    y[j] += b
                    z = tuple(cell[k]*width+(width-1-y[k] if cell[k] else y[k])
                              for k in range(4))
                    assert all(0 <= v < period for v in z)
                    vertices.append(z)
                face = tuple(sorted(vertices))
                assert face not in seen
                seen.add(face)
                if cell == (0, 0, 0, 0):
                    local_count += 1
    assert len(seen) == 16*local_count
    assert local_count == 6*width**2*(width-1)**2
    return dict(width=width, cells=16, local_faces=local_count,
                disjoint_reflected_faces=len(seen))


def one_link_checks():
    results = []
    for beta in np.geomspace(1, 10**8, 33):
        # z(beta)=(2/pi) int_0^pi exp(-beta(1-cos theta)) sin^2 theta dtheta.
        # Evaluate beta^(3/2) z using y=sqrt(beta)*theta, avoiding cancellation.
        root = math.sqrt(beta)
        def integrand(y):
            theta = y/root
            return 2/math.pi*math.exp(-2*beta*math.sin(theta/2)**2)*beta*math.sin(theta)**2
        scaled, error = quad(integrand, 0, min(math.pi*root, 16),
                             epsabs=1e-11, epsrel=1e-11, limit=200)
        bessel = 2*float(ive(1, beta))*root
        assert abs(scaled-bessel) < 1e-9 and error < 1e-9
        assert LOWER <= scaled <= UPPER
        results.append(dict(beta=float(beta), scaled_one_link=scaled,
                            bessel_error=abs(scaled-bessel)))
    return results


def boundary_budget():
    rows = []
    s = 1/8
    rho = 1-2*s
    for width in [2, 3, 4, 8, 16, 64]:
        for multiple in [1, 6, 12, 24]:
            # n is a multiple of 2*width, as the pinned tiling requires.
            n = 2*width*math.ceil(multiple*width**4/(2*width))
            cells = (n//width)**4
            r = 3*n**4-4*n**3+1
            extra = 4*n**3
            sigma = 1.5*extra/cells
            assert math.isclose(sigma, 6*width**4/n)
            log_k = (r*(math.log(UPPER)-1.5*math.log(rho))
                     +(r+extra)*(1.5*math.log(24)-math.log(LOWER)))/cells
            log_k_bound = width**4*(3*math.log(UPPER)-4.5*math.log(rho)
                                    +4*(1.5*math.log(24)-math.log(LOWER)))
            assert log_k <= log_k_bound
            if multiple >= 12:
                assert sigma <= .5
            rows.append(dict(width=width, period=n, cells=cells,
                             residual_beta_power=sigma, capped_error_beta_power=sigma-1,
                             log_prefactor=log_k, uniform_log_prefactor=log_k_bound))
    return rows


def fixed_patch_budget():
    rows = []
    for j in [4, 16, 64, 256]:
        radius = 3*(j+3)
        points = (2*radius+1)**4
        route_bound = 24*points**2*(24*radius)**4
        connector_bound = points*(18*radius)**4
        b = 800*route_bound+2*connector_bound
        t = 1/(8*b)
        eta = 1/8
        assert math.isclose(t*b+eta, .25)
        rows.append(dict(L=3, J=j, radius=radius, dispersion_energy_coefficient_upper=b,
                         admissible_exponential_coefficient=t, energy_parameter=.25))
    return rows


def main():
    reviewed = ['YM/Cells/Certificate.lean', 'YM/Cells/Chess.lean',
                'YM/Cells/Tiling.lean', 'YM/Cells/Interior.lean']
    local_reviewed = ['external/yang_mills/FrameTransportControl.lean',
                      'external/yang_mills/RoutePlaquetteControl.lean',
                      'external/yang_mills/WilsonConnectorMoments.lean',
                      'external/yang_mills/QuaternionWeightedMean.lean',
                      'external/yang_mills/CappedDispersionMoment.lean']
    record = dict(
        status='passed', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        upstream_revision='55ba9fc36293b3f4d52c6b1f813169a0be76ee98',
        reviewed_upstream_sha256={p: hashlib.sha256((PIN/p).read_bytes()).hexdigest() for p in reviewed},
        reviewed_local_sha256={p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local_reviewed},
        free_box_elimination=[free_box(n) for n in range(2, 7)],
        reflected_packing=[reflected_packing(n) for n in range(2, 6)],
        one_link_lower=LOWER, one_link_upper=UPPER,
        one_link_checks=one_link_checks(), boundary_budgets=boundary_budget(),
        fixed_patch_small_exponent_budgets=fixed_patch_budget(),
        analytic_scope='Original finite periodic SU2 Wilson law; local squared-chord energy inside one reflected cell; beta>=1, 0<=s<1/2 and even cell count per axis.',
        analytic_bound='E exp(s beta Q) <= K(width,s) beta^(6 width^4/period); period>=12 width^4 gives capped good-event dispersion error O(beta^(-1/2)).',
        analytic_all_frame_tags_corollary='At fixed patch geometry, D<=b_fix Q for every original tag, with b_fix=800 routeGeometry+2 connectorGeometry. For 0<=t<=1/(8 b_fix) and eta=1/8, the unguarded dispersion moment has O(beta^(-1/2)) excess on sufficiently large compatible tori. The allowed t depends on geometry.',
        analytic_bridge_lean_verified=False, fresh_upstream_replay=False,
        actual_wilson_numerically_integrated=False, evolved_law_bound_proved=False,
        selected_history_verified=False, full_frame_fallback_control=False,
        uniform_contraction_proved=False, mass_gap_proved=False,
        limitations=['Gauge fixing, the free-box integral factorization and local-energy chessboard specialization are written analytic arguments, not new Lean endpoints.',
                     'The large periodic size and tiling divisibility conditions must be checked against any selected history.',
                     'The all-frame-tags corollary requires a small geometry-dependent coefficient; it does not settle fallback at a prescribed coefficient or along growing patches.',
                     'No bound for RG-evolved laws, the loop-direction term, physical-time decay or a continuum mass gap.'])
    target = ROOT/'data/yang_mills_chessboard_energy_diagnostic.json'
    target.write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps({k:record[k] for k in ['status', 'analytic_bridge_lean_verified', 'mass_gap_proved']}))
    print('Checks: 5 free boxes, 4 reflected packings, 33 one-link integrals, 24 boundary budgets, 4 fixed-patch coefficient budgets')


if __name__ == '__main__':
    main()
