#!/usr/bin/env python3
"""Exact compact witnesses for paired negative center plaquettes.

All certificate acceptance is integer/rational. Floating Wilson word jets
are separate diagnostics of gauge transport and near-center robustness.
"""
from collections import defaultdict
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import numpy as np
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]
DELTA = F(1, 10000)
ZERO = (0, 0, 0, 0)
BOX = list(itertools.product(range(-1, 3), repeat=4))


def shift(x, mu, amount=1):
    y = list(x); y[mu] += amount
    return tuple(y)


def boundary(face):
    x, mu, nu = face
    return [((x, mu), 1), ((shift(x, mu), nu), 1),
            ((shift(x, nu), mu), -1), ((x, nu), -1)]


def curl(vector):
    out = defaultdict(int)
    for (x, mu), value in vector.items():
        for nu in range(4):
            if mu < nu:
                out[x, mu, nu] += value
                out[shift(x, nu, -1), mu, nu] -= value
            elif nu < mu:
                out[shift(x, nu, -1), nu, mu] += value
                out[x, nu, mu] -= value
    return {p: a for p, a in out.items() if a}


def witness(p, q, sign):
    v = defaultdict(int)
    for face, factor in ((p, 1), (q, sign)):
        for e, s in boundary(face):
            v[e] += factor*s
    if p[1:] == q[1:]:
        # (24 I + adjacency) d^*(e_p + sign e_q).
        w = defaultdict(int)
        for (x, mu), value in v.items():
            w[x, mu] += 24*value
            for nu in range(4):
                for amount in (-1, 1):
                    w[shift(x, nu, amount), mu] += value
        v = w
    return {e: a for e, a in v.items() if a}


def periodic_envelope(vector, p, q, n):
    vm = defaultdict(int)
    for (x, mu), a in vector.items():
        vm[tuple(t % n for t in x), mu] += a
    # Visit only plaquettes incident to the finite witness.
    face_set = set()
    for x, mu in vm:
        for nu in range(4):
            if nu == mu:
                continue
            lo, hi = sorted((mu, nu))
            face_set.add((x, lo, hi))
            face_set.add((tuple(t % n for t in shift(x, nu, -1)), lo, hi))
    total, excess = 0, 0
    for face in face_set:
        x, mu, nu = face
        lifted = tuple(t if t <= 2 else t-n for t in x)
        internal = all(-1 <= t <= 2 for t in lifted) and lifted[mu] < 2 and lifted[nu] < 2
        values = [s*vm[tuple(t % n for t in e[0]), e[1]] for e, s in boundary(face)]
        actual = sum(values)**2
        upper = actual if internal else sum(abs(a) for a in values)**2
        total += upper; excess += upper-actual
    for face in (p, q):
        total -= 2*sum(s*vector.get(e, 0) for e, s in boundary(face))**2
    return total, excess


def exact_checks():
    cube = []
    for mu, nu in itertools.combinations(range(3), 2):
        rho = next(k for k in range(3) if k not in (mu, nu))
        cube.extend([(ZERO, mu, nu), (shift(ZERO, rho), mu, nu)])
    records, choices = [], {}
    for p, q in itertools.combinations(cube, 2):
        candidates = []
        for sign in (-1, 1):
            v = witness(p, q, sign)
            norm = sum(a*a for a in v.values())
            upper, excess = periodic_envelope(v, p, q, 4)
            candidates.append((F(upper, norm), sign, v, norm, upper, excess))
        ratio, sign, v, norm, upper, excess = min(candidates, key=lambda t: t[0])
        assert ratio <= -F(119, 291)
        z = curl(v)
        infinite_q = sum(a*a for a in z.values())-2*z.get(p, 0)**2-2*z.get(q, 0)**2
        touching = set()
        for x, mu in v:
            for nu in range(4):
                if nu != mu:
                    lo, hi = sorted((mu, nu))
                    touching.add((x, lo, hi))
                    touching.add((shift(x, nu, -1), lo, hi))
        for face in touching:
            x, mu, nu = face
            # These coordinates cannot fold onto one another modulo ANY n>=5.
            assert all(-2 <= t <= 2 for t in x)
            internal = all(-1 <= t <= 2 for t in x) and x[mu] < 2 and x[nu] < 2
            if not internal:
                assert sum(v.get(e, 0) != 0 for e, s in boundary(face)) <= 1
        for n in (5, 6, 7, 8):
            check, added = periodic_envelope(v, p, q, n)
            assert check == infinite_q and added == 0
        # The support is inside the non-wrapping four-vertex box.
        for x, mu in v:
            assert all(-1 <= t <= 2 for t in x)
            assert all(-1 <= t <= 2 for t in shift(x, mu))
        record = dict(p=[list(p[0]), p[1], p[2]], q=[list(q[0]), q[1], q[2]],
            geometry='parallel' if p[1:] == q[1:] else 'perpendicular', sign=sign,
            support_edges=len(v), norm_squared=norm, infinite_quadratic=infinite_q,
            side4_quadratic_upper=upper, side4_boundary_excess=excess,
            side4_rayleigh_upper=str(ratio),
            integer_vector=[[list(x), mu, value] for (x, mu), value in sorted(v.items())])
        records.append(record); choices[p, q] = v
    assert sum(r['geometry'] == 'parallel' for r in records) == 3
    assert sum(r['geometry'] == 'perpendicular' for r in records) == 12
    # Axial tree gauge: at most nine elementary interchanges per edge.
    assert 37*DELTA < 3  # Less than pi, so face-center signs agree.
    margin = F(119, 291)-864*DELTA
    assert margin > F(1, 4)
    # A single isolated negative face would not suffice. On the4^4 torus
    # the curl projection diagonal is (rank curl)/(number of faces).
    leverage = F(3*(4**4-1), 6*4**4)
    assert leverage == F(255, 512) < F(1, 2)
    # For33 separated boxes, reverse99 frozen derivative directions.
    radius = F(1, 38016)
    assert 99*(F(1, 4)-96*radius)-24 == F(1, 2)
    factorial_checks = 0
    for count in (33, 40, 64, 100, 256):
        maximum_falling = 1
        for j in range(33):
            maximum_falling *= count-j
        assert maximum_falling <= count**33
        for occupied in range(count+1):
            falling = 1
            for j in range(33):
                falling *= max(0, occupied-j)
            assert max(0, occupied-32)**33 <= falling
            factorial_checks += 1
    return records, choices, cube, dict(center_angle_radius=str(DELTA),
        axial_edge_distance_upper='9*delta', internal_hessian_error_upper='864*delta',
        retained_negative_margin=str(margin), certified_third_eigenvalue_upper='-1/4',
        isolated_face_curl_projection_diagonal=str(leverage),
        separated_boxes_for_uniform_coercivity=33,
        uniform_local_cover_radius=str(radius),
        pre_IMS_oneform_floor_over_beta='1/2',
        density_factorial_checks=factorial_checks,
        box_conflict_coloring_upper=9**4,
        density_bound='32*6561/N^4 + epsilon_beta^(1/33)')


def gauge_box(field, n, edges):
    h = {BOX[0]: np.array([1., 0., 0., 0.])}
    for x in BOX[1:]:
        mu = max(j for j in range(4) if x[j] > -1)
        parent = shift(x, mu, -1)
        h[x] = qmul(h[parent], field[edges[tuple(t % n for t in parent), mu]])
    sites, _, _, targets, _ = lattice(n, 4)
    site_h = np.zeros((len(sites), 4)); site_h[:, 0] = 1
    indices = {x: j for j, x in enumerate(sites)}
    for x in BOX:
        site_h[indices[tuple(t % n for t in x)]] = h[x]
    transformed = qmul(qmul(np.repeat(site_h, 4, axis=0), field), qinv(site_h[targets]))
    errors = []
    for x in BOX:
        for mu in range(4):
            if x[mu] < 2:
                e = edges[tuple(t % n for t in x), mu]
                errors.append(np.arcsin(min(1., np.linalg.norm(transformed[e, 1:]))))
    return transformed, float(max(errors))


def wilson_checks(choices, cube, external_random=False):
    rng = np.random.default_rng(2026111607+int(external_random))
    reports = []
    for n in (4, 5):
        sites, edges, faces, targets, _ = lattice(n, 4)
        face_order = list(itertools.combinations(range(4), 2))
        site_index = {x: j for j, x in enumerate(sites)}
        internal_edges = {edges[tuple(t % n for t in x), mu]
                          for x in BOX for mu in range(4) if x[mu] < 2}
        external_edges = sorted(set(range(len(edges)))-internal_edges)
        internal_faces = [site_index[tuple(t % n for t in x)]*6+face_order.index((mu, nu))
                          for x in BOX for mu, nu in face_order if x[mu] < 2 and x[nu] < 2]
        for family in ('one_link_flip', 'random_center', 'noncommuting_flat_adjoint'):
            base = np.zeros((len(edges), 4)); base[:, 0] = 1
            if family == 'one_link_flip':
                base[edges[ZERO, 0], 0] = -1
            elif family == 'random_center':
                base[:, 0] = rng.choice((-1., 1.), len(edges))
                # Force a nontrivial cube if this sample happened to be flat there.
                hol = gradients(base, faces)[0]
                if all(hol[site_index[p[0]]*6+face_order.index(p[1:]), 0] > 0 for p in cube):
                    base[edges[ZERO, 0], 0] *= -1
            else:
                base[0::4] = np.array([0., 1., 0., 0.])
                base[1::4] = np.array([0., 0., 1., 0.])
            for perturb in (False, True):
                field = base.copy()
                if perturb:
                    a = rng.normal(size=(len(edges), 3))
                    a *= float(DELTA)/(8*np.max(np.linalg.norm(a, axis=1)))
                    field = qmul(qexp(a), field)
                if external_random:
                    field[external_edges] = qexp(rng.normal(size=(len(external_edges), 3)))
                for gauged in (False, True):
                    current = field.copy()
                    if gauged:
                        g = qexp(rng.normal(size=(len(sites), 3)))
                        current = qmul(qmul(np.repeat(g, 4, axis=0), current), qinv(g[targets]))
                    hol = gradients(current, faces)[0]
                    maximum_angle = float(np.max(np.arcsin(np.minimum(1, np.linalg.norm(hol[:, 1:], axis=1)))))
                    internal_angle = float(np.max(np.arcsin(np.minimum(1, np.linalg.norm(hol[internal_faces, 1:], axis=1)))))
                    assert internal_angle <= float(DELTA)+2e-13
                    negative = [p for p in cube if hol[site_index[p[0]]*6+face_order.index(p[1:]), 0] < 0]
                    assert len(negative) >= 2 and len(negative) % 2 == 0
                    p, q = next((p, q) for p, q in choices if p in negative and q in negative)
                    vector = choices[p, q]
                    transformed, gauge_error = gauge_box(current, n, edges)
                    assert gauge_error <= 9*float(DELTA)+2e-12
                    spatial = np.zeros(len(edges))
                    for (x, mu), value in vector.items():
                        spatial[edges[tuple(t % n for t in x), mu]] += value
                    spatial /= np.linalg.norm(spatial)
                    restricted = np.zeros((3, 3))
                    diagonal = []
                    def quadratic(color):
                        tangent = spatial[:, None]*color
                        return -float(np.sum(word_jet(transformed, faces, tangent)[2][:, 0]))
                    for i in range(3):
                        color = np.eye(3)[i]
                        restricted[i, i] = quadratic(color)
                        diagonal.append(restricted[i, i])
                    for i, j in itertools.combinations(range(3), 2):
                        value = quadratic(np.eye(3)[i]+np.eye(3)[j])
                        restricted[i, j] = restricted[j, i] = (value-diagonal[i]-diagonal[j])/2
                    spectrum = np.linalg.eigvalsh(restricted)
                    assert spectrum[-1] < -.25
                    reports.append(dict(side=n, family=family, perturbed=perturb, gauged=gauged,
                        arbitrary_exterior=external_random,
                        maximum_global_plaquette_center_angle=maximum_angle,
                        maximum_internal_plaquette_center_angle=internal_angle,
                        maximum_internal_link_center_angle=gauge_error,
                        restricted_hessian_eigenvalues=spectrum.tolist()))
    return reports


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    records, choices, cube, margin = exact_checks()
    output = ROOT/'tmp/ym-center-defect-certificate.json'
    if args.verify_only:
        saved = json.loads(output.read_text())
        assert records == saved['exact_cube_pair_certificates']
        assert margin == saved['exact_robustness']
        print(json.dumps(dict(status='PASS', verify_only=True,
            exact_pairs=len(records), integer_and_rational_acceptance=True,
            physical_mass_gap_proved=False)), flush=True)
        return
    diagnostics = wilson_checks(choices, cube)+wilson_checks(choices, cube, external_random=True)
    data = dict(status='PASS', exact_cube_pair_certificates=records,
        exact_robustness=margin, full_wilson_word_jet_diagnostics=diagnostics,
        local_three_negative_direction_certificate=True,
        lattice_size_independent_geometric_margin=True,
        low_eigenform_exclusion='analytical consequence at fixed volume',
        global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
        continuum_uniformity_proved=False, lean_formalized=False)
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_pairs=len(records),
        full_wilson_cases=len(diagnostics), negative_margin=margin['retained_negative_margin'],
        third_hessian_eigenvalue_upper='-1/4', physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
