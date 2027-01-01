#!/usr/bin/env python3
"""Check the sharp local star lemma and the improved auxiliary gap bound."""
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp

from probe_yang_mills_four_colour_gap import lattice, layer_data, star_jets, marginal_derivatives
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_nonflat_hessian import jet, mul


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def star_matrix(u):
    n = len(u)
    w = u.sum(axis=0)
    jacobian = np.zeros((4, 9*n))
    blocks, data = [], []
    skew = np.array([[0., -1, -1], [1, 0, -1], [1, 1, 0]])
    for j, q in enumerate(u):
        frame = np.stack([qmul(np.r_[0., a], q) for a in np.eye(3)], axis=1)
        s, h = float(q@w), frame.T@w
        block = -s*np.kron(np.ones((3, 3)), np.eye(3))+np.kron(skew, cross(h))
        jacobian[:, 9*j:9*j+9] = np.tile(frame, (1, 3))
        blocks.append(block)
        data.append((s, h, frame))
    hessian = jacobian.T@jacobian
    for j, block in enumerate(blocks):
        hessian[9*j:9*j+9, 9*j:9*j+9] += block
    return hessian, jacobian, blocks, data


def independent_star_second(u, tangent):
    # The actual product exp(t a1) exp(t a2) exp(t a3) u_j is
    # differentiated with quaternion jets, independently of star_matrix.
    one = np.tile(np.array([1., 0., 0., 0.]), (len(u), 1))
    value = mul(mul(jet(one, tangent[:, 0]), jet(one, tangent[:, 1])), jet(u, tangent[:, 2]))
    w, wp, wpp = [v.sum(axis=0) for v in value]
    return float(wp@wp+w@wpp)


def symbolic_checks():
    lam, h, s, n = sp.symbols('lam h s n', real=True)
    skew = sp.Matrix([[0, -1, -1], [1, 0, -1], [1, 1, 0]])
    e = sp.ones(3, 1)
    base = sp.simplify((e.T*(lam*sp.eye(3)+sp.I*h*skew).inv()*e)[0])
    expected = (3*lam**2-h**2)/(lam*(lam**2-3*h**2))
    assert sp.simplify(base-expected) == 0
    compressed = sp.simplify(base/(1+s*base))
    at_threshold = compressed.subs(lam, 3*n)
    denominator = n+s-8*n*h*h/(27*n*n-h*h)
    assert sp.simplify(1/at_threshold-denominator) == 0
    w = sp.symbols('w', real=True)
    difference = (n+s-8*n*(w*w-s*s)/(27*n*n-(w*w-s*s))
                  -(n*n-w*w)/(n-s))
    factor = ((w*w-s*s)*(27*n*n-(w*w-s*s)-8*n*(n-s))
              /((n-s)*(27*n*n-(w*w-s*s))))
    assert sp.factor(difference-factor) == 0
    assert sp.Rational(18*6, 4) == 27
    assert sp.Rational(14, 5)/27 == sp.Rational(14, 135)
    return dict(compressed_inverse=str(expected),
                reciprocal_chord_difference_factored=str(sp.factor(factor)),
                star_upper='3n', Wilson_star_upper=18, global_curvature_constant=27)


def local_matrix_checks():
    rng = np.random.default_rng(20261115162)
    rows = []
    for n in [2, 3, 6, 8]:
        configurations = []
        for _ in range(8):
            u = rng.normal(size=(n, 4))
            u /= np.linalg.norm(u, axis=1)[:, None]
            configurations.append(('random', u))
        aligned = np.zeros((n, 4))
        aligned[:, 0] = 1
        configurations.append(('aligned', aligned))
        for negatives in [1, n//2]:
            u = aligned.copy()
            u[:negatives] *= -1
            configurations.append(('mixed_central', u))
        for label, u in configurations:
            matrix, jacobian, blocks, data = star_matrix(u)
            top = float(np.linalg.eigvalsh(matrix)[-1])
            assert top <= 3*n+2e-12
            tangent = rng.normal(size=(n, 3, 3))
            tangent /= np.linalg.norm(tangent)
            direct = independent_star_second(u, tangent)
            analytic = float(tangent.ravel()@matrix@tangent.ravel())
            jet_error = abs(direct-analytic)
            assert jet_error < 3e-13
            w = float(np.linalg.norm(u.sum(axis=0)))
            inverse_error = 0.
            schur_top = None
            chord_sum = None
            if w < n-1e-12:
                total = np.zeros((4, 4))
                chord_sum = 0.
                for j, (s, h, frame) in enumerate(data):
                    d = 3*n*np.eye(9)-blocks[j]
                    assert np.linalg.eigvalsh(d).min() > 0
                    sub = jacobian[:, 9*j:9*j+9]
                    actual = sub@np.linalg.solve(d, sub.T)
                    h2 = float(h@h)
                    fp = 1/(n+s)
                    ft = 1/(n+s-8*n*h2/(27*n*n-h2))
                    projection = np.outer(h, h)/h2 if h2 > 1e-24 else np.zeros((3, 3))
                    predicted = frame@(ft*np.eye(3)+(fp-ft)*projection)@frame.T
                    inverse_error = max(inverse_error, float(np.max(abs(actual-predicted))))
                    chord = (n-s)/(n*n-w*w)
                    assert fp <= ft+1e-13 and ft <= chord+1e-13
                    assert np.linalg.eigvalsh(chord*np.eye(4)-actual).min() > -2e-13
                    total += actual
                    chord_sum += chord
                assert inverse_error < 2e-13
                assert abs(chord_sum-1) < 2e-13
                schur_top = float(np.linalg.eigvalsh(total)[-1])
                assert schur_top <= 1+2e-13
            else:
                assert top < 2e-12
            rows.append(dict(paths=n, configuration=label, staple_sum_norm=w,
                             maximum_Hessian_eigenvalue=top, rigorous_upper=3*n,
                             independent_jet_error=jet_error,
                             compressed_inverse_error=inverse_error,
                             Schur_matrix_maximum=schur_top, chord_sum=chord_sum))
    # A normalized explicit sharp direction, not an optimizer output.
    u = np.zeros((6, 4)); u[:3, 0] = 1; u[3:, 0] = -1
    tangent = np.zeros((6, 3, 3))
    tangent[:, :, 0] = u[:, 0, None]/math.sqrt(18)
    assert abs(np.linalg.norm(tangent)-1) < 1e-15
    value = independent_star_second(u, tangent)
    assert abs(value-18) < 2e-13
    return rows, dict(paths=6, tangent_norm=float(np.linalg.norm(tangent)), sharp_Hessian=value)


def actual_lattice_checks():
    rng = np.random.default_rng(20261115163)
    sites, edges, faces, colors = lattice((4,)*4)
    integrated, _, star_faces, slots = layer_data(faces, colors)
    rows = []
    for background in ['random', 'zero_staples']:
        field = qexp(.7*rng.normal(size=(len(edges), 3)))
        if background == 'zero_staples':
            field[:] = np.array([1., 0., 0., 0.])
            for (x, mu), e in edges.items():
                field[e] *= (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
        tangent = rng.normal(size=(len(edges), 3))
        tangent[integrated] = 0
        tangent /= np.linalg.norm(tangent)
        parts = star_jets(field, tangent, faces, slots, star_faces)
        local_energy = np.sum(tangent[faces[star_faces]]**2, axis=(1, 2, 3))
        assert abs(local_energy.sum()-6) < 2e-13
        for beta in [.2, .3, .32, 1., 16.]:
            _, hessian, phi_second, norms = marginal_derivatives(parts, beta)
            assert np.max(phi_second-18*local_energy) < 2e-12
            assert hessian <= 27*beta*beta+1e-10
            if background == 'zero_staples':
                assert max(norms) == 0
            rows.append(dict(background=background, beta=beta,
                             marginal_Hessian=hessian, rigorous_upper=27*beta*beta,
                             worst_local_star_margin=float(np.max(phi_second-18*local_energy))))
    return rows


def pair_graph_checks():
    rows = []
    for side in [4, 6, 8]:
        sites, edges, faces, colors = lattice((side,)*4)
        integrated = np.isin(colors, [0, 1])
        bonds = set()
        degree = np.zeros(len(edges), int)
        for face in faces:
            a, b = map(int, face[integrated[face]])
            assert colors[a] != colors[b]
            bond = tuple(sorted((a, b)))
            assert bond not in bonds
            bonds.add(bond); degree[a] += 1; degree[b] += 1
        assert np.all(degree[integrated] == 6)
        cycle = []
        for x in range(side):
            first = edges[(x, 1, 0, 0), 0]
            axis = 3 if x % 2 == 0 else 2
            middle = edges[((x+1) % side, 1, 0, 0), axis]
            final = edges[((x+1) % side, 1, 0, 0), 0]
            assert colors[first] == colors[final] == 1 and colors[middle] == 0
            assert tuple(sorted((first, middle))) in bonds
            assert tuple(sorted((middle, final))) in bonds
            cycle += [first, middle]
        assert len(set(cycle)) == 2*side
        rows.append(dict(side=side, conditional_variables=int(integrated.sum()),
                         bonds=len(bonds), degree=6, explicit_cycle_length=len(cycle),
                         conditional_gap_lower='3-6beta for beta<1/2',
                         log_partition_second_coefficient='number_of_bonds/8',
                         uniform_fourth_order_remainder_proved=False))
    # Orthogonal bond covariance: independent uniform S3 endpoints have
    # E(q^T R r)^2=tr(R^T R)/16=1/4.
    rng = np.random.default_rng(20261115164)
    for _ in range(8):
        matrix, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        assert abs(np.trace(matrix.T@matrix)/16-.25) < 3e-16
    return rows


def gap_formula_checks():
    threshold = math.sqrt(14/135)
    rows = []
    for beta in [0., .2, .249, .25, .28, .3, .32, threshold-1e-7]:
        k = 2.8-27*beta*beta
        lower = 12*k/(k+9*(1+math.sqrt(3)*beta)**2)
        assert k > 0 and lower > 0
        old_k = 2.8-45*beta*beta
        old = 12*old_k/(old_k+9*(1+math.sqrt(3)*beta)**2) if old_k > 0 else None
        assert old is None or lower >= old-1e-14
        rows.append(dict(beta=beta, marginal_GI_gap_lower=k,
                         full_auxiliary_GI_gap_lower=lower, preceding_lower=old,
                         actual_spectrum_computed=False))
    return dict(threshold_exact='sqrt(14/135)', threshold=threshold, samples=rows)


def main():
    local, sharp = local_matrix_checks()
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  arbitrary_coupling_gap_proved=False,
                  symbolic=symbolic_checks(), local=local, sharpness=sharp,
                  lattice=actual_lattice_checks(), two_colour_graph=pair_graph_checks(),
                  gap=gap_formula_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-sharp-star-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          local_matrix_cases=len(local),
                          maximum_independent_jet_error=max(r['independent_jet_error'] for r in local),
                          maximum_inverse_error=max(r['compressed_inverse_error'] for r in local),
                          actual_lattice_cases=len(result['lattice']),
                          beta_threshold=result['gap']['threshold'],
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
