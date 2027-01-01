#!/usr/bin/env python3
"""Reflection-fixed Yang--Mills trial fields and irreducibility obstruction.

The existence argument uses compactness and exact parity identities, not
the numerical optimizer. Small-lattice relaxation is exploratory only.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy import sparse
from threadpoolctl import threadpool_limits

from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(None)
def lattice(n, dimension=3):
    sites = list(itertools.product(range(n), repeat=dimension))
    index = {x: j for j, x in enumerate(sites)}
    edges = {(x, mu): dimension*j+mu for j, x in enumerate(sites) for mu in range(dimension)}
    faces, targets, reflected = [], [], []
    for x in sites:
        for mu in range(dimension):
            y = list(x); y[mu] = (y[mu]+1) % n
            targets.append(index[tuple(y)])
            z = [(-v) % n for v in x]; z[mu] = (z[mu]-1) % n
            reflected.append(edges[tuple(z), mu])
        for mu, nu in itertools.combinations(range(dimension), 2):
            xm, xn = list(x), list(x)
            xm[mu] = (xm[mu]+1) % n; xn[nu] = (xn[nu]+1) % n
            faces.append([edges[x, mu], edges[tuple(xm), nu], edges[tuple(xn), mu], edges[x, nu]])
    return sites, edges, np.array(faces), np.array(targets), np.array(reflected)


def reflection_gauge(n):
    sites, _, _, _, _ = lattice(n)
    x = 2*np.pi*np.array(sites)/n
    raw = np.column_stack((-2+np.sum(np.cos(x), axis=1), np.sin(x)))
    norm = np.linalg.norm(raw, axis=1)
    assert np.min(norm) >= 1-2e-14
    return raw/norm[:, None]


def involution(field, n, gauge):
    sites, _, _, targets, reflected = lattice(n)
    source = np.repeat(np.arange(len(sites)), 3)
    return qmul(qmul(gauge[source], qinv(field[reflected])), qinv(gauge[targets]))


def trial_field(n):
    sites, _, _, targets, _ = lattice(n)
    g = reflection_gauge(n)
    pure = qmul(np.repeat(g, 3, axis=0), qinv(g[targets]))
    half = pure+np.array([1., 0., 0., 0.])
    assert np.min(np.linalg.norm(half, axis=1)) > .1
    half /= np.linalg.norm(half, axis=1)[:, None]
    return g, half


def hessian_blocks(field, faces):
    hol, _, force = gradients(field, faces)
    values = field[faces]
    a, b, c = (values[:, j] for j in range(3))
    rotations = np.stack([np.broadcast_to(np.eye(3), (len(faces), 3, 3)),
        adjoint(a), -adjoint(qmul(qmul(a, b), qinv(c))), -adjoint(hol)], axis=1)
    cross = np.zeros((len(faces), 3, 3))
    v = hol[:, 1:]
    cross[:, 0, 1] = -v[:, 2]; cross[:, 0, 2] = v[:, 1]
    cross[:, 1, 0] = v[:, 2]; cross[:, 1, 2] = -v[:, 0]
    cross[:, 2, 0] = -v[:, 1]; cross[:, 2, 1] = v[:, 0]
    blocks = np.zeros((len(faces), 4, 4, 3, 3))
    for i in range(4):
        for j in range(4):
            middle = hol[:, 0, None, None]*np.eye(3)+np.sign(i-j)*cross
            blocks[:, i, j] = np.einsum('pki,pkl,plj->pij', rotations[:, i], middle, rotations[:, j])
    return hol, force, blocks


def hessian_matrix(field, faces):
    hol, force, blocks = hessian_blocks(field, faces)
    coordinates = 3*faces[..., None]+np.arange(3)
    rows = np.broadcast_to(coordinates[:, :, None, :, None], blocks.shape)
    cols = np.broadcast_to(coordinates[:, None, :, None, :], blocks.shape)
    matrix = sparse.coo_matrix((blocks.ravel(), (rows.ravel(), cols.ravel())),
                              shape=(3*len(field), 3*len(field))).tocsr()
    return hol, force, matrix


def exact_checks():
    # The squared norm of q=(sum c_i-2,sin x_1,sin x_2,sin x_3)
    # is multi-affine in c_i, so its minimum is attained at a cube vertex.
    norms = [(sum(c)-2)**2 for c in itertools.product((-1, 1), repeat=3)]
    assert min(norms) == 1
    fixed = list(itertools.product((0, 1), repeat=3))
    signs = {v: (1 if v == (0, 0, 0) else -1) for v in fixed}
    assert math.prod(signs.values()) == -1
    # Every quadratic sign polynomial has even parity across all8 vertices.
    for coefficients in itertools.product((0, 1), repeat=7):
        values = []
        for v in fixed:
            exponent = coefficients[0]+sum(coefficients[1+j]*v[j] for j in range(3))
            exponent += sum(c*v[i]*v[j] for c, (i, j) in
                            zip(coefficients[4:], itertools.combinations(range(3), 2)))
            values.append((-1)**exponent)
        assert math.prod(values) == 1
    pi_upper = Fraction(22, 7)
    n = 32768
    assert 108*pi_upper**4/n < Fraction(1, 2)
    return dict(multiaffine_vertex_norm_squared=norms, gauge_fixed_point_product=-1,
                quadratic_sign_patterns_checked=128, explicit_even_side_threshold=n,
                trial_action_upper_rational=str(108*pi_upper**4/n))


def geometric_checks():
    rng = np.random.default_rng(2026111555)
    rows = []
    for n in (4, 6, 8, 12, 16):
        sites, edges, faces, targets, reflected = lattice(n)
        g, field = trial_field(n)
        hol, _, force = gradients(field, faces)
        energy = float(np.sum(1-hol[:, 0]))
        symmetry = float(np.max(abs(involution(field, n, g)-field)))
        assert symmetry < 3e-14
        arbitrary = qexp(rng.normal(size=(len(edges), 3)))
        first = involution(arbitrary, n, g)
        second = involution(first, n, g)
        assert np.max(abs(second-arbitrary)) < 5e-14
        h0, _, _ = gradients(arbitrary, faces)
        h1, _, _ = gradients(first, faces)
        assert abs(np.sum(h0[:, 0])-np.sum(h1[:, 0])) < 5e-10
        if n >= 10:
            delta = math.pi/n
            assert np.max(.5*np.sum((hol-np.array([1., 0., 0., 0.]))**2, axis=1)) <= 36*delta**4
            assert energy <= 108*math.pi**4/n
        rows.append(dict(side=n, trial_action=energy, side_times_action=n*energy,
                         maximum_plaquette_angle=float(np.max(np.arccos(np.clip(hol[:, 0], -1, 1)))),
                         fixed_symmetry_error=symmetry,
                         involution_error=float(np.max(abs(second-arbitrary)))))
    sites, edges, faces, _, _ = lattice(4)
    field = qexp(rng.normal(size=(len(edges), 3)))
    _, force, matrix = hessian_matrix(field, faces)
    errors = []
    for _ in range(8):
        v = rng.normal(size=force.shape); v /= np.linalg.norm(v)
        _, _, jet = word_jet(field, faces, v)
        error = abs(float(v.ravel()@(matrix@v.ravel()))+np.sum(jet[:, 0]))
        assert error < 2e-12
        errors.append(float(error))
    return rows, errors


def relax(n, maxiter, seed=None):
    sites, edges, faces, targets, reflected = lattice(n)
    g, base = trial_field(n)

    def project(tangent):
        rotation = adjoint(qmul(base, g[targets]))
        reflected_tangent = -np.einsum('eij,ej->ei', rotation, tangent[reflected])
        return .5*(tangent+reflected_tangent)

    if seed is not None:
        rng = np.random.default_rng(seed)
        base = qmul(qexp(project(.15*rng.normal(size=(len(edges), 3)))), base)
        assert np.max(abs(involution(base, n, g)-base)) < 5e-14
    # Exact differential of exp(a) in left-trivialized coordinates.
    def objective(flat):
        a = project(flat.reshape(-1, 3))
        field = qmul(qexp(a), base)
        hol, _, force = gradients(field, faces)
        r = np.linalg.norm(a, axis=1)
        safe = np.where(r > 1e-12, r, 1.)
        nvec = a/safe[:, None]
        s = np.where(r > 1e-12, np.sin(2*r)/(2*safe), 1.)
        c = np.where(r > 1e-12, (1-np.cos(2*r))/(2*safe), 0.)
        coordinate = s[:, None]*force+(1-s)[:, None]*nvec*np.sum(nvec*force, axis=1)[:, None]
        coordinate -= c[:, None]*np.cross(nvec, force)
        return float(np.sum(1-hol[:, 0])), project(coordinate).ravel()

    # Exponential equivariance makes the projected coordinate chart exactly
    # reflection-fixed. The midpoint only removes roundoff between segments.
    history = []
    for stage in range(maxiter//100):
        result = minimize(objective, np.zeros((len(edges)*3,)), jac=True,
                          method='L-BFGS-B', options=dict(maxiter=100, gtol=1e-11, ftol=1e-15))
        field = qmul(qexp(project(result.x.reshape(-1, 3))), base)
        partner = involution(field, n, g)
        field = field+partner
        field /= np.linalg.norm(field, axis=1)[:, None]
        base = field
        hol, _, force = gradients(field, faces)
        record = dict(stage=stage, action=float(np.sum(1-hol[:, 0])), force_norm=float(np.linalg.norm(force)))
        history.append(record)
        print(json.dumps(record), flush=True)
        if np.linalg.norm(force) < 2e-9:
            break
    hol, force, hessian = hessian_matrix(base, faces)
    spectrum = eigh(hessian.toarray(), eigvals_only=True)
    # Parallel color sections are the kernel of the adjoint gauge Laplacian.
    count = len(sites)
    rows, cols, values = [], [], []
    rotations = adjoint(base)
    for e in range(len(edges)):
        for i in range(3):
            rows.append(3*e+i); cols.append(3*(e//3)+i); values.append(1.)
            for j in range(3):
                rows.append(3*e+i); cols.append(3*targets[e]+j); values.append(-rotations[e, i, j])
    d = sparse.coo_matrix((values, (rows, cols)), shape=(3*len(edges), 3*count)).tocsr()
    color = eigh((d.T@d).toarray(), eigvals_only=True, subset_by_index=[0, 3])
    record = dict(side=n, history=history, action=float(np.sum(1-hol[:, 0])),
                  force_norm=float(np.linalg.norm(force)),
                  maximum_plaquette_angle=float(np.max(np.arccos(np.clip(hol[:, 0], -1, 1)))),
                  symmetry_error=float(np.max(abs(involution(base, n, g)-base))),
                  negative_eigenvalues=spectrum[spectrum < -1e-7].tolist(),
                  smallest_hessian_eigenvalues=spectrum[:16].tolist(),
                  smallest_color_laplacian_eigenvalues=color.tolist(),
                  exact_critical_field_certified=False, exact_morse_index_certified=False)
    suffix = '' if seed is None else f'-seed{seed}'
    np.save(ROOT/f'tmp/ym-reflection-relaxed-{n}{suffix}.npy', base)
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--relax', action='store_true')
    parser.add_argument('--side', type=int, default=4)
    parser.add_argument('--maxiter', type=int, default=2000)
    parser.add_argument('--seed', type=int)
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        exact = exact_checks()
        geometry, hessian = geometric_checks()
        relaxed = relax(args.side, args.maxiter, args.seed) if args.relax else None
    data = dict(status='PASS', exact_checks=exact, full_field_checks=geometry,
        hessian_jet_errors=hessian, relaxed_candidate=relaxed,
        existence_proof='analytical compactness and symmetry; not inferred from relaxation',
        global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
        volume_uniform_gap_proved=False, lean_formalized=False)
    suffix = '' if args.seed is None else f'-seed{args.seed}'
    output = ROOT/f'tmp/ym-reflection-critical{suffix}-diagnostic.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', output=str(output), relaxed_candidate=relaxed)), flush=True)


if __name__ == '__main__':
    main()
