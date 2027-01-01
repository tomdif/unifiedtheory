#!/usr/bin/env python3
"""Check gauge-invariant local coercivity inputs near central plaquettes.

The proof is in tmp/ym-next-plaquette-lyapunov-plan.txt. Checks compare
nonlinear quaternion jets, gradients and gauge transforms. They do not
compute a physical spectral gap or establish continuum identification.
"""
import json
import math

import numpy as np

from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import jet, mul, inv


def radius(beta):
    return min(1/32, 1/math.sqrt(6+20*beta))


def word_jet(field, faces, tangent):
    js = [jet(field[faces[:, s]], tangent[faces[:, s]]) for s in range(4)]
    return mul(mul(mul(js[0], js[1]), inv(js[2])), inv(js[3]))


def inputs(field, faces, negative):
    hol, _, gs = gradients(field, faces)
    bad_hol, _, gb = gradients(field, faces[negative])
    cross = float(np.sum(gb*(gs-gb)))
    lap_b = float(12*np.sum(bad_hol[:, 0]))
    return hol, gs, gb, cross, lap_b


def hessian_formula(field, faces, tangent):
    hol, _, _ = gradients(field, faces)
    vals = field[faces]
    a, b, c = (vals[:, s] for s in range(3))
    rotations = np.stack([np.broadcast_to(np.eye(3), (len(faces), 3, 3)),
                          adjoint(a), -adjoint(qmul(qmul(a, b), qinv(c))),
                          -adjoint(hol)], axis=1)
    vectors = np.einsum('pfij,pfj->pfi', rotations, tangent[faces])
    curl = vectors.sum(axis=1)
    crosses = np.zeros((len(faces), 3))
    for i in range(4):
        for j in range(i+1, 4):
            crosses += np.cross(vectors[:, i], vectors[:, j])
    per_face = hol[:, 0]*np.sum(curl*curl, axis=-1)
    per_face += 2*np.sum(hol[:, 1:]*crosses, axis=-1)
    return float(per_face.sum())


def center_field(n, kind, sites, edges, rng):
    field = np.zeros((len(edges), 4))
    field[:, 0] = 1
    if kind == 'central_links':
        field[:, 0] = rng.choice([-1., 1.], len(edges))
    else:
        for x in sites:
            if kind == 'homogeneous' or x[0] == n-1:
                field[edges[x, 0]] = [0, 1, 0, 0]
            if kind == 'homogeneous' or x[1] == n-1:
                field[edges[x, 1]] = [0, 0, 1, 0]
    return field


def gauge_transform(field, sites, edges, n, rng):
    indices = {x: i for i, x in enumerate(sites)}
    gauges = qexp(rng.normal(size=(len(sites), 3)))
    out = np.empty_like(field)
    for (x, axis), e in edges.items():
        y = list(x)
        y[axis] = (y[axis]+1) % n
        out[e] = qmul(qmul(gauges[indices[x]], field[e]),
                      qinv(gauges[indices[tuple(y)]]))
    return out


def main():
    rng = np.random.default_rng(2026111471)
    rows = []
    patch_rows = []
    worst_jet = worst_gradient = worst_gauge = 0.
    for n in (4, 6):
        sites, edges, faces, _ = geometry(n)
        for kind in ('seam', 'homogeneous', 'central_links'):
            center = center_field(n, kind, sites, edges, rng)
            hol0, _, _ = gradients(center, faces)
            signs = hol0[:, 0]
            assert np.all(np.abs(signs) == 1)
            negative = np.flatnonzero(signs < 0)
            k = len(negative)
            counts = np.bincount(faces[negative].ravel(), minlength=len(edges))
            bmax = int(counts.max())
            assert 0 < bmax <= min(6, k)
            for beta in (.1, 1., 100., 10000.):
                eps = radius(beta)
                v = rng.normal(size=(len(edges), 3))
                v /= np.linalg.norm(v, axis=1, keepdims=True)
                v *= (eps/4)*rng.uniform(.2, 1., size=(len(edges), 1))
                field = qmul(qexp(v), center)
                hol, gs, gb, cross, lap_b = inputs(field, faces, negative)
                target = np.zeros_like(hol)
                target[:, 0] = signs
                rho = float(np.linalg.norm(hol-target, axis=-1).max())
                assert rho <= eps+3e-14
                assert cross >= -20*k*eps**2-3e-12
                assert lap_b <= -12*k+6*k*eps**2+3e-11
                drift = beta**2*cross-beta*lap_b
                bound = beta*k*(12-(6+20*beta)*eps**2)
                assert bound >= 11*beta*k-3e-7
                assert drift >= bound-3e-7
                direct_drift = -beta*lap_b+beta**2*(np.sum(gs*gb)-np.sum(gb*gb))
                assert abs(drift-direct_drift) < 1e-7
                h = rng.normal(size=(len(edges), 3))
                h /= np.linalg.norm(h)
                js = word_jet(field, faces, h)
                exact_hessian = float(-np.sum(js[2][:, 0]))
                formula = hessian_formula(field, faces, h)
                jet_error = abs(exact_hessian-formula)
                gradient_error = abs(-np.sum(js[1][negative, 0])-np.sum(gb*h))
                assert jet_error < 3e-12
                assert gradient_error < 3e-12
                assert exact_hessian >= -4*bmax-18*eps-3e-12
                worst_jet = max(worst_jet, jet_error)
                worst_gradient = max(worst_gradient, gradient_error)
                transformed = gauge_transform(field, sites, edges, n, rng)
                hol2, _, _, cross2, lap2 = inputs(transformed, faces, negative)
                rho2 = float(np.linalg.norm(hol2-target, axis=-1).max())
                gauge_error = max(abs(cross-cross2), abs(lap_b-lap2), abs(rho-rho2))
                assert gauge_error < 3e-9
                worst_gauge = max(worst_gauge, gauge_error)
                rows.append(dict(side=n, center=kind, beta=beta,
                                 negative_plaquettes=k, max_negative_incidence=bmax,
                                 radius=eps, tested_plaquette_distance=rho,
                                 exact_drift=drift, certified_drift=bound,
                                 certified_oneform_lower_bound=2+beta*(11*k-4*bmax-18*eps)))
                if n == 6 and kind == 'seam':
                    bad_edges = np.unique(faces[negative])
                    patch = np.any(np.isin(faces, bad_edges), axis=1)
                    protected_edges = np.unique(faces[patch])
                    free_edges = np.setdiff1d(np.arange(len(edges)), protected_edges)
                    assert len(free_edges) > 0
                    unrestricted = field.copy()
                    unrestricted[free_edges] = qexp(rng.normal(size=(len(free_edges), 3)))
                    uh, _, _, ucross, ulap = inputs(unrestricted, faces, negative)
                    patch_rho = float(np.linalg.norm(uh[patch]-target[patch], axis=-1).max())
                    full_rho = float(np.linalg.norm(uh-target, axis=-1).max())
                    assert patch_rho <= eps+3e-14
                    assert full_rho > 1
                    assert abs(ucross-cross) < 3e-12
                    assert abs(ulap-lap_b) < 3e-11
                    udrift = beta**2*ucross-beta*ulap
                    assert udrift >= 11*beta*k-3e-7
                    uj = word_jet(unrestricted, faces, h)
                    uhessian = float(-np.sum(uj[2][:, 0]))
                    uformula = hessian_formula(unrestricted, faces, h)
                    assert abs(uhessian-uformula) < 3e-12
                    assert uhessian >= -24-3e-12
                    patch_rows.append(dict(side=n, beta=beta,
                                           negative_plaquettes=k,
                                           controlled_plaquettes=int(patch.sum()),
                                           total_plaquettes=len(faces),
                                           unrestricted_links=len(free_edges),
                                           patch_plaquette_distance=patch_rho,
                                           full_plaquette_distance=full_rho,
                                           certified_local_bound=2+beta*(11*k-24)))
    print(json.dumps(dict(
        status='passed', nonlinear_cases=rows,
        unrestricted_exterior_cases=patch_rows,
        maximum_independent_hessian_jet_error=worst_jet,
        maximum_independent_gradient_jet_error=worst_gradient,
        maximum_gauge_invariance_error=worst_gauge,
        proved_radius='min(1/32, 1/sqrt(6+20 beta))',
        proved_local_oneform_bound='2+beta*(11k-4b_max-18 epsilon_beta)',
        gauge_invariant_neighborhood=True, global_gap_proved=False,
        physical_continuum_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
