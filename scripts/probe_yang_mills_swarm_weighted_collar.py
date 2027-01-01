#!/usr/bin/env python3
"""Weighted-collar projection algebra and exact original Wilson force checks.

Finite cubatures diagnose identities; they do not certify a continuous
large-beta conditional gap or the continuum physical spectrum.
"""
import itertools
import json
import math

import numpy as np
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection
from probe_yang_mills_swarm_finite_size_gap import graph
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_energy_generator import gradients


def conditional_average(indices, mass, values, updated):
    outside = [i for i in range(indices.shape[1]) if i != updated]
    _, labels = np.unique(indices[:, outside], axis=0, return_inverse=True)
    total = np.bincount(labels, weights=mass)
    return np.bincount(labels, weights=mass*values)[labels]/total[labels]


def weighted_projection_checks():
    # A genuine original-word restriction: a single spatial link per time,
    # with zero or four aligned spatial staples. The four-staple version
    # has all other links identity. Zero staples are realized by flipping
    # the opposite parallel edge in two of its four spatial faces.
    W = 6
    indices = np.array(list(itertools.product(range(2), repeat=W)))
    spins = 2*indices-1
    I = np.eye(len(indices))
    rows = []
    for field in (0., 4.):
        for beta in (.2, 1., 3.):
            score = field*spins.sum(axis=1)+(spins*np.roll(spins, -1, axis=1)).sum(axis=1)
            mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
            Q = [conditional_projection(indices, mass, (i,)) for i in range(W)]
            P = [I-q for q in Q]
            H = sum(P, start=np.zeros_like(I)); H2 = H@H
            kappa = 0.
            for i in range(W):
                j = (i+1) % W
                qpair = conditional_projection(indices, mass, (i, j))
                kappa = max(kappa, float(linalg.svdvals(Q[i]@Q[j]-qpair)[0]))
            neighbor_anti = sum((P[i]@P[(i+1) % W]+P[(i+1) % W]@P[i]
                                 for i in range(W)), start=np.zeros_like(I))
            far = sum((P[i]@P[j] for i in range(W) for j in range(W)
                       if i != j and (i-j) % W not in (1, W-1)), start=np.zeros_like(I))
            identity_error = float(np.max(abs(far-(H2-H-neighbor_anti))))
            assert identity_error < 2e-12
            assert linalg.eigvalsh(H2+(2*kappa-1)*H-far)[0] > -2e-11
            patch_rows = []
            for L in (2, 3):
                nu = 1.
                D = np.zeros_like(I); sum_hx2 = np.zeros_like(I)
                p = 0.; marginal_deficits = []; minimum_gap = 1.
                for x in range(W):
                    block = tuple((x+k) % W for k in range(L))
                    anchor = (x-1) % W
                    hx = sum((P[i] for i in block), start=np.zeros_like(I))
                    sum_hx2 += hx@hx
                    outside = [j for j in range(W) if j not in block]
                    _, labels = np.unique(indices[:, outside], axis=0, return_inverse=True)
                    gaps = np.zeros(len(indices))
                    for label in range(labels.max()+1):
                        ix = np.where(labels == label)[0]
                        gap = float(linalg.eigvalsh(hx[np.ix_(ix, ix)])[1])
                        gaps[ix] = gap; minimum_gap = min(minimum_gap, gap)
                    weights = np.maximum(0., 1-gaps/nu)
                    D += weights[:, None]*hx
                    conditional = conditional_average(indices, mass, weights, anchor)
                    p = max(p, float(conditional.max()))
                    marginal_deficits.append(float(mass@weights))
                    QwQ = (Q[anchor]*weights[None, :])@Q[anchor]
                    assert linalg.eigvalsh(p*Q[anchor]-QwQ)[0] > -2e-12
                    assert linalg.eigvalsh(hx@hx-nu*hx+nu*weights[:, None]*hx)[0] > -2e-11
                s = L; d = 2; r = 1
                bound = 2*r*H2+(r*(2*d*kappa+d-2)+2*p*s)*H
                margin = float(linalg.eigvalsh(bound-D)[0])
                assert margin > -3e-11
                boundary = 2*kappa/L
                assert linalg.eigvalsh(s*H2+s*boundary*H-sum_hx2)[0] > -3e-11
                gamma = (nu*(1-2*p)-boundary-r*nu*(2*d*kappa+d-2)/s)/(1+2*r*nu/s)
                gap_margin = float(linalg.eigvalsh(H2-gamma*H)[0])
                assert gap_margin > -3e-11
                patch_rows.append(dict(patch_size=L, actual_conditional_deficit_ceiling=p,
                                       mean_deficit=max(marginal_deficits), minimum_patch_gap=minimum_gap,
                                       exact_weighted_defect_margin=margin, weighted_gap_bound=gamma,
                                       weighted_gap_matrix_margin=gap_margin))
            rows.append(dict(beta=beta, spatial_staple_field=field, states=len(indices),
                             measured_pair_angle=kappa, far_pair_identity_error=identity_error,
                             nested_patch_cases=patch_rows))
    return rows


def force_probability_checks():
    rows = []
    for beta, w, threshold in ((.1, 2., 1.), (1., 6., 4.), (5., 6., 4.),
                               (10., 6., 4.), (30., 6., 4.), (10., 4., 3.),
                               (30., 4., 3.), (100., 6., 4.), (100., 5., 4.)):
        k = beta*w
        cut = math.sqrt(1-(threshold/w)**2)
        integrand = lambda c: math.sqrt(max(0., 1-c*c))*math.exp(k*(c-1))
        denominator = integrate.quad(integrand, -1., 1., epsabs=1e-13, epsrel=2e-12)[0]
        numerator = integrate.quad(integrand, -cut, cut, epsabs=1e-300, epsrel=2e-10)[0]
        probability = numerator/denominator
        energy_loss = 6-math.sqrt(36-threshold*threshold)
        log_bound = math.log(12)+.5+1.5*math.log1p(6*beta)-beta*energy_loss
        bound = min(1., math.exp(log_bound))
        assert probability <= bound*(1+1e-8)
        exact_loss = w-math.sqrt(w*w-threshold*threshold)
        assert exact_loss >= energy_loss-1e-14
        rows.append(dict(beta=beta, staple_length=w, force_threshold=threshold,
                         conditional_probability=probability, uniform_probability_bound=bound,
                         uniform_energy_loss=energy_loss, exact_energy_loss=exact_loss))
    return rows


def original_anchor_checks():
    rng = np.random.default_rng(20261116831)
    rows = []
    for n, L in ((4, 2), (6, 3)):
        _, edges, faces, _, _ = lattice(n, 4)
        keys, product_edges, neighbors, factors, _ = graph(n)
        # Coordinate labels in the note are1-based: mu=2, nu=1.
        anchor_key = ((n-1, 0, 0, 0), 1)
        j = edges[anchor_key]
        free_keys = [(x, mu) for x, mu in keys if all(v < L for v in x)]
        free = np.array([edges[key] for key in free_keys])
        incident = faces[np.any(faces == j, axis=1)]
        touching = np.any(np.isin(incident, free), axis=1)
        assert len(incident) == 6 and int(touching.sum()) == 1
        inverse = {e: key for key, e in edges.items()}
        temporal = np.array([any(inverse[int(e)][1] == 3 for e in face) for face in incident])
        assert int(temporal.sum()) == 2
        assert not np.any(temporal & touching)
        for delta in (0., 1/256):
            values = []
            for trial in range(4):
                field = np.zeros((len(edges), 4)); field[:, 0] = 1
                field[j] = [0., 1., 0., 0.]
                field[free] = qexp(rng.normal(size=(len(free), 3)))
                if delta:
                    outside_spatial = np.array([edges[key] for key in keys if edges[key] not in set(free)])
                    axes = rng.normal(size=(len(outside_spatial), 3))
                    axes /= np.linalg.norm(axes, axis=1)[:, None]
                    radius = .9*delta*rng.random(len(axes))
                    field[outside_spatial] = qmul(qexp(axes*radius[:, None]), field[outside_spatial])
                _, _, total = gradients(field, faces)
                force = float(np.linalg.norm(total[j]))
                lower = 4-28*delta*delta
                assert force >= lower-3e-12
                values.append(force)
            # The map x -> (x-e1,mu2) is injective and never inside B_x.
            assigned = []
            for x in itertools.product(range(n), repeat=4):
                y = list(x); y[0] = (y[0]-1) % n
                assigned.append(product_edges[tuple(y), 1])
                assert not all((y[a]-x[a]) % n < L for a in range(4))
            assert len(set(assigned)) == n**4
            rows.append(dict(side=n, patch_side=L, delta=delta, anchor_faces=6,
                             crossing_faces=1, fixed_spatial_faces=3, fixed_temporal_bonds=2,
                             force_lower_bound=4-28*delta*delta, measured_forces=values,
                             anchor_multiplicity=1))
    return rows


def original_cycle_word_checks():
    # Independently realize the two scalar path laws used above using
    # original four-dimensional words with temporal links exactly identity.
    n = 6
    _, edges, faces, _, _ = lattice(n, 4)
    selected = [edges[((0, 0, 0, t), 0)] for t in range(n)]
    inverse = {e: key for key, e in edges.items()}
    rng = np.random.default_rng(20261116832)
    rows = []
    for flipped in (0, 2):
        background = np.zeros((len(edges), 4)); background[:, 0] = 1
        for t, central in enumerate(selected):
            spatial = [face for face in faces if central in face
                       and all(inverse[int(e)][1] != 3 for e in face)]
            assert len(spatial) == 4
            for face in spatial[:flipped]:
                opposite = [int(e) for e in face if e != central and inverse[int(e)][1] == 0]
                assert len(opposite) == 1
                background[opposite[0], 0] = -1
        base = float(gradients(background, faces)[0][:, 0].sum())
        field_strength = 4-2*flipped
        score_base = field_strength*n+n
        errors = []
        for _ in range(5):
            spins = 2*rng.integers(2, size=n)-1
            field = background.copy(); field[selected, 0] = spins
            actual = float(gradients(field, faces)[0][:, 0].sum())-base
            expected = field_strength*spins.sum()+(spins*np.roll(spins, -1)).sum()-score_base
            errors.append(abs(actual-expected))
            assert abs(actual-expected) < 1e-12
        rows.append(dict(spatial_staple_field=field_strength, periodic_time=n,
                         original_action_errors=errors))
    return rows


def main():
    with threadpool_limits(limits=1):
        out = dict(status='PASS', date='2026-11-16',
                   scope='Original-law algebra and finite diagnostics only; no weak-coupling block certificate.',
                   weighted_projection=weighted_projection_checks(),
                   conditional_force=force_probability_checks(),
                   original_anchor=original_anchor_checks(),
                   original_cycle_words=original_cycle_word_checks())
    out['high_level_cases'] = sum(len(out[key]) for key in (
        'weighted_projection', 'conditional_force', 'original_anchor', 'original_cycle_words'))
    target = ROOT/'tmp/ym-swarm-weighted-collar-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status=out['status'], high_level_cases=out['high_level_cases'],
                         diagnostic=str(target))))


if __name__ == '__main__':
    main()
