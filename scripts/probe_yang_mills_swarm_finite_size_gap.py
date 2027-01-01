#!/usr/bin/env python3
"""Original Wilson finite-size criterion and physical-time bridge diagnostics.

Continuous estimates are proved in the note. Finite cubatures check algebra,
and are never assigned the continuous S3 spectral-gap constants as input.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from scipy.special import ive, lambertw
from scipy.sparse.linalg import svds
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import (
    sphere_nodes, conditional_projection,
)
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_energy_generator import gradients


def logz(v):
    radius = np.linalg.norm(v, axis=-1)
    out = np.zeros_like(radius)
    mask = radius > 1e-10
    r = radius[mask]
    out[mask] = np.log(2*ive(1, r)/r)+r
    return out


def gradlogz(v):
    radius = np.linalg.norm(v)
    if radius < 1e-10:
        return v/4
    return (ive(2, radius)/ive(1, radius))*v/radius


def pair_checks():
    q, w = sphere_nodes()
    gram = q@q.T
    cases = [(0., np.zeros(4), np.zeros(4)),
             (.1, np.zeros(4), np.zeros(4)),
             (.247, np.array([.2, -.3, .1, .4]), np.array([-.3, .2, .4, .1])),
             (.4, np.array([3., -1., 2., .7]), np.array([-2., .2, 1., .3])),
             (1., np.array([.4, -.2, .3, .7]), np.array([-.3, .8, .2, -.4])),
             (3., np.array([2., -1., .4, .7]), np.array([-.8, 1., .3, -.4]))]
    rows = []
    for beta, A, B in cases:
        remainder = logz(A+beta*q)-logz(A)-beta*(q@gradlogz(A))
        assert remainder.min() > -2e-13
        assert remainder.max() <= beta*beta/8+2e-13
        log = beta*gram+(q@A)[:, None]+(q@B)[None, :]
        joint = w[:, None]*w[None, :]*np.exp(log-log.max())
        joint /= joint.sum()
        left = joint.sum(axis=1); right = joint.sum(axis=0)
        centered = (joint/np.sqrt(left[:, None]*right[None, :])
                    -np.sqrt(left[:, None]*right[None, :]))
        angle = float(svds(centered, k=1, which='LM', tol=1e-10,
                           return_singular_vectors=False, random_state=20261117)[0])
        marginal_gap = max(1., 3*math.exp(-beta*beta/8))
        bound = beta/math.sqrt(beta*beta+4*marginal_gap)
        assert angle <= bound+2e-7
        rows.append(dict(beta=beta, A=A.tolist(), B=B.tolist(), nodes=len(q),
                         remainder_min=float(remainder.min()),
                         remainder_max=float(remainder.max()), remainder_bound=beta*beta/8,
                         quadrature_pair_angle=angle, continuous_angle_bound=bound,
                         marginal_gap_bound=marginal_gap))
    return rows


def graph(n):
    points = list(itertools.product(range(n), repeat=4))
    keys = [(x, mu) for x in points for mu in range(3)]
    edge = {key: i for i, key in enumerate(keys)}
    neighbors = [set() for _ in keys]
    factors = []
    def shift(x, mu):
        y = list(x); y[mu] = (y[mu]+1) % n
        return tuple(y)
    for x in points:
        for mu in range(3):
            for nu in range(mu+1, 3):
                face = [edge[x, mu], edge[shift(x, mu), nu],
                        edge[shift(x, nu), mu], edge[x, nu]]
                factors.append(face)
            factors.append([edge[x, mu], edge[shift(x, 3), mu]])
    for face in factors:
        for i in face:
            neighbors[i].update(j for j in face if j != i)
    color = np.array([4*mu+2*(sum(x[nu] for nu in range(3) if nu != mu) % 2)
                      +x[3] % 2 for x, mu in keys])
    return keys, edge, neighbors, factors, color


def graph_checks():
    rows = []
    rng = np.random.default_rng(2026111701)
    for n, L in ((4, 2), (6, 3), (8, 4)):
        keys, edge, neighbors, factors, color = graph(n)
        assert {len(v) for v in neighbors} == {14}
        assert all(len(set(color[f])) == len(f) for f in factors)
        anchors = np.array(list(itertools.product(range(n), repeat=4)))
        checked = []
        for mu in range(3):
            x = tuple(int(v) for v in rng.integers(n, size=4))
            i = edge[x, mu]
            in_i = np.all((np.array(x)-anchors) % n < L, axis=1)
            assert int(in_i.sum()) == L**4
            missing = 0
            for j in neighbors[i]:
                y = np.array(keys[j][0])
                in_j = np.all((y-anchors) % n < L, axis=1)
                missing += L**4-int(np.count_nonzero(in_i & in_j))
            assert missing == 14*L**3-2*L**2
            checked.append(dict(orientation=mu, center=x, missing_patch_count=missing))
        # The backward-cone support rule, using actual original interactions.
        support = {i for i, (x, mu) in enumerate(keys) if x[3] == 0}
        cone = set(support)
        for color_id in reversed(range(12)):
            active = {i for i in range(len(keys))
                      if color[i] == color_id and (i in support or neighbors[i] & cone)}
            # Kept centers, not the supports of their coefficient functions.
            cone |= active
        rows.append(dict(side=n, cube_side=L, variables=len(keys), neighbors=14,
                         colors=12, checked_missing_patch_counts=checked,
                         one_sweep_kept_centers=len(cone)))
    return rows


def original_word_checks():
    n = 4
    _, original_edges, faces, _, _ = lattice(n, 4)
    keys, edge, _, _, _ = graph(n)
    rng = np.random.default_rng(2026111702)
    rows = []
    for scale in (.1, .4, 1.):
        values = qexp(scale*rng.normal(size=(len(keys), 3)))
        original = np.zeros((len(original_edges), 4)); original[:, 0] = 1
        for (x, mu), i in edge.items():
            original[original_edges[x, mu]] = values[i]
        word_total = float(gradients(original, faces)[0][:, 0].sum())
        # Spatial original words plus exact temporal quaternion dot products.
        inverse = {e: key for key, e in original_edges.items()}
        spatial_mask = np.array([all(inverse[int(f)][1] != 3 for f in face) for face in faces])
        spatial = float(gradients(original, faces[spatial_mask])[0][:, 0].sum())
        temporal = 0.
        for (x, mu), i in edge.items():
            y = list(x); y[3] = (y[3]+1) % n
            temporal += float(values[i]@values[edge[tuple(y), mu]])
        error = abs(word_total-spatial-temporal)
        assert error < 3e-10
        rows.append(dict(field_scale=scale, original_faces=len(faces),
                         spatial_faces=int(spatial_mask.sum()),
                         temporal_bonds=len(keys), original_word_error=error))
    return rows


def cycle_checks():
    # Original-word positive cubature: one spatial link at each time is +/-I,
    # all other links I. Four spatial plaquettes give4 beta s_t; temporal
    # plaquettes give beta s_t s_(t+1). No continuous S3 constants are imported.
    W = 8
    indices = np.array(list(itertools.product(range(2), repeat=W)))
    spins = 2*indices-1
    I = np.eye(len(indices))
    score = 4*spins.sum(axis=1)+(spins*np.roll(spins, -1, axis=1)).sum(axis=1)
    rows = []
    for beta in (0., .1, .4, .8):
        mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
        omega = np.sqrt(mass); vacuum = np.outer(omega, omega)
        Q = [conditional_projection(indices, mass, (j,)) for j in range(W)]
        P = [I-q for q in Q]
        H = sum(P, start=np.zeros_like(I))
        gap = float(linalg.eigvalsh(H)[1])
        angles = []
        for j in range(W):
            l = (j+1) % W
            q0 = conditional_projection(indices, mass, (j, l))
            angle = float(linalg.svdvals(Q[j]@Q[l]-q0)[0])
            angles.append(angle)
            assert linalg.eigvalsh(P[j]@P[l]+P[l]@P[j]+angle*(P[j]+P[l]))[0] > -1e-11
        kappa = max(angles)
        gamma = 1-2*kappa
        assert gap >= gamma-1e-11
        R = I.copy()
        for parity in (0, 1):
            for j in range(parity, W, 2):
                R = Q[j]@R
        contraction2 = float(linalg.eigvalsh(R.T@R-vacuum)[-1])
        assert contraction2 <= 4/(4+gap)+1e-11
        assert linalg.eigvalsh(4*(I-R.T@R)-R.T@H@R)[0] > -1e-11
        a = (spins[:, 0]-mass@spins[:, 0])*omega
        b = (spins[:, 4]-mass@spins[:, 4])*omega
        identity_error = abs(float(a@(R@b)-a@b))
        assert identity_error < 2e-12
        assert abs(float(a@b)) <= math.sqrt(4/(4+gap))*np.linalg.norm(a)*np.linalg.norm(b)+1e-12
        patch_rows = []
        for L in (2, 3):
            Hpatch = sum(P[:L], start=np.zeros_like(I))
            _, outside = np.unique(indices[:, L:], axis=0, return_inverse=True)
            patch_gap = math.inf
            for label in range(outside.max()+1):
                ix = np.where(outside == label)[0]
                patch_gap = min(patch_gap, float(linalg.eigvalsh(Hpatch[np.ix_(ix, ix)])[1]))
            gammaL = patch_gap-2*kappa/L
            margin = float(linalg.eigvalsh(H@H-gammaL*H)[0])
            assert margin > -5e-11
            patch_rows.append(dict(length=L, worst_exact_conditional_gap=patch_gap,
                                   finite_size_lower=gammaL, matrix_form_margin=margin))
        state = np.array([-1., 1.])
        K = np.exp(2*beta*state[:, None]+beta*state[:, None]*state[None, :]
                   +2*beta*state[None, :])
        eigen, vec = linalg.eigh(K); K /= eigen[-1]
        ratio = float(eigen[0]/eigen[1]); h = vec[:, -1]
        if h[0] < 0:
            h = -h
        stationary = h*h; f = state-stationary@state
        target = float((f*h)@np.linalg.matrix_power(K, 4)@(f*h))
        trace_errors = []
        for length in (8, 16, 32):
            density = np.linalg.matrix_power(K, length)
            mean = float(np.trace(np.diag(state)@density)/np.trace(density))
            cov = float(np.trace(np.diag(state)@np.linalg.matrix_power(K, 4)
                                 @np.diag(state)@np.linalg.matrix_power(K, length-4))
                        /np.trace(density)-mean*mean)
            trace_errors.append(abs(cov-target))
            if length == W:
                assert abs(cov-float(a@b)) < 2e-12
        assert trace_errors[-1] < 2e-12
        assert ratio <= (4/(4+gamma))**.25+1e-12
        rows.append(dict(beta=beta, states=len(indices), measured_pair_angle=kappa,
                         exact_auxiliary_gap=gap, sweep_contraction_squared=contraction2,
                         lightcone_identity_error=identity_error,
                         exact_physical_transfer_ratio=ratio,
                         pair_to_physical_bound=(4/(4+gamma))**.25,
                         finite_size_cases=patch_rows, periodic_Perron_errors=trace_errors))
    return rows


def boundary_checks():
    # Exact finite conditional original chain with noncentral collar quaternions.
    m = 3
    indices = np.array(list(itertools.product(range(2), repeat=m)))
    spins = 2*indices-1; I = np.eye(len(indices))
    b = qexp(np.array([[.3, -.1, .2], [.1, .2, -.4]]))
    bp = qexp(np.array([[.34, -.1, .2], [.1, .24, -.4]]))
    chord = np.linalg.norm(bp-b, axis=1)
    rows = []
    for beta in (.2, 1., 3.):
        sweeps = []; projections = []
        for collar in (b, bp):
            score = (4*spins.sum(axis=1)+(spins[:, :-1]*spins[:, 1:]).sum(axis=1)
                     +collar[0, 0]*spins[:, 0]+collar[1, 0]*spins[:, -1])
            mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
            Q = [conditional_projection(indices, mass, (j,)) for j in range(m)]
            R = Q[1]@Q[2]@Q[0]
            sweeps.append(R.T@R); projections.append(Q)
        q_error = [float(linalg.norm(projections[0][i]-projections[1][i], 2)) for i in range(m)]
        q_bound = [math.tanh(beta*chord[0]/2), 0., math.tanh(beta*chord[1]/2)]
        assert all(x <= y+3e-13 for x, y in zip(q_error, q_bound))
        sweep_error = float(linalg.norm(sweeps[0]-sweeps[1], 2))
        sweep_bound = 2*sum(q_bound)
        assert sweep_error <= sweep_bound+3e-13
        eig_error = abs(float(linalg.eigvalsh(sweeps[0])[-2]-linalg.eigvalsh(sweeps[1])[-2]))
        assert eig_error <= sweep_error+3e-13
        rows.append(dict(beta=beta, collar_chord_distances=chord.tolist(),
                         one_site_projection_errors=q_error, one_site_angle_bounds=q_bound,
                         sweep_error=sweep_error, telescoping_bound=sweep_bound,
                         second_eigenvalue_error=eig_error))
    return rows


def main():
    with threadpool_limits(limits=1):
        pair = pair_checks()
        graphs = graph_checks()
        original = original_word_checks()
        cycles = cycle_checks()
        boundary = boundary_checks()
    result = dict(status='PASS', high_level_checks=sum(map(len, (pair, graphs, original, cycles, boundary))),
                  original_pair_quadratures=pair, original_graph_and_patch_counts=graphs,
                  original_temporal_word_checks=original, exact_original_cubature_trace_laws=cycles,
                  boundary_projection_continuity=boundary,
                  improved_pair_threshold=float(math.sqrt(8*lambertw(1/130).real)),
                  earlier_14_tanh_threshold=math.atanh(1/14),
                  scope='Exact algebra and continuous quadrature diagnostics; no large-beta block certification or continuum gap.')
    path = ROOT/'tmp'/'ym-swarm-finite-size-gap-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=result['high_level_checks'],
                         diagnostic=str(path), beta_star=result['improved_pair_threshold']), indent=2))


if __name__ == '__main__':
    main()
