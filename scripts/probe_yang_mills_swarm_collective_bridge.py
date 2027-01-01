#!/usr/bin/env python3
"""Collective Wilson slabs: exact geometry, normalized angles and clock costs."""
import itertools
import json
import math
from collections import Counter

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection
from probe_yang_mills_swarm_accelerated_bridge import chebyshev_apply


def spatial_neighbors(z, n):
    values = set()
    for mu in range(3):
        for sign in (-1, 1):
            v = list(z); v[mu] = (v[mu]+sign) % n; values.add(tuple(v))
        for nu in range(3):
            if mu != nu:
                v = list(z); v[mu] = (v[mu]+1) % n; v[nu] = (v[nu]-1) % n
                values.add(tuple(v))
    assert len(values) == 12
    return values


def block_geometry(n, nt):
    keys = [(z, t) for z in itertools.product(range(n), repeat=3) for t in range(nt)]
    index = {key: i for i, key in enumerate(keys)}
    neighbors = []
    colors = []
    for z, t in keys:
        ns = {index[z, (t+s) % nt] for s in (-1, 1)}
        ns.update(index[y, (t+s) % nt] for y in spatial_neighbors(z, n) for s in (-1, 0, 1))
        assert len(ns) == 38
        neighbors.append(ns)
        spatial_color = (z[0] % 2) ^ (2*(z[1] % 2)) ^ (3*(z[2] % 2))
        colors.append(4*(t % 2)+spatial_color)
    colors = np.array(colors)
    assert all(colors[i] != colors[j] for i, ns in enumerate(neighbors) for j in ns)
    return keys, index, neighbors, colors


def original_geometry_checks():
    rows = []
    for L, R in ((1, 2), (2, 2), (2, 3)):
        ncoarse = 4; nt = 6; n = L*ncoarse; W = R*nt
        keys, index, expected, colors = block_geometry(ncoarse, nt)
        actual = [set() for _ in keys]; spatial_faces = Counter()
        def memberships(x, t):
            z = tuple(v//L for v in x); j, residue = divmod(t, R)
            answer = {index[z, j]}
            if residue < R-1:
                answer.add(index[z, (j-1) % nt])
            return answer
        def add_factor(blocks, spatial):
            for i, j in itertools.combinations(sorted(blocks), 2):
                actual[i].add(j); actual[j].add(i)
                if spatial:
                    spatial_faces[i, j] += 1
        for x in itertools.product(range(n), repeat=3):
            for t in range(W):
                here = memberships(x, t)
                for mu in range(3):
                    for nu in range(mu+1, 3):
                        xmu = list(x); xmu[mu] = (xmu[mu]+1) % n
                        xnu = list(x); xnu[nu] = (xnu[nu]+1) % n
                        # Four original spatial letters have these three bases.
                        add_factor(here | memberships(tuple(xmu), t)
                                   | memberships(tuple(xnu), t), True)
                    add_factor(here | memberships(x, (t+1) % W), False)
        assert actual == expected
        checks = []
        i = index[(0, 0, 0), 0]
        for name, z, per_slice in [('axis', (1, 0, 0), 2*L*L),
                                    ('diagonal', (1, ncoarse-1, 0), L)]:
            for shift in (-1, 0, 1):
                j = index[z, shift % nt]
                measured = spatial_faces[tuple(sorted((i, j)))]
                overlap = 2*R-1 if shift == 0 else R-1
                assert measured == per_slice*overlap
                checks.append(dict(kind=name, window_shift=shift,
                                   original_cross_faces=measured, formula=per_slice*overlap))
        rows.append(dict(L=L, R=R, block_count=len(keys), original_variables=3*n**3*W,
                         exact_neighbor_degree=38, proper_colors=8, cross_face_checks=checks))
    return rows


def cone_checks():
    keys, index, neighbors, colors = block_geometry(4, 20)
    layers = [np.where(colors == c)[0].tolist() for c in range(8)]
    order = list(range(8))+list(reversed(range(8)))
    rows = []
    for R in (2, 3, 4):
        W = 20*R; checks = []
        intervals = [{(j*R+s) % W for s in range(2*R-1)} for z, j in keys]
        for time in (0, R-1, R):
            initial = {i for i, ts in enumerate(intervals) if time in ts}
            for degree in (1, 2, 3):
                kept = set()
                for color in order*degree:
                    active = {i for i in layers[color]
                              if i in initial or i in kept or neighbors[i] & kept}
                    kept |= active
                reached = set().union(*(intervals[i] for i in kept))
                radius = max(min((t-time) % W, (time-t) % W) for t in reached)
                bound = 2*R*degree+2*R-2
                assert radius <= bound
                if time == 0:
                    assert radius == bound
                checks.append(dict(source_time=time, degree=degree, kept_blocks=len(kept),
                                   time_radius=radius, proved_bound=bound))
        rows.append(dict(R=R, time_length=W, original_block_cones=checks))
    return rows


def binary_overlap_checks():
    rows = []
    rng = np.random.default_rng(2026111901)
    for R in (2, 3):
        N = 3*R-1
        ix = np.array(list(itertools.product(range(2), repeat=N)))
        s = 2*ix-1
        for beta, random_fields in ((.3, True), (.9, True), (.7, False)):
            fields = rng.uniform(-2*beta, 2*beta, size=N) if random_fields else np.zeros(N)
            log = beta*(s[:, :-1]*s[:, 1:]).sum(axis=1)+s@fields
            mass = np.exp(log-log.max()); mass /= mass.sum()
            QB = conditional_projection(ix, mass, tuple(range(2*R-1)))
            QC = conditional_projection(ix, mass, tuple(range(R, 3*R-1)))
            vacuum = np.outer(np.sqrt(mass), np.sqrt(mass))
            angle = float(linalg.norm(QB@QC-vacuum, 2))
            left, right = R-1, 2*R-1
            joint = np.zeros((2, 2)); np.add.at(joint, (ix[:, left], ix[:, right]), mass)
            mx = joint.sum(axis=1); my = joint.sum(axis=0)
            normalized = joint/np.sqrt(mx[:, None]*my[None, :])-np.sqrt(mx[:, None]*my[None, :])
            endpoint_angle = float(linalg.norm(normalized, 2))
            bound = math.tanh(beta)**R
            assert abs(angle-endpoint_angle) < 3e-12
            assert angle <= bound+3e-12
            if not random_fields:
                assert abs(angle-bound) < 3e-12
            gap = float(linalg.eigvalsh(2*np.eye(len(ix))-QB-QC)[1])
            assert abs(gap-(1-angle)) < 3e-12
            rows.append(dict(R=R, beta=beta, states=len(ix), arbitrary_fields=random_fields,
                             full_projection_angle=angle, exclusive_endpoint_angle=endpoint_angle,
                             original_temporal_rectangle_bound=bound, pair_projection_sum_gap=gap))
    return rows


def centered_angle(joint):
    joint = joint/joint.sum()
    px = joint.sum(axis=1); py = joint.sum(axis=0)
    return float(linalg.norm(joint/np.sqrt(px[:, None]*py[None, :])
                            -np.sqrt(px[:, None]*py[None, :]), 2))


def quaternion_column_checks():
    rng = np.random.default_rng(2026111902)
    rows = []
    nodes = np.eye(4)
    for b, R, beta in ((1, 2, .4), (1, 4, 1.), (3, 2, .4), (3, 4, 1.)):
        ix = np.array(list(itertools.product(range(4), repeat=b)))
        q = nodes[ix]; nstates = len(ix); N = 3*R-1
        score = np.einsum('iax,jax->ij', q, q)
        K = np.exp(beta*score); K /= K.max()
        field = rng.normal(size=(N, b, 4))
        potential = np.einsum('tax,iax->ti', field, q)*beta
        if b > 1:
            potential += .3*beta*np.einsum('ix,ix->i', q[:, 0], q[:, 1])[None, :]
        a = np.exp(potential-potential.max(axis=1)[:, None])
        forward = [a[0]]
        for t in range(1, N):
            nxt = a[t]*(forward[-1]@K); forward.append(nxt/nxt.max())
        backward = [None]*N; backward[-1] = np.ones(nstates)
        for t in range(N-2, -1, -1):
            nxt = K@(a[t+1]*backward[t+1]); backward[t] = nxt/nxt.max()
        left, right = R-1, 2*R-1
        bridge = np.eye(nstates)
        for t in range(left+1, right+1):
            bridge = (bridge@K)*a[t][None, :]
            bridge /= bridge.max()
        joint = forward[left][:, None]*bridge*backward[right][None, :]
        angle = centered_angle(joint)
        edge_angles = []
        for t in range(left, right):
            pair = forward[t][:, None]*K*(a[t+1]*backward[t+1])[None, :]
            edge_angles.append(centered_angle(pair))
        bound = math.tanh(beta*b)**R
        assert angle <= np.prod(edge_angles)+3e-12
        assert max(edge_angles) <= math.tanh(beta*b)+3e-12
        assert angle <= bound+3e-12
        rows.append(dict(links_per_column=b, R=R, beta=beta, states_per_column=nstates,
                         original_temporal_overlap_angle=angle, adjacent_true_marginal_angles=edge_angles,
                         product_of_adjacent_angles=float(np.prod(edge_angles)), uniform_bound=bound))
    return rows


def collective_filter_checks():
    rows = []
    cases = [(True, 16, .2, .8), (True, 16, .6, 2.4), (True, 16, .4, 0.),
             (False, 12, .3, 1.2), (False, 12, .8, 3.2)]
    for periodic, N, beta, field in cases:
        R = 2
        ix = np.array(list(itertools.product(range(2), repeat=N)))
        spins = 2*ix-1
        log = field*spins.sum(axis=1)+beta*(spins[:, :-1]*spins[:, 1:]).sum(axis=1)
        if periodic:
            log += beta*spins[:, -1]*spins[:, 0]
        else:
            log += beta*(spins[:, 0]+spins[:, -1])
        mass = np.exp(log-log.max()); mass /= mass.sum()
        omega = np.sqrt(mass); shape = (2,)*N
        tensor_mass = mass.reshape(shape); tensor_root = omega.reshape(shape)
        blocks = []
        for j in range(N//R):
            blocks.append(tuple(sorted({(j*R+s) % N for s in range(2*R-1)})) if periodic
                          else tuple(range(j*R, min(N, j*R+2*R-1))))
        def apply_Q(v, block):
            numerator = np.sum(tensor_root*v.reshape(shape), axis=block, keepdims=True)
            denominator = np.sum(tensor_mass, axis=block, keepdims=True)
            return (tensor_root*numerator/denominator).ravel()
        order = list(range(0, len(blocks), 2))+list(range(1, len(blocks), 2))
        def apply_S(v):
            for j in order+list(reversed(order)):
                v = apply_Q(v, blocks[j])
            return v
        Gamma = 1-2*math.tanh(beta)**R
        assert Gamma > 0
        b0 = 4/(4+Gamma); theta = 2*math.asinh(math.sqrt(Gamma)/2)
        right = (spins[:, 0]-mass@spins[:, 0])*omega
        checks = []
        for degree in ((1,) if periodic else (1, 2)):
            separation = 2*R*degree+2*R-1
            assert separation < N
            left = (spins[:, separation]-mass@spins[:, separation])*omega
            filtered = chebyshev_apply(apply_S, right, b0, degree)
            error = abs(float(left@filtered-left@right))
            norm = float(np.linalg.norm(filtered)/np.linalg.norm(right))
            bound = 1/math.cosh(degree*theta)
            assert error < 4e-12
            assert norm <= bound+4e-12
            checks.append(dict(degree=degree, separation=separation, covariance=float(left@right),
                               filtered_covariance_identity_error=error, filtered_norm=norm,
                               Chebyshev_bound=bound))
        vals = np.array([-1., 1.])
        K = np.exp(field*vals[:, None]/2+beta*vals[:, None]*vals[None, :]+field*vals[None, :]/2)
        ev = linalg.eigvalsh(K)
        rate = -math.log(ev[0]/ev[1]); lower = math.asinh(math.sqrt(Gamma)/2)/R
        assert rate >= lower
        rows.append(dict(periodic=periodic, time_length=N, states=len(mass), beta=beta,
                         original_flat_spatial_collar_word=field == 4*beta,
                         collective_gap_lower=Gamma, R=R, physical_rate=rate,
                         span_accounted_lower=lower, filtered_identities=checks))
    return rows


def clock_calibrations():
    rows = []
    for p in (.9, .99, .999):
        R = max(2, math.ceil(math.log(4)/(-math.log(p))))
        Gamma = 1-2*p**R
        actual = -math.log(p)
        valid = math.asinh(math.sqrt(Gamma)/2)/R
        wrong = math.asinh(math.sqrt(Gamma)/2)
        assert Gamma >= .5 and valid <= actual < wrong
        rows.append(dict(binary_transfer_ratio=p, window_stride=R,
                         proved_collective_gap_lower=Gamma, actual_physical_rate=actual,
                         valid_rate_with_span=valid, invalid_rate_omitting_span=wrong))
    return rows


def main():
    with threadpool_limits(limits=1):
        geometry = original_geometry_checks()
        cones = cone_checks()
        binary = binary_overlap_checks()
        columns = quaternion_column_checks()
        filtered = collective_filter_checks()
        clocks = clock_calibrations()
    result = dict(status='PASS', high_level_checks=sum(map(len, (geometry, cones, binary, columns, filtered, clocks))),
                  original_word_block_geometry=geometry, collective_temporal_cones=cones,
                  complete_conditional_overlap_projections=binary, original_quaternion_temporal_columns=columns,
                  complete_collective_filter_laws=filtered, physical_span_calibrations=clocks,
                  actual_theorem='gap_phys >= asinh(sqrt(Gamma)/38)/(R*a) from a certified collective original-path projection gap.',
                  all_beta_same_tile_temporal_angle='<=tanh(3 beta L^3)^R',
                  large_beta_spatial_angles_verified=False, physical_continuum_mass_gap_proved=False)
    path = ROOT/'tmp'/'ym-swarm-collective-bridge-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=result['high_level_checks'], diagnostic=str(path)), indent=2))


if __name__ == '__main__':
    main()
