#!/usr/bin/env python3
"""Finite checks of a localized first-moment estimate on noncommuting line fields.

Small boxes independently enumerate actual paths, links and plaquettes.
Valid large patches check every longitudinal root in the exact axial cost
formula. This is a geometric diagnostic, not a Wilson-law or mass-gap proof.
"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
AXIS_SCRIPT = ROOT/'scripts/probe_yang_mills_axis_frame.py'
SPEC = importlib.util.spec_from_file_location('axis_diagnostic', AXIS_SCRIPT)
AXIS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AXIS)
ONE = np.array([1., 0., 0., 0.])


def mul(a, b):
    """Hamilton quaternion product, with broadcasting."""
    a, b = np.broadcast_arrays(a, b)
    return np.concatenate(((a[..., :1]*b[..., :1]
                            - np.sum(a[..., 1:]*b[..., 1:], axis=-1, keepdims=True)),
                           a[..., :1]*b[..., 1:]+b[..., :1]*a[..., 1:]
                           + np.cross(a[..., 1:], b[..., 1:])), axis=-1)


def inverse(q):
    return q*np.array([1., -1., -1., -1.])


def rotation(axis, angle):
    q = np.zeros(4)
    q[0], q[axis+1] = math.cos(angle), math.sin(angle)
    return q


def profile(kind, radius):
    if kind == 'returning':
        g, h = rotation(0, .4), rotation(1, .65)
        return [g, h, inverse(h), inverse(g)]
    if kind == 'drifting':
        return [rotation(i, math.pi/(3*radius)) for i in range(3)]
    if kind == 'commutator':
        g, h = rotation(0, 1/math.sqrt(radius)), rotation(1, 1/math.sqrt(radius))
        return [g, h, inverse(g), inverse(h)]
    raise ValueError(kind)


def at_link(x, i, gs):
    return gs[x[0] % len(gs)] if i == 0 and x[1:] == (0, 0, 0) else ONE


def route(start, target, order, gs):
    """Read every directed link in the actual coordinate-ordered path."""
    x, value = tuple(start), ONE.copy()
    for i in order:
        while x[i] != target[i]:
            if x[i] < target[i]:
                value = mul(value, at_link(x, i, gs))
                x = AXIS.shift(x, i)
            else:
                x = AXIS.shift(x, i, -1)
                value = mul(value, inverse(at_link(x, i, gs)))
    assert x == tuple(target)
    return value


def prefixes(gs, lo, hi):
    p = [ONE.copy()]
    for n in range(lo, hi):
        q = mul(p[-1], gs[n % len(gs)])
        p.append(q/np.linalg.norm(q))
    return np.asarray(p)


def small_checks():
    radius, width = 2, 5
    gs = profile('returning', radius)
    # A nontrivial commutator prevents accidentally testing only an abelian slice.
    commutator = mul(mul(mul(gs[0], gs[1]), inverse(gs[0])), inverse(gs[1]))
    commutator_chord = float(np.linalg.norm(commutator-ONE))
    assert commutator_chord > .4
    points = list(itertools.product(range(-radius, radius+1), repeat=4))
    indices = {x: i for i, x in enumerate(points)}
    cases, max_error = 0, 0.
    for origin in [(0, 0, 0, 0), (1, 1, 0, 0)]:
        global_points = [tuple(a+b for a, b in zip(origin, x)) for x in points]
        lo, hi = origin[0]-radius, origin[0]+radius
        p = prefixes(gs, lo, hi)
        base = sum(np.linalg.norm(gs[n % len(gs)]-ONE) for n in range(lo, hi))
        base4 = sum(np.linalg.norm(gs[n % len(gs)]-ONE)**4 for n in range(lo, hi))
        facesum, energy = 0., 0.
        for x, gx in zip(points, global_points):
            for i, j in itertools.combinations(range(4), 2):
                if x[i] == radius or x[j] == radius:
                    continue
                holonomy = mul(mul(mul(at_link(gx, i, gs), at_link(AXIS.shift(gx, i), j, gs)),
                                   inverse(at_link(AXIS.shift(gx, j), i, gs))),
                               inverse(at_link(gx, j, gs)))
                chord = np.linalg.norm(holonomy-ONE)
                facesum += chord
                energy += chord**2/2
        np.testing.assert_allclose(facesum, 6*base, atol=1e-11)
        np.testing.assert_allclose(energy, 3*sum(np.linalg.norm(gs[n % len(gs)]-ONE)**2
                                              for n in range(lo, hi)), atol=1e-11)
        for k in range(4):
            prior, later = tuple(range(1, k+1)), tuple(range(k+1, 4))
            order = prior+(0,)+later
            for a in [-radius, 0, radius]:
                for active in ([True, False] if later else [True]):
                    root = [a]+[-origin[j] for j in range(1, 4)]
                    if not active:
                        root[later[0]] += 1
                    start = tuple(u+v for u, v in zip(origin, root))
                    center = route(start, origin, order, gs)
                    frames = np.asarray([mul(inverse(center), route(start, x, order, gs))
                                         for x in global_points])
                    for x, frame in zip(points, frames):
                        raw = mul(inverse(p[a+radius]), p[x[0]+radius]) if (
                            active and all(x[j]+origin[j] == 0 for j in prior)) else ONE
                        np.testing.assert_allclose(frame, mul(inverse(center), raw), atol=2e-13)
                    cost, fourth = 0., 0.
                    for i in range(4):
                        starts = [j for j, x in enumerate(points) if x[i] < radius]
                        ends = [indices[AXIS.shift(points[j], i)] for j in starts]
                        links = np.asarray([at_link(global_points[j], i, gs) for j in starts])
                        framed = mul(mul(frames[starts], links), inverse(frames[ends]))
                        chords = np.linalg.norm(framed-ONE, axis=1)
                        cost += float(chords.sum())
                        fourth += float((chords**4).sum())
                    distances = np.linalg.norm(p-p[a+radius], axis=1)
                    expected = ((width**len(later)-1)*base+2*k*width**len(later)*distances.sum()
                                if active else base)
                    expected4 = ((width**len(later)-1)*base4+2*k*width**len(later)*(distances**4).sum()
                                 if active else base4)
                    max_error = max(max_error, abs(cost-expected), abs(fourth-expected4))
                    np.testing.assert_allclose([cost, fourth], [expected, expected4], atol=1e-9)
                    cases += 1
    return dict(cases=cases, max_absolute_error=max_error,
                noncommuting_pair_commutator_chord=commutator_chord,
                valid_stepdata_sizes=False)


def large_case(kind, depth):
    length, factor, frame_cut, predictor_cut = 3, 16., .1, .1
    radius, width = (depth+3)*length, 2*(depth+3)*length+1
    assert radius > 6*factor
    gs = profile(kind, radius)
    # A periodic fine torus can repeat this motif, with all four patches
    # embedded. The bound uses only the local interval, not this full period.
    period = math.lcm(length, len(gs))*math.ceil(100*(radius+1)/math.lcm(length, len(gs)))
    assert period > 2*(radius+length)
    probability = AXIS.roll_probability(length, depth)
    half = depth*(length//2)
    roll = np.array([probability[x % len(probability)] if abs(x) <= half else 0.
                     for x in range(-radius, radius+1)])
    peak = float(roll.max())
    assert peak <= 3/(length*math.sqrt(depth))
    local_lo, local_hi = -radius, radius+length
    local_energy = 3*sum(np.linalg.norm(gs[n % len(gs)]-ONE)**2
                         for n in range(local_lo, local_hi))
    kfactor = max(1., 3*factor/2)
    frame_upper = kfactor*peak**3*math.sqrt(2*radius*local_energy/3)
    connector_upper = (2*kfactor+1)*peak**3*math.sqrt(2*radius*local_energy/3)
    b_exact = (2*kfactor+1)**2*peak**6*(2*radius/3)
    b_analytic = 486*(2*kfactor+1)**2*(depth+3)/(depth**3*length**5)
    assert connector_upper**2 <= b_analytic*local_energy*(1+1e-12)
    patches = []
    for origin in [(0, 0, 0, 0), (length, 0, 0, 0),
                   (length, length, 0, 0), (0, length, 0, 0)]:
        lo, hi = origin[0]-radius, origin[0]+radius
        p = prefixes(gs, lo, hi)
        base = sum(np.linalg.norm(gs[n % len(gs)]-ONE) for n in range(lo, hi))
        assert base**2 <= 2*radius*local_energy/3*(1+1e-12)
        c, weighted = np.zeros(width), np.zeros(width)
        max_path = 0.
        for start in range(0, width, 64):
            distances = np.linalg.norm(p[start:start+64, None, :]-p[None, :, :], axis=2)
            c[start:start+64] = distances.sum(axis=1)
            weighted[start:start+64] = distances@roll
            max_path = max(max_path, float(distances.max()))
        assert max_path <= math.sqrt(2*radius*local_energy/3)*(1+1e-12)
        # An explicit usesMin counterexample. Center-rooted axis-first
        # framing and an axis-parallel route on/off the physical axis
        # give the displayed nonidentity holonomy.
        n = int(np.argmax(np.linalg.norm(p-p[radius], axis=1)))-radius
        x = [0, 1, 0, 0] if origin[1:] == (0, 0, 0) else [0]+[-z for z in origin[1:]]
        y = x.copy(); y[0] = n
        gx, gy = [tuple(u+v for u, v in zip(origin, z)) for z in [x, y]]
        hx, hy = [route(origin, z, (0, 1, 2, 3), gs) for z in [gx, gy]]
        via = mul(mul(hx, route(gx, gy, (0, 1, 2, 3), gs)), inverse(hy))
        witness = float(np.linalg.norm(via-ONE))
        assert witness >= frame_cut
        classes = []
        for k in range(4):
            cost = (width**(3-k)-1)*base+2*k*width**(3-k)*c
            eligible = cost <= factor*width*6*base
            if k < 2:
                assert not eligible.any()
            bound = peak**k*weighted
            max_weighted = float(bound[eligible].max()) if eligible.any() else 0.
            assert max_weighted <= frame_upper*(1+1e-11)
            if k == 2:
                assert np.all(c[eligible] <= 1.5*factor*base*(1+1e-12))
            classes.append(dict(transverse_axes_before_axis=k,
                                eligible_longitudinal_roots=int(eligible.sum()),
                                maximum_weighted_frame_first_moment_upper=max_weighted))
        patches.append(dict(origin=origin, fallback_witness_chord=witness,
                            axis_link_chord_sum=base, classes=classes))
    if kind == 'returning':
        assert all(p['classes'][2]['eligible_longitudinal_roots'] for p in patches)
    return dict(profile=kind, averaging_depth=depth, block_length=length, radius=radius,
                fine_period=period, axial_factor=factor, frame_cut=frame_cut,
                predictor_cut=predictor_cut, local_axis_interval=[local_lo, local_hi],
                local_wilson_energy=local_energy, roll_peak=peak,
                weighted_frame_first_moment_upper=frame_upper,
                connector_first_moment_upper=connector_upper,
                connector_squared_over_local_energy_coefficient=b_exact,
                analytic_connector_squared_over_local_energy_coefficient=b_analytic,
                analytic_predicted_loop_squared_over_local_energy_coefficient=(64+16/predictor_cut**2)*b_analytic,
                all_predictors_forced_best_by_estimate=connector_upper < predictor_cut,
                patches=patches)


def connector_checks(kind):
    """Exact finite-support averages, plus independent directed-path checks.

    Outside the enumerated union of active frame fibers and raw-axis
    fibers, every connector equals its flat anchor. No sampling is used.
    """
    length, depth, factor, cutoff = 3, 32, 16., .1
    radius, half = (depth+3)*length, depth*(length//2)
    width = 2*radius+1
    gs = profile(kind, radius)
    origins = [(0, 0, 0, 0), (length, 0, 0, 0),
               (length, length, 0, 0), (0, length, 0, 0)]
    bonds = [(0, 1, 0), (1, 2, 1), (3, 2, 0), (0, 3, 1)]
    lo, hi = -radius, radius+length
    p = prefixes(gs, lo, hi)
    prob = AXIS.roll_probability(length, depth)
    coordinates = range(-half, half+1)
    tags, support = [], set()

    def add_fiber(origin, fixed):
        free = [i for i in range(4) if i not in fixed]
        for values in itertools.product(coordinates, repeat=len(free)):
            x = [0]*4
            for j in fixed:
                x[j] = -origin[j]
            for j, value in zip(free, values):
                x[j] = value
            if all(abs(z) <= half for z in x):
                support.add(tuple(x))

    for v, origin in enumerate(origins):
        prior = [(2, 3), (1, 2, 3), (1, 3), (1, 2, 3)][v]
        if kind == 'drifting':
            prior = (1, 2, 3)
        later = tuple(j for j in range(1, 4) if j not in prior)
        k = len(prior)
        patch_p = p[origin[0]:origin[0]+width]
        base = sum(np.linalg.norm(gs[n % len(gs)]-ONE)
                   for n in range(origin[0]-radius, origin[0]+radius))
        eligible = []
        for a in range(-radius, radius+1):
            c = np.linalg.norm(patch_p-patch_p[a+radius], axis=1).sum()
            cost = (width**(3-k)-1)*base+2*k*width**(3-k)*c
            if cost <= factor*width*6*base:
                eligible.append(a)
        assert eligible
        a = eligible[(v*len(eligible)//3) % len(eligible)]
        root = (a, -origin[1], -origin[2], -origin[3])
        order = prior+(0,)+later
        raw_center = (mul(inverse(p[origin[0]+a-lo]), p[origin[0]-lo])
                      if all(origin[j] == 0 for j in prior) else ONE)
        tags.append(dict(root=root, prior=prior, order=order, constant=inverse(raw_center)))
        add_fiber(origin, prior)
        add_fiber(origin, (1, 2, 3))
    samples = np.asarray(sorted(support), dtype=int)
    weights = np.prod(prob[samples % len(prob)], axis=1)
    frames = []
    for origin, tag in zip(origins, tags):
        active = np.all(samples[:, tag['prior']]+np.array(origin)[list(tag['prior'])] == 0, axis=1)
        raw = np.tile(ONE, (len(samples), 1))
        raw[active] = mul(inverse(p[origin[0]+tag['root'][0]-lo]),
                          p[origin[0]+samples[active, 0]-lo])
        frames.append(mul(tag['constant'], raw))
    # Independently read each path, including negative directed links and
    # translated endpoint patches, at well-spaced points of the full union.
    checked = 0
    for index in np.linspace(0, len(samples)-1, 13, dtype=int):
        x = tuple(samples[index])
        for v, (origin, tag) in enumerate(zip(origins, tags)):
            start = tuple(u+z for u, z in zip(origin, tag['root']))
            target = tuple(u+z for u, z in zip(origin, x))
            center = route(start, origin, tag['order'], gs)
            actual = mul(inverse(center), route(start, target, tag['order'], gs))
            np.testing.assert_allclose(actual, frames[v][index], atol=2e-12)
        checked += 1
    moments, predictions, anchors = [], [], []
    costs = []
    for source, target, direction in bonds:
        origin = origins[source]
        raw = np.tile(ONE, (len(samples), 1))
        if direction == 0:
            active = np.all(samples[:, 1:]+np.array(origin[1:]) == 0, axis=1)
            raw[active] = mul(inverse(p[origin[0]+samples[active, 0]-lo]),
                              p[origin[0]+samples[active, 0]+length-lo])
        connector = mul(mul(frames[source], raw), inverse(frames[target]))
        anchor = mul(tags[source]['constant'], inverse(tags[target]['constant']))
        mean = anchor+np.sum(weights[:, None]*(connector-anchor), axis=0)
        first = float(weights@np.linalg.norm(connector-anchor, axis=1))
        best_cost = 1-float(np.linalg.norm(mean))
        assert best_cost <= first+1e-12 and best_cost < cutoff
        prediction = mean/np.linalg.norm(mean)
        assert np.linalg.norm(prediction-anchor) <= 2*first+1e-12
        # Check the raw connector path itself independently as well.
        for index in np.linspace(0, len(samples)-1, 13, dtype=int):
            gx = tuple(u+z for u, z in zip(origin, samples[index]))
            gy = AXIS.shift(gx, direction, length)
            actual = mul(mul(frames[source][index], route(gx, gy, (0, 1, 2, 3), gs)),
                         inverse(frames[target][index]))
            np.testing.assert_allclose(actual, connector[index], atol=2e-12)
        moments.append(first); costs.append(best_cost)
        predictions.append(prediction); anchors.append(anchor)
    def loop(values):
        return mul(mul(mul(values[0], values[1]), inverse(values[2])), inverse(values[3]))
    np.testing.assert_allclose(loop(anchors), ONE, atol=2e-12)
    actual_loop = float(np.linalg.norm(loop(predictions)-ONE)**2)
    first_bound = 16*sum(m*m for m in moments)
    assert actual_loop <= first_bound+1e-12
    energy = 3*sum(np.linalg.norm(gs[n % len(gs)]-ONE)**2 for n in range(lo, hi))
    peak = float(prob.max())
    analytic_m = (2*max(1., 1.5*factor)+1)*peak**3*math.sqrt(2*radius*energy/3)
    assert max(moments) <= analytic_m+1e-12
    return dict(profile=kind, averaging_depth=depth, radius=radius,
                enumerated_exceptional_union_size=len(samples),
                full_positive_sampling_support_size=(2*half+1)**4,
                independently_checked_frame_sample_tuples=checked,
                independently_checked_connector_samples=4*checked,
                prior_axis_counts=[len(t['prior']) for t in tags],
                weighted_connector_first_moments=moments, best_costs=costs,
                all_predictors_best=True, actual_predicted_loop_chord_squared=actual_loop,
                first_moment_loop_upper=first_bound,
                local_energy=energy, common_analytic_first_moment_upper=analytic_m)


def main():
    checks = small_checks()
    cases = [large_case(kind, depth) for kind in ['returning', 'drifting', 'commutator']
             for depth in [32, 128, 512]]
    connectors = [connector_checks(kind) for kind in ['returning', 'drifting', 'commutator']]
    report = dict(schema_version=1, status='noncommuting_axis_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependency_sha256={str(AXIS_SCRIPT.relative_to(ROOT)):
                                     hashlib.sha256(AXIS_SCRIPT.read_bytes()).hexdigest()},
                  numpy_version=np.__version__, geometry_lean_verified=False,
                  mass_gap_proved=False, wilson_or_evolved_law_estimate=False,
                  all_frame_branches_covered=False, all_predictor_branches_covered_analytically=True,
                  independent_path_and_count_checks=checks,
                  analytic_scope='Arbitrary SU2 profile g_n on one periodic axis; other links identity. The axis is strictly inside each of four endpoint patches. All four frame branches must be fallback; positive-weight axial tags are retained. R>6*A, where A is the axial eligibility factor.',
                  local_energy='E_I=3*sum_{n in [-R,R+L)} chord(g_n)^2, exactly the sum of six plaquette prices adjacent to each indicated axis link. It is independent of the ambient torus period and no larger than the full action.',
                  counting='For k transverse axes preceding axis zero, d=2R+1, B=sum internal axis-link chords, and C(a)=sum_{n=-R}^R chord(T(a,n)), an active axial tag has cost (d^(3-k)-1)*B+2*k*d^(3-k)*C(a); inactive tags have constant normalized frames. Eligibility and R>6*A exclude active k=0,1 when B>0. For k=2 they imply C(a)<=3*A*B/2. If B=0 every axial frame is constant.',
                  weighted_bound='Let p*=max single-coordinate roll mass and K=max(1,3*A/2). For every eligible fallback tag, sum_x w(x)*distance(h(x),c)<=K*(p*)^3*sqrt(2*R*E_I/3). k=2 uses the sum C(a) and two fixed transverse coordinates; k=3 uses a maximum path bound and three fixed coordinates. The normalization constant c is the inverse axial value at the patch center.',
                  connector_bound='The flat vertex reference V_e=c_source*c_target^-1 gives m_e=sum_x w(x)*distance(Y_e(x),V_e)<=(2*K+1)*(p*)^3*sqrt(2*R*E_I/3). The extra term is the raw longitudinal segment, supported on the physical axis. Transverse raw segments are identity. Noncommutativity is handled by bi-invariance and the chord triangle inequality.',
                  loop_bound='With predictor cutoff delta>0, every predicted plaquette has chord^2 <= (16+4/delta^2)*sum_{e in face}m_e^2 <= 1944*(16+4/delta^2)*(2*K+1)^2*(J+3)/(J^3*L^5)*E_I. This includes fallback predictors. The peak estimate p*<=3/(L*sqrt(J)) is analytic, not Lean checked here.',
                  limitations='These line configurations form a restricted deterministic family. No neighborhood estimate, minimizing-frame control, Wilson/evolved-law exponential moment, selected-history estimate, separation decay, physical-time conversion, or continuum mass gap follows. Small-box enumeration checks algebra at sizes that are not valid StepData; large cases use valid patch scales and exact finite formulas, not full four-dimensional enumeration.',
                  cases=cases, actual_connector_checks=connectors)
    out = ROOT/'data/yang_mills_noncommuting_axis_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], small_checks=checks,
                          large_cases=len(cases), connector_cases=len(connectors),
                          output=str(out)), indent=2))


if __name__ == '__main__':
    main()
