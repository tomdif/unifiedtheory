#!/usr/bin/env python3
"""Repeat the gauge-aware correction about a nonzero time component.

The first candidate U=V+z has Psi=div_V z. The next solve is
  w_t = L_U w - [Psi,w] - r_U.
Its independently checked linear defect and nonlinear norm remainder certify
U+w with time component Psi+div_U w. All omitted Fourier modes are included.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time
import yang_mills_fourier_2d as a
from yang_mills_integer_convolution import install, cross_checks
from verify_yang_mills_linear_correction import validate_support

ROOT = Path(__file__).resolve().parents[1]
FIRST = ROOT/'data/yang_mills_linear_correction_candidates.json'
CANDIDATE = ROOT/'data/yang_mills_second_correction_candidates.json'
AUDIT = ROOT/'data/yang_mills_second_correction_audit.json'


def interval_record(lo, hi):
    return {'rational': [str(lo), str(hi)],
            'decimal_outward': [a.decimal_out(lo, 20), a.decimal_out(hi, 20, upper=True)]}


def generate():
    import numpy as np
    from scipy.integrate import solve_ivp
    import generate_yang_mills_linear_correction as g
    first = json.loads(FIRST.read_text())
    base = first['candidates'][0]
    n, nz, nw = base['base_cutoff'], base['correction_cutoff'], 5
    m = 2*(2*nz+nw)+1
    times = list(map(F, base['times']))
    shape = (2, 2*nw+1, 2*nw+1, 3)
    w = np.zeros(shape, complex)
    nodes, slopes = [g.encode(w, denominator=10**18)], []
    evaluations = 0
    start = time.perf_counter()
    for index, (left, right) in enumerate(zip(times, times[1:])):
        duration = float(right-left)
        v0, v1 = [g.field(g.decode(raw, n), m) for raw in base['base_nodes'][index:index+2]]
        z0, z1 = [g.field(g.decode(raw, nz), m) for raw in base['correction_nodes'][index:index+2]]
        s0, s1 = [g.field(g.decode(raw, nz), m) for raw in base['correction_slopes'][index]]
        coeff = [z0, duration*s0, 3*(z1-z0)-duration*(2*s0+s1),
                 -2*(z1-z0)+duration*(s0+s1)]
        def rhs(t, raw):
            theta = t/duration
            v = v0+theta*(v1-v0)
            z = sum(c*theta**j for j, c in enumerate(coeff))
            zt = sum(j*coeff[j]*theta**(j-1) for j in range(1, 4))/duration
            u = v+z
            ut = (v1-v0)/duration+zt
            psi = sum(g.covariant(v, z[j], j) for j in range(2))
            curvature, gradient = g.geometry(u)
            residual = ut-gradient-np.stack([g.covariant(u, psi, i) for i in range(2)])
            wf = g.field(raw.reshape(shape), m)
            answer = g.linear(u, wf, curvature)-np.stack([g.bracket(psi, wf[i]) for i in range(2)])-residual
            return g.project(answer, nw).ravel()
        wa = w.copy()
        sol = solve_ivp(rhs, (0, duration), wa.ravel(), method='DOP853', rtol=2e-11, atol=2e-18)
        if not sol.success:
            raise RuntimeError(sol.message)
        encoded = g.encode(sol.y[:, -1].reshape(shape), denominator=10**18)
        w = g.decode(encoded, nw)
        nodes.append(encoded)
        slopes.append([g.encode(rhs(0, wa.ravel()).reshape(shape), denominator=10**18),
                       g.encode(rhs(duration, w.ravel()).reshape(shape), denominator=10**18)])
        evaluations += sol.nfev
        print('Generated second correction:', index+1, '/', len(times)-1, flush=True)
    CANDIDATE.write_text(json.dumps({'first_candidate_sha256': hashlib.sha256(FIRST.read_bytes()).hexdigest(),
                                    'first_candidate_index': 0, 'cutoff': nw, 'nodes': nodes, 'slopes': slopes,
                                    'rhs_evaluations_diagnostic': evaluations,
                                    'generation_seconds_diagnostic': time.perf_counter()-start}, indent=2)+'\n')


def reconstruct_first(candidate, index):
    duration = F(candidate['times'][index+1])-F(candidate['times'][index])
    v = a.affine(*[a.read_node(x) for x in candidate['base_nodes'][index:index+2]])
    z = a.hermite(*[a.read_node(x) for x in candidate['correction_nodes'][index:index+2]],
                  *[a.read_node(x) for x in candidate['correction_slopes'][index]], duration)
    u = a.pair_add(v, z)
    psi = a.vadd(*(a.covariant(v, z[j], j) for j in range(2)))
    return u, psi, duration


def interpolate(samples, locations):
    if len(samples) != len(locations) or len(set(locations)) != len(locations):
        raise ValueError('Invalid polynomial interpolation data')
    result = [[{} for _ in range(3)] for _ in range(2)]
    for k, sample in enumerate(samples):
        coefficients = [F(1)]
        for j, location in enumerate(locations):
            if j == k:
                continue
            new = [F(0)]*(len(coefficients)+1)
            for t, c in enumerate(coefficients):
                new[t] -= location*c/(locations[k]-location)
                new[t+1] += c/(locations[k]-location)
            coefficients = new
        result = a.pair_add(result, [[a.add(*(a.shift_time(a.scale(p, c), t)
                                             for t, c in enumerate(coefficients)))
                                      for p in vector] for vector in sample])
    return result


def verify(subdivisions, path_order=0):
    checks = cross_checks()
    install()
    first, candidate = json.loads(FIRST.read_text()), json.loads(CANDIDATE.read_text())
    assert candidate['first_candidate_sha256'] == hashlib.sha256(FIRST.read_bytes()).hexdigest()
    base = first['candidates'][candidate['first_candidate_index']]
    times = list(map(F, base['times']))
    if len(times) < 2 or times[0] != 0 or any(t <= s for s, t in zip(times, times[1:])):
        raise ValueError('Invalid time grid')
    if any(len(base[key]) != len(times) for key in ['base_nodes', 'correction_nodes']):
        raise ValueError('Invalid first reconstruction length')
    if len(base['correction_slopes']) != len(times)-1:
        raise ValueError('Invalid first slope length')
    nodes = [a.read_node(x) for x in candidate['nodes']]
    spectral = 'segment_samples' in candidate
    if spectral:
        locations = list(map(F, candidate['interpolation_nodes']))
        if len(locations) < 2 or locations[0] != 0 or locations[-1] != 1 or any(t <= s for s, t in zip(locations, locations[1:])):
            raise ValueError('Invalid interpolation nodes')
        samples = [[a.read_node(x) for x in group] for group in candidate['segment_samples']]
        if len(samples) != len(times)-1 or any(len(p) != len(locations) for p in samples):
            raise ValueError('Invalid interpolation sample lengths')
        slopes = []
        extra_nodes = [x for group in samples for x in group]
    else:
        slopes = [[a.read_node(x) for x in pair] for pair in candidate['slopes']]
        if len(slopes) != len(times)-1 or any(len(p) != 2 for p in slopes):
            raise ValueError('Invalid second slope lengths')
        extra_nodes = [x for pair in slopes for x in pair]
    if len(nodes) != len(times):
        raise ValueError('Invalid second reconstruction lengths')
    for node in nodes+extra_nodes:
        validate_support(node, candidate['cutoff'])
    zero = [[{} for _ in range(3)] for _ in range(2)]
    if nodes[0] != zero:
        raise ValueError('Second correction must start at zero')
    start = time.perf_counter()
    m = r1 = s_low = s_high = wnorm = dnorm = knorm = F(0)
    segments = []
    for index in range(len(times)-1):
        u, psi, duration = reconstruct_first(base, index)
        if index == 0 and a.at_time(u, F(0)) != a.read_node(first['initial']):
            raise ValueError('First corrected trajectory has wrong initial data')
        w = (interpolate(samples[index], locations) if spectral else
             a.hermite(nodes[index], nodes[index+1], *slopes[index], duration))
        wt = [[a.dt(p, duration) for p in vec] for vec in w]
        assert a.at_time(w, F(0)) == nodes[index]
        assert a.at_time(w, F(1)) == nodes[index+1]
        if spectral:
            for theta, sample in zip(locations, samples[index]):
                assert a.at_time(w, theta) == sample
        else:
            assert a.at_time(wt, F(0)) == slopes[index][0]
            assert a.at_time(wt, F(1)) == slopes[index][1]
        if index:
            assert a.at_time(u, F(0)) == previous_u
            assert a.at_time([psi], F(0)) == previous_psi
        previous_u = a.at_time(u, F(1))
        previous_psi = a.at_time([psi], F(1))
        curvature, gradient = a.geometry(u)
        ut = [[a.dt(p, duration) for p in vec] for vec in u]
        residual = a.pair_add(ut, a.pair_scale(gradient, -1),
                              a.pair_scale([a.covariant(u, psi, i) for i in range(2)], -1))
        linear_residual = a.pair_add(wt, a.pair_scale(a.linear(u, w, curvature), -1),
                                     [a.bracket(psi, vec) for vec in w], residual)
        dw = [[a.covariant(u, w[j], k) for j in range(2)] for k in range(2)]
        ml, rl = a.vbound(curvature), a.pair_bound(residual)
        sl = a.pair_bound(linear_residual, lambda x, y: max(abs(x), abs(y)) <= candidate['cutoff'])
        sh = a.pair_bound(linear_residual, lambda x, y: max(abs(x), abs(y)) > candidate['cutoff'])
        wl = a.pair_bound(w)
        dl = sum(a.vbound(dw[k][j]) for k in range(2) for j in range(2))
        kl = a.vbound(a.vadd(dw[0][1], a.vscale(dw[1][0], -1)))
        m, r1 = max(m, ml), max(r1, rl)
        s_low, s_high = max(s_low, sl), max(s_high, sh)
        wnorm, dnorm, knorm = max(wnorm, wl), max(dnorm, dl), max(knorm, kl)
        segments.append({key: str(value) for key, value in
                         [('M', ml), ('R1', rl), ('S_retained', sl), ('S_omitted', sh),
                          ('W', wl), ('D', dl), ('K', kl)]})
        print('Second exact:', index+1, '/', len(times)-1,
              'R1=', float(rl), 'S2=', float(sl+sh), flush=True)
    s = s_low+s_high
    r2 = s+6*wnorm*dnorm+4*wnorm**3
    m2 = m+knorm+wnorm**2
    certificates = []
    for name, connection, curvature_bound, residual_bound in [
        ('first_correction_exact_residual', previous_u, m, r1),
        ('second_correction', a.pair_add(previous_u, nodes[-1]), m2, r2)]:
        radius = a.choose_radius(F(0), times[-1], curvature_bound, residual_bound)
        slack = a.tube_slack(F(0), times[-1], curvature_bound, residual_bound, radius)
        assert slack > 0
        if path_order:
            from yang_mills_taylor_transport import loop_enclosure
            loop = loop_enclosure(connection, subdivisions, path_order)
            lo, hi, _, _ = a.refine(*loop['trace'], 4*radius)
            reference = loop['trace']
        else:
            loop = a.loop_enclosure(connection, subdivisions)
            lo, hi, _, _ = a.refine(*loop['midpoint'], loop['operator_path_error']+4*radius)
            reference = loop['midpoint']
        certificates.append({'name': name, 'M': a.bound_record(curvature_bound),
                             'R': a.bound_record(residual_bound), 'rho': a.bound_record(radius),
                             'strict_tube_slack': a.bound_record(slack),
                             'continuum_interval': interval_record(lo, hi),
                             'transport_reference_interval': interval_record(*reference),
                             'path_operator_error': a.bound_record(loop['operator_path_error']),
                             'path_trace_error': a.bound_record(loop['trace_path_error'])})
        print(name, certificates[-1]['continuum_interval']['decimal_outward'], flush=True)
    output = {'status': 'PASS', 'candidate_sha256': hashlib.sha256(CANDIDATE.read_bytes()).hexdigest(),
              'first_candidate_sha256': candidate['first_candidate_sha256'],
              'integer_convolution_cross_checks': checks, 'time_segments': len(times)-1,
              'cutoff': candidate['cutoff'], 'path_subdivisions_per_side': subdivisions,
              'path_Taylor_order': path_order, 'correction_degree': len(locations)-1 if spectral else 3,
              'S2': a.bound_record(s), 'S2_retained': a.bound_record(s_low),
              'S2_omitted': a.bound_record(s_high), 'W_all_time': a.bound_record(wnorm),
              'D_U_w_all_time': a.bound_record(dnorm), 'covariant_curl_w': a.bound_record(knorm),
              'nonlinear_remainder': a.bound_record(6*wnorm*dnorm+4*wnorm**3),
              'certificates': certificates, 'segments': segments,
              'verification_seconds_diagnostic': time.perf_counter()-start}
    AUDIT.write_text(json.dumps(output, indent=2)+'\n')


def main():
    global CANDIDATE, AUDIT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['generate', 'verify'])
    parser.add_argument('--path-subdivisions', type=int, default=256)
    parser.add_argument('--path-order', type=int, default=0)
    parser.add_argument('--candidate', type=Path, default=CANDIDATE)
    parser.add_argument('--output', type=Path, default=AUDIT)
    args = parser.parse_args()
    CANDIDATE, AUDIT = args.candidate, args.output
    if args.mode == 'generate':
        generate()
    else:
        verify(args.path_subdivisions, args.path_order)


if __name__ == '__main__':
    main()
