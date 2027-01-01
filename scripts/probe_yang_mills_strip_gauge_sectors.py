#!/usr/bin/env python3
"""Check local trace-sector repair and exact failure of its stronger closure.

These are conditional and pushforward calculations, not a physical mass-gap
test. The all-parameter arguments are in StripGaugeSectors.txt.
"""
import collections
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
import sympy as sp

from probe_yang_mills_diamond_resummation import log_z, haar_rule
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_strip_response import radial
from probe_yang_mills_two_colour_loops import bond_jets


def symbolic_checks():
    x, n = sp.symbols('x n', real=True)
    phi = sp.Function('phi')(x)
    h = sp.exp(-2*phi/(n+2))
    s = 1-x*x
    result = (-s*sp.diff(h, x, 2)+((n+2)*x-s*sp.diff(phi, x))*sp.diff(h, x)
              +(n+2*x*sp.diff(phi, x)-s*sp.diff(phi, x, 2))*h)/h
    expected = n-n*s*sp.diff(phi, x, 2)/(n+2)+2*n*s*sp.diff(phi, x)**2/(n+2)**2
    assert sp.simplify(result-expected) == 0
    a, b = sp.symbols('a b', real=True)
    gram = sp.Matrix([[1, a, b], [a, 1, x], [b, x, 1]])
    assert sp.expand(gram.det()-(1+2*a*b*x-a*a-b*b-x*x)) == 0
    assert sp.factor(a*a+(1-a)**2/3-sp.Rational(1, 4)) == (4*a-1)**2/12
    quotient = (1-a*a-(1-a)**2/3)/(a*a+(1-a)**2/3)
    assert sp.simplify(quotient.subs(a, 0)) == 2
    base = sp.eye(4)
    plus = base.col_join(sp.Matrix([[1, 0, 0, 0]]))
    minus = base.col_join(sp.Matrix([[-1, 0, 0, 0]]))
    gp, gm = plus*plus.T, minus*minus.T
    assert gp.rank() == gm.rank() == 4
    assert (gp+gm)/2 == sp.eye(5)
    assert ((gp+gm)/2).rank() == 5
    return dict(Jacobi_positive_comparison_verified=True,
                Gram_support_determinant=str(gram.det()),
                strict_second_moment_excess='(4a-1)^2/12',
                equatorial_limit_test_quotient=2,
                actual_pairwise_trace_support_not_convex=True,
                endpoint_Gram_ranks=[4, 4], impossible_midpoint_Gram_rank=5)


def b_derivative_ratio(k):
    """(m'-m/k)/k^2, including its analytic limit at zero."""
    k = np.asarray(k, dtype=float)
    b, prime = radial(k)
    safe = np.where(k < .005, 1., k*k)
    return np.where(k < .005, -1/48+k*k/384, (prime-b)/safe)


def profile(beta, x, kind):
    x = np.asarray(x, dtype=float)
    if kind == 'balanced':
        k = beta*np.sqrt(2-2*x)
        b, _ = radial(k)
        return (5*beta*x+log_z(k),
                5*beta-beta*beta*b,
                beta**4*b_derivative_ratio(k))
    if kind == 'paired':
        kp = beta*np.sqrt(2+2*x)
        km = beta*np.sqrt(2-2*x)
        bp, _ = radial(kp); bm, _ = radial(km)
        return (2*(log_z(kp)+log_z(km)),
                2*beta*beta*(bp-bm),
                2*beta**4*(b_derivative_ratio(kp)+b_derivative_ratio(km)))
    if kind == 'quadratic':
        return (3*x-beta*x*x, 3-2*beta*x, np.full_like(x, -2*beta))
    raise ValueError(kind)


def comparison_checks():
    rows = []
    for n in [2, 3]:
        nodes, weights = haar_rule(512) if n == 3 else leggauss(512)
        s = 1-nodes*nodes
        for kind in ['balanced', 'paired', 'quadratic']:
            for beta in [0., .32, 1., 4., 16., 64.]:
                phi, first, second = profile(beta, nodes, kind)
                assert np.max(second) <= 2e-12
                probability = weights*np.exp(phi-np.max(phi))
                probability /= math.fsum(probability)
                u = 1+.3*nodes-.2*nodes**2+.1*nodes**3
                du = .3-.4*nodes+.3*nodes**2
                potential = n+2*nodes*first-s*second
                left = math.fsum(probability*(s*s*du*du+potential*s*u*u))
                comparison = n-n*s*second/(n+2)+2*n*s*first*first/(n+2)**2
                right = math.fsum(probability*(s*s*(du+2*first*u/(n+2))**2
                                                +comparison*s*u*u))
                error = abs(left-right)
                assert error < 3e-9*max(1., abs(left), abs(right))
                assert np.min(comparison) >= n-2e-12
                rows.append(dict(n=n, profile=kind, beta=beta,
                                 minimum_comparison=float(np.min(comparison)),
                                 ground_state_identity_error=error))
    return rows


def polynomial_rayleigh_checks():
    nodes, weights = haar_rule(512)
    s = 1-nodes*nodes
    rows = []
    for kind in ['balanced', 'paired']:
        for beta in [0., .32, 1., 4., 16.]:
            logarithm = profile(beta, nodes, kind)[0]
            probability = weights*np.exp(logarithm-max(logarithm))
            probability /= math.fsum(probability)
            mean = math.fsum(probability*nodes)
            scale = math.sqrt(math.fsum(probability*(nodes-mean)**2))
            coordinate = (nodes-mean)/scale
            # Centering/scaling changes the basis, not its degree-six span.
            values = np.array([coordinate**j for j in range(1, 7)]).T
            derivatives = np.array([j*coordinate**(j-1)/scale for j in range(1, 7)]).T
            centered = values-probability@values
            mass = centered.T@(probability[:, None]*centered)
            energy = derivatives.T@((probability*s)[:, None]*derivatives)
            eigenvalues = eigh(energy, mass, eigvals_only=True)
            assert eigenvalues[0] >= 3-3e-7
            rows.append(dict(profile=kind, beta=beta,
                             degree_six_radial_Ritz_upper=float(eigenvalues[0]),
                             analytical_radial_lower=3,
                             finite_Ritz_values_are_upper_bounds=True))
    return rows


def convolution_density(beta, x, order=128):
    """Independent continuous scalar/orientation quadrature of f*f."""
    a, wa = haar_rule(order)
    t, wt = leggauss(96)
    wt /= 2
    la = profile(beta, a, 'paired')[0]
    shift = float(profile(beta, np.array([0.]), 'paired')[0][0])
    normalizer = math.fsum(wa*np.exp(la-shift))
    tilted = wa*np.exp(la-shift)/normalizer
    outputs = []
    for x_batch in np.array_split(np.asarray(x), max(1, math.ceil(len(x)/8))):
        b = (x_batch[:, None, None]*a[None, :, None]
             +np.sqrt(1-x_batch*x_batch)[:, None, None]
             *np.sqrt(1-a*a)[None, :, None]*t[None, None, :])
        f_b = np.exp(profile(beta, b, 'paired')[0]-shift)/normalizer
        outputs.extend(np.einsum('xat,a,t->x', f_b, tilted, wt).tolist())
    return np.array(outputs)


def convolution_checks():
    nodes, weights = haar_rule(128)
    grid = np.linspace(-.97, .97, 81)
    rows = []
    for beta in [.5, 1., 4., 16.]:
        logf = profile(beta, nodes, 'paired')[0]
        probability = weights*np.exp(logf-max(logf)); probability /= math.fsum(probability)
        a = math.fsum(probability*nodes*nodes)
        assert 0 < a < .25
        exact_second = a*a+(1-a)**2/3
        assert exact_second > .25
        values = convolution_density(beta, np.concatenate((nodes, grid)))
        density, grid_density = values[:len(nodes)], values[len(nodes):]
        norm = math.fsum(weights*density)
        second = math.fsum(weights*density*nodes*nodes)
        assert abs(norm-1) < 2e-10
        assert abs(second-exact_second) < 2e-10
        log_haar_density = np.log(grid_density)
        log_trace_density = log_haar_density+.5*np.log(1-grid*grid)
        haar_second_difference = np.diff(log_haar_density, n=2)
        trace_second_difference = np.diff(log_trace_density, n=2)
        assert np.max(haar_second_difference) > 0
        assert np.max(trace_second_difference) <= 3e-11
        quotient = (1-exact_second)/exact_second
        assert 2 < quotient < 3
        rows.append(dict(beta=beta, single_link_trace_second_moment=a,
                         product_trace_second_moment=exact_second,
                         product_moment_quadrature_error=abs(second-exact_second),
                         convolution_normalization_error=abs(norm-1),
                         maximum_Haar_log_density_second_difference=float(max(haar_second_difference)),
                         maximum_trace_log_density_second_difference=float(max(trace_second_difference)),
                         holonomy_metric_radial_Rayleigh=quotient,
                         original_two_link_metric_Rayleigh=2*quotient,
                         analytical_holonomy_gap_lower=2))
    return rows


def actual_two_strip_checks():
    sides = (4, 12, 4, 4)
    _, edges, faces, colors = lattice(sides)
    inverse = {e:key for key, e in edges.items()}
    strips = []
    for y in [1, 7]:
        backbone = [edges[(i, y, 0, 0), 0] for i in range(4)]
        middle = []
        for i in range(4):
            nu = 3 if i % 2 == 0 else 2
            base = [(i+1) % 4, y, 0, 0]
            positive = edges[tuple(base), nu]
            base[nu] = 3
            middle.append((positive, edges[tuple(base), nu]))
        strip = set(backbone) | {e for pair in middle for e in pair}
        active = [p for p, face in enumerate(faces) if any(int(e) in strip for e in face)]
        assert len(active) == 56
        strips.append(dict(backbone=backbone, middle=middle, strip=strip, active=active))
    assert not strips[0]['strip'] & strips[1]['strip']
    assert not set(strips[0]['active']) & set(strips[1]['active'])
    field = np.zeros((len(edges), 4)); field[:, 0] = 1
    owners = {}
    for data in strips:
        boundary = collections.defaultdict(list)
        for p in data['active']:
            pair = [int(e) for e in faces[p] if colors[e] < 2]
            inside = [e for e in pair if e in data['strip']]
            if len(inside) == 1:
                outside = next(e for e in pair if e not in data['strip'])
                assert outside not in owners
                owners[outside] = inside[0]
                boundary[inside[0]].append(outside)
        for neighbors in boundary.values():
            neighbors = sorted(neighbors)
            assert len(neighbors) in [2, 4]
            for e in neighbors[len(neighbors)//2:]:
                field[e, 0] = -1
        field[data['backbone'][3], 0] = -1
    assert len(owners) == 80
    rng = np.random.default_rng(20261115341)
    trials = []
    for data in strips:
        matrices = bond_jets(field, np.zeros((len(edges), 3)), faces[data['active']], colors)[0]
        fields = {e:np.zeros(4) for e in data['strip']}
        selected = {}
        for matrix, p in zip(matrices, data['active']):
            a = next(int(e) for e in faces[p] if colors[e] == 0)
            b = next(int(e) for e in faces[p] if colors[e] == 1)
            if a in data['strip'] and b in data['strip']:
                selected[a, b] = matrix
            elif a in data['strip']:
                fields[a] += matrix@field[b]
            else:
                fields[b] += matrix.T@field[a]
        assert all(np.array_equal(value, np.zeros(4)) for value in fields.values())
        for beta in [.32, 1., 4., 16.]:
            def integrated_middle_log(q):
                backbones = {e:field[e] for e in data['backbone']}
                backbones[data['backbone'][0]] = q
                values = []
                for pair in data['middle']:
                    for k in pair:
                        w = sum((matrix@backbones[j] for (kk, j), matrix in selected.items()
                                 if kk == k), np.zeros(4))
                        values.append(float(log_z(np.array(beta*np.linalg.norm(w)))))
                return math.fsum(values)
            reference = integrated_middle_log(np.array([1., 0., 0., 0.]))
            for _ in range(3):
                q = qexp(rng.normal(size=3))
                actual = integrated_middle_log(q)-reference
                expected = float(profile(beta, np.array([q[0]]), 'paired')[0][0]
                                 -profile(beta, np.array([1.]), 'paired')[0][0])
                error = abs(actual-expected)
                assert error < 2e-11
                trials.append(error)
    # This is an actual closed rectangle, with two unpinned horizontal links.
    loop = [(edges[(0, 1, 0, 0), 0], 1)]
    loop += [(edges[(1, y, 0, 0), 1], 1) for y in range(1, 7)]
    loop += [(edges[(0, 7, 0, 0), 0], -1)]
    loop += [(edges[(0, y, 0, 0), 1], -1) for y in range(6, 0, -1)]
    variable = {strips[0]['backbone'][0], strips[1]['backbone'][0]}
    assert {e for e, _ in loop} & set.union(*(d['strip'] for d in strips)) == variable
    central_sign = math.prod(int(field[e, 0]) for e, _ in loop if e not in variable)
    loop_errors = []
    for _ in range(12):
        u, v = qexp(rng.normal(size=(2, 3)))
        changed = field.copy()
        changed[strips[0]['backbone'][0]] = u
        changed[strips[1]['backbone'][0]] = v
        holonomy = np.array([1., 0., 0., 0.])
        for e, orientation in loop:
            holonomy = qmul(holonomy, changed[e] if orientation == 1 else qinv(changed[e]))
        expected = central_sign*qmul(u, qinv(v))
        error = float(np.max(abs(holonomy-expected)))
        assert error < 2e-14
        loop_errors.append(error)
    return dict(sides=sides, actual_strips=2, touched_faces=112,
                distinct_boundary_conditional_links=len(owners),
                all_boundary_fields_exactly_zero=True,
                disjoint_touched_faces_verified=True,
                actual_middle_integral_cases=len(trials),
                maximum_middle_integral_error=max(trials),
                Wilson_rectangle_length=len(loop), central_connector_sign=central_sign,
                maximum_Wilson_product_identity_error=max(loop_errors),
                conditional_factorization_is_exact=True)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_exterior_covariance_controlled=False,
                  repeated_convolution_closure_proved=False,
                  auxiliary_gap_window_extended=False,
                  symbolic=symbolic_checks(), comparisons=comparison_checks(),
                  radial_Ritz=polynomial_rayleigh_checks(),
                  convolutions=convolution_checks(),
                  actual_geometry=actual_two_strip_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-strip-gauge-sectors-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         positive_comparisons=len(result['comparisons']),
                         radial_Ritz_cases=len(result['radial_Ritz']),
                         convolution_cases=len(result['convolutions']),
                         actual_strips=result['actual_geometry']['actual_strips'],
                         balanced_radial_gap_lower=3,
                         single_convolution_gap_lower=2,
                         stronger_trace_concavity_closed=False,
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
