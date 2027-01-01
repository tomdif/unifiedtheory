#!/usr/bin/env python3
"""Check exact four-colour decimation and an auxiliary GI gap bound.

The analytical proof is in FourColourDecimationGap.txt. These checks
do not compute the physical Hamiltonian or a full Wilson spectrum.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive
import sympy as sp

from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_energy_generator import edge_word
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import inv, jet, mul


def lattice(sides):
    sites = list(itertools.product(*(range(n) for n in sides)))
    edges = {(x, mu):4*j+mu for j, x in enumerate(sites) for mu in range(4)}
    faces = []
    for x in sites:
        for mu, nu in itertools.combinations(range(4), 2):
            xm, xn = list(x), list(x)
            xm[mu] = (xm[mu]+1) % sides[mu]
            xn[nu] = (xn[nu]+1) % sides[nu]
            faces.append([edges[x, mu], edges[tuple(xm), nu], edges[tuple(xn), mu], edges[x, nu]])
    colors = np.zeros(len(edges), dtype=int)
    linear = [0, 2, 3, 1]
    for (x, mu), e in edges.items():
        parity = sum(x) % 2
        total = 0
        for nu in range(4):
            if x[nu] % 2:
                total ^= nu
        colors[e] = linear[mu] ^ (mu if parity else 0) ^ total
    return sites, edges, np.array(faces), colors


def layer_data(faces, colors, selected=0):
    integrated = colors == selected
    ids = np.flatnonzero(integrated)
    star_faces = []
    for e in ids:
        touching = np.flatnonzero(np.any(faces == e, axis=1))
        assert len(touching) == 6
        star_faces.append(touching)
    slots = np.argmax(integrated[faces], axis=1)
    assert np.all(np.sum(integrated[faces], axis=1) == 1)
    return integrated, ids, np.array(star_faces), slots


def colouring_checks():
    rows = []
    for sides in [(4, 4, 4, 4), (6, 6, 6, 6), (8, 8, 8, 8), (4, 6, 4, 8)]:
        sites, edges, faces, colors = lattice(sides)
        assert np.all(np.sort(colors[faces], axis=1) == np.arange(4))
        assert np.all(np.bincount(colors) == len(sites))
        for x in sites:
            assert len({colors[edges[x, mu]] for mu in range(4)}) == 4
            for mu in range(4):
                nxt = list(x)
                nxt[mu] = (nxt[mu]+1) % sides[mu]
                assert colors[edges[x, mu]] == colors[edges[tuple(nxt), mu]]
        integrated, ids, sf, _ = layer_data(faces, colors)
        occurrence = np.zeros(len(edges), dtype=int)
        neighbors = [set() for _ in edges]
        for e, touching in zip(ids, sf):
            paths = [set(map(int, faces[p]))-{int(e)} for p in touching]
            assert len(set.union(*paths)) == 18
            for path in paths:
                for f in path:
                    neighbors[f].add(int(e))
            for first, second in itertools.combinations(paths, 2):
                loop = first | second
                assert len(loop) == 6 and not any(integrated[e_] for e_ in loop)
                for f in loop:
                    occurrence[f] += 1
        assert np.all(occurrence[~integrated] == 30)
        assert np.all(occurrence[integrated] == 0)
        assert all(len(neighbors[e]) == 6 for e in np.flatnonzero(~integrated))
        # Both endpoint stars contain six retained links; the off-diagonal
        # sets in the Ward identity have five disjoint links each.
        incidence = {x:set() for x in sites}
        inverse = {e:(x, mu) for (x, mu), e in edges.items()}
        for (x, mu), e in edges.items():
            if integrated[e]:
                continue
            nxt = list(x)
            nxt[mu] = (nxt[mu]+1) % sides[mu]
            incidence[x].add(e)
            incidence[tuple(nxt)].add(e)
        assert all(len(value) == 6 for value in incidence.values())
        for e in np.flatnonzero(~integrated):
            x, mu = inverse[int(e)]
            nxt = list(x)
            nxt[mu] = (nxt[mu]+1) % sides[mu]
            first, second = incidence[x]-{e}, incidence[tuple(nxt)]-{e}
            assert len(first) == len(second) == 5 and not first & second
        rows.append(dict(sides=sides, links=len(edges), integrated_links=len(ids),
                         every_face_has_four_colors=True, retained_degree=6,
                         joined_loops_per_retained_link=30,
                         exterior_row_degree=6, interior_column_degree=18))
    return rows


def star_jets(field, tangent, faces, slots, star_faces):
    parts = [np.zeros((len(faces), 4)) for _ in range(3)]
    rows = np.arange(len(faces))
    for component in range(4):
        local = field[faces].copy()
        direction = tangent[faces].copy()
        local[rows, slots] = np.eye(4)[component]
        direction[rows, slots] = 0
        pieces = [jet(local[:, k], direction[:, k]) for k in range(4)]
        value = mul(mul(mul(pieces[0], pieces[1]), inv(pieces[2])), inv(pieces[3]))
        for order in range(3):
            parts[order][:, component] = value[order][:, 0]
    return [part[star_faces] for part in parts]


def radial(k):
    k = np.asarray(k)
    mean = np.empty_like(k)
    derivative = np.empty_like(k)
    b = np.empty_like(k)
    small = k < 1e-4
    t = k[small]
    b[small] = .25-t*t/96+t**4/1536
    mean[small] = t*b[small]
    derivative[small] = .25-t*t/32+5*t**4/1536
    t = k[~small]
    mean[~small] = ive(2, t)/ive(1, t)
    b[~small] = mean[~small]/t
    derivative[~small] = 1-3*b[~small]-mean[~small]**2
    return mean, derivative, b


def marginal_derivatives(parts, beta):
    w, wp, wpp = [part.sum(axis=1) for part in parts]
    norm = np.linalg.norm(w, axis=1)
    first = np.divide(np.sum(w*wp, axis=1), norm, out=np.zeros_like(norm), where=norm > 0)
    quadratic = np.sum(wp*wp+w*wpp, axis=1)
    mean, derivative, b = radial(beta*norm)
    hessian = beta*beta*(b*quadratic+(derivative-b)*first**2)
    assert np.all(b <= .25+2e-13) and np.all(derivative-b <= 2e-13)
    return float(np.sum(beta*mean*first)), float(np.sum(hessian)), quadratic, norm


def marginal_checks():
    rng = np.random.default_rng(20261115158)
    sites, edges, faces, colors = lattice((4,)*4)
    integrated, ids, star_faces, slots = layer_data(faces, colors)
    negative = np.ones(len(edges))
    zero = np.ones(len(edges))
    for (x, mu), e in edges.items():
        negative[e] = (-1)**sum(x[:mu])
        zero[e] = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
    rows = []
    for label, width in [('positive_flat', 0.), ('random', .7), ('zero_staples', 0.)]:
        field = qexp(width*rng.normal(size=(len(edges), 3)))
        if label == 'zero_staples':
            field *= zero[:, None]
        tangent = rng.normal(size=(len(edges), 3))
        tangent[integrated] = 0
        tangent /= np.linalg.norm(tangent)
        parts = star_jets(field, tangent, faces, slots, star_faces)
        # Independently sum the fifteen joined-loop Hessians.
        pair_sum = np.zeros(len(ids))
        for a, b_ in itertools.combinations(range(6), 2):
            second = np.sum(parts[2][:, a]*parts[0][:, b_]
                            +2*parts[1][:, a]*parts[1][:, b_]
                            +parts[0][:, a]*parts[2][:, b_], axis=1)
            support = np.concatenate([faces[star_faces[:, a]], faces[star_faces[:, b_]]], axis=1)
            # The integrated tangent is zero, so its two appearances add0.
            bound = 6*np.sum(tangent[support]**2, axis=(1, 2))
            assert np.max(second-bound) < 2e-12
            pair_sum += second
        for beta in [0., .2, 1., 8., 32.]:
            first, hessian, quadratic, norms = marginal_derivatives(parts, beta)
            assert np.max(abs(pair_sum-quadratic)) < 2e-12
            assert hessian <= 45*beta*beta+1e-10
            if label == 'positive_flat':
                assert hessian <= 1e-12
            if label == 'zero_staples':
                assert np.max(norms) == 0
                independent = beta*beta*np.sum(parts[1].sum(axis=1)**2)/4
                assert abs(hessian-independent) < 2e-12
            # Differentiate the exact first derivative on a product geodesic.
            step = 2e-5
            plus = qmul(qexp(step*tangent), field)
            minus = qmul(qexp(-step*tangent), field)
            fp = marginal_derivatives(star_jets(plus, tangent, faces, slots, star_faces), beta)[0]
            fm = marginal_derivatives(star_jets(minus, tangent, faces, slots, star_faces), beta)[0]
            finite = (fp-fm)/(2*step)
            error = abs(finite-hessian)/(1+abs(hessian))
            assert error < 2e-7
            # The all-negative center flip becomes an exact symmetry after
            # this integration; no unintegrated plaquette term remains.
            flipped = star_jets(field*negative[:, None], tangent, faces, slots, star_faces)
            flipped_data = marginal_derivatives(flipped, beta)
            assert abs(flipped_data[1]-hessian) < 2e-10
            assert np.max(abs(flipped_data[3]-norms)) < 2e-13
            rows.append(dict(background=label, beta=beta, exact_marginal_Hessian=hessian,
                             uniform_upper=45*beta*beta, derivative_relative_error=error,
                             minimum_staple=float(norms.min()),
                             center_flip_Hessian_error=abs(flipped_data[1]-hessian)))
    return rows


def loop_jet(points, signs, tangent):
    value = (np.array([1., 0, 0, 0]), np.zeros(4), np.zeros(4))
    for q, sign, a in zip(points, signs, tangent):
        piece = jet(q, a)
        value = mul(value, piece if sign == 1 else inv(piece))
    return [float(item[0]) for item in value]


def ward_checks():
    rng = np.random.default_rng(20261115159)
    sides = (4,)*4
    sites, edges, faces, colors = lattice(sides)
    integrated, ids, star_faces, _ = layer_data(faces, colors)
    inverse = {e:(x, mu) for (x, mu), e in edges.items()}
    rows = []
    for trial in range(3):
        e = int(ids[trial])
        p, q = star_faces[trial][:2]
        first = edge_word(faces[p], e, 1)
        second = edge_word(faces[q], e, -1)
        word = first[1:]+second[:-1]
        loop_ids = [int(i) for i, _ in word]
        signs = [sign for _, sign in word]
        assert len(set(loop_ids)) == 6 and not any(integrated[loop_ids])
        points = qexp(.8*rng.normal(size=(6, 3)))
        basis = np.eye(18).reshape(18, 6, 3)
        gradient = np.zeros(18)
        hessian = np.zeros((18, 18))
        for i in range(18):
            value = loop_jet(points, signs, basis[i])
            gradient[i], hessian[i, i] = value[1], value[2]
        for i, j in itertools.combinations(range(18), 2):
            second_ = loop_jet(points, signs, basis[i]+basis[j])[2]
            hessian[i, j] = hessian[j, i] = (second_-hessian[i, i]-hessian[j, j])/2
        gauge = {x:rng.normal(size=3) for x in sites}
        d, target = [], []
        for i, edge in enumerate(loop_ids):
            x, mu = inverse[edge]
            y = list(x)
            y[mu] = (y[mu]+1) % sides[mu]
            transported = adjoint(points[i])@gauge[tuple(y)]
            d.append(gauge[x]-transported)
            target.append(np.cross(gauge[x]+transported, gradient[3*i:3*i+3]))
        error = float(np.max(abs(hessian@np.array(d).ravel()-np.array(target).ravel())))
        assert error < 5e-13
        mixed = sum(np.sum(hessian[3*i:3*i+3, 3*j:3*j+3]**2)
                    for i in range(6) for j in range(6) if i != j)
        norm = float(gradient@gradient)
        assert mixed >= .8*norm-2e-12
        rows.append(dict(trial=trial, Ward_identity_error=error, gradient_squared=norm,
                         mixed_Hessian_squared=float(mixed), required_Ward_floor=.8*norm))
    return rows


def gap_constants():
    beta, kappa = sp.symbols('beta kappa', positive=True)
    matrix = sp.Matrix([[sp.Rational(1, 3)+9*beta**2/kappa, 3*beta/kappa],
                        [3*beta/kappa, 1/kappa]])
    assert sp.simplify(matrix.det()-1/(3*kappa)) == 0
    inverse = sp.simplify(matrix.inv())
    assert sp.simplify(sp.trace(inverse)-(3+kappa+27*beta**2)) == 0
    assert sp.simplify(inverse.det()-3*kappa) == 0
    assert sp.Rational(6*30, 4) == 45
    assert sp.Rational(8, 10) == sp.Rational(4, 5)
    assert sp.Rational(6*18, 12) == 9
    threshold = math.sqrt(14)/15
    rows = []
    rng = np.random.default_rng(20261115160)
    allocations = np.vstack([rng.dirichlet(np.ones(4), size=100),
                             np.ones((1, 4))/4, np.eye(4)])
    crosses = np.sqrt(allocations*(1-allocations)).sum(axis=1)
    assert max(crosses) <= math.sqrt(3)+2e-15
    for b in [0., .1, .2, .21, .23, .24, .249, threshold-1e-7]:
        k = 2.8-45*b*b
        t = 3+k+27*b*b
        lower = 6*k/(t+math.sqrt(t*t-12*k))
        m = np.array([[1/3+9*b*b/k, 3*b/k], [3*b/k, 1/k]])
        numerical = 1/np.linalg.eigvalsh(m).max()
        assert k > 0 and lower > 0
        assert abs(lower-numerical) < 1e-12
        averaged = 12*k/(k+9*(1+math.sqrt(3)*b)**2)
        vector = np.array([.5, math.sqrt(3)/2])
        assert abs(averaged-1/(vector@m@vector)) < 2e-12
        assert averaged >= lower-2e-12
        costs = 1/12+(3+9*b*b+6*b*crosses)/(4*k)
        assert max(costs) <= 1/averaged*(1+2e-14)
        rows.append(dict(beta=b, marginal_GI_gap_lower=k,
                         full_GI_auxiliary_gap_lower=averaged,
                         one_class_gap_lower=lower, eigenvalue_matrix_check=numerical,
                         actual_Wilson_spectrum_computed=False))
    assert threshold > .2494 and threshold > .209143657
    return dict(positive_beta_threshold=threshold, threshold_exact='sqrt(14)/15',
                marginal_Hessian_upper='45 beta^2', marginal_Ward_floor='4/5',
                derivative_response_squared_constant='9 beta^2',
                averaged_gap_formula='12 kappa/[kappa+9(1+sqrt(3)beta)^2]',
                four_partition_energy_allocations=len(allocations), samples=rows)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  auxiliary_GI_gap_window_extended=True,
                  uniform_gap_at_arbitrary_beta_proved=False,
                  colouring=colouring_checks(), marginal=marginal_checks(),
                  Ward=ward_checks(), constants=gap_constants())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-four-colour-gap-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          colouring_cases=len(result['colouring']),
                          marginal_jet_cases=len(result['marginal']),
                          maximum_marginal_derivative_error=max(r['derivative_relative_error'] for r in result['marginal']),
                          maximum_Ward_error=max(r['Ward_identity_error'] for r in result['Ward']),
                          beta_threshold=result['constants']['positive_beta_threshold'],
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
