#!/usr/bin/env python3
"""Exact finite diagnostics for the local conditional-null argument.

The Q8 model retains the original six-staple action for three collinear
free links. Its channel and reflection coupling are deliberately finite
algebra models, NOT the accepted minimizing-branch RG algorithm or the
full Wilson torus. The actual-law theorem is analytical in the note.
All probability, nullity, dimension and Hessian checks use exact rationals.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
GROUP = tuple(tuple(sign if i == axis else 0 for i in range(4))
              for axis in range(4) for sign in (1, -1))
STATES = tuple(product(GROUP, repeat=3))


def multiply(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v-x*p-y*q-z*r, w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p, w*r+x*q-y*p+z*v)


def inverse(a):
    return (a[0], -a[1], -a[2], -a[3])


def mean(weights, values):
    return sum((p*x for p, x in zip(weights, values)), F(0))


def conditional_case(activity):
    # Original conditional action: 6 sum_i (1-z Re U_i).
    # activity=exp(6 beta), so all normalized weights are rational.
    mixture = (F(2, 5), F(3, 5))
    euclidean = F(0)
    physical_f = F(0)
    physical_squared_r = F(0)
    replicated_f = F(0)
    replicated_sharp = F(0)
    root_r = F(0)
    channel_normalizer = sum((F(2)**v[0] for v in GROUP), F(0))
    predicted = [multiply(multiply(u[0], u[1]), u[2]) for u in STATES]
    all_residuals = []
    for z, outside_weight in zip((1, -1), mixture):
        weights = [F(activity)**(z*sum(u[i][0] for i in range(3))) for u in STATES]
        total = sum(weights)
        probability = [p/total for p in weights]
        f = [F(z)*(u[0][0]+F(1, 3)*u[1][0]) for u in STATES]
        branch = [z*sum(u[i][0] for i in range(3)) >= 1 for u in STATES]
        mass, moment = {}, {}
        for p, x, q, h in zip(probability, f, predicted, branch):
            key = (q, h)
            mass[key] = mass.get(key, F(0))+p
            moment[key] = moment.get(key, F(0))+p*x
        regression = [moment[q, h]/mass[q, h] for q, h in zip(predicted, branch)]
        r = [x-u if h else F(0) for x, u, h in zip(f, regression, branch)]
        sharp = [x-y for x, y in zip(f, r)]
        assert mean(probability, r) == 0
        for key in mass:
            assert sum((p*y for p, y, q, h in zip(probability, r, predicted, branch)
                        if (q, h) == key), F(0)) == 0

        # On the branch the channel uses Q alone. Away from the branch
        # it can inspect another fine coordinate; r is then exactly zero.
        kernel = []
        for u, q, h in zip(STATES, predicted, branch):
            target = q if h else inverse(u[2])
            row = [F(2)**multiply(v, inverse(target))[0]/channel_normalizer for v in GROUP]
            assert sum(row) == 1
            kernel.append(row)
        for column in range(len(GROUP)):
            coarse_mass = sum((p*row[column] for p, row in zip(probability, kernel)), F(0))
            numerator_r = sum((p*y*row[column] for p, y, row in zip(probability, r, kernel)), F(0))
            numerator_f = sum((p*x*row[column] for p, x, row in zip(probability, f, kernel)), F(0))
            numerator_sharp = sum((p*x*row[column] for p, x, row in zip(probability, sharp, kernel)), F(0))
            assert coarse_mass > 0 and numerator_r == 0
            assert numerator_f/coarse_mass == numerator_sharp/coarse_mass

        var = mean(probability, [x*x for x in r])
        conditional_variance = mean(probability, [(x-u)**2 if h else F(0)
                                                  for x, u, h in zip(f, regression, branch)])
        assert var == conditional_variance and var > 0
        mf, ms, mr = (mean(probability, values) for values in (f, sharp, r))
        assert mf == ms and mr == 0
        # Two conditionally independent reflected halves give the exact
        # positive Gram sum_z rho_z conj(E_z f) E_z g. Four replicas give
        # sum_z rho_z (E_z f)^4. These are explicit finite model couplings.
        euclidean += outside_weight*var
        physical_f += outside_weight*mf**2
        physical_squared_r += outside_weight*var**2
        replicated_f += outside_weight*mf**4
        replicated_sharp += outside_weight*ms**4
        root_r += outside_weight*mr**4
        all_residuals.append(r)
    assert euclidean > 0 and physical_f > 0
    assert replicated_f == replicated_sharp and root_r == 0
    assert physical_squared_r > 0  # Multiplying a null innovation need not preserve nullity.
    return dict(kind='exact_Q8_conditional_null_and_representative_algebra',
                exp_6beta=activity, configurations_per_exterior=len(STATES),
                original_six_staple_conditional_action_retained=True,
                channel_is_accepted_RG=False, reflection_coupling_is_full_Wilson=False,
                all_rational_equalities_exact=True,
                Euclidean_residual_norm_squared=str(euclidean),
                OS_residual_norm_squared='0', source_OS_norm_squared=str(physical_f),
                replicated_source_moment=str(replicated_f),
                squared_residual_OS_norm_squared=str(physical_squared_r))


def frame_hessian_case(points):
    # Derive the one-color Hessian directly from every ordered pair
    # in the actual flat frame cost, with the center fixed at zero.
    incidence = []
    for x in range(points):
        for y in range(points):
            row = [0]*(points-1)
            if x: row[x-1] += 1
            if y: row[y-1] -= 1
            incidence.append(row)
    d = sp.Matrix(incidence)
    h = d.T*d/points**2
    asserted = 2*sp.eye(points-1)/points-2*sp.ones(points-1)/points**2
    assert h == asserted
    ones = sp.ones(points-1, 1)
    floor = sp.Rational(2, points**2)
    assert h*ones == floor*ones
    # Subtract half the claimed positive minimum, then exact LDL.
    l, diagonal = (h-floor*sp.eye(points-1)/2).LDLdecomposition(hermitian=False)
    assert all(pivot > 0 for pivot in diagonal.diagonal())
    assert l*diagonal*l.T == h-floor*sp.eye(points-1)/2
    assert h-floor*sp.eye(points-1) == 2*((points-1)*sp.eye(points-1)-sp.ones(points-1))/points**2
    return dict(kind='exact_original_flat_frame_hessian', patch_points=points,
                ordered_pairs=points**2, smallest_eigenvalue=str(floor),
                positive_shift_LDL_pivots=[str(x) for x in diagonal.diagonal()])


def dimension_case(j, blocking):
    q = j+4
    side = 20*q*blocking
    vertices = side**4
    edges = 4*(side-1)*side**3
    invariant_dimensions = 3*edges-3*vertices
    output_edges_bound = 4*(22*q+3)**4
    output_dimensions_bound = 3*output_edges_bound
    assert q >= 8 and blocking >= 3
    assert invariant_dimensions >= 8*side**4
    assert 22*q+3 <= 23*q
    assert invariant_dimensions > output_dimensions_bound
    return dict(kind='exact_conservative_invariant_dimension_surplus', J=j,
                L=blocking, fine_cube_side=side, internal_edges=edges,
                invariant_dimensions_lower=invariant_dimensions,
                output_dimensions_upper=output_dimensions_bound,
                dimension_surplus=invariant_dimensions-output_dimensions_bound,
                rank_or_coarea_theorem_numerically_simulated=False)


def main():
    rows = [conditional_case(a) for a in (2, 3, 5, 7)]
    rows += [frame_hessian_case(m) for m in (3, 7, 10)]
    rows += [dimension_case(j, l) for j, l in ((4, 3), (5, 5), (8, 7), (12, 9))]
    result = dict(status='PASS', high_level_cases=len(rows), cases=rows,
                  all_algebra_and_counts_exact=True, accepted_RG_simulated=False,
                  continuum_mass_gap_proved=False)
    path = ROOT/'tmp/ym-rg-invisible-null-directions-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(rows), diagnostic=str(path))))


if __name__ == '__main__':
    main()
