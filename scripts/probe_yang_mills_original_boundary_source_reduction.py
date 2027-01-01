#!/usr/bin/env python3
"""Exact geometry and conditional-algebra tests for boundary source reduction.

All geometry uses original four-letter plaquettes. Finite sign/Q8 sums
retain specified original conditional Wilson words but replace Haar by
a finite group grid. The two-half reflection coupling and exterior law
in the word tests are explicit probability models, not the full torus.
Actual-law and continuum-core conclusions are analytical in the note.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
ZERO = (0, 0, 0, 0)
Q8 = tuple(tuple(sign if i == axis else 0 for i in range(4))
           for axis in range(4) for sign in (1, -1))


def shift(x, axis, amount=1):
    return tuple(v+amount*(j == axis) for j, v in enumerate(x))


def face_edges(base, mu, nu):
    return ((base, mu), (shift(base, mu), nu),
            (shift(base, nu), mu), (base, nu))


def incident_faces(edges):
    faces = set()
    for x, mu in edges:
        for nu in range(4):
            if nu != mu:
                a, b = sorted((mu, nu))
                faces.add((x, a, b))
                faces.add((shift(x, nu, -1), a, b))
    return faces


def cube_case(side):
    vertices = set(product(range(side), repeat=4))
    edges = {(v, mu) for v in vertices for mu in range(4)
             if shift(v, mu) in vertices}
    faces = incident_faces(edges)
    collar = set()
    internal = straddling = 0
    incidence = {}
    for p in faces:
        word = face_edges(*p)
        inside = sum(e in edges for e in word)
        assert inside in (1, 4)
        internal += inside == 4
        straddling += inside == 1
        for e in word:
            if e not in edges:
                collar.add(e)
                incidence[e] = incidence.get(e, 0)+1
    crossing = {e for e in collar if (e[0] in vertices) != (shift(e[0], e[1]) in vertices)}
    tangential = collar-crossing
    assert len(edges) == 4*(side-1)*side**3
    assert len(crossing) == 8*side**3
    assert len(tangential) == 24*(side-1)*side**2
    assert len(collar) == 32*side**3-24*side**2
    assert internal == 6*(side-1)**2*side**2
    assert straddling == 24*(side-1)*side**2
    assert all(incidence[e] == 1 for e in tangential)
    assert all(3 <= incidence[e] <= 6 for e in crossing)
    return dict(kind='exact_original_four_dimensional_cube_collar', side=side,
                internal_links=len(edges), collar_links=len(collar),
                crossing_links=len(crossing), exterior_tangential_links=len(tangential),
                internal_faces=internal, straddling_faces=straddling,
                crossing_incidence_min=min(incidence[e] for e in crossing),
                crossing_incidence_max=max(incidence[e] for e in crossing),
                collar_to_interior_ratio=str(F(len(collar), len(edges))))


def patch_inventory():
    free = face_edges(ZERO, 0, 1)
    faces = incident_faces(free)
    varied = (shift(ZERO, 2, -1), 0)
    assert len(faces) == 21
    touch_varied = [p for p in faces if varied in face_edges(*p)]
    assert len(touch_varied) == 1
    assert set(face_edges(*touch_varied[0])) & set(free) == {free[0]}
    counts = {e: 0 for e in free}
    central = []
    for p in faces:
        inside = set(face_edges(*p)) & set(free)
        if len(inside) == 4:
            central.append(p)
        else:
            assert len(inside) == 1
            counts[next(iter(inside))] += 1
    assert central == [(ZERO, 0, 1)]
    assert set(counts.values()) == {5}
    return dict(kind='original_four_link_patch_and_single_boundary_response_inventory',
                free_links=4, original_faces=21, central_four_letter_faces=1,
                other_faces_per_free_link=5, varied_boundary_incidence=1,
                conditional_exponent='(4+z)u0+5(u1+u2+u3)+u0u1u2u3 on central signs')


def spin_hol(u):
    return u[0]*u[1]*u[2]*u[3]


SPINS = tuple(product((-1, 1), repeat=4))


def spin_exponent(z, u):
    return (4+z)*u[0]+5*sum(u[1:])+spin_hol(u)


def word_case(activity):
    # Two separated four-link patches. Their conditional actions are the
    # original words above. The chosen exterior coupling is a finite model.
    outside = tuple(product((-1, 1), repeat=2))
    local_weights = {z: [F(activity)**spin_exponent(z, u) for u in SPINS]
                     for z in (-1, 1)}
    local_z = {z: sum(w) for z, w in local_weights.items()}
    means = {z: sum((w*spin_hol(u) for w, u in zip(local_weights[z], SPINS)), F(0))/local_z[z]
             for z in (-1, 1)}
    joint = []
    for z0, z1 in outside:
        for u0, u1 in product(SPINS, repeat=2):
            w = F(3)**(z0*z1)*F(activity)**(spin_exponent(z0, u0)+spin_exponent(z1, u1))
            joint.append(((z0, z1), u0, u1, w))
    partition = sum(row[3] for row in joint)
    raw = replaced = residual_mean = residual_euclidean = F(0)
    singleton0 = singleton1 = product_mean = F(0)
    exterior_probability = {z: F(0) for z in outside}
    conditional_residual = {z: F(0) for z in outside}
    for z, u0, u1, w in joint:
        p = w/partition
        f0, f1 = spin_hol(u0), spin_hol(u1)
        f = f0*f1
        b = means[z[0]]*means[z[1]]
        ext = z[0]+2*z[1]+z[0]*z[1]
        raw += p*ext*f
        replaced += p*ext*b
        residual_mean += p*(f-b)
        residual_euclidean += p*(f-b)**2
        conditional_residual[z] += p*(f-b)
        exterior_probability[z] += p
        singleton0 += p*f0
        singleton1 += p*f1
        product_mean += p*f
    assert raw == replaced and residual_mean == 0
    assert all(x == 0 for x in conditional_residual.values())
    assert residual_euclidean > 0
    covariance = product_mean-singleton0*singleton1
    assert covariance > 0  # The original sources in this model are NOT independent.

    # The finite reflection model has independent halves only conditional
    # on the shared exterior. Its coarse observations have separate noise.
    attenuation = F(1, 3)
    mixed_original = mixed_boundary = F(0)
    posterior_difference = F(0)
    physical_f_norm = F(0)
    for z, pz in exterior_probability.items():
        b = means[z[0]]*means[z[1]]
        physical_f_norm += pz*b*b
        py = {y: (1+attenuation*y*means[z[0]])/2 for y in (-1, 1)}
        cf = {y: (b+attenuation*y*means[z[1]])/(1+attenuation*y*means[z[0]])
              for y in (-1, 1)}
        posterior_difference = max(posterior_difference, *(abs(cf[y]-b) for y in (-1, 1)))
        for ym, yp in product((-1, 1), repeat=2):
            p = pz*py[ym]*py[yp]
            g = 1+F(1, 2)*yp
            mixed_original += p*cf[ym]*g
            mixed_boundary += p*b*g
    assert posterior_difference > 0
    assert mixed_original == mixed_boundary
    assert physical_f_norm > 0
    return dict(kind='exact_joint_word_exterior_and_physical_mixed_data',
                exp_beta=activity, original_conditional_patch_words_retained=True,
                full_fine_configurations=len(joint), exterior_states=len(outside),
                source_correlation_preserved=True,
                nonzero_unconditional_source_covariance=str(covariance),
                Euclidean_residual_norm_squared=str(residual_euclidean),
                model_OS_residual_norm_squared='0',
                global_posterior_changes=True, mixed_physical_pairing_preserved=True,
                posterior_difference_max=str(posterior_difference),
                exterior_and_reflection_laws_are_models=True)


def qmul(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v-x*p-y*q-z*r, w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p, w*r+x*q-y*p+z*v)


def qinv(q):
    return (q[0], -q[1], -q[2], -q[3])


def boundary_response_case(activity):
    # Vary the one actual exterior edge counted by patch_inventory.
    # z=(3/5,4/5,0,0); beta=5 log(activity), so every weight is rational.
    inverse_boundary = (F(3, 5), F(-4, 5), F(0), F(0))
    derivative_inverse_boundary = (F(-4, 5), F(-3, 5), F(0), F(0))
    rows = []
    for u in product(Q8, repeat=4):
        hol = qmul(qmul(qmul(u[0], u[1]), qinv(u[2])), qinv(u[3]))[0]
        boundary_trace = qmul(u[0], inverse_boundary)[0]
        score = -qmul(u[0], derivative_inverse_boundary)[0]
        exponent = 5*(4*u[0][0]+5*sum(v[0] for v in u[1:])+hol+boundary_trace)
        assert exponent.denominator == 1 and abs(score) <= 1
        weight = F(activity)**int(exponent)
        # A complex invariant local source: chi(loop)+i chi(loop)^2/2.
        rows.append((weight, F(hol), F(hol*hol, 2), score))
    total = sum(row[0] for row in rows)
    real = sum(w*f for w, f, _, _ in rows)/total
    imag = sum(w*f for w, _, f, _ in rows)/total
    score_mean = sum(w*s for w, _, _, s in rows)/total
    dual_denominator = sum(-w*s for w, _, _, s in rows)
    derivatives = []
    for column, source_mean in ((1, real), (2, imag)):
        numerator = sum(row[0]*row[column] for row in rows)
        dual_numerator = sum(-row[0]*row[column]*row[3] for row in rows)
        derivative_over_beta = (dual_numerator*total-numerator*dual_denominator)/total**2
        covariance = sum(row[0]*row[column]*row[3] for row in rows)/total-source_mean*score_mean
        assert derivative_over_beta == -covariance
        derivatives.append(derivative_over_beta)
    variance = sum(w*((r-real)**2+(i-imag)**2) for w, r, i, _ in rows)/total
    score_variance = sum(w*(s-score_mean)**2 for w, _, _, s in rows)/total
    response_squared = sum(x*x for x in derivatives)
    assert 0 < response_squared <= variance*score_variance <= variance
    return dict(kind='exact_complex_boundary_response_in_original_patch_words',
                exp_beta_over_5=activity, Q8_configurations=len(rows),
                differentiated_boundary_incidence=1,
                covariance_identity_exact=True, covariance_order_handles_complex_source=True,
                response_squared_over_beta_squared=str(response_squared),
                conditional_source_variance=str(variance),
                conditional_score_variance=str(score_variance),
                Haar_replaced_by_finite_Q8_grid=True)


def main():
    cases = [cube_case(side) for side in (2, 3, 5, 8)]
    cases += [patch_inventory()]
    cases += [word_case(activity) for activity in (2, 3, 5)]
    cases += [boundary_response_case(activity) for activity in (2, 3, 5)]
    result = dict(status='PASS', high_level_cases=len(cases), cases=cases,
                  exact_integer_geometry_and_rational_probability_checks=True,
                  accepted_RG_simulated=False, continuum_mass_gap_proved=False)
    path = ROOT/'tmp/ym-original-boundary-source-reduction-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(cases), diagnostic=str(path))))


if __name__ == '__main__':
    main()
