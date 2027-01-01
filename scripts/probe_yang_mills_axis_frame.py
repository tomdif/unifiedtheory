#!/usr/bin/env python3
"""Check the actual eligible axial-frame formula on a sparse SU2 line field.

The calculations are commuting quaternion phases, so products are exact
phase additions before numerical trig evaluation. Small-box enumeration
independently checks support/counting formulas. Large valid patches use
those formulas. No selected-law moment or mass-gap claim is made.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
ORDER = (1, 2, 3, 0)


def shift(x, i, amount=1):
    y = list(x)
    y[i] += amount
    return tuple(y)


def phase(x, i, theta):
    return theta if i == 0 and x[1:] == (0, 0, 0) else 0.


def axial_phase(x, theta, origin=(0, 0, 0, 0)):
    at = origin
    endpoint = tuple(a+b for a, b in zip(origin, x))
    value = 0.
    for i in ORDER:
        direction = 1 if endpoint[i] >= at[i] else -1
        while at[i] != endpoint[i]:
            if direction == 1:
                value += phase(at, i, theta)
                at = shift(at, i)
            else:
                at = shift(at, i, -1)
                value -= phase(at, i, theta)
    assert at == endpoint
    return value


def explicit_frame_phase(x, theta):
    return theta*x[0] if x[1:] == (0, 0, 0) else 0.


def chord(t):
    return 2*np.abs(np.sin(np.asarray(t)/2))


def enumerate_small_box(radius):
    theta = math.pi/radius
    cost, fourth, facesum = 0., 0., 0.
    for x in itertools.product(range(-radius, radius+1), repeat=4):
        np.testing.assert_allclose(axial_phase(x, theta), explicit_frame_phase(x, theta), atol=1e-12)
        for i in range(4):
            if x[i] < radius:
                y = shift(x, i)
                a = axial_phase(x, theta)+phase(x, i, theta)-axial_phase(y, theta)
                cost += float(chord(a))
                fourth += float(chord(a)**4)
        for i in range(4):
            for j in range(i+1, 4):
                if x[i] < radius and x[j] < radius:
                    face = (phase(x, i, theta)+phase(shift(x, i), j, theta)
                            -phase(shift(x, j), i, theta)-phase(x, j, theta))
                    facesum += float(chord(face))
    np.testing.assert_allclose(cost, 6*chord(theta*np.arange(-radius, radius+1)).sum(), atol=1e-10)
    np.testing.assert_allclose(fourth, 72*radius+96, atol=1e-10)
    np.testing.assert_allclose(facesum, 12*radius*chord(theta), atol=1e-10)


def roll_probability(length, depth):
    """Circular FFT with enough zero padding to prevent convolution aliasing."""
    support = depth*(length-1)+1
    size = 1 << (support-1).bit_length()
    base = np.zeros(size)
    base[np.arange(-(length//2), length//2+1) % size] = 1/length
    fourier = np.fft.rfft(base)
    assert np.max(np.abs(fourier.imag)) < 1e-14
    probability = np.fft.irfft(fourier.real**depth, n=size)
    assert probability.min() > -1e-13
    np.testing.assert_allclose(probability.sum(), 1, atol=1e-12)
    return probability


def weighted_connector_case(length, depth, action):
    """Actual center-rooted axis-last tags at both endpoints of each bond.

    The source and translated target tags are eligible fallback tags under
    the stated cuts. Their joint probability and other tags are not estimated.
    """
    radius = (depth+3)*length
    theta = math.pi/radius
    p = roll_probability(length, depth)
    p0, p1, p_length = float(p[0]), float(p[1]), float(p[length])
    a, b = p0**3, p0**2*p_length
    # Stable delta=1-E cos(theta*S), where S is one J-fold roll coordinate.
    positions = np.arange(-(length//2), length//2+1)
    one_step_defect = float(2*np.mean(np.sin(theta*positions/2)**2))
    delta = -math.expm1(depth*math.log1p(-one_step_defect))
    longitudinal = 4*a*(1-a)*math.sin(theta*length/2)**2
    transverse = 2*(a+b)*delta-((a+b)*delta)**2
    frame_gradient_one_direction = 2*(p0+p1)*p0**2*delta
    # Analytic estimates: p(k)<=3/(L sqrt(J)), and 1-phi(theta)^J
    # <= theta^2 J(L^2-1)/24. These are bounds, not fits to these cases.
    longitudinal_upper = 27*math.pi**2/(length**3*depth**1.5*(depth+3)**2)
    transverse_upper = (4.5*math.pi**2*(length**2-1)
                        /(length**5*math.sqrt(depth)*(depth+3)**2))
    ratio_upper = (9*math.pi**4*(length**2-1)**2
                   /(640000*length**8*depth*(depth+3)**2))
    assert 0 <= longitudinal <= longitudinal_upper
    assert 0 <= transverse <= transverse_upper
    assert 0 <= frame_gradient_one_direction <= transverse_upper
    assert action >= 1200/radius
    assert (transverse/action)**2 <= ratio_upper
    if length == 3 and depth == 4:
        # Independently evaluate the actual route/connector definition on
        # every point of the positive roll support, including translated
        # target origins. This does not use the closed connector formula.
        half = depth*(length//2)
        means = np.zeros(4, dtype=complex)
        for x in itertools.product(range(-half, half+1), repeat=4):
            weight = math.prod(float(p[k % len(p)]) for k in x)
            source = axial_phase(x, theta)
            for j in range(4):
                origin = shift((0, 0, 0, 0), j, length)
                target = axial_phase(x, theta, origin)
                segment = sum(phase(shift(x, j, k), j, theta) for k in range(length))
                means[j] += weight*np.exp(1j*(source+segment-target))
        expected = [1+a*np.expm1(1j*theta*length)] + [1-(a+b)*delta]*3
        np.testing.assert_allclose(means, expected, atol=2e-13)
        np.testing.assert_allclose(1-np.abs(means)**2,
                                   [longitudinal]+[transverse]*3, atol=5e-13)
    return dict(roll_mass_at_zero=p0, roll_mass_at_block_length=p_length,
                characteristic_defect=delta,
                longitudinal_connector_dispersion=longitudinal,
                transverse_connector_dispersion=transverse,
                source_frame_gradient_per_transverse_direction=frame_gradient_one_direction,
                longitudinal_analytic_upper=longitudinal_upper,
                transverse_analytic_upper=transverse_upper,
                transverse_squared_action_ratio_analytic_upper=ratio_upper,
                transverse_dispersion_squared_over_action_squared=(transverse/action)**2)


def all_tag_case(length, depth, action):
    """Classify every root and order using exact finite counting identities."""
    radius = (depth+3)*length
    width = 2*radius+1
    theta = math.pi/radius
    roots0 = np.arange(-radius, radius+1)
    boundary_chord = chord(theta*(radius-roots0))
    cycle_chord = 2/math.tan(math.pi/(4*radius))
    chord_sum = cycle_chord+boundary_chord
    fourth_sum = 12*radius+boundary_chord**4
    link_sum = 2*radius*float(chord(theta))
    link_fourth = 2*radius*float(chord(theta)**4)
    threshold = 16*width*6*link_sum
    eligible_total, fourth_total = 0, 0.
    counts = []
    for before in range(4):
        after = 3-before
        active_cost = ((width**after-1)*link_sum
                       +2*before*width**after*chord_sum)
        eligible = active_cost <= threshold
        active_roots0 = int(np.count_nonzero(eligible))
        # Six orders place axis zero in each possible position. Before-axis
        # root coordinates are free; after-axis roots must lie on the axis.
        inactive_count = 6*(width**4-width**(before+1))
        active_count = 6*width**before*active_roots0
        active_fourth = ((width**after-1)*link_fourth
                         +2*before*width**after*fourth_sum)
        eligible_total += inactive_count+active_count
        fourth_total += inactive_count*link_fourth
        fourth_total += 6*width**before*float(active_fourth[eligible].sum())
        counts.append(dict(axis_zero_position=before,
                           eligible_active_longitudinal_roots=active_roots0,
                           eligible_active_tags=active_count,
                           eligible_identity_frame_tags=inactive_count))
    assert counts[0]['eligible_active_tags'] == counts[1]['eligible_active_tags'] == 0
    assert counts[3]['eligible_active_longitudinal_roots'] == width
    if radius >= 97:
        assert counts[2]['eligible_active_tags'] == 0
        assert eligible_total == 6*(4*width**4-width**3-width**2-width)
    tag_mean_fourth = fourth_total/eligible_total
    axis_last_probability = 6*width**4/eligible_total
    assert axis_last_probability >= .25
    assert tag_mean_fourth >= 18*radius
    result = dict(classification=counts, eligible_tag_count=eligible_total,
                  axis_last_tag_probability=axis_last_probability,
                  original_tag_mean_unweighted_fourth=tag_mean_fourth,
                  original_tag_mean_fourth_over_action_squared=tag_mean_fourth/action**2,
                  all_eligible_sparse_classification_applies=radius >= 97)
    if radius >= 97:
        p = roll_probability(length, depth)
        exceptional_mass = float(p[0]**3+p[0]**2*p[length])
        dispersion_upper = 4*exceptional_mass
        analytic_upper = 216/(length**3*depth**1.5)
        ratio_upper = 81*(depth+3)**2/(2500*length**4*depth**3)
        assert dispersion_upper <= analytic_upper
        assert (dispersion_upper/action)**2 <= ratio_upper
        result.update(exceptional_sampling_mass_upper=exceptional_mass,
                      all_eligible_connector_dispersion_upper=dispersion_upper,
                      all_eligible_dispersion_analytic_upper=analytic_upper,
                      all_eligible_squared_dispersion_action_ratio_upper=ratio_upper,
                      all_eligible_best_cost_upper=2*exceptional_mass,
                      all_eligible_best_prediction_loop_chord_squared_upper=256*exceptional_mass**2)
    return result


def enumerate_tag_counts():
    """Independent path evaluation checks the general root/order formulas.

    The small radius checks finite algebra, not valid StepData geometry.
    """
    radius, theta, width = 2, math.pi/2, 5
    points = list(itertools.product(range(-radius, radius+1), repeat=4))
    checked = 0
    for origin in [(0, 0, 0, 0), (0, 1, 0, 0)]:
        for before in range(4):
            prior = tuple(range(1, before+1))
            later = tuple(range(before+1, 4))
            order = prior+(0,)+later
            for root0 in [-radius, 0, radius]:
                for active in ([True, False] if later else [True]):
                    root = [root0]+[-origin[j] for j in range(1, 4)]
                    if not active:
                        root[later[0]] += 1

                    def raw_route(x):
                        at = tuple(a+b for a, b in zip(origin, root))
                        target = tuple(a+b for a, b in zip(origin, x))
                        value = 0.
                        for i in order:
                            direction = 1 if target[i] >= at[i] else -1
                            while at[i] != target[i]:
                                if direction == 1:
                                    value += phase(at, i, theta)
                                    at = shift(at, i)
                                else:
                                    at = shift(at, i, -1)
                                    value -= phase(at, i, theta)
                        return value

                    center = raw_route((0, 0, 0, 0))
                    frame = {x: raw_route(x)-center for x in points}
                    for x in points:
                        expected = theta*(x[0]-root0) if active and all(x[j]+origin[j] == 0 for j in prior) else 0.
                        assert abs(frame[x]-(expected-center)) < 1e-12
                    cost, fourth = 0., 0.
                    for x in points:
                        global_x = tuple(a+b for a, b in zip(origin, x))
                        for i in range(4):
                            if x[i] == radius:
                                continue
                            value = chord(frame[x]+phase(global_x, i, theta)-frame[shift(x, i)])
                            cost += float(value)
                            fourth += float(value**4)
                    base = 2*radius*float(chord(theta))
                    base4 = 2*radius*float(chord(theta)**4)
                    if active:
                        c1 = 2/math.tan(math.pi/(4*radius))+float(chord(theta*(radius-root0)))
                        c4 = 12*radius+float(chord(theta*(radius-root0))**4)
                        expected_cost = (width**len(later)-1)*base+2*before*width**len(later)*c1
                        expected_fourth = (width**len(later)-1)*base4+2*before*width**len(later)*c4
                    else:
                        expected_cost, expected_fourth = base, base4
                    np.testing.assert_allclose(cost, expected_cost, atol=1e-9)
                    np.testing.assert_allclose(fourth, expected_fourth, atol=1e-9)
                    checked += 1
    return checked


def main():
    # These enumerate the algebraic counting identities, not valid YM Patch sizes.
    for radius in [2, 3]:
        enumerate_small_box(radius)
    independently_enumerated_tag_cases = enumerate_tag_counts()
    cases = []
    length = 3
    for depth in [4, 16, 64, 256, 1024, 4096, 16384, 65536]:
        radius = (depth+3)*length
        period = length*math.ceil(100*(radius+1)/length)
        theta = math.pi/radius
        axis = np.arange(-radius, radius+1)
        axial_cost = float(6*chord(theta*axis).sum())
        facesum = float(12*radius*chord(theta))
        fourth = float(6*np.sum(chord(theta*axis)**4))
        np.testing.assert_allclose(fourth, 72*radius+96, rtol=2e-13)
        eligibility_ratio = axial_cost/((2*radius+1)*facesum)
        assert eligibility_ratio <= .5+1e-12
        # Exactly six nontrivial plaquettes per site on the periodic axis line.
        wilson_action = float(12*period*np.sin(theta/2)**2)
        assert 100*(radius+1) <= period <= 200*radius and period % length == 0
        assert 1200/radius <= wilson_action <= 600*math.pi**2/radius
        assert fourth/wilson_action**2 >= radius**3/(5000*math.pi**4)
        cases.append(dict(block_length=length, averaging_depth=depth, radius=radius,
                          fine_period=period, kernel_axial_factor=16,
                          route_witness_chord=2., fallback_when_frame_cut_at_most=2.,
                          axial_cost=axial_cost, facesum=facesum,
                          eligibility_ratio=eligibility_ratio,
                          unweighted_frame_fourth_sum=fourth,
                          single_direction_frame_fourth_sum=24*radius+32,
                          wilson_action=wilson_action,
                          fourth_over_action_squared=fourth/wilson_action**2,
                          weighted_connectors=weighted_connector_case(length, depth, wilson_action),
                          all_tags=all_tag_case(length, depth, wilson_action)))
    report = dict(
        schema_version=3, status="axis_frame_weighted_connector_and_all_tag_checks_passed",
        script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        numpy_version=np.__version__, lean_verified=False, mass_gap_proved=False,
        actual_refined_loop_moment_refuted=False, actual_connector_dispersion_refuted=False,
        weighted_frame_moment_refuted=False,
        original_tag_mean_unweighted_fourth_bound_refuted_analytically=True,
        independently_enumerated_root_order_origin_cases=independently_enumerated_tag_cases,
        field="U_0(x)=rotation(pi/R) on the transverse-zero periodic axis, all other links identity",
        actual_frame="Axial tag rooted at patch center, axes ordered (1,2,3,0). Its normalized frame is rotation(pi*x_0/R) on the axis and identity elsewhere. The center normalization is identity.",
        branch="The identity-order route witness has chord 2, so usesMin fails for frame_cut<=2. The chosen axial tag has axialCost/((2R+1)*facesum)<=1/2, so it is eligible for axial_factor>=1/2, including the upstream viable construction's factor 16. Consequently its original frameMass is positive on this fallback branch.",
        analytic_obstruction="For R>=2, total unweighted framed-link fourth sum is exactly Q=72R+96 (each transverse direction 24R+32). The fine torus action is exactly E=6*f*(1-cos(pi/R)). With 100*(R+1)<=f<=200R, 1200/R<=E<=600*pi^2/R, and Q/E^2>=R^3/(5000*pi^4). Thus no constant independent of allowed patches can bound this Q by C*E^2 (or C*E), even on eligible original fallback frames. This counting/trigonometric argument is not yet Lean verified.",
        eligibility_argument="There are six transverse framed edges per axis coordinate, each chord<=2, giving axialCost<=12(2R+1). Exactly 12R internal plaquettes have chord(rotation(pi/R))>=2/R, so facesum>=24. Their ratio is therefore <=1/2.",
        weighted_connector_formula="Use the same center-rooted axis-last tag at each endpoint. Write p(k) for one roll coordinate, a=p(0)^3, b=p(0)^2*p(L), theta=pi/R, and delta=1-phi(theta)^J. The longitudinal connector mean is 1+a*(exp(i*theta*L)-1), so D_parallel=2*a*(1-a)*(1-cos(theta*L)). Each transverse mean is 1-(a+b)*delta, so D_perp=2*(a+b)*delta-((a+b)*delta)^2. The source framed-link gradient in one transverse direction is F=2*(p(0)+p(1))*p(0)^2*delta. These formulas retain the actual roll weights and the translated target frame.",
        weighted_analytic_bounds="The sampling peak proof gives p(k)<=3/(L*sqrt(J)); 1-phi(theta)^J<=theta^2*J*(L^2-1)/24. Consequently D_parallel<=27*pi^2/(L^3*J^(3/2)*(J+3)^2), and D_perp,F<=9*pi^2*(L^2-1)/(2*L^5*sqrt(J)*(J+3)^2). Using E>=1200/R further gives D_perp^2/E^2<=9*pi^4*(L^2-1)^2/(640000*L^8*J*(J+3)^2), tending to zero while Q/E^2 diverges. The formulas and inequalities are analytic, not Lean verified.",
        weighted_endpoint_scope="For a transverse target displaced by L, the axis lies at local transverse coordinate -L, still strictly inside the patch. The same framed-link cost and face counts prove its center-rooted axis-last tag eligible. A length-R identity-order route along that shifted axis witnesses fallback. A longitudinal target has the same local field as the source. This verifies the specified endpoint tags, not every frame tag or an average over the original tag law.",
        all_tag_counting="Let d=2R+1, B=2R*chord(rotation(pi/R)), and k be the number of transverse axes preceding axis zero in the route. If any of the 3-k later root coordinates misses the physical axis, the axial frame is identity and its cost is B. Otherwise, with longitudinal root a, its cost is (d^(3-k)-1)*B+2*k*d^(3-k)*C(a), where C(a)=2*cot(pi/(4R))+chord(pi*(R-a)/R). Its fourth sum is (d^(3-k)-1)*2R*chord(pi/R)^4+2*k*d^(3-k)*(12R+chord(pi*(R-a)/R)^4). The global center normalization leaves these chords unchanged. Six orders have each k; earlier root coordinates are free. The shifted endpoint patches have the same counts.",
        all_tag_analytic_classification="For axial_factor=16 and R>=97, only identity axial frames and axis-last active frames are eligible. Indeed B<=2*pi<8, C(a)>=2R by pairing antipodal points, while eligibility requires cost<=96*d*B. For k=0, d^3-1>96d; for k=1 at R>=21, 4R*d^2>768d; for k=2 at R>=97, 8R*d>768d. Axis-last tags all satisfy eligibility. The eligible count is then 6*(4*d^4-d^3-d^2-d). This is an analytic argument, not Lean verified.",
        original_tag_mean_obstruction="All 6*d^4 axis-last tags are eligible, among at most 24*d^4 total tags. Each has unweighted fourth sum at least 72R. Thus the original normalized fallback tag law has mean Q>=18R, independently of how many other tags are eligible. Its mean Q/E^2 diverges. This refutes the unweighted tag-mean surrogate on this deterministic family, not a Wilson/evolved-law bound on actual weighted connectors.",
        all_tag_weighted_bound="For axial_factor=16, frame_cut<=2, and R>=97, every eligible endpoint frame is constant off its translated physical axis. On an origin plaquette in the (0,j) plane with j transverse, each actual connector is constant off the union of its endpoint axis sampling sets. Their mass is at most q=p(0)^3+p(0)^2*p(L)<=54/(L^3*J^(3/2)). Every eligible tag pair satisfies D<=4q<=216/(L^3*J^(3/2)); hence D^2/E^2<=81*(J+3)^2/(2500*L^4*J^3), tending to zero. The anchors are pure vertex-gauge factors, so have trivial plaquette product. If 2q<predictor_cut, every bond predictor takes the best branch, its distance from its anchor is <=4q, and the actual predicted plaquette chord squared is <=256q^2 for every bond tag. Without that cutoff condition the exceptional-sample bound gives (256+64/predictor_cut^2)*q^2. These are analytic consequences for this family, not yet Lean-verified axis-family theorems or estimates under a fluctuating input law.",
        limitation="This refutes both the pointwise and original-tag-mean unweighted fourth-power surrogate on the deterministic axis family. The actual weighted connector dispersions instead decay uniformly over all eligible tags at sufficiently large radius. No bound on a fluctuating Wilson/evolved input law, specified selected history, or mass gap is inferred. The axis-family geometry and counting remain analytic, even when a generic exceptional-sample inequality is separately Lean checked.",
        cases=cases)
    path = ROOT/'data/yang_mills_axis_frame_diagnostic.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
