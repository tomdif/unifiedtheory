"""Certify the cut signs and the conserved-source propagator for six mass thresholds."""

from fractions import Fraction as Q
from math import isqrt
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
if __package__:
    from .tensor_unitary_matter_induction import berger_modes, split_energy
else:
    from tensor_unitary_matter_induction import berger_modes, split_energy


MASS2 = (1, 2, 3, 4, 5, 6)
W = (1, -2, 1, 0, 0, 0)
C = (9, -3, -12, -1, 5, 2)
D = (-16, 29, 9, -22, -19, 19)
CC = (9, 15, 9, 2)
DD = (-16, -3, 19, 19)
H = tuple(Q(w, 4) - d for w, d in zip(W, D))


def signed_sum_bound(coefficients, intervals):
    return sum(c * (lo if c >= 0 else hi) for c, (lo, hi) in zip(coefficients, intervals))


def sqrt_enclosure(x):
    if x <= 0:
        return Q(0), Q(0)
    grid = 2**48
    floor = isqrt(x.numerator * grid**2 // x.denominator)
    return Q(floor, grid), Q(floor + 1, grid)


def trace_interval_lower(left, right, small):
    # t=4/s. Each entry bounds sqrt((1-x*t)_+) on the closed panel.
    bands = [(sqrt_enclosure(1 - x*right)[0], sqrt_enclosure(1 - x*left)[1]) for x in MASS2]
    if not small:
        cubes = [(lo**3, hi**3) for lo, hi in bands]
        return signed_sum_bound(C, bands) + signed_sum_bound(D, cubes)
    # Divide by t² analytically near infinity using adjacent equal-mass
    # second differences, including their continuous limits at t=0.
    sqrt_terms, cube_terms = [], []
    for (al, ah), (bl, bh), (cl, ch) in zip(bands, bands[1:], bands[2:]):
        small_prod = (al+bl)*(bl+cl)
        large_prod = (ah+bh)*(bh+ch)
        sqrt_terms.append((-2 / ((al+cl)*small_prod), -2 / ((ah+ch)*large_prod)))
        factor = (1-bh**2/small_prod, 1-bl**2/large_prod)
        scales = (2/(ah+ch), 2/(al+cl))
        candidates = [f*v for f in factor for v in scales]
        cube_terms.append((min(candidates), max(candidates)))
    return signed_sum_bound(CC, sqrt_terms) + signed_sum_bound(DD, cube_terms)


def certify_trace():
    assert np.array_equal(np.convolve(CC, [1, -2, 1]), C)
    assert np.array_equal(np.convolve(DD, [1, -2, 1]), D)
    edges = [Q(0), Q(1, 12)] + [Q(1, i) for i in range(6, 1, -1)]
    pending = [(a, b, i == 0, 0) for i, (a, b) in enumerate(zip(edges, edges[1:]))]
    leaves = deepest = 0
    while pending:
        a, b, small, depth = pending.pop()
        if trace_interval_lower(a, b, small) > 0:
            leaves += 1
            deepest = max(deepest, depth)
        else:
            assert depth < 30, (a, b)
            mid = (a+b)/2
            pending.extend([(a, mid, small, depth+1), (mid, b, small, depth+1)])
    # From 1/2 to 1 only the lightest mass contributes; f=(1-t)^½[9-16(1-t)].
    assert min(C[0], C[0] + D[0]*Q(1, 2)) > 0
    print(f"exact trace sign certificate: {leaves} rational panels, max bisection depth {deepest}")


def verify_fields():
    # The starting comparison moves the two A multiplets from mass 2 to
    # masses 1 and 3. Additional pairs trade masses with the mass-6 anchor.
    hc = [h-Q(3,2)*w for h,w in zip(H,W)]
    cc = [Q(c)-Q(9,4)*w for c,w in zip(C,W)]
    assert sum(hc) == sum(cc) == 0
    for h, c in zip(hc[:-1], cc[:-1]):
        p, q = (c/h + h)/2, (c/h - h)/2
        assert p-q == h and p*p-q*q == c
    for row in [W, C, D, H]:
        assert sum(row) == sum(x*a for x,a in zip(MASS2, row)) == 0
    # Positive tensor contact is equivalent to sum_i (4H_i-6w_i)x_i log x_i > 0.
    powers = [int((4*h-6*w)*x) for h,w,x in zip(H,W,MASS2)]
    num = den = 1
    for x, exponent in zip(MASS2, powers):
        if exponent > 0:
            num *= x**exponent
        else:
            den *= x**(-exponent)
    assert num > den


def cut(t, trace):
    # f=96π²ρ0/s² or 384π²ρ2/s². Stable t→0 via exact differences.
    v = np.sqrt(np.maximum(1-t*np.array(MASS2), 0))
    if t > 1/12:
        return (C @ v + D @ v**3) if trace else W @ v**3
    a, b, c = v[:-2], v[1:-1], v[2:]
    prod = (a+b)*(b+c)
    second = (2*t*t/(a+c)) * (1-b*b/prod)
    return CC @ (-2*t*t / ((a+c)*prod)) + DD @ second if trace else second[0]


def spectral_checks():
    x = np.array(MASS2)
    logs = x*np.log(x)
    b0 = W @ logs / (32*np.pi**2)
    b = (2/3) * np.asarray(H, dtype=float) @ logs / (32*np.pi**2)
    trace_moment = (np.array(C)/3+np.array(D)) @ logs / (32*np.pi**2)
    ct = (b-b0)/4
    nodes, weights = leggauss(64)
    edges = [0.] + [1/i for i in MASS2[::-1]]
    t = np.concatenate([lo+(1+nodes)*(hi-lo)/2 for lo, hi in zip(edges, edges[1:])])
    dt = np.concatenate([weights*(hi-lo)/2 for lo, hi in zip(edges, edges[1:])])
    masses = 4/t
    def moments(trace):
        rho = masses**2 * np.array([cut(a, trace) for a in t]) / ((96 if trace else 384)*np.pi**2)
        return dt*rho/(2*t)
    shear, scalar = moments(False), moments(True)
    assert np.all(shear > 0) and np.all(scalar > 0)
    np.testing.assert_allclose(sum(shear/masses), b0/4, rtol=1e-7)
    np.testing.assert_allclose(sum(scalar/masses), trace_moment, rtol=2e-5)

    # For the trace remainder after subtracting the Einstein pole, positive
    # quadratures give U(z)=v.T (z+S)^-1 v, Gplus(z)=U/[B(B+zU)].
    # Sherman--Morrison gives a positive matrix pencil for exactly this Gplus.
    B = b/2
    v = np.sqrt(scalar/masses)
    kinetic = np.eye(len(t)) + np.outer(v, v)/B
    eigenvalues, states = eigh(np.diag(masses), kinetic)
    residues = (v @ states / B)**2
    assert eigenvalues.min() > 0
    for z in (1e-3, 1, 15, 250, 4000):
        fs = ct + sum(shear/(masses+z))
        u = sum(scalar/(masses*(masses+z)))
        absolute_trace = -1/(z*(B+z*u))
        np.testing.assert_allclose(absolute_trace + 1/(B*z), sum(residues/(z+eigenvalues)), rtol=2e-9)
        assert fs > 0
    print(f"b/b_min={b/b0:.10f}, tensor contact={ct:.10g}, trace moment={trace_moment:.10g}")
    print(f"positive trace remainder: lowest quadrature mass squared {eigenvalues.min():.7f}")
    # The positive oscillator pencil for a shear h with its bare kinetic ct.
    n = len(masses)
    spring = np.diag(np.r_[shear.sum(), shear])
    spring[0, 1:] = spring[1:, 0] = -shear
    shear_masses, shear_states = eigh(spring, np.diag(np.r_[ct, shear/masses]))
    shear_residues = shear_states[0, :]**2
    pole = shear_residues[0]
    assert len(shear_masses) == n+1 and abs(shear_masses[0]) < 1e-8
    np.testing.assert_allclose(pole, 4/b, rtol=1e-7)
    for r in (1., 5., 15.):
        y2 = shear_residues[1:] @ np.exp(-r*np.sqrt(shear_masses[1:]))
        y0 = residues @ np.exp(-r*np.sqrt(eigenvalues))
        ratio = (.5*pole + (2*y2+y0)/3)/(pole+y2)
        ceiling = ((1/ct-pole)*np.exp(-2*r)/(6*pole)
                   + residues.sum()*np.exp(-2*r*np.sqrt(B/(B+sum(scalar/masses))))/(3*pole))
        assert 0 <= ratio-.5 <= ceiling+1e-12
        print(f"plane separation {r:2.0f}: dust-dust / dust-light pressure {ratio:.9f}")


def spectator_mode_energies(lap, scalar_r, scale):
    # Only the physical scalar spectra change; all spectator spinors cancel.
    # At the anchor the same pairs undergo the reverse assignment.
    combined = np.zeros_like(lap)
    for x, c, d in zip(MASS2[:-1], C[:-1], D[:-1]):
        h = -d
        mean = c/(2*h)
        eta_p, eta_q = mean + h/(2*scale), mean - h/(2*scale)
        xi_p, xi_q = (1.5 - eta_p)/6, (1.5 - eta_q)/6
        a, b = (np.sqrt(lap + scale*x + xi*scalar_r) for xi in (xi_p, xi_q))
        big_a, big_b = (np.sqrt(lap + 6*scale + xi*scalar_r) for xi in (xi_p, xi_q))
        difference = ((xi_p-xi_q) * scalar_r * scale*(6-x) *
                      (1/(a+big_a) + 1/(b+big_b))/((a+b)*(big_a+big_b)))
        combined += 2*difference  # 4 real scalar vacua with factor 1/2
    return combined


def spectator_sphere_energy(radius, scale, resolution):
    n = np.arange(1, int(resolution*radius*np.sqrt(scale)) + 1, dtype=float)
    return n**2 @ spectator_mode_energies((n*n-1)/radius**2, 6/radius**2, scale)


def full_shape_energy(radius, shear, scale, resolution):
    curvature = (8*np.exp(-2*shear)-2*np.exp(-8*shear))/radius**2
    center, step = 2*scale, np.sqrt(scale)/2
    energy = 0.
    for mult, lap, spin in berger_modes(radius, shear, int(resolution*radius*np.sqrt(scale))):
        spectator = spectator_mode_energies(lap, curvature, scale)
        core = (2*np.sum(split_energy(lap+center+curvature/4, step))
                - np.sum(split_energy(spin+center, step)))
        energy += mult * (spectator.sum()+core)
    return energy


def verify_heavy_limit():
    x = np.array(MASS2)
    norm = 32*np.pi**2
    b = -(2/3) * (D @ (x*np.log(x))) / norm
    ms = (np.array(C)/3+D) @ (x*np.log(x)) / norm
    for scale in (1., 4., 16., 64.):
        # The additional physical tensor cut is from a narrow symmetric
        # split of four xi=1/4 scalar fields plus a Dirac field.
        center, step = 2*scale, np.sqrt(scale)/2
        bm = ((center+step)*np.log1p(step/center) +
              (center-step)*np.log1p(-step/center)) / norm
        assert 0 < bm <= 1/(6*norm) < b
        threshold = 4*scale
        scalar_cut_floor = threshold * (b/2) / (b/2 + ms + bm/4)
        absolute = spectator_sphere_energy(6., scale, 240)
        finer = spectator_sphere_energy(6., scale, 480)
        ratio = -finer/(12*np.pi**2*6*b)
        assert abs((finer-absolute)/(12*np.pi**2*6*b)) < .001
        print(f"heavy scale {scale:4.0f}   scalar spectral gap bound {scalar_cut_floor:.6f}"
              f"   sphere spectator energy / Einstein {ratio:.8f}")
    assert abs(ratio-1) < .02
    radius, shear = 3., .09
    expectation = -2*np.pi**2*radius*b * (2*np.sinh(8*shear)-8*np.sinh(2*shear))
    expected_slope = -32*np.pi**2*radius*b * (np.exp(-8*shear)-np.exp(-2*shear))
    ratios = []
    for scale in (4., 16., 64.):
        energy_plus = full_shape_energy(radius, shear, scale, 96)
        energy_minus = full_shape_energy(radius, -shear, scale, 96)
        ratios.append((energy_plus-energy_minus) / (2*expectation))
        step = .0002
        upper = full_shape_energy(radius, shear+step, scale, 96)
        lower = full_shape_energy(radius, shear-step, scale, 96)
        slope = (upper-lower)/(2*step*expected_slope)
        print(f"heavy scale {scale:4.0f}   full odd shear energy / Einstein {ratios[-1]:.7f}"
              f"   metric derivative / Einstein {slope:.7f}")
    assert abs(ratios[-1]-1)<.02 and abs(ratios[-1]-1)<abs(ratios[0]-1)
    assert abs(slope-1)<.01
    plus = full_shape_energy(radius, shear, scale, 192)
    minus = full_shape_energy(radius, -shear, scale, 192)
    finer = (plus-minus)/(2*expectation)
    print(f"heavy scale {scale:4.0f}   doubled angular cutoff {finer:.7f}")
    assert abs(finer-ratios[-1]) < .01


if __name__ == "__main__":
    verify_fields()
    certify_trace()
    spectral_checks()
    verify_heavy_limit()
