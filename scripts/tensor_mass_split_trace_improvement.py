"""Covariant stress improvements of four real scalars in a stable mass split."""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from math import pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from tensor_unitary_matter_induction import einstein_coefficient, shear_spectrum


def trace_change(s, center, split, C, D):
    """Signed spectral change at timelike invariant s; stable at large s."""
    u, h = s - 4 * center, 4 * split
    a, b, c = (sqrt(max(t, 0.0)) for t in (u + h, u, u - h))
    if u >= h:
        scale = 2 * h**2 / ((a + b) * (b + c) * (a + c))
        numerator = scale * (D * (a * c + b * (a + c)) - C * s)
    else:
        numerator = C * s * (a - 2*b + c) + D * (a**3 - 2*b**3 + c**3)
    return sqrt(s) * numerator / (96 * pi**2)


def scalar_and_dirac_sum(s, x, eta):
    """Independent vertex formula at one physical mass, before the mass split."""
    y = x / s
    scalar = np.mean((eta - 0.5 + 2*y)**2)
    dirac = y * (1 - 4*y)
    return s**2 * sqrt(max(1 - 4*y, 0.0)) * (scalar + dirac) / (96*pi**2)


def dispersion(z, center, split, density):
    s0 = 4 * (center - split)
    points = (0.0, s0/(4*(center + split)), s0/(4*center), 1.0)
    return sum(quad(lambda u: density(s0/u) / (2*(s0 + z*u)), l, r,
                    epsabs=1e-12, epsrel=1e-9)[0] for l, r in zip(points, points[1:]))


def check_trace_and_contacts():
    center, split = 4.0, 1.0
    eta = np.array([0.04, 0.07, 0.13, 0.16])
    C, D = np.mean(eta**2), 0.25 - np.mean(eta)
    b_min = einstein_coefficient(center, split)
    b = (2/3) * np.mean(eta) * b_min
    thresholds = 4 * (center + split * np.array([-1, 0, 1]))
    s0, _, upper = thresholds
    density = lambda s: trace_change(s, center, split, C, D)
    for s in np.linspace(s0 - 1, 4*upper, 155):
        delta = np.array([1, -2, 1]) @ [scalar_and_dirac_sum(s, x/4, eta) for x in thresholds]
        np.testing.assert_allclose(density(s), delta, atol=2e-14)
    margin = sqrt(2)*split/(center + split)*D - C
    assert margin > 0 and b > 0
    probes = np.r_[np.geomspace(s0 + 1e-8, 1e13, 2000), thresholds]
    assert all(density(s) >= 0 for s in probes)
    # Exact bottleneck at the highest threshold; use mixtures to vary C at fixed D.
    critical = sqrt(2)*split/(center + split)*D
    symmetric_eta = np.mean(eta) + np.array([-1,-1,1,1])*sqrt(critical-np.mean(eta)**2)
    np.testing.assert_allclose(np.mean(symmetric_eta**2), critical)
    assert abs(trace_change(upper, center, split, critical, D)) < 1e-14
    assert trace_change(upper, center, split, critical*(1+1e-7), D) < 0
    assert all(trace_change(s, center, split, critical, D) >= -1e-14 for s in probes)
    S0 = dispersion(0, center, split, density)
    np.testing.assert_allclose(S0, b_min*(C/3 + D), rtol=1e-10)
    shear = lambda s: shear_spectrum(s, center, split)
    S2 = lambda z: dispersion(z, center, split, shear)
    np.testing.assert_allclose(S2(0), b_min/4, rtol=1e-8)
    c2 = (b - b_min)/4
    zero = brentq(lambda z: c2 + S2(z), 0, 100*upper)
    assert zero > s0*(b/b_min)/(1 - b/b_min)
    print(f'positive-cut margin {margin:.8f}, b/b_min={b/b_min:.9f}, '
          f'uncorrected spacelike pole z={zero:.9f}, first timelike threshold s={s0:g}')
    print(f'S0(0)/b_min={S0/b_min:.12f}, predicted C/3+D={C/3+D:.12f}')


def check_subtracted_scalar_exchange():
    """Every pole of the rational positive-cut approximant can be counted exactly."""
    masses = np.array([4., 7., 14., 37.])
    strengths = np.array([.14, .31, .08, .23])
    B = .07
    S0 = sum(strengths/masses)
    F = lambda z: -B - S0 + sum(strengths/(masses+z))
    deriv = lambda z: -sum(strengths/(masses+z)**2)
    bounds = [0.0, *masses]
    poles = [brentq(lambda t: F(-t), a+1e-8, b-1e-8) for a, b in zip(bounds,bounds[1:])]
    residues = np.array([1/(-t*deriv(-t)) for t in poles])
    assert np.all(residues > 0)
    np.testing.assert_allclose(sum(residues), 1/B - 1/(B+S0))
    for z in np.geomspace(.01, 1e4, 30):
        massive = sum(residues/(z+np.array(poles)))
        np.testing.assert_allclose(massive - 1/(B*z), 1/(z*F(z)), rtol=5e-10)
    print('positive massive trace pole weights', np.round(residues, 7))


def check_common_calibration():
    """Positive matter can implement either two common heat subtractions or a pure relative contact."""
    for H, C in ((-.7, .21), (.32, -.44), (0., -.5)):
        signs = np.array([-1., -1., 1., 1.])
        on = H/2 + signs * sqrt(max(C, 0.))
        off = -H/2 + signs * sqrt(max(-C, 0.))
        np.testing.assert_allclose([np.mean(on-off), np.mean(on**2-off**2)],
                                   [H, C], atol=1e-15)
    xs = np.array([1., 4., 7.])
    moments = np.array([2.5, 3.2])
    matrix = np.vstack((np.ones(3), xs))
    weights = np.r_[np.linalg.solve(matrix[:, :2], -moments), 0.]
    xi = (6-weights)/24
    np.testing.assert_allclose(moments + matrix@(6-24*xi), [0,0], atol=1e-14)
    free = np.array([1., -2., 1.])
    np.testing.assert_allclose(matrix@free, [0,0])
    assert (xs*np.log(xs))@free > 0
    K = np.diag([2.1, 3.2, 4.5]) + np.ones((3,3))
    curvature = np.array([-.12, .65, .22])
    alpha = 1.3
    def effective(v):
        field = v - np.linalg.solve(K, alpha*curvature)
        delta = field - v
        return .5*delta@K@delta + alpha*curvature@field + .5*np.linalg.slogdet(K)[1]
    np.testing.assert_allclose(effective(.7)-effective(-.3), alpha*sum(curvature))
    print('common absolute heat subtractions and shifted-scalar curvature contact verified')


def secant_ports(center, split, step):
    """Rational signed moments that make each nonlinear trace contribution positive."""
    masses = (center-split, center, center+split)
    w = dict(zip(masses, (1, -2, 1)))
    C = {x: 10*weight for x, weight in w.items()}
    D = defaultdict(Fraction)
    for x, weight in w.items():
        far = x+step if weight > 0 else x-step
        transfer = Fraction(2, 3)*C[x]*x/(far-x)
        D[x] += Fraction(weight, 4)-C[x]-transfer
        D[far] += transfer
    for channel in (w, C, D):
        assert sum(channel.values()) == sum(x*v for x, v in channel.items()) == 0
    return w, C, D


def dec(x):
    x = Fraction(x)
    return Decimal(x.numerator)/x.denominator


def log_moment(channel):
    return sum(dec(weight)*dec(x)*dec(x).ln() for x, weight in channel.items())


def check_convex_secant_model():
    with localcontext() as context:
        context.prec = 55
        h = Fraction(1, 16)
        w, C, D = secant_ports(2, 1, h)
        assert set(D) == set(Fraction(x, 16) for x in (16, 17, 31, 32, 48, 49))
        G = log_moment(w)
        ratio = dec(Fraction(2, 3))*(G/4-log_moment(D))/G
        assert ratio > dec(Fraction(28, 27))
        # Direct mass-table evaluation, independent of derivative sign proof.
        for s in map(dec, (4, Fraction(401,100), Fraction(17,4), Fraction(31,4),
                           8, 12, Fraction(49,4), 30, 10000, 10**10)):
            def cut(x):
                return max(s-4*dec(x), Decimal(0)).sqrt()
            trace = sum(dec(D[x])*cut(x)**3 + dec(C.get(x, 0))*s*cut(x) for x in D)
            strict_lower = sum(dec(weight)*cut(x)**3 for x, weight in w.items())/4
            assert trace >= strict_lower - Decimal('1e-35')
            assert strict_lower >= 0
        print(f'six rational thresholds b/b_min={ratio:.12f}, rigorous bound 28/27')
        for mass in (10, 100, 1000, 10000):
            w, C, D = secant_ports(mass*mass, mass, h)
            G = log_moment(w)
            b_ratio = dec(Fraction(2, 3))*(G/4-log_moment(D))/G
            s0_ratio = (log_moment(C)/3+log_moment(D))/G
            assert abs(b_ratio-dec(Fraction(5,3))) < dec(Fraction(2,mass**2))
            assert abs(s0_ratio-dec(Fraction(13,12))) < dec(Fraction(2,mass**2))
        print(f'heavy thresholds at X=10^8: b/b_min={b_ratio:.12f}, '
              f'S0(0)/b_min={s0_ratio:.12f}')
        # Physical symmetric spectator encoding, using minimal scalars in the base A.
        eta_min = Fraction(3, 2)
        cubic = Fraction(0)
        for x in D:
            count = w.get(x, 0)
            mean = Fraction(count, 4)-D[x]-count*eta_min
            square = C.get(x, 0)-count*eta_min**2
            signed_cube = count*eta_min**3 + mean**3/4 + Fraction(3,2)*mean*abs(square)
            cubic += signed_cube/x
        slope = Fraction(20, 3)
        limit = -6*slope**2*(slope+3*Fraction(17, 2))/(4*h**2)
        ratio = dec(cubic/(mass**2*limit))
        assert abs(ratio-1) < Decimal('1e-7')
        pulse = np.array([1.,1.,-2.,0.])
        assert all(np.mean(pulse**j-(-pulse)**j) == 0 for j in (0,1,2))
        assert np.mean(pulse**3-(-pulse)**3) == -3
        print(f'symmetric spectator cubic / predicted linear-in-X term={ratio:.12f}')


def check_bounded_curvature_controls():
    """Dilate the trace-only ports independently of the primary shear mass split."""
    w, C, D = secant_ports(2, 1, Fraction(1, 16))
    H = {y: Fraction(w.get(y, 0), 4)-D[y] for y in D}
    D_trace_only = {y: -value for y, value in H.items()}
    with localcontext() as context:
        context.prec = 55
        limit = dec(Fraction(4,3))*log_moment(H)
        assert limit > dec(Fraction(28,27))
        for m in (10,100,1000):
            center = m**2
            primary = dict(zip((center-m,center,center+m), (1,-2,1)))
            mass2 = lambda tab: {center*y: Fraction(2,center)*p for y,p in tab.items()}
            G = log_moment(primary)
            H_scaled = mass2(H)
            b = dec(Fraction(2,3))*log_moment(H_scaled)
            assert abs(b-limit) < Decimal('1e-36')
            assert b > G
            assert max(abs(p) for p in H_scaled.values()) < Fraction(900,center)
            trace_relative = (log_moment(mass2(C))/3+log_moment(mass2(D_trace_only)))/G
            assert trace_relative > 0
            # Relative scalar heat coefficient quadratic in ξ, up to fixed constants.
            # Its whole surviving logarithmic contribution shrinks with inverse mass squared.
            a_squared = {center*y: Fraction(2,center)*(C.get(y,0)-H[y]) for y in H}
            assert sum(a_squared.values()) == 0
            log_term = sum(dec(p)*dec(x).ln() for x,p in a_squared.items())
            assert abs(log_term) < Decimal(100)/center
        print(f'bounded-curvature six-spectator model: 32π² b/σ²={limit:.12f}')


if __name__ == '__main__':
    check_trace_and_contacts()
    check_subtracted_scalar_exchange()
    check_common_calibration()
    check_convex_secant_model()
    check_bounded_curvature_controls()
