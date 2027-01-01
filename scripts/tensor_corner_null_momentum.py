"""Relative boost phases from null rotations, translated wedges and closed Lorentz transports."""

from itertools import combinations
from math import comb
import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh, expm, norm
from scipy.optimize import brentq
from scipy.special import j0

from tensor_corner_regge import BASE, FLAT, GAMMA, POINTS, SIMPLICES, action, edge_residual, spacetime
from tensor_corner_modular import SingletCounts
from tensor_corner_lorentz import log_density
from tensor_intertwiner_gluing import AreaStar
from tensor_intertwiner_transport import MINKOWSKI, hinge_normal_transport, simplex_frame


def check_affine_boost():
    """Act on full wavefunctions in x=log(p/p0), with boosts acting by shift."""
    x = np.linspace(-6, 6, 601)
    eta, a, b = .41, .18, 2.7
    def wave(z):
        return np.exp(-.3*z*z + .21j*z) * (1 + .2j*np.sin(1.3*z))

    # Boost about the translated wedge, followed on its right by the inverse old boost.
    translated = (np.exp(1j*a*np.exp(x))
                  * np.exp(-1j*a*np.exp(x+eta)) * wave(x))
    expected = np.exp(1j*a*(1-np.exp(eta))*np.exp(x)) * wave(x)
    np.testing.assert_allclose(translated, expected, atol=2e-14)
    for scale in (.35, 1., 7.):
        endpoint = lambda z: np.exp(1j*b*(z-np.log(scale)))
        result = endpoint(x).conj() * endpoint(x+eta) * wave(x)
        np.testing.assert_allclose(result, np.exp(1j*b*eta)*wave(x), atol=3e-14)
    single = abs(np.vdot(wave(x), wave(x+eta)) / np.vdot(wave(x), wave(x)))
    print(f"Single boost return {single:.8f}; relative boost returns the full packet.")


def thermal_calibration():
    """Calibrate unknown spectral shifts from forward/reverse odds for a broad probe."""
    def density(k):
        return (.7*np.exp(-((k-.37)/.75)**2)/.75
                + .3*np.exp(-((k-1.1)/.5)**2)/.5) / np.sqrt(np.pi)

    def odds(b):
        integral = quad(lambda k: np.exp(-2*np.pi*k)*density(k-b),
                        b-11, b+11, epsabs=1e-15, epsrel=2e-12)[0]
        return integral / quad(lambda k: density(k-b), b-11, b+11)[0]

    calibrated = []
    for spin in (.5, 1, 1.5, 2, 2.5, 3):
        area = 2*np.pi*GAMMA*np.sqrt(spin*(spin+1))
        observed = brentq(lambda b: np.log(odds(b)/odds(0)) + area, -1, 3)
        assert abs(observed - area/(2*np.pi)) < 2e-11
        calibrated.append(observed)
    return np.array(calibrated)


def check_geometric_face():
    """Fourier-space null rotations and a position-space boost in the face representation."""
    nodes, weights = np.polynomial.legendre.leggauss(230)
    log_k = -9.5 + 14 * nodes
    k = np.exp(log_k)
    measure = 14 * weights * k**2
    radii = np.array([0., .22, .65, 1., 1.45, 2.2])
    eta = .34
    for spin in (.5, 2.):
        rho = GAMMA * (spin + 1)
        charge = GAMMA * np.sqrt(spin * (spin+1))
        nu = spin + 1 - 1j*rho
        normalization = np.sqrt((2*spin + 1)/np.pi)
        coefficient = normalization / complex(2**(nu-1) * mp.gamma(nu))

        def fourier(radial_k):
            bessel = np.array([complex(mp.besselk(nu-1, float(x))) for x in radial_k])
            return coefficient * radial_k**(nu-1) * bessel

        base = fourier(k)
        boost_weight = np.exp((-1+1j*rho)*eta)
        fourier_boosted = np.exp((1+1j*rho)*eta) * fourier(np.exp(eta)*k)
        hankel = j0(radii[:, None]*k)
        np.testing.assert_allclose(hankel @ (measure*base),
                                   normalization*(1+radii**2)**(-nu), atol=2e-11)
        np.testing.assert_allclose(2*np.pi*(measure @ abs(base)**2), 1., atol=2e-12)
        multiplier = np.exp(1j*charge*log_k)
        dressed_boost = hankel @ (measure*multiplier*fourier_boosted)
        boost_dressed = boost_weight * (j0((np.exp(-eta)*radii)[:, None]*k)
                                        @ (measure*multiplier*base))
        error = max(abs(boost_dressed - np.exp(1j*charge*eta)*dressed_boost))
        assert error < 2e-11
        raw = abs(2*np.pi*(measure @ (abs(base)**2*multiplier)))
        assert raw < .999
        print(f"Geometric j={spin:g}: one endpoint overlap {raw:.8f}, "
              f"boost/dressing phase error {error:.2g}.")


def check_full_thermal_form():
    """Two unitarily identified sectors with noncommuting, approximately matched forms."""
    rng = np.random.default_rng(99)
    beta, b, epsilon = 2*np.pi, 1.15, .075
    spectrum = np.array([.03, .2, .8, 2., 4.])
    ref = np.diag(spectrum)
    root = np.diag(np.sqrt(spectrum))
    x = rng.normal(size=(5, 5)) + 1j*rng.normal(size=(5, 5))
    mixing = (x + x.conj().T)/2
    mixing /= norm(mixing, 2)
    other = np.exp(-beta*b)*root @ expm(epsilon*mixing) @ root
    ratios = eigvalsh(other, np.exp(-beta*b)*ref)
    assert np.max(abs(np.log(ratios))) <= epsilon + 1e-12
    assert norm(other@ref - ref@other, 2) > 1e-7
    def generator(form):
        values, vecs = np.linalg.eigh(form)
        return (vecs * (-np.log(values)/beta)) @ vecs.conj().T
    old, new = generator(ref), generator(other)
    generator_error = norm(new-old-b*np.eye(5), 2)
    assert generator_error <= epsilon/beta + 1e-13
    for eta in (-1.3, .02, .6):
        relative = expm(1j*eta*new) @ expm(-1j*eta*old)
        assert norm(relative - np.exp(1j*eta*b)*np.eye(5), 2) <= abs(eta)*epsilon/beta
    print(f"Noncommuting thermal forms: charge error {generator_error:.7f}, "
          f"bound {epsilon/beta:.7f}.")


def check_one_sided_thermal_ambiguity():
    """An inner function of a strip passes the forward tests and changes real-time transport."""
    b, eta = .7, .46
    def inner(z):
        p = np.exp(z)
        return (p-1j)/(p+1j)
    def endpoint(z):
        return np.exp(1j*b*z) * inner(z)
    # A coherent combination of boost-translated Gaussians, sampled at the opposite strip edge.
    z = np.linspace(-9, 9, 2001) + np.pi*1j
    v = np.exp(-z*z/3) + .7j*np.exp(-(z-.42)**2/3)
    ratio = np.vdot(endpoint(z)*v, endpoint(z)*v).real / np.vdot(v, v).real
    np.testing.assert_allclose(ratio, np.exp(-2*np.pi*b), rtol=2e-13)
    assert abs(inner(np.pi*.5j)) < 1e-14
    x = np.linspace(-6, 6, 1201) - eta/2
    defect = max(abs(endpoint(x).conj()*endpoint(x+eta) - np.exp(1j*b*eta)))
    np.testing.assert_allclose(defect, 2*np.tanh(abs(eta)/2), atol=2e-13)
    print(f"One-sided thermal ratio {ratio:.9f}; exact real-time operator error {defect:.8f}.")


def check_frame_average():
    """Direct finite Haar integrals using the same window and radial seed at every charge."""
    def taper(x):
        u = abs(x)
        if u <= 1:
            return 1 - 1.5*u*u + .75*u**3
        return max(2-u, 0)**3 / 4

    def channel(x, b, length):
        # Center y=x+t. Split at the Laplace cusp and the polynomial knots of the taper.
        knots = sorted(set([x+pos*length for pos in (-2, -1, 0, 1, 2)] +
                           ([0.] if abs(x) < 2*length else [])))
        total = 0j
        for left, right in zip(knots, knots[1:]):
            def envelope(y):
                return .5*np.exp(-abs(y))*taper((y-x)/length)
            cos = quad(envelope, left, right, weight="cos", wvar=b, epsabs=2e-15)[0]
            sin = quad(envelope, left, right, weight="sin", wvar=b, epsabs=2e-15)[0]
            total += cos - 1j*sin
        return np.exp(1j*b*x)*total

    max_error = 0.
    for length in (4, 16, 64):
        for b in (.3, 5., 100.):
            for x in (-12., .7, 8.):
                normalized = channel(x, b, length)*(1+b*b)*np.exp(-1j*b*x)
                error = abs(normalized - taper(x/length))
                assert error <= np.sqrt(3)/length + 3/length**2
                if length == 64:
                    max_error = max(max_error, error)
    print(f"Finite frame average at L=64: largest normalized error from taper {max_error:.3g}.")

    def casimir_remainder(j):
        return -1 / (4*(np.sqrt(j*(j+1)) + j + .5))

    def sector_residue(j, r):
        return GAMMA*(casimir_remainder(j) - casimir_remainder(r))

    for j, r in ((.5, 3), (50, 120), (1000, 2400)):
        lam = sector_residue(j, r)
        gap = GAMMA*(np.sqrt(j*(j+1)) - np.sqrt(r*(r+1)))
        dx, eta, length = .73, .63, 64
        coefficient = channel(dx, lam, length)
        shifted = channel(dx+eta, lam, length)
        physical_phase = np.exp(1j*GAMMA*(j-r)*eta)
        relative = np.conj(coefficient)*shifted*physical_phase
        ideal = np.exp(1j*gap*eta)/(1+lam**2)**2
        assert abs(relative-ideal) < .006
    n, faces = 10000, 1000
    macro = np.exp(-2*faces*np.log1p(sector_residue(n, 2*n)**2))
    offset = GAMMA*casimir_remainder(n)
    matched = np.exp(-2*faces*np.log1p(offset**2))
    conventional = np.exp(-2*faces*np.log1p((offset + GAMMA/2)**2))
    assert min(macro, matched) > .9999999 and conventional < 1e-12
    print(f"Raw return prefactors over {faces} faces: two large spins {macro:.10f}, "
          f"matched reference {matched:.10f}, fixed offset {conventional:.3g}.")


def check_state_gluing():
    """Test positivity, spin information and an ordinary boost in the averaged state norm."""
    j = 3
    u, polar_weight = np.polynomial.legendre.leggauss(2*j+2)
    azimuth = np.arange(4*j+1)*2*np.pi/(4*j+1)
    components = np.arange(2*j+1)
    gram = np.zeros((2*j+1, 2*j+1), dtype=complex)
    for z, w in zip(u, polar_weight):
        radial = np.sqrt([comb(2*j, k) for k in components])
        radial *= ((1+z)/2)**((2*j-components)/2) * ((1-z)/2)**(components/2)
        states = radial[None, :]*np.exp(1j*azimuth[:, None]*components)
        gram += (2*j+1)*w/2 * (states.T @ states.conj()) / len(azimuth)
    np.testing.assert_allclose(gram, np.eye(2*j+1), atol=3e-14)

    nodes, weights = np.polynomial.legendre.leggauss(14)
    centers = 2*np.pi*(np.arange(-220, 220) + .5)
    z = (centers[:, None] + np.pi*nodes).ravel()
    law = (np.tile(weights, len(centers))*3/4) * np.sinc(z/(2*np.pi))**4
    assert 1-2e-9 < sum(law) < 1+1e-10
    limit = np.exp(GAMMA*np.arctan(GAMMA)/2)/(2*np.sqrt(1+GAMMA**2)*np.cosh(np.pi*GAMMA/4))
    eta = .42
    for spin in (10, 100, 1000):
        b = GAMMA*np.sqrt(spin*(spin+1))
        rho = GAMMA*(spin+1)
        peak = np.exp(log_density(b, spin, spin, rho))
        assert abs(peak-limit) < .3/spin
        for length in (8, 32, 128):
            shift = z/length
            positive = law*np.exp(log_density(b+shift, spin, spin, rho))
            normalization = np.sum(positive)
            error = np.sqrt(positive @ abs(np.expm1(1j*eta*shift))**2 / normalization)
            assert abs(normalization-peak) < 4/length**2 + 3e-9
            assert error < 2*abs(eta)/length
        adverse = (log_density(b, spin, -spin, rho) - np.log(peak))/np.log(10)
        print(f"State gluing j={spin}: aligned weight {peak:.8f}, fixed-axis log10 "
              f"opposite/aligned {adverse:.2f}, L={length} boost state error {error:.6f}.")
    print(f"Large-spin aligned density {limit:.9f}; direction-record Gram is the identity.")


def check_shell_conditioning():
    """Compare local odds to the same transition conditional on a common bath energy."""
    bath = SingletCounts(49)
    old, new = (1, 1, 1, 1), (2, 2, 1, 1)
    lo, hi = 45, 49
    n_old = bath.count(lo, hi, old)
    n_new = bath.count(lo, hi, new)
    common = bath.count(0, hi, new) - bath.count(0, lo, old)
    assert 0 < common < n_new < n_old
    print(f"Fixed singlet shell: local odds {n_new/n_old:.8f}; "
          f"odds on {common} common bath states = 1; "
          f"fractions retained {common/n_old:.5f}, {common/n_new:.5f}.")


def check_star(calibrated):
    star = AreaStar()
    ones = np.ones(6)
    root = brentq(lambda a: sum(star.evaluate(a*ones)[1]), .7493, .75)
    _, deficits, decoded = star.evaluate(root*ones)
    frames = [simplex_frame(s, x) for s, x in zip(SIMPLICES, decoded)]
    rng = np.random.default_rng(41)
    spatial = rng.normal(size=(75, 3))
    momenta = np.column_stack((np.sqrt(1 + np.sum(spatial**2, axis=1)), spatial))
    gauges = []
    for _ in frames:
        raw = rng.normal(size=(4, 4))
        gauges.append(expm(.21*MINKOWSKI @ (raw - raw.T)))
    gauged_frames = [{v: g@p for v, p in chart.items()} for g, chart in zip(gauges, frames)]
    errors = []
    for charts in (frames, gauged_frames):
        history = np.ones(len(momenta), dtype=complex)
        for i, (eta, b) in enumerate(zip(deficits, calibrated)):
            loop, owner, time_axis, space_axis = hinge_normal_transport(star, charts, (0, 1, i+2))
            # Regge sign convention in the star is the inverse of this traversal.
            holonomy = np.linalg.inv(loop)
            probe = momenta if charts is frames else momenta @ gauges[owner].T
            for direction in (+1, -1):
                ray = (time_axis + direction*space_axis) * rng.uniform(.3, 2.)
                p = -probe @ MINKOWSKI @ ray
                transformed_p = -probe @ MINKOWSKI @ holonomy @ ray
                assert min(p) > 0 and min(transformed_p) > 0
                factor = np.exp(1j*b*np.log(transformed_p/p))
                target = np.exp(1j*direction*b*eta)
                errors.append(np.max(abs(factor - target)))
                if direction == 1:
                    history *= factor
            # Insert two arbitrary chart changes and unrelated intermediate reference rays.
            links = [gauges[1], gauges[3], holonomy @ np.linalg.inv(gauges[3] @ gauges[1])]
            rays = [time_axis + space_axis, np.array([1.,1.,0.,0.]),
                    np.array([1.,0.,1.,0.]), time_axis + space_axis]
            incoming = probe.copy()
            composed = np.ones(len(probe), dtype=complex)
            for index, link in enumerate(links):
                outgoing = incoming @ link.T
                ratio = (incoming @ MINKOWSKI @ rays[index]) / (outgoing @ MINKOWSKI @ rays[index+1])
                composed *= np.exp(1j*b*np.log(ratio))
                incoming = outgoing
            errors.append(np.max(abs(composed - np.exp(1j*b*eta))))
        errors.append(np.max(abs(history - np.exp(1j*(calibrated @ deficits)))))
    assert max(errors) < 2e-11
    print(f"Six signed hinges, both null rays, 75 momenta and independent frame changes: "
          f"maximum complex error {max(errors):.3g}.")


def null_wedge_action(metrics):
    """Sum the area-weighted log null-normal scale for all 80 simplex wedges."""
    total = 0.
    future = np.linalg.eigh(FLAT)[1][:, 0]
    for simplex, metric in zip(SIMPLICES, metrics):
        for tri in combinations(simplex, 3):
            plane = (POINTS[list(tri[1:])] - POINTS[tri[0]]).T
            gram = plane.T @ metric @ plane
            other = [vertex for vertex in simplex if vertex not in tri]
            legs = (POINTS[other] - POINTS[tri[0]]).T
            legs -= plane @ np.linalg.solve(gram, plane.T @ metric @ legs)
            legs /= np.sqrt(np.diag(legs.T @ metric @ legs))
            s1, s2 = legs.T
            branch = np.sign(s1 @ metric @ s2)
            s2 = branch*s2

            def unit_time(axis):
                t = future - plane @ np.linalg.solve(gram, plane.T @ metric @ future)
                t -= (axis @ metric @ t)*axis
                return t / np.sqrt(-t @ metric @ t)

            t1, t2 = unit_time(s1), unit_time(s2)
            orientation = branch*np.sign(t1 @ metric @ s2)
            # The normal-plane transport sends t1 ± s1 to t2 ± s2.
            ray, transported_ray = t1 + orientation*s1, t2 + orientation*s2
            scale = (t1 @ metric @ transported_ray) / (t1 @ metric @ ray)
            assert scale > 0
            np.testing.assert_allclose(transported_ray, scale*ray, atol=1e-12)
            total += .5*np.sqrt(np.linalg.det(gram))*np.log(scale)
    return total


def check_stationary_phase():
    root = brentq(lambda c: edge_residual(c, .025), BASE[0, 1]-.01, BASE[0, 1])
    derivative_errors = []
    for central in (root-.005, root, root+.005):
        metrics = spacetime(central, .025)
        assert abs(null_wedge_action(metrics) - action(metrics)) < 1e-11
        step = 2e-5
        derivative = (null_wedge_action(spacetime(central+step, .025))
                      - null_wedge_action(spacetime(central-step, .025))) / (2*step)
        derivative_errors.append(abs(derivative - edge_residual(central, .025)))
    assert max(derivative_errors) < 2e-8
    print(f"All 80 wedges, including the boundary: stationary squared length {root:.12f}, "
          f"maximum action derivative error {max(derivative_errors):.2g}.")


if __name__ == "__main__":
    check_affine_boost()
    check_geometric_face()
    check_full_thermal_form()
    check_one_sided_thermal_ambiguity()
    check_frame_average()
    check_state_gluing()
    check_shell_conditioning()
    check_star(thermal_calibration())
    check_stationary_phase()
