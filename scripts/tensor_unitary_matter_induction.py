"""Physical scalar, Dirac and Proca vacuum tests, with a common spatial cutoff."""

from math import factorial

import numpy as np
from scipy.integrate import quad
from scipy.linalg import block_diag, eigh, expm
from numpy.polynomial.legendre import leggauss


def einstein_coefficient(center, split):
    points = center + split * np.array([-1, 0, 1])
    return np.array([1, -2, 1]) @ (points * np.log(points / center)) / (32 * np.pi**2)


def canonical_inertias(p, h, mass2):
    """One real Fourier oscillator per bosonic component and the filled Dirac bands."""
    omega = np.sqrt(p @ p + mass2)
    eye = np.eye(3)

    def widths(y):
        q = expm(y * h)
        iq = np.linalg.inv(q)
        volume = np.sqrt(np.linalg.det(q))
        w2 = p @ iq @ p + mass2
        kinetic = (q + np.outer(p, p) / mass2) / volume
        potential = volume * (w2 * iq - np.outer(iq @ p, iq @ p))
        np.testing.assert_allclose(kinetic @ potential, w2 * eye, atol=4e-13)
        return volume * np.sqrt(w2), np.sqrt(w2) * np.linalg.inv(kinetic)

    eps = 1e-5
    z0, zmat = widths(0)
    plus, vector_plus = widths(eps)
    minus, vector_minus = widths(-eps)
    v_deriv = np.linalg.solve(zmat, (vector_plus - vector_minus) / (2 * eps))
    scalar = ((plus - minus) / (2 * eps * z0))**2 / (16 * omega)
    vector = np.trace(v_deriv @ v_deriv) / (16 * omega)
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    alpha = [np.kron(pauli[0], sig) for sig in pauli]
    beta = block_diag(np.eye(2), -np.eye(2))

    def dirac(y):
        k = expm(-y * h / 2) @ p
        return sum(k[i] * alpha[i] for i in range(3)) + np.sqrt(mass2) * beta

    energies, states = eigh(dirac(0))
    vertex = states[:, 2:].conj().T @ ((dirac(eps) - dirac(-eps)) / (2 * eps)) @ states[:, :2]
    spinor = np.sum(abs(vertex)**2 / (energies[2:, None] - energies[:2])**3)
    return np.array([scalar, spinor, vector])


def verify_canonical_ports():
    rng = np.random.default_rng(57)
    for _ in range(10):
        p = rng.normal(size=3)
        h = rng.normal(size=(3, 3))
        h = (h + h.T) / 2
        mass2 = rng.uniform(.8, 3.5)
        omega = np.sqrt(p @ p + mass2)
        a = p @ h @ p / omega**2
        ell = np.linalg.norm(h @ p)**2 / omega**2
        tr = np.trace(h)
        formula = np.array([(tr - a)**2 / 4, ell - a**2,
                            np.trace(h @ h) - 2 * ell + a**2 - (tr - a)**2/4]) / (16 * omega)
        np.testing.assert_allclose(canonical_inertias(p, h, mass2), formula, rtol=2e-7, atol=4e-12)


def rotation_average_integrand(p, center, split):
    # The shear has Frobenius norm one. A consists of 4 scalars + 1 Dirac,
    # B of 4 Procas + 3 Diracs. The middle mass carries two copies of B.
    omega = np.sqrt(p**2 + center + split * np.array([-1, 0, 1]))
    a = p**2 / omega**3
    return p**2 * (a[0] + a[2] - 10 * a[1] + 24 / omega[1]) / (96 * np.pi**2)


def stable_mass_second_difference(p, center, split, power):
    # ∆² f is an integral of f'' against a triangular weight. This keeps
    # the UV tails of the independent quantities accurate at large cutoff.
    y = p*p + center
    return split**2 * power * (power - 1) * np.sum(
        TRI_WEIGHT * ((y + split * TRI_NODE)**(power - 2) + (y - split * TRI_NODE)**(power - 2)))


TRI_NODE, TRI_WEIGHT = leggauss(12)
TRI_NODE = (TRI_NODE + 1) / 2
TRI_WEIGHT = TRI_WEIGHT * (1 - TRI_NODE) / 2
FACTORIALS = [(j, factorial(j)) for j in range(2, 14)]


def test_cutoff_response(center, split):
    b = einstein_coefficient(center, split)
    for cutoff in (3, 7, 14, 35, 90):
        inertia = quad(rotation_average_integrand, 0, cutoff, args=(center, split), epsabs=1e-13)[0]
        omegas = np.sqrt(cutoff**2 + center + split * np.array([-1, 0, 1]))
        surface = cutoff**3 * np.array([-1, 10, -1]) @ (1 / omegas) / (96 * np.pi**2)
        bulk = quad(lambda p: p**2 * stable_mass_second_difference(p, center, split, -.5),
                    0, cutoff, epsabs=1e-12)[0] / (32 * np.pi**2)
        np.testing.assert_allclose(inertia, bulk + surface, rtol=8e-13)
        difference = quad(lambda p: p**4 * stable_mass_second_difference(p, center, split, -1.5),
                          0, cutoff, epsabs=1e-12)[0] / (96 * np.pi**2)
        degenerate = quad(rotation_average_integrand, 0, cutoff, args=(center, 0))[0]
        np.testing.assert_allclose(inertia - degenerate, difference, rtol=3e-8)
        print(f"cutoff {cutoff:2}   absolute shear inertia {inertia:.7f}   split change/(b/4) {difference / (b/4):.7f}")
    assert abs(difference / (b/4) - 1) < .001
    for h in [np.eye(3), np.diag([1., 0., -.7])]:
        tr, tr2 = np.trace(h), np.trace(h @ h)
        def radial(p):
            t0 = tr**2 * stable_mass_second_difference(p, center, split, -.5)
            t1 = (tr2 - 2 * tr**2) * p**2 * stable_mass_second_difference(p, center, split, -1.5) / 3
            return p**2 * (t0 + t1) / (32 * np.pi**2)
        delta = quad(radial, 0, np.inf, epsabs=1e-13)[0]
        np.testing.assert_allclose(delta, b/4 * (tr2 - tr**2), rtol=2e-10)


def spherical_trace(t, r, center, split):
    s = t / r**2
    lo, mid, hi = np.exp(-(center + split * np.array([-1, 0, 1])) * t)
    if s < .09:
        # Poisson-resummed physical spectra. Image terms are exponentially
        # small; expm1(s)-s is evaluated by its convergent series near zero.
        tail = sum(s**j / fact for j, fact in FACTORIALS)
        delta2 = lo * (-np.expm1(-split * t))**2
        return np.sqrt(np.pi) / (4 * s**1.5) * (3 * s * delta2 + 2 * tail * (lo + 2 * mid + hi))
    n = np.arange(1, int(np.ceil(np.sqrt(55 / s))) + 3)
    scalar = np.sum(n**2 * np.exp(-(n**2 - 1) * s))
    vector = scalar - 1 + 2 * np.sum((n**2 - 1) * np.exp(-n**2 * s))
    spinor = 2 * np.sum(n * (n + 1) * np.exp(-(n + .5)**2 * s))
    return (2 * scalar - spinor) * (lo + hi) + 2 * (2 * vector - 3 * spinor) * mid


def verify_sphere(center, split):
    eps = 1e-5
    b = einstein_coefficient(center, split)
    # The 1/r local energy drops out of 2r E(2r) - r E(r), at common eps.
    def energy(r):
        return -quad(lambda u: np.exp(-u / 2) * spherical_trace(np.exp(u), r, center, split),
                     np.log(eps), np.log(55 / (center - split)), epsabs=2e-12)[0] / (2 * np.sqrt(np.pi))
    ratios = []
    for r in (2.5, 5., 10., 20.):
        inferred = -(2 * r * energy(2*r) - r * energy(r)) / (36 * np.pi**2 * r**2)
        ratios.append(inferred / b)
        print(f"sphere radius {r:4.1f}   physical energy b(r)/b = {ratios[-1]:.8f}")
    assert abs(ratios[-1] - 1) < 5e-5
    # Feynman--Hellmann force on a mass-splitting coordinate on one sphere.
    r = 20.
    def one_energy(d):
        return -quad(lambda u: np.exp(-u/2) * spherical_trace(np.exp(u), r, center, d),
                     np.log(eps), np.log(70 / (center - d)), epsabs=2e-12)[0] / (2*np.sqrt(np.pi))
    dd = 2e-4
    force = -(one_energy(split + dd) - one_energy(split - dd)) / (2*dd)
    prediction = 12 * np.pi**2 * r * np.log((center+split)/(center-split)) / (32*np.pi**2)
    print(f"single-sphere force on mass splitting / predicted curvature force = {force / prediction:.8f}")
    assert abs(force / prediction - 1) < .002


def test_mass_angle_contact(center):
    # Derivative source from squaring the Dirac operator, including the sign.
    # In flat space the mass-potential bubbles of the four scalar fields
    # cancel the analogous part of one Dirac determinant exactly.
    def i2(x, cutoff):
        return (np.log1p(cutoff**2 / x) - cutoff**2 / (cutoff**2 + x)) / (16*np.pi**2)

    def stiffness(angle, cutoff):
        cs = np.array([np.cos(angle)**2, np.sin(angle)**2])
        return 2 * center * cs[::-1] @ i2(2 * center * cs, cutoff)

    for cutoff in (20., 100., 1000.):
        measured = (stiffness(.38, 2*cutoff) - stiffness(.38, cutoff)) / np.log(4)
        reference = (stiffness(.72, 2*cutoff) - stiffness(.72, cutoff)) / np.log(4)
    expected = 2 * center / (16*np.pi**2)
    np.testing.assert_allclose([measured, reference], [expected]*2, rtol=4e-6)


def shear_spectrum(s, center, split):
    """Mass-splitting change of the stationary shear spectral density at ν=√s."""
    s = np.asarray(s)
    u = s - 4*center
    gap = 4*split
    a, b, c = (np.sqrt(np.maximum(t, 0)) for t in (u+gap, u, u-gap))
    delta = a**3 - 2*b**3 + c**3
    all_open = u > gap
    # Rationalized second difference when all three cuts are open.
    safe = np.where(all_open, a+c, 1)
    product = np.where(all_open, (a+b)*(b+c), 1)
    delta = np.where(all_open, 2*gap**2 / safe * (1-b**2/product), delta)
    return np.sqrt(s) * delta / (384*np.pi**2)


def test_spectral_completion(center, split):
    threshold = 4*(center - split)
    nodes, weights = leggauss(30)
    us, ws = [], []
    edges = [0, threshold/(4*(center+split)), threshold/(4*center), 1]
    for left, right in zip(edges[:-1], edges[1:]):
        us.extend(left + (1+nodes)*(right-left)/2)
        ws.extend(weights*(right-left)/2)
    u = np.array(us)
    masses2 = threshold/u
    weight = np.array(ws) * shear_spectrum(masses2, center, split) / (2*u)
    assert np.all(weight > 0)
    f0 = np.sum(weight / masses2)
    np.testing.assert_allclose(f0, einstein_coefficient(center, split)/4, rtol=4e-7)
    np.testing.assert_allclose(shear_spectrum(1e12, center, split), split**2/(32*np.pi**2), rtol=1e-8)
    stiffness = np.diag(weight) - np.outer(weight, weight)/weight.sum()
    kinetic = np.diag(weight / masses2)
    eigenvalues, modes = eigh(stiffness, kinetic)
    assert abs(eigenvalues[0]) < 1e-8 and eigenvalues[1] >= threshold
    current = weight / weight.sum()
    residues = (current @ modes)**2
    np.testing.assert_allclose(residues[0] * f0, 1, rtol=1e-8)
    for z in (.08, 1.3, 40, 1e4):
        form = np.sum(weight/(z+masses2))
        pole_sum = 1/weight.sum() + np.sum(residues/(eigenvalues+z))
        np.testing.assert_allclose(pole_sum, 1/(z*form), rtol=1e-8)
        assert 0 < 1-form/f0 <= z/(z+threshold)
    print(f"positive shear spectral quadrature F(0)/(b/4) = {f0/(einstein_coefficient(center, split)/4):.9f}; "
          f"massless residue × F(0) = {residues[0]*f0:.9f}")
    def trace_density(s):
        x = center + split * np.array([-1, 0, 1])
        f = (s+5*x) * np.sqrt(np.maximum(s-4*x, 0))
        return np.sqrt(s) * (np.array([1, -2, 1]) @ f) / (96*np.pi**2)
    trace_change = np.array([trace_density(s) for s in masses2])
    trace_f0 = np.sum(np.array(ws) * trace_change / (2*threshold))
    assert trace_density(4*center-split) > 0 and trace_density(8*(center+split)) < 0
    # The threshold cusp of a trace (spin-zero) channel converges more
    # slowly than the shear. Integrate with its known thresholds as breaks.
    panels = list(zip(edges[:-1], edges[1:]))
    trace_adaptive = sum(quad(lambda u: trace_density(threshold/u)/(2*threshold), left, right,
                              epsabs=1e-10)[0] for left, right in panels)
    np.testing.assert_allclose(trace_adaptive, -einstein_coefficient(center, split)/2, rtol=4e-7)
    assert abs(trace_f0/trace_adaptive - 1) < .002
    print(f"trace-channel F(0)/(-b/2) = {trace_adaptive/(-einstein_coefficient(center, split)/2):.9f}")


def split_energy(u, d):
    lo, mid, hi = np.sqrt(u - d), np.sqrt(u), np.sqrt(u + d)
    return -2 * d**2 / ((hi + lo) * (hi + mid) * (mid + lo))


def berger_modes(r, shear, max_label):
    """Scalar and squared Dirac spectra of each SU(2) orbital multiplet."""
    a = r * np.exp(shear)
    c = r * np.exp(-2 * shear)
    spin_connection = (2 * a*a + c*c) / (2 * a*a*c)
    for n in range(max_label + 1):
        j = n / 2
        m = np.arange(n + 1) - j
        scalar_lap = 4 * (j*(j+1)/a**2 + (1/c**2 - 1/a**2)*m**2)
        inner = m[:-1]
        root = np.sqrt(((2*inner + 1)/c)**2 + 4 * (j-inner)*(j+inner+1)/a**2)
        middle = spin_connection - 1/c
        edge = (spin_connection + 2*j/c)**2
        spin_squared = np.r_[edge, edge, (middle + root)**2, (middle - root)**2]
        yield n + 1, scalar_lap, spin_squared


def berger_energy(r, shear, center, split, max_label):
    # Only the endpoint fields change mass.
    total = 0.
    for multiplicity, scalar_lap, spin_squared in berger_modes(r, shear, max_label):
        scalar = np.sum(split_energy(scalar_lap + center, split))
        spin = np.sum(split_energy(spin_squared + center, split))
        total += multiplicity * (2 * scalar - spin)
    return total


def verify_nonlinear_shear(center, split):
    b = einstein_coefficient(center, split)
    shear = .10
    ratios = []
    for r in (3, 6, 12):
        def odd_energy(cutoff):
            return (berger_energy(r, shear, center, split, cutoff)
                    - berger_energy(r, -shear, center, split, cutoff)) / 2
        odd = odd_energy(100*r)
        reference = -b * 2 * np.pi**2 * r * (-8*np.sinh(2*shear) + 2*np.sinh(8*shear))
        ratios.append(odd / reference)
        print(f"Berger r={r:2d}   odd ground-energy change / Einstein = {ratios[-1]:.8f}")
    # The first odd power allowed here is cubic in the fixed-volume shear.
    assert np.all(np.diff(abs(np.array(ratios) - 1)) < 0) and abs(ratios[-1] - 1) < .06
    finer = odd_energy(200*r) / reference
    assert abs(finer - ratios[-1]) < .001
    # Isolate the cubic coefficient at fixed volume by canceling the fifth
    # power. The exact Einstein coefficient is -320π² r b.
    for r in (12, 24, 48):
        def cubic(s):
            return (berger_energy(r, s, center, split, 100*r)
                    - berger_energy(r, -s, center, split, 100*r)) / (2 * s**3)
        coefficient = (4*cubic(.025) - cubic(.05)) / 3
        ratio = coefficient / (-320 * np.pi**2 * r * b)
        print(f"Berger r={r:2d}   extrapolated cubic / Einstein cubic = {ratio:.8f}")
    assert abs(ratio - 1) < .003


if __name__ == "__main__":
    verify_canonical_ports()
    test_cutoff_response(2., 1.)
    verify_sphere(2., 1.)
    test_mass_angle_contact(2.)
    test_spectral_completion(2., 1.)
    verify_nonlinear_shear(2., 1.)
