"""Uniform-clock failure on two unprepared copies of the genuine Lorentz packet ports."""

import numpy as np
from scipy.linalg import expm

from tensor_lorentz_packet_transport import PAULI, packet_increment, port_energy


AXES = np.eye(4)
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
IDENTITY = np.eye(2, dtype=complex)


def port_measure(u, v, loop, a):
    """The inert vector's exact spectral probabilities, with all gap periods removed."""
    inc = packet_increment(u, v, loop)
    w, gap = a*a, a**-4
    sigma2 = w*(-2*inc.real - w*abs(inc)**2)
    if sigma2 <= 0:
        np.testing.assert_allclose(inc, 0, atol=3e-14)
        return np.zeros(3), np.array([1-w, 0., w])

    sigma = np.sqrt(sigma2)
    diagonal = w*inc.imag/a
    mixing = sigma/(2*a)
    separation = gap-diagonal
    tangent = 2*mixing/(separation + np.hypot(separation, 2*mixing))
    lower = diagonal - mixing*tangent
    residuals = np.array([lower, mixing*tangent, 0.])
    # The basis is the pinned ket followed by its normalized transported remainder.
    inert = np.sqrt(1-w)*np.array([1., -w*inc.conjugate()/sigma])
    eigenvectors = np.array([[1., 1j*tangent], [1j*tangent, 1.]])/np.sqrt(1+tangent**2)
    weights = abs(eigenvectors.conj().T @ inert)**2
    remainder = 1-np.vdot(inert, inert).real
    assert remainder > -3e-15
    weights = np.r_[weights, max(remainder, 0.)]
    np.testing.assert_allclose(weights.sum(), 1., atol=2e-15)
    return residuals, weights


def cell_measure(rod, loops, a):
    """Tensor convolution for the three spatial port spectra."""
    spectrum, weights = np.zeros(1), np.ones(1)
    for (_, _, k), loop in zip(CYCLIC, loops):
        energies, probabilities = port_measure(rod, AXES[k+1], loop, a)
        spectrum = np.add.outer(spectrum, energies).ravel()
        weights = np.multiply.outer(weights, probabilities).ravel()
    return spectrum, weights


def log_sinc_small(x):
    x2 = x*x
    return -x2*(1/6 + x2*(1/180 + x2*(1/2835 + x2/37800)))


def clock_failure(d, t0, steps):
    """One minus the exact Fejer-kernel return probability at each energy."""
    x = t0*np.asarray(d)/2
    assert np.max(abs(x)) < .5
    z = steps*x
    # The expansion preserves the small positive signals on constrained smooth data.
    result = np.asarray(1-(np.sinc(z/np.pi)/np.sinc(x/np.pi))**2)
    small = abs(z) < .07
    result[small] = -np.expm1(2*(log_sinc_small(z[small])-log_sinc_small(x[small])))
    return result


def detector(rod, loops, a, exponent):
    t0 = 2*np.pi*a**4
    steps = int(round(a**-exponent/t0))
    active, p = cell_measure(rod, loops, a)
    reference, q = cell_measure(np.zeros(4), loops, a)
    delta = np.subtract.outer(active, reference)
    failure = np.sum(np.multiply.outer(p, q)*clock_failure(delta, t0, steps))
    return active[0], reference[0], failure, p[0]*q[0]


def boost_loops(boosts, a):
    links = [expm(a*b*sigma/2) for b, sigma in zip(boosts, PAULI)]
    return [links[i] @ links[j] @ np.linalg.inv(links[i]) @ np.linalg.inv(links[j])
            for i, j, _ in CYCLIC]


def check_spectral_measure():
    a = .22
    loop = expm((.4*PAULI[1]-.64j*PAULI[2])/2)
    u = AXES[0]+.18*AXES[1]
    inc = packet_increment(u, AXES[3], loop)
    residual, weights = port_measure(u, AXES[3], loop, a)
    np.testing.assert_allclose(residual[0], port_energy(u, AXES[3], loop, a), atol=2e-15)
    w = a*a
    c = 1+w*inc
    sigma = np.sqrt(1-abs(c)**2)
    h = np.array([[c.imag/a, 1j*sigma/(2*a)], [-1j*sigma/(2*a), a**-4]])
    inert = np.sqrt(1-w)*np.array([1., (1-c.conjugate())/sigma])
    t = 2*np.pi*a**4*7
    measured = inert.conj() @ expm(-1j*t*h) @ inert + (1-np.vdot(inert, inert).real)
    np.testing.assert_allclose(measured, np.sum(weights*np.exp(-1j*t*residual)), atol=2e-14)
    energies = np.array([0., .0004, .06, .3])
    steps, t0 = 17, .8
    direct = abs(np.mean(np.exp(-1j*np.arange(steps)[:, None]*t0*energies), axis=0))**2
    np.testing.assert_allclose(clock_failure(energies, t0, steps), 1-direct, atol=2e-15)


def check_smooth():
    arbitrary = np.array([.35, .45, .6])
    kasner = np.array([-2., 3., 6.])/7
    charge = sum(arbitrary[i]*arbitrary[j] for i, j, _ in CYCLIC)
    for exponent in (1.75, 2.):
        values, zeros = [], []
        for a in (.2, .1, .05, .025):
            _, _, failure, _ = detector(AXES[0], boost_loops(arbitrary, a), a, exponent)
            normalized = failure/a**(6-2*exponent)
            _, _, dark, _ = detector(AXES[0], boost_loops(kasner, a), a, exponent)
            values.append(normalized)
            zeros.append(dark/a**3)
        np.testing.assert_allclose(values[-1], charge**2/12, rtol=.006)
        assert zeros[-1] < zeros[0]/6
        print(f"T=a^-{exponent:g}, scaled charge {np.round(values, 8)} "
              f"(limit {charge**2/12:.8f}), bare Kasner {np.round(zeros, 8)}")


def check_momentum():
    derivative, shift = .85, .4
    target = (shift*derivative)**2/12
    for a in (.16, .08, .04):
        # omega_y(x)=x·derivative·sigma_y/2. Only the xy derivative plaquette is active.
        loops = [expm(a*a*derivative*PAULI[1]/2), IDENTITY, IDENTITY]
        rods = [AXES[0], *(AXES[0]+shift*axis for axis in AXES[1:])]
        responses = np.array([detector(u, loops, a, 1.75)[:3] for u in rods])
        scaled = responses[:, 2]/a**2.5
        charges = (responses[:, 0]-responses[:, 1])/a**3
        print(f"a={a:g} shift probe charges {np.round(charges, 6)}, "
              f"scaled penalties {np.round(scaled, 7)}")
    np.testing.assert_allclose(charges, [0, -shift*derivative, 0, 0], atol=7e-5)
    np.testing.assert_allclose(scaled, [0, target, 0, 0], atol=5e-5)


def check_constraint_force():
    # omega_y(x)=(x²/2+h x)J_z is smooth. At the origin the scalar charge
    # vanishes for h=0, but the forward xy loop samples the linear stencil error a/2.
    for exponent in (1.75, 2.):
        gradients = []
        for a in (.2, .1, .05, .025):
            def density(h):
                loop = expm(-1j*PAULI[2]*(a*a*h+a**3/2)/2)
                return detector(AXES[0], [loop, IDENTITY, IDENTITY], a, exponent)[2]/a**3
            step = .001*a
            gradients.append((density(step)-density(-step))/(2*step))
        np.testing.assert_allclose(gradients[-1]/(.025**(4-2*exponent)), 1/12, rtol=.001)
        print(f"T=a^-{exponent:g}, on-shell force density {np.round(gradients, 8)}")


def check_alternating_lapse():
    # Reuse the alternating-lapse counterexample from tensor_lorentz_packet_transport.py.
    generator = -1j*PAULI[2]/2
    for a in (1/32, 1/64, 1/128):
        amplitude = a**.25
        samples = []
        for sign in (-1, 1):
            lapse = 1-sign*amplitude
            loop = expm(-2*a*amplitude*sign*generator)
            samples.append(detector(lapse*AXES[0], [loop, IDENTITY, IDENTITY], a, 1.75))
        signed, _, penalty, _ = np.mean(samples, axis=0)/a**3
        np.testing.assert_allclose(signed*np.sqrt(a), -2., rtol=.001)
        assert penalty > -signed
        print(f"Alternating lapse a=1/{1/a:g}, signed density {signed:.5f}, "
              f"clock penalty density {penalty:.5f}")


def check_inhomogeneous_wave_data():
    """Spatially flat torus with nonconstant transverse extrinsic shear."""
    trace_yz = .7
    rods = [AXES[0], *(AXES[0]+.4*axis for axis in AXES[1:])]
    penalties = []
    real_returns = []
    for n in (8, 16, 32, 64):
        a = 1/n
        samples = np.arange(n)*a
        def curvature(x):
            shear = .2*np.sin(2*np.pi*x)
            ky, kz = trace_yz/2+shear, trace_yz/2-shear
            return np.array([-ky*kz/trace_yz, ky, kz])
        links = [[expm(a*k*s/2) for k, s in zip(
            [curvature(x+a/2)[0], *curvature(x)[1:]], PAULI)] for x in samples]
        mean = np.zeros(4)
        max_charge = 0.
        real_cost = 0.
        for x in range(n):
            local, across = links[x], links[(x+1) % n]
            loops = []
            for i, j, _ in CYCLIC:
                gi = across[i] if j == 0 else local[i]
                gj = across[j] if i == 0 else local[j]
                loops.append(local[i] @ gj @ np.linalg.inv(gi) @ np.linalg.inv(local[j]))
            real_cost -= sum(packet_increment(AXES[0], np.zeros(4), g).real
                             for g in loops) / (n*a**3)
            for k, rod in enumerate(rods):
                energy, ref, failed, _ = detector(rod, loops, a, 1.75)
                mean[k] += failed / (n*a**3)
                max_charge = max(max_charge, abs(energy-ref)/a**3)
        penalties.append(mean.sum())
        real_returns.append(real_cost)
        print(f"Inhomogeneous constrained data, {n} cells: four-probe cost {mean.sum():.8g}, "
              f"maximum charge density {max_charge:.8g}, real return cost {real_cost:.8g}")
    assert penalties[-1] < penalties[0]/12 and max_charge < .025
    assert real_returns[-1] < real_returns[0]/6
    for loop, expected in [(-IDENTITY, 1-np.exp(-2)),
                           (expm(-.61j*PAULI[0]), 1-np.exp(np.cos(.61)-1))]:
        measured = -packet_increment(AXES[0], np.zeros(4), loop).real
        np.testing.assert_allclose(measured, expected, atol=2e-15)
        print(f"Real return on a fixed-angle spin loop {measured:.8f}")


def check_rough_and_scalar_bound():
    # g_y(x)=exp(-i pi (x/a) sigma_z/4), periodic in 8 sites, gives this xy flux.
    # Rotating the alternated links about direction 1 instead gives a dark xy flux.
    for a in (.15, .08, .04, .02):
        rough = [expm(-1j*np.pi*PAULI[2]/4), IDENTITY, IDENTITY]
        dark = [expm(-.61j*PAULI[0]), IDENTITY, IDENTITY]
        active, reference, failure, weight = detector(AXES[0], rough, a, 1.75)
        _, _, quiet, _ = detector(AXES[0]+.3*AXES[2], dark, a, 1.75)
        assert active < 0 < active+failure and -a**4 < reference <= 0
        assert weight > 1-8*a*a
        print(f"a={a:g}, rough signed/penalty {active:.7f}/{failure:.7f}, "
              f"dark rough penalty per volume {quiet/a**3:.7g}, ground-pair weight {weight:.6f}")
        # Test both sides of the minimum, including separations of order hold^-2.
        if 5*a > .25:
            continue
        t0 = 2*np.pi*a**4
        steps = int(round(a**-1.75/t0))
        timespan = steps*t0
        ds = -np.geomspace(1e-6/timespan**2, 5*a, 3001)
        minimum = np.min(ds + .5*clock_failure(ds, t0, steps))
        assert minimum >= -17/timespan**2
        print(f"  scalar lower-bound test, (hold)^2 min(d + F/2) = {minimum*timespan**2:.6f}")


if __name__ == "__main__":
    check_spectral_measure()
    check_smooth()
    check_momentum()
    check_constraint_force()
    check_alternating_lapse()
    check_rough_and_scalar_bound()
    check_inhomogeneous_wave_data()
