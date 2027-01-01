"""Static density polarization and the temporal cost of a positive oscillator partner."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad


def lattice_coefficients(mass, order=112):
    # Each quadrant contains one eighth of each sine node. The normalized
    # zone integral is the average over [0, pi/2]^3 by cubic reflection.
    roots, weights = leggauss(order)
    u = (roots + 1) / 2
    p = np.pi * u**3 / 2
    weights = weights * 1.5 * u**2
    sine2 = np.sin(p)**2
    e2 = mass**2 + sine2[:, None, None] + sine2[None, :, None] + sine2[None, None, :]
    zone = weights[:, None, None] * weights[None, :, None] * weights[None, None, :]
    energy = np.sqrt(e2)
    metric = np.cos(p)[:, None, None]**2 * (1 - sine2[:, None, None] / e2) / e2
    negative_static = -np.sum(zone * metric / (4*energy))
    oscillator_temporal = np.sum(zone / (2 * energy**3))
    group_velocity2 = sine2[:, None, None] * np.cos(p)[:, None, None]**2 / e2
    charged_static = -np.sum(zone * group_velocity2 / (8*energy**3))
    return negative_static, oscillator_temporal, charged_static


def dirac_matrices():
    identity = np.eye(2)
    x = np.array([[0, 1], [1, 0]], complex)
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    return [np.kron(x, spin) for spin in (x, y, z)] + [np.kron(z, identity)]


def check_real_potential():
    sites = 16
    mass = .63
    q = 2*np.pi / sites
    momenta = q * np.arange(sites)
    alpha, beta, _, mass_matrix = dirac_matrices()
    blocks = [np.sin(k)*alpha + .37*beta + mass*mass_matrix for k in momenta]
    flat = np.zeros((4*sites, 4*sites), complex)
    potential = np.zeros_like(flat)
    for j, block in enumerate(blocks):
        here = slice(4*j,4*j+4)
        flat[here, here] = block
        other = (j+1) % sites
        there = slice(4*other,4*other+4)
        potential[there, here] = np.eye(4)/2
        potential[here, there] = np.eye(4)/2

    def prices(amplitude):
        eigen = np.linalg.eigvalsh(flat + amplitude*potential)
        sea = np.sum(np.minimum(eigen, 0)) / sites
        oscillators = np.sum(abs(eigen)) / sites
        return np.array([sea, oscillators])

    delta = .001
    coefficient = (prices(delta) + prices(-delta) - 2*prices(0))/(2*delta**2)
    energy = np.sqrt(np.sin(momenta)**2 + .37**2 + mass**2)
    hat = np.stack([np.sin(momenta), np.zeros(sites)+.37, np.zeros(sites)+mass],
                   axis=1) / energy[:, None]
    overlap = 1 - np.sum(hat * np.roll(hat, -1, axis=0), axis=1)
    predicted = -np.mean(overlap / (energy + np.roll(energy, -1))) / 2
    assert abs(coefficient[0]-predicted) < 6e-8
    assert abs(coefficient[1]+2*predicted) < 1.2e-7
    print("finite cosine potential sea and oscillator energy shifts", *coefficient)


def check_uv_logs():
    # Eight four-component cones at v=1, coefficients multiplying the
    # squared derivative itself. Halving m doubles the cutoff-to-mass ratio.
    previous = np.array(lattice_coefficients(.02))
    target = np.array([-8/(12*np.pi**2), 8/(4*np.pi**2), -8/(48*np.pi**2)])
    for mass in [.01, .005, .0025, .00125]:
        current = np.array(lattice_coefficients(mass))
        slope = (current-previous)/np.log(2)
        previous = current
    assert np.max(abs(slope/target-1)) < .00015
    print("logarithmic slopes: sea space, partner time, complex charged space", *slope)
    print("eight-cone predictions", *target)


def check_opposite_masses():
    for mass, velocity in [(1., 1.), (.17, 1.8)]:
        def integrand(k):
            energy = np.hypot(velocity*k, mass)
            return k*k*mass**2/(4*energy**5)/(2*np.pi**2)
        per_flavor = quad(integrand,0,np.inf)[0]
        target = 1/(24*np.pi**2*velocity**3)
        assert abs(per_flavor - target) < 3e-12
    print("two opposite masses, homogeneous temporal coefficient per unit tr(T²)",
          1/(24*np.pi**2))


def check_anisotropic_flavor_shell():
    # Direct eigenvectors at two displaced momenta. No differentiation of
    # an eigenvector is needed, including at equal eigenvalues in one band.
    spin = dirac_matrices()
    identity = np.eye(4)
    flip = np.array([[0, 1.], [1., 0]])
    x1 = np.kron(flip, np.eye(2))
    x2 = np.kron(np.eye(2), flip)
    mix = np.zeros((4, 4))
    mix[1, 2] = mix[2, 1] = 1
    m, heavy, c, d, t = 1., 8., .8, .3, 1.
    offset = .3*heavy
    cz = np.sqrt(c*c + 2*m*d*d*(m+heavy) / ((m+heavy)**2-offset**2))
    base = np.kron(spin[3], np.diag([m, heavy, heavy, heavy])) + offset*np.kron(identity, mix)
    source = t*np.kron(identity, x2)
    velocities = [c*identity + d*x1, c*identity - d*x1, cz*identity]
    hopping = np.array([np.kron(matrix, velocity) for matrix, velocity in zip(spin, velocities)])
    reversal = np.kron(np.kron(flip, np.eye(2)), np.kron(np.eye(2), np.diag([1., -1.])))
    np.testing.assert_allclose(reversal @ hopping @ reversal, hopping)
    np.testing.assert_allclose(reversal @ base @ reversal, -base)
    np.testing.assert_allclose(reversal @ source @ reversal, -source)
    target = -t**2 * cz / (3*np.pi**2*(c*c-d*d))

    polar, weights = leggauss(22)
    azimuth = np.arange(64) * (2*np.pi/64)
    sin_polar = np.sqrt(1 - polar[:, None]**2)
    directions = np.stack(np.broadcast_arrays(sin_polar*np.cos(azimuth),
                                              sin_polar*np.sin(azimuth), polar[:, None]), axis=-1)
    leading = np.einsum("abk,kij->abij", directions, hopping)

    def static_kernel(negative, positive):
        lo, u = negative
        hi, v = positive
        assert np.all(lo[..., 7] < 0) and np.all(hi[..., 8] > 0)
        transition = u[..., :8].conj().swapaxes(-1, -2) @ source @ v[..., 8:]
        gaps = hi[..., None, 8:] - lo[..., :8, None]
        return -np.sum(abs(transition)**2 / gaps, axis=(-1, -2))

    def shell_slope(radius, transfer):
        center = radius*leading + base
        left = np.linalg.eigh(center - transfer*hopping[2]/2)
        right = np.linalg.eigh(center + transfer*hopping[2]/2)
        flat = np.linalg.eigh(center)
        signal = (static_kernel(left, right) + static_kernel(right, left))/2 - static_kernel(flat, flat)
        polar_integral = np.dot(weights, signal.mean(axis=1))
        return radius**3 * polar_integral / (4*np.pi**2*transfer**2)

    slopes = [shell_slope(mult*heavy, .6) for mult in (3, 8, 32, 128)]
    half_transfer = shell_slope(128*heavy, .3)
    assert abs(slopes[-1]/target - 1) < .0002
    assert abs(half_transfer/slopes[-1] - 1) < 2e-6
    print("four-flavor connected density shell slopes at radii/M = 3,8,32,128:",
          *(f"{value:.9f}" for value in slopes),
          f"half transfer {half_transfer:.9f}, target {target:.9f}")


if __name__ == "__main__":
    check_real_potential()
    check_uv_logs()
    check_opposite_masses()
    check_anisotropic_flavor_shell()
