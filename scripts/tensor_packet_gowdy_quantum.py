"""Quantize the reduced polarized packet wave and test its longitudinal geometry."""

import numpy as np
from scipy.special import jv, yv, digamma, roots_genlaguerre

from tensor_packet_constraint_energy import clock_failure


def basis(t, k):
    """Exact real fundamental matrix for xi=sqrt(t)*phi and pi=dot xi."""
    z = k*t
    root = np.sqrt(t)
    a, b = jv(0, z), yv(0, z)
    return np.array([[root*a, root*b],
                     [a/(2*root)-k*root*jv(1, z), b/(2*root)-k*root*yv(1, z)]])


def propagation(t, k):
    start = basis(1., k)
    inverse = np.array([[start[1, 1], -start[0, 1]], [-start[1, 0], start[0, 0]]]) * (np.pi/2)
    return np.einsum("ij...,jl...->il...", basis(t, k), inverse)


def beta(matrix, k):
    return (matrix[0, 0]-matrix[1, 1]+1j*(matrix[1, 0]/k+k*matrix[0, 1])) / 2


def physical_energy():
    t = 1.8
    eta = .7
    scale = 1/np.sqrt(t)
    expected_unscaled_number = (scale-1/scale)**2 / 2
    expected_sheared_shell = eta**2*np.log(2)/2
    for cutoff in [256, 1024, 4096]:
        k = np.arange(cutoff, 2*cutoff, dtype=float)
        good = propagation(t, k)
        unscaled = good * np.array([scale, 1/scale])[:, None, None]
        shifted = good.copy()
        shifted[1] += eta*good[0]
        good_energy = 2*np.sum(k*abs(beta(good, k))**2)
        bad_count_per_mode = 2*np.mean(abs(beta(unscaled, k))**2)
        shifted_energy = 2*np.sum(k*abs(beta(shifted, k))**2)
        print(f"Shell [{cutoff},{2*cutoff}) canonical energy {good_energy:.4g}, "
              f"unscaled pair count per mode {bad_count_per_mode:.8f}, "
              f"momentum-shift energy {shifted_energy:.8f}")
    assert good_energy < 1e-8
    assert abs(shifted_energy-expected_sheared_shell) < 1e-4
    assert abs(bad_count_per_mode-expected_unscaled_number) < 1e-6


def creation_mode(t, k):
    k = abs(k)
    xi, momentum = propagation(t, k) @ np.array([1/np.sqrt(2*k), 1j*np.sqrt(k/2)])
    return xi/np.sqrt(t), np.sqrt(t)*(momentum-xi/(2*t))


def pair_densities(t, n, l):
    fn, pn = creation_mode(t, n)
    fl, pl = creation_mode(t, l)
    flux = -.5j * (l*pn*fl+n*pl*fn)
    energy = pn*pl/(2*t)-t*n*l*fn*fl/2
    return flux, energy


def harmonic(k):
    return digamma(k+1)+np.euler_gamma


def log_metric_power(m, t):
    m = np.asarray(m)
    return (m-1/m)/12+(harmonic(m-1)+harmonic(m))/(16*m*t*t)


def reconstruction():
    h = 1e-5
    errors = []
    for t in [1., 1.4, 2.]:
        for n, l in [(1, 3), (6, -2), (3, -3), (-5, -9)]:
            rate = (pair_densities(t+h, n, l)[0]-pair_densities(t-h, n, l)[0])/(2*h)
            _, energy = pair_densities(t, n, l)
            errors.append(abs(rate+1j*(n+l)*energy))
    assert max(errors) < 1e-6
    print(f"Lapse/shift reconstruction integrability, largest pair residual {max(errors):.3g}")

    # Form the independent finite-cutoff two-particle sum at the reference time.
    cutoff = 10000
    t = 1.
    for m in [1, 3, 7, 16]:
        n = np.arange(-cutoff, cutoff+1, dtype=float)
        n = n[(n != 0) & (n != m) & (abs(m-n) <= cutoff)]
        l = m-n
        fn, fl = 1/np.sqrt(2*t*abs(n)), 1/np.sqrt(2*t*abs(l))
        pn, pl = (1j*t*abs(n)-.5)*fn, (1j*t*abs(l)-.5)*fl
        amplitudes = -.5j*(l*pn*fl+n*pl*fn)
        power = 2*np.sum(abs(amplitudes/m)**2)
        exact = log_metric_power(m, t)
        assert 0 < exact-power < 1e-5
        print(f"Geometry harmonic {m}: vacuum power {power:.8f}, infinite sum {exact:.8f}")

    for width in [.04, .02, .01]:
        m = np.arange(1, np.ceil(7/width), dtype=float)
        variance = 2*np.sum(np.exp(-(m*width)**2)*log_metric_power(m, t))
        ratio = 12*width**2*variance
        print(f"Gaussian resolution {width:g}, variance / leading prediction {ratio:.8f}")
    assert abs(ratio-1) < .01

    # At fixed m the sharp-time rate is a more singular observable than c_m.
    m = 3
    for cutoff in (512, 2048, 8192):
        n = np.arange(-cutoff, cutoff+1, dtype=float)
        n = n[(n != 0) & (n != m) & (abs(m-n) <= cutoff)]
        l = m-n
        opposite = n*l < 0
        fn, fl = 1/np.sqrt(2*t*abs(n)), 1/np.sqrt(2*t*abs(l))
        pn, pl = (1j*t*abs(n)-.5)*fn, (1j*t*abs(l)-.5)*fl
        amplitudes = pn*pl/(2*t)-t*n*l*fn*fl/2
        variance = 2*np.sum(abs(amplitudes[opposite])**2)
        print(f"Sharp-time log-metric rate, opposite-pair variance / cutoff {variance/cutoff:.8f}")
    assert abs(variance/cutoff-1/(4*t*t)) < .0002


def periodic_sector():
    mode = 3
    # Exact Fourier charge of the retained Fock basis and of its partner states.
    nplus, nminus = np.meshgrid(np.arange(5), np.arange(5))
    charge = mode*(nplus-nminus)
    order = 31
    invariant = np.mean(np.exp(2j*np.pi*np.arange(order)[:, None, None]*charge/order), axis=0)
    np.testing.assert_allclose(invariant, charge == 0, atol=1e-14)
    assert abs(invariant[0, 1]) < 1e-14 and abs(invariant[1, 1]-1) < 1e-14
    # At t=1 the excited pair above vacuum contributes two oscillator quanta.
    f, p = creation_mode(1., mode)
    excess = 2*(abs(p)**2+mode**2*abs(f)**2)
    np.testing.assert_allclose(excess, 2*mode+1/(4*mode), atol=1e-13)
    print(f"Physical (+{mode},-{mode}) pair: excess mean log-metric rate {excess:.9f}")


def check_order_of_projection():
    """Compare a phase-space clock return with the measured oscillator translation."""
    mode, quantum = 3, .1
    for number in [0, 1, 3]:
        nodes, weights = roots_genlaguerre(40, number)
        weights /= weights.sum()
        # |z|² / h has a Gamma(number+1,1) law in the coherent-state symbol integral.
        classical_charge = mode*quantum*(nodes[:, None]-nodes[None, :])
        expected = (mode*quantum)**2 * (2*number+2) / 12
        for a in (1/16, 1/32, 1/64):
            gap_period = 2*np.pi*a**4
            steps = int(round(a**-1.75 / gap_period))
            failed = clock_failure(a**3*classical_charge, gap_period, steps)
            scaled = weights @ failed @ weights / a**2.5
        assert abs(scaled/expected-1) < 2e-4
        projected_charge = mode*quantum*(number-number)
        assert clock_failure(np.array([a**3*projected_charge]), gap_period, steps)[0] == 0
        print(f"Balanced {number},{number} return then project: scaled {scaled:.8f}, "
              f"limit {expected:.8f}; project then return: zero")


if __name__ == "__main__":
    physical_energy()
    periodic_sector()
    reconstruction()
    check_order_of_projection()
