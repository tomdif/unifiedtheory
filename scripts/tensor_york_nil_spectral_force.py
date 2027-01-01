"""Finite-mass occupied-band curvature and two forces on the unit Nil quotient.

Spectrum from Andriot and Tsimpis, arXiv:1806.05156, equations (2.9)-(2.11),
with (r1,r2,r3)=(B,C,A) and unit twist. The curvature and its first heat
correction enter the comparisons only. The integrand uses both exact spectral
branches with flat volume removed analytically by Poisson summation.
"""

import numpy as np
from scipy.special import k0, roots_genlaguerre


TAIL = 48.


def windings(length, time):
    extent = int(np.ceil(2 * np.sqrt(TAIL * time) / length.real))
    n = np.arange(1, extent+1)
    return 2 * np.exp(-(length*n)**2 / (4*time)).sum()


def oscillator_correction(x):
    # x/sinh(x)-1; cancellation-free at small x, bounded at large x.
    result = np.zeros_like(x)
    small = abs(x) < .02
    squared = x[small]**2
    result[small] = squared * (-1/6 + squared * (7/360 + squared * (-31/15120)))
    z = x[~small]
    result[~small] = (2*z * np.exp(-z) / (-np.expm1(-2*z))) - 1
    return result


def heat_excess(time, lengths):
    a, b, c = lengths
    base = b*c / (4*np.pi*time)
    free = a*b*c / (4*np.pi*time)**1.5
    wb = windings(b, time)
    wc = windings(c, time)
    exponent = (2*np.pi/a)**2 * time
    l = np.arange(1, int(np.ceil(np.sqrt(TAIL/exponent.real)))+1)
    spacing = 2*np.pi*time/(b*c)
    correction = np.exp(-exponent*l*l) @ oscillator_correction(spacing*l)
    return base * (wb + wc + wb*wc + 2*correction) + free * windings(a, time)


def direct_heat(time, lengths):
    a, b, c = lengths
    def theta(length):
        limit = int(np.ceil(length*np.sqrt(TAIL/time)/(2*np.pi)))
        return 1 + 2*np.exp(-time*(2*np.pi*np.arange(1,limit+1)/length)**2).sum()
    l = np.arange(1, int(np.ceil(a*np.sqrt(TAIL/time)/(2*np.pi)))+1)
    return theta(b)*theta(c) + np.sum(l * np.exp(-time*(2*np.pi*l/a)**2)
                                       / np.sinh(2*np.pi*l*time/(b*c)))


def semicircle(mass, count=24):
    sigma = 48*np.pi*mass
    angles = np.pi * np.arange(1, count+1)/(count+1)
    frequencies = np.sqrt(1 + sigma - 2*np.sqrt(sigma)*np.cos(angles))
    return frequencies, 2*np.sin(angles)**2/(count+1)


def measured(mass, lengths, count, dressed=False):
    nodes, weights = roots_genlaguerre(count, .5)
    values = [heat_excess(x/mass**2, lengths) for x in nodes]
    if dressed:
        # Exact half-filled lower eigenvalue per mode as a semicircle average
        # of 1/[(m^2+d)^2+frequency^2]. Subtract the corresponding flat density.
        frequencies, semicircle_weights = semicircle(mass)
        heat_window = np.sinc(np.outer(nodes/mass**2, frequencies)/np.pi) @ semicircle_weights
        weights = weights * heat_window
    return (48*np.pi/mass) * (weights @ (np.sqrt(nodes)*values))


def base_force(mass, lengths):
    # The area-preserving base response is an exact winding sum for all m.
    _, b, c = lengths
    limit = int(np.ceil(55/(mass*min(b,c))))
    r, s = np.meshgrid(np.arange(-limit,limit+1), np.arange(-limit,limit+1))
    nonzero = (r != 0) | (s != 0)
    rr, ss = (b*r[nonzero])**2, (c*s[nonzero])**2
    return -12 * mass**3 * b*c * np.sum((rr-ss)*k0(mass*np.sqrt(rr+ss)))


def main():
    lengths = np.array([1.06, .91, 1.19])
    a, b, c = lengths
    for time in (.014, .079, .31, 1.7):
        flat = np.prod(lengths)/(4*np.pi*time)**1.5
        assert abs(heat_excess(time, lengths) + flat - direct_heat(time, lengths)) < 1e-12
    rate = np.array([1., -.5, -.5])
    base_rate = np.array([0., 1., -1.])
    # Analytic continuation of the convergent exact spectral sums. The tiny
    # imaginary argument measures a shape derivative without subtracting traces.
    def derivative(m, direction, count, dressed=False):
        eta = 1e-12
        return measured(m, lengths*np.exp(1j*eta*direction), count, dressed).imag/eta

    volume = a*b*c
    f = a/(b*c)
    target = -volume*f**2/4
    next_term = 21*volume*f**4/320
    print(f"VR/2 {target:.10f}, fixed-volume shear derivative {4*target:.10f}")
    for m in (6., 12., 24., 48., 80.):
        energy = measured(m, lengths, 256)
        force = derivative(m, rate, 256)
        winding_force = base_force(m, lengths)
        # For tiny winding signals use the analytic winding expression itself.
        direct_force = derivative(m, base_rate, 256)
        assert abs(direct_force - winding_force) < 2e-9
        assert abs(energy - measured(m, lengths, 192)) < 2e-8
        assert abs(force - derivative(m, rate, 192)) < 1e-7
        dressed_force = derivative(m, rate, 256, dressed=True)
        frequencies, weights = semicircle(m)
        mode = m*m + 2.8
        row = np.array([mode, 1.])
        fast = m*m*np.outer(row,row) + np.diag([48*np.pi*m**3, 0.])
        direct_mode = np.linalg.eigvalsh(fast)[0]
        spectral_mode = 48*np.pi*m**3*(weights @ (1/(mode**2 + frequencies**2)))
        assert abs(direct_mode - spectral_mode) < 1e-10
        print(f"m={m:2.0f}: B={energy:.10f}, axial shear={force:.10f}, "
              f"dressed axial shear={dressed_force:.10f}, base shear={winding_force:.6e}")
        if m >= 48:
            # f^2 grows by e^(4 eta), hence factors 4 and 8 on the first two terms.
            assert abs((energy-target)*m*m / next_term - 1) < .001
            assert abs((force-4*target)*m*m/(8*next_term)-1) < .001
            predicted_ratio = -5*(1 + 48*np.pi*m)/(8*m**4)
            assert abs((dressed_force/force-1)/predicted_ratio - 1) < .004
    swapped = lengths[[0,2,1]]
    assert abs(base_force(9, lengths) + base_force(9, swapped)) < 1e-14
    assert abs(base_force(9, [a, b, b])) < 1e-14


if __name__ == "__main__":
    main()
