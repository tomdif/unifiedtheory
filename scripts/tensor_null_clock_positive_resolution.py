"""Independent fixed-resolution null-cone focusing and monotonicity checks."""

from math import pi, sqrt

import numpy as np
from scipy.linalg import schur
from scipy.stats import poisson


EPS = .1
NODES, WEIGHTS = np.polynomial.legendre.leggauss(64)


def local_partition_sum(n, end=1.):
    u, w = (NODES+1)/2, WEIGHTS/2
    angle = 2*pi*u
    first = np.sin(angle)/2 - np.sin(2*angle)/4
    derivative = pi*(np.cos(angle) - np.cos(2*angle))
    second = (np.cos(angle)-np.cos(2*angle))/4
    antiderivative = (np.sin(angle)-np.sin(2*angle)/2)/(8*pi)
    np.testing.assert_allclose([first@w, second@w, (derivative*second)@w,
                                (first*first)@w, (second*second)@w],
                               [0, 0, pi/4, 5/32, 1/16], atol=2e-15)
    h = (end-EPS)/n
    t = EPS + h*(np.arange(n)[:, None]+u)
    bracket = h/2*((first + t*derivative/h)*t*second + first*h*antiderivative) @ w
    gram_11 = h*(t**3*first**2) @ w
    gram_22 = h*(t**3*second**2) @ w
    gram_12 = h*(t**3*first*second) @ w
    return np.sum(abs(bracket)/(4*np.sqrt(gram_11*gram_22-gram_12**2)))


def interval(a, b):
    return (a+b)/2 + (b-a)*NODES/2, (b-a)*WEIGHTS/2


def cone_modes(t, n):
    t = np.atleast_1d(t)[:, None]
    wave = pi*np.arange(1, n+1)/(1-EPS)
    e = np.sin((t-EPS)*wave)
    de = wave*np.cos((t-EPS)*wave)
    return de-e/t, -wave**2*e-de/t+e/t**2


def symplectic_inverse(n):
    m, k = np.ogrid[1:n+1, 1:n+1]
    omega = np.zeros((n, n))
    np.divide(4*m*k, k*k-m*m, out=omega, where=(m+k) % 2 == 1)
    return np.linalg.inv(omega)


def mesh_floor(n=4, center=.55):
    j = symplectic_inverse(n)
    phi, derivative = cone_modes(center, n)
    leading = abs((phi @ j @ derivative.T).item()) / (4*center*sqrt(12))
    ratios = []
    for width in (.04, .01, .0025, .000625):
        t, w = interval(center-width/2, center+width/2)
        phi, _ = cone_modes(t, n)
        b = phi*np.sqrt(w/t)[:, None]/2
        # I has weight dt, and Q(I)=r^T B^T B r.
        floor = np.linalg.svd(b @ j @ b.T, compute_uv=False).sum()/2
        ratios.append(floor/(width**2*leading))
    assert abs(ratios[-1]-1) < 2e-5
    print("Short-bin ground energy divided by leading h^2 term:", np.round(ratios, 7))


def native_quadrature_matrices(n=4, readout=.55):
    def gram(end):
        t, w = interval(EPS, end)
        phi, _ = cone_modes(t, n)
        b = phi*np.sqrt(w/t)[:, None]/2
        return b.T @ b
    h = 2*gram(1.)
    val, vec = np.linalg.eigh(h)
    root = (vec * np.sqrt(val)) @ vec.T
    anti = root @ symplectic_inverse(n) @ root
    triangular, o = schur((anti-anti.T)/2, output="real")
    frequencies = abs(triangular[::2, 1::2].diagonal())
    s = np.linalg.solve(root, o) * np.repeat(np.sqrt(frequencies), 2)
    np.testing.assert_allclose(s.T @ h @ s, np.diag(np.repeat(frequencies, 2)), atol=1e-12)
    for i in range(0,n,2):
        # Orient each Darboux pair so [q,p]=+i hbar.
        if triangular[i, i+1] < 0:
            s[:,i+1] *= -1
    return s.T @ gram(readout) @ s, frequencies


def oscillator_inputs(hbar, phase, max_occupation, corrected):
    # Rectangular operators retain the raising action at the last input level.
    n = np.arange(max_occupation+1)
    coeff = np.sqrt(poisson.pmf(n, 1/hbar)) * np.exp(1j*phase*n)
    assert abs(np.linalg.norm(coeff)-1) < 1e-11
    if corrected:
        coeff *= np.sqrt(n/(n+.5))
    lo = np.zeros(n.size+1, dtype=complex)
    hi = np.zeros_like(lo)
    lo[:n.size-1] = np.sqrt(n[1:])*coeff[1:]
    hi[1:] = np.sqrt(n+1)*coeff
    return np.array([lo+hi, -1j*(lo-hi)])*sqrt(hbar/2)


def repaired_profile():
    partial, frequencies = native_quadrature_matrices()
    # Select one populated mode. The other is exactly dark, since F_k(0)=0.
    index = int(np.argmin(frequencies))
    block = partial[2*index:2*index+2, 2*index:2*index+2]
    omega = frequencies[index]
    classical_readings = []
    for phase in (0., 1.1):
        classical = sqrt(2)*np.array([np.cos(phase), np.sin(phase)])
        target = classical @ block @ classical
        classical_readings.append(target)
        errors = []
        for hbar in (.2, .05, .0125):
            projections = oscillator_inputs(hbar, phase, 180, True)
            covariance = (projections.conj() @ projections.T).real
            np.testing.assert_allclose(omega*np.trace(covariance)/2, omega, atol=1e-11)
            seen = np.sum(covariance*block)
            e0 = hbar*omega/2
            assert abs(target-seen) <= e0 + sqrt(e0)*(sqrt(omega+e0)+sqrt(omega))
            errors.append(abs(target-seen))
        assert errors[-1] < errors[0]/5
        print(f"Phase {phase:3.1f}, classical partial reading {target:.7f}; errors",
              np.round(errors, 7))
    assert abs(classical_readings[0] - classical_readings[1]) > 1e-3


def smooth_window_trial():
    from tensor_null_clock_sharp_cut import A, LENGTH, find_frequencies, mode_values

    k = find_frequencies(1024)
    left, right = A+.15*LENGTH, A+.65*LENGTH
    nodes, weights = np.polynomial.legendre.leggauss(12)
    pieces = int((right-left)*k[-1]/2)+1
    width = (right-left)/pieces
    u = (left + width*(np.arange(pieces)[:, None]+(nodes+1)/2)).ravel()
    measure = np.tile(weights*width/2, pieces)*np.sin(pi*(u-left)/(right-left))**4
    potential = 1/(2*u)
    gamma = np.sum(measure*potential**2)/(4*pi)
    predicted = gamma*(2-sqrt(6))/4
    indices = np.array([64, 256, 1024])
    _, selected, _, _ = mode_values(k[indices-1], u)
    linear = np.sqrt(indices)*(selected @ measure)
    linear_limit = 1j*np.sum(measure*potential)/sqrt(4*pi)
    assert abs(linear[-1]-linear_limit) < 3e-4

    # Blockwise evaluation avoids storing a dense full modes-by-quadrature array.
    summed = np.zeros(u.size, dtype=complex)
    harmonic = 0.
    energies = []
    for i in range(0, 256, 32):
        n = np.arange(i+1, i+33)
        _, shear, _, _ = mode_values(k[i:i+32], u)
        summed += np.sum(shear/np.sqrt(n)[:, None], axis=0)
        harmonic += np.sum(1/n)
        if n[-1] in (32, 64, 128, 256):
            number = np.sum(measure * abs(summed)**2)/(2*harmonic)
            pair = np.sum(measure * summed**2)/(4*harmonic)
            energies.append(-2*abs(pair)**2/(number+sqrt(number**2+2*abs(pair)**2)))
    assert all(e2 < e1 for e1, e2 in zip(energies, energies[1:]))
    assert abs(energies[-1]/harmonic/predicted-1) < .08
    print("Smooth compact window, vacuum+two-particle energies:", np.round(energies,7))
    print(f"Window-smeared mode at 1024: {linear[-1]:.6f}, limiting value {linear_limit:.6f}")


if __name__ == "__main__":
    limit = pi/sqrt(10)*np.log(1/EPS)/(1-EPS)**2
    vals = [local_partition_sum(n)/n**2 for n in (1, 16, 256, 4096)]
    assert vals[0] < limit and abs(vals[-1]-limit) < 5e-7
    print("Partition floors divided by N^2:", np.round(vals, 8), "limit", round(limit, 8))
    mesh_floor()
    repaired_profile()
    smooth_window_trial()
