"""Occupation-resolving detector for the positive null-cone shear square.

The readout first records (empty,1,2-3,4-7,...) for each endpoint mode.
Within each resulting number box it samples the full partial shear square
of the occupied modes and calibrates against the measured endpoint energy.
Amplitudes in the same box still interfere. The proof and scope are in
NULL_CLOCK_SHARP_FOCUSING.md. This program tests both the clock exponential
and a field whose mean occupation lands on a register boundary each time.
"""

import numpy as np
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply
from scipy.stats import poisson

from tensor_null_clock_sharp_cut import A, B, find_frequencies, mode_values, quadrature


def responses(k, cuts):
    result = []
    for v in cuts:
        u, weights = quadrature(v*v/2, k[-1])
        _, f, _, _ = mode_values(k, u)
        number = (f.conj()*weights) @ f.T/2
        pair = (f*weights) @ f.T/4
        result.append((number, pair))
    return result


def single_mode_box(lo, hi, hbar, a, b):
    n = np.arange(lo, hi+1)
    scale = np.sqrt(n/(n+.5))
    upper = hbar*b*scale[2:]*scale[:-2]*np.sqrt(n[2:]*(n[2:]-1))
    entries, offsets = [hbar*a*n], [0]
    if len(n) > 2:
        entries.extend((upper, upper.conj()))
        offsets.extend((2, -2))
    return diags(entries, offsets, shape=(len(n), len(n)), format="csr")


def coherent_profile(mean_n, phase, weights, partial, energy):
    # Classical amplitude |z|=1, so hbar=1/mean_n. Include entire dyadic
    # boxes up to an exponentially small tail. The omitted clock-weighted
    # tail is controlled by a Poisson exponential tilt, independently below.
    hbar = 1/mean_n
    lam = .55
    ncut = 2**int(np.ceil(np.log2(2*mean_n+36*np.sqrt(mean_n)+16)))-1
    tilted_mean = mean_n*np.exp(4*lam*hbar*energy)
    tail = np.exp(2*lam*energy + tilted_mean-mean_n)*poisson.sf(ncut, tilted_mean)
    assert tail < 1e-13
    n = np.arange(ncut+1)
    state = np.sqrt(poisson.pmf(n, mean_n))*np.exp(1j*phase*n)
    observed, classical, mean_error = 0., 0., 0.
    for weight, (number, pair) in zip(weights, partial):
        a, b = number[0, 0].real, pair[0, 0]
        target = np.exp(lam*(a+2*np.real(b*np.exp(2j*phase))))
        action = np.zeros_like(state)
        action[0] = state[0]
        start = 1
        while start <= ncut:
            stop = 2*start-1
            segment = slice(start, stop+1)
            q = single_mode_box(start, stop, hbar, a, b)
            action[segment] = expm_multiply(lam*q, state[segment])
            start *= 2
        observed += weight*np.vdot(state, action).real
        classical += weight*target
        mean_error += weight*np.linalg.norm(action-target*state)**2
    return observed, classical, np.sqrt(mean_error)


def mixed_mode_check(k):
    """Interference of distinct radial frequencies inside a two-mode box."""
    number, pair = responses(k, [.55])[0]
    # The two number states (2,3) and (3,2) give nonzero number interference.
    E = k/2
    states = [(2, 3), (3, 2)]
    energies = [E @ s for s in states]
    scales = np.sqrt(np.array(energies)/(energies+sum(E)/2))
    mixed = 3*number[0, 1]*scales.prod()
    assert abs(mixed) > .01
    end_number, end_pair = responses(k, [1.])[0]
    np.testing.assert_allclose(end_number, np.diag(E), atol=3e-9)
    np.testing.assert_allclose(end_pair, 0, atol=3e-9)
    for s, scale, energy in zip(states, scales, energies):
        np.testing.assert_allclose(scale**2*(end_number.diagonal() @ (np.array(s)+.5)),
                                   energy, atol=3e-9)
    print(f"Two-mode intra-box matrix element magnitude {abs(mixed):.7f}")


def late_pulse_check():
    """Bound the early response to a pulse supported strictly after the cut."""
    k = find_frequencies(48)
    length = B-A
    cut = A+.35*length
    left, right = A+.52*length, A+.82*length
    # Map a composite quadrature to just the pulse support. A compact
    # sin^4 pulse (extended by zero) belongs to the Dirichlet energy space.
    nodes, base_weights = quadrature(B, k[-1])
    s = (nodes-A)/length
    u = left+(right-left)*s
    weights = base_weights*(right-left)/length
    sine = np.sin(np.pi*s)
    pulse = sine**4
    dpulse = 4*np.pi*sine**3*np.cos(np.pi*s)/(right-left)
    shear = dpulse-pulse/(2*u)
    energy = np.sum(weights*shear**2)/4
    energy_first = k[0]/2
    amplitude = np.sqrt(energy_first/energy)
    x, f, _, _ = mode_values(k, u)
    c = f.conj() @ (weights*shear*amplitude)/k
    # Independent extraction by the symplectic form, plus energy completeness.
    c_symplectic = -2j*(f+x/(2*u)).conj() @ (weights*pulse*amplitude)
    np.testing.assert_allclose(c, c_symplectic, atol=3e-12)
    energy_fraction = np.sum(k*abs(c)**2/2)/energy_first
    assert .999 < energy_fraction <= 1+1e-10
    early_nodes, early_weights = quadrature(cut, k[-1])
    _, early_f, _, _ = mode_values(k, early_nodes)
    one_quantum_reading = (abs(early_f)**2 @ early_weights)/2
    # The exact squared one-particle norm is at most Q_1(h)/E_1=1.
    # Only the first 48 positive one-quantum terms enter the lower bound.
    click_lower = np.exp(-1)*np.sum(abs(c)**2*(-np.expm1(-one_quantum_reading)))
    assert early_nodes.max() < left and click_lower > 0.002
    print(f"Pulse strictly beyond the cut: early classical shear 0, "
          f"registered click probability >= {click_lower:.7f}, "
          f"resolved energy fraction {energy_fraction:.9f}")


def two_cell_vacuum():
    """Rank on a sampled continuous corner, with no radial excitations."""
    t = 1.02
    width = np.sqrt(1-(2/t**2-1)**2)
    for size in (128, 512, 2048):
        x = (np.arange(size)+.5)/size
        reading = np.sqrt(2)/(np.sqrt(x)+np.sqrt(1-x))
        rank = np.count_nonzero(reading <= t)
        assert abs(rank-size*width) <= 1.1
        print(f"{size} area fractions: {rank} vacuum readings pass, "
              f"limiting accepted fraction {width:.6f}")
    # Equispaced points in the accepted interval. Relative boosts of a
    # flat wavefunction on it form an orthonormal discrete Fourier family.
    d = 24
    phase = (np.arange(d)+.5)/d
    states = np.exp(2j*np.pi*np.outer(phase, np.arange(d)))/np.sqrt(d)
    np.testing.assert_allclose(states.conj().T @ states, np.eye(d), atol=2e-14)


if __name__ == "__main__":
    k = find_frequencies(2)
    mixed_mode_check(k)
    two_cell_vacuum()
    late_pulse_check()
    nodes, weights = np.polynomial.legendre.leggauss(18)
    eps = np.sqrt(2*A)
    cuts, weights = eps+(np.sqrt(2*B)-eps)*(nodes+1)/2, weights*(1-eps)/2
    partial = responses(k[:1], cuts)
    last = []
    for phase in (.50, -.82):
        errors = []
        for mean_n in (8, 32, 128, 512):
            seen, target, rms = coherent_profile(mean_n, phase, weights, partial, k[0]/2)
            print(f"phase {phase:.2f}, mean {mean_n:3d}, clock {seen:.7f}, "
                  f"classical {target:.7f}, rms integrand error {rms:.6f}")
            errors.append(rms)
        assert errors[-1] < errors[0]/2 and abs(seen-target) < .1
        last.append((seen, target))
    assert abs(last[0][1]-last[1][1]) > .3
    assert abs((last[0][0]-last[1][0])/(last[0][1]-last[1][1])-1) < .08
