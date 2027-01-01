"""Vacuum metric, spin exchange and moving-register poles from independent calculations."""
from itertools import product

import numpy as np
from scipy.linalg import block_diag, eigh
from scipy.stats import binom


def occupations(cap):
    return [(i, j, degree-i-j) for degree in range(cap+1)
            for i in range(degree+1) for j in range(degree-i+1)]


def gaussian(q, cap):
    """Exact oscillator coefficients of the Gaussian, followed by local projection."""
    squeeze = np.linalg.solve(np.eye(3)+q, np.eye(3)-q)
    states = occupations(cap)
    amplitudes = {(0, 0, 0): 1.}
    for state in states[1:]:
        i = next(i for i, count in enumerate(state) if count)
        parent = np.array(state)
        parent[i] -= 1
        value = 0.
        for j in np.flatnonzero(parent):
            child = parent.copy()
            child[j] -= 1
            value += squeeze[i, j]*np.sqrt(parent[j])*amplitudes[tuple(child)]
        amplitudes[state] = value/np.sqrt(state[i])
    vector = np.array([amplitudes[state] for state in states])
    return vector/np.linalg.norm(vector)


def vacuum_readings(q, cap):
    vector = gaussian(q, cap)
    states = occupations(cap)
    enlarged = {s: i for i, s in enumerate(occupations(cap+1))}
    plus = np.zeros((len(enlarged), 3))
    minus = np.zeros_like(plus)
    for state, coefficient in zip(states, vector):
        for i in range(3):
            target = list(state)
            target[i] += 1
            plus[enlarged[tuple(target)], i] += np.sqrt(target[i])*coefficient
            if state[i]:
                target[i] -= 2
                minus[enlarged[tuple(target)], i] += np.sqrt(state[i])*coefficient
    return (plus-minus).T @ (plus-minus), (plus+minus).T @ (plus+minus)


def gaussian_check():
    frame, _ = np.linalg.qr(np.array([[.2, 1., .4], [2., -.3, 1.], [-1., .2, 1.]]))
    q = frame @ np.diag(np.exp([.6, -.6, 0.])) @ frame.T
    for cap in (4, 8, 12):
        rulers, conductance = vacuum_readings(q, cap)
        error = np.linalg.norm(rulers @ conductance-np.eye(3), 2)
        print(f"Local level cutoff {cap:2}, reciprocal-covariance error {error:.3g}")
    assert error < 1e-6 and np.linalg.norm(rulers-q) < 3e-6

    directions = []
    for i in range(3):
        for j in range(i, 3):
            matrix = np.zeros((3, 3))
            matrix[i, j] = matrix[j, i] = 1
            directions.append(matrix)
    step = 2e-5
    jac = np.column_stack([(gaussian(q+step*a, 12)-gaussian(q-step*a, 12))/(2*step)
                           for a in directions])
    gram = jac.T @ jac
    inverse = np.linalg.inv(q)
    reference = np.array([[np.trace(inverse @ a @ inverse @ b)/8 for a in directions]
                          for b in directions])
    assert np.max(abs(reference-gram)) < 6e-6

    # Include an independent two-state matter angle. Diagonalize the actual
    # coupled oscillators and read both pole weights and directions.
    gram = block_diag(gram, 1.)
    lower = np.linalg.cholesky(gram).T
    j_exchange, mass, momentum = .7, 2e-5, .085
    speeds = []
    for axis in frame.T:
        d = np.expm1(1j*axis*momentum)
        delta = 1+j_exchange*np.vdot(d, conductance @ d).real
        count = len(gram)
        potential = np.block([[2*gram/mass, -np.sqrt(2*delta/mass)*lower.T],
                              [-np.sqrt(2*delta/mass)*lower, delta**2*np.eye(count)]])
        values, vectors = eigh(potential)
        target = delta*(delta-1)
        assert np.max(abs(values[:count]-target)) < 3e-6
        # Sum of residue matrices on the acoustic cluster, with canonical mass M.
        metric_block = vectors[:count, :count]
        residues = metric_block @ metric_block.T/mass
        assert np.linalg.norm(residues-delta*np.linalg.inv(gram)/2, 2) < .01
        speeds.append(np.sqrt(values[:count])/momentum)
    ratio = speeds[0]/speeds[1]
    assert max(abs(ratio-np.exp(-.6))) < .003
    print(f"Seven speeds on largest/smallest metric axes, ratios {ratio.min():.7f} to {ratio.max():.7f}")
    print(f"Six-direction Gaussian inertia Gram error {np.max(abs(reference-gram[:6,:6])):.3g}")


def permutations_check():
    """Full star permutations, including the common output slot for cross terms."""
    states = list(product(range(2), repeat=4))
    lookup = {s: i for i, s in enumerate(states)}

    def swap(i, j):
        permutations = []
        for state in states:
            target = list(state)
            target[i], target[j] = target[j], target[i]
            permutations.append(lookup[tuple(target)])
        return np.eye(16)[permutations]

    d = [swap(1, i) @ (np.eye(16)-swap(0, i))/np.sqrt(2) for i in range(1, 4)]
    b = .37
    v = np.array([np.cos(b), np.sin(b)])
    w = np.array([-v[1], v[0]])
    single = []
    for i in range(4):
        state = np.ones(1)
        for j in range(4):
            state = np.kron(state, w if i == j else v)
        single.append(state)
    single = np.array(single).T
    c = np.array([[1.3, -.3, .23], [-.3, .8, .11], [.23, .11, 1.4]])
    h = sum(c[i, j]*d[i].T @ d[j] for i, j in product(range(3), repeat=2))
    difference = np.column_stack((-np.ones(3), np.eye(3)))
    assert np.linalg.eigvalsh(h)[0] > -2e-14
    assert np.max(abs(h @ single-single @ (difference.T @ c @ difference))) < 3e-14


def two_site_check():
    """Full two-copy, two-site spins compared with the exact spectator spectral law."""
    theta, exchange = -.17, .18
    v = np.array([np.cos(theta), np.sin(theta)])
    w = np.array([-v[1], v[0]])
    onsite = np.outer(w, w)
    cov = np.array([[1., np.sqrt(2)], [np.sqrt(2), 5.]])
    one = np.eye(2)
    local = np.kron(onsite, one)+np.kron(one, onsite)
    measured = np.kron(cov, one)+np.kron(one, cov)
    singlet = (np.kron(v, w)-np.kron(w, v))/np.sqrt(2)
    swap_cost = 2*np.outer(singlet, singlet)
    blank = np.kron(v, v)
    for copies in (2, 3, 4, 16, 128):
        t = 2*exchange/(copies-1)
        levels, modes = eigh(onsite+t*cov)
        count = 2*(copies-1)
        upper_weight = abs(modes[:, 1] @ v)**2
        idx = np.arange(count+1)
        weights = binom.pmf(idx, count, upper_weight)
        energies = 1+count*levels[0]+idx*(levels[1]-levels[0])
        mean = 1+4*exchange*(v @ cov @ v)
        variance = weights @ (energies-mean)**2
        expected = 8*exchange**2*((v @ cov @ cov @ v)-(v @ cov @ v)**2)/(copies-1)
        assert abs(weights @ energies-mean) < 1e-13 and abs(variance-expected) < 1e-13
        if copies <= 3:
            def tensor(terms):
                result = np.ones((1, 1))
                for op in terms:
                    result = np.kron(result, op)
                return result
            extent = 4**copies
            h = np.zeros((extent, extent))
            state = np.zeros(extent)
            for i in range(copies):
                h += tensor([local if l == i else np.eye(4) for l in range(copies)])
                state += tensor([singlet if l == i else blank for l in range(copies)]).ravel()/np.sqrt(copies)
                for j in range(copies):
                    if j != i:
                        h += exchange/(copies-1)*tensor(
                            [swap_cost if l == i else measured if l == j else np.eye(4)
                             for l in range(copies)])
            spectrum, eigen = eigh(h)
            assert abs(spectrum[0]) < 1e-13
            z = .76+.13j
            green = abs(eigen.T @ state)**2 @ (1/(z-spectrum))
            assert abs(green-weights @ (1/(z-energies))) < 1e-12
        print(f"Copies {copies:3}, measured energy {mean:.7f}, spectral variance {variance:.7g}")


if __name__ == "__main__":
    permutations_check()
    two_site_check()
    gaussian_check()
