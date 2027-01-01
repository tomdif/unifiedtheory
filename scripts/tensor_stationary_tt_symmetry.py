"""Axial TT versus lapse/shift response for physically reflected forward cochains."""

from itertools import product

import numpy as np
from scipy.linalg import block_diag


def derivatives(length, signs):
    sites = list(product(range(length), repeat=3))
    deriv = []
    for axis, step in enumerate(signs):
        difference = -np.eye(len(sites))
        for row, site in enumerate(sites):
            neighbor = list(site)
            neighbor[axis] = (neighbor[axis] + step) % length
            difference[row, sites.index(tuple(neighbor))] += 1
        deriv.append(step * difference)
    return deriv, np.array(sites)


def pairs(matrix, eigvec, amp, kind):
    entry = eigvec.T @ matrix @ eigvec
    if kind == 'phi':
        return entry / (4 * amp[:, None] * amp[None, :])
    if kind == 'pi':
        return -entry * (amp[:, None] * amp[None, :]) / 4
    mixed = entry * amp[:, None] / amp[None, :]
    return 1j * (mixed + mixed.T) / 4


def response(signs):
    deriv, sites = derivatives(3, signs)
    eye = np.eye(len(sites))
    mass = 1.3
    omega2, eigvec = np.linalg.eigh(mass**2 * eye + sum(d.T @ d for d in deriv))
    omega = np.sqrt(omega2)
    denom = omega[:, None] + omega[None, :]
    amp = np.sqrt(omega)
    matrices = {}
    for label, profile in [('c', np.cos), ('s', np.sin)]:
        f = np.diag(np.sqrt(2) * profile(2 * np.pi * sites[:, 2] / 3))
        def phi(m):
            return pairs(m, eigvec, amp, 'phi')
        def shear(i, j):
            return phi(-2 * (deriv[i].T @ f @ deriv[j] + deriv[j].T @ f @ deriv[i]))
        matrices['plus', label] = phi(-2 * (deriv[0].T @ f @ deriv[0] - deriv[1].T @ f @ deriv[1]))
        matrices['cross', label] = shear(0, 1)
        matrices['xz', label], matrices['yz', label] = shear(0, 2), shear(1, 2)
        matrices['N', label] = phi(mass**2 * f + sum(d.T @ f @ d for d in deriv)) + pairs(f, eigvec, amp, 'pi')
        for i, d in enumerate(deriv):
            matrices[f'b{i}', label] = pairs(f @ d, eigvec, amp, 'mixed')
    axes = ('plus', 'cross')
    remaining = ('N', 'b0', 'b1', 'b2', 'xz', 'yz')
    def correlation(first, second, w):
        prod = matrices[first].conj() * matrices[second]
        return 2 * np.sum(prod / (denom - w) + prod.conj() / (denom + w)) / len(sites)
    values = np.array([[[[correlation((axis, 'c'), (other, label), w)
                           for label in ('c', 's')] for other in remaining]
                         for axis in axes] for w in (0.0, 0.61j, 1.21+0.33j)])
    internal = [correlation(('plus','c'), ('cross','c'), .92j),
                correlation(('plus','c'), ('plus','s'), 1.17+.2j)]
    return values, np.array(internal)


def car_time_reversal():
    deriv, sites = derivatives(3, (1, 1, 1))
    n = len(sites)
    i0, iz = np.eye(n), np.eye(3*n)
    d = np.vstack(deriv)
    base = np.arange(n)
    beta = np.hstack([np.diag(.13*np.sin(base+i)) for i in range(3)])
    weights, basis = np.linalg.eigh(iz - beta.T @ beta)
    root = (basis * np.sqrt(weights)) @ basis.T
    def microscopic(b):
        l0 = np.block([[1.7*i0, 0*i0], [b @ d, i0]])
        l1 = np.hstack([root @ d, np.zeros_like(d)])
        l = np.vstack([l0,l1])
        guard = np.hstack([-np.linalg.solve(l0.T, l1.T).T, iz])
        j = np.block([[0*i0, i0], [-i0, 0*i0]])
        return 1j * l @ j @ l.T + .87 * guard.T @ guard
    parity = block_diag(i0, -i0, iz)
    discrepancy = np.max(abs(parity @ microscopic(beta).conj() @ parity - microscopic(-beta)))
    assert discrepancy < 3e-13
    return discrepancy


if __name__ == '__main__':
    a, ai = response((1,1,1))
    b, bi = response((-1,-1,1))
    c, ci = response((1,-1,1))
    d, di = response((-1,1,1))
    native_mixed = np.max(abs(a[1,0,1:3,0]))  # Euclidean dynamic shear/transverse shift
    two_copy = np.max(abs((a+b)[:,0]))
    four_copy = np.max(abs(a+b+c+d))
    internal = np.max(abs(ai+bi+ci+di))
    assert native_mixed > .001
    assert max(two_copy, four_copy, internal) < 3e-13
    print(f'native shear/shift {native_mixed:.8g}, two-copy plus mixing {two_copy:.3g}')
    print(f'four-copy TT mixing {four_copy:.3g}, TT off-diagonals {internal:.3g}')
    print(f'filled scalar CAR time-reversal defect {car_time_reversal():.3g}')
