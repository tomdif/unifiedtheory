"""True coframe stress, vacuum spectrum, oscillator response and two-packet exchange."""

from itertools import combinations

import numpy as np
from scipy.integrate import quad
from scipy.linalg import block_diag, expm
from scipy.sparse.linalg import expm_multiply

from tensor_weyl_ball_modular import PAULI


def seed_vertex(p):
    # The q=pi/2 transverse wave closes a four-momentum orbit. Units a=1.
    ky = -np.pi/4 + np.arange(4)*np.pi/2
    block = [np.sin(p)*PAULI[0]+np.sin(y)*PAULI[1] for y in ky]
    modes = [np.linalg.eigh(matrix) for matrix in block]
    basis = block_diag(*(vectors for _, vectors in modes))
    energies = np.concatenate([values for values, _ in modes])
    d = np.diag(energies)
    shift = basis.conj().T @ np.kron(np.roll(np.eye(4), 1, axis=0), np.eye(2)) @ basis
    complex_vertex = (d @ shift+shift @ d)/2
    ward_error = d @ complex_vertex-complex_vertex @ d-(d @ d @ shift-shift @ d @ d)/2
    np.testing.assert_allclose(ward_error, 0, atol=1e-14)
    np.testing.assert_allclose(abs(complex_vertex[3, 1]), abs(np.sin(p)), rtol=2e-14)
    cosine = (shift+shift.conj().T)/2
    return d, cosine, (d @ cosine+cosine @ d)/2


def fock_lift(matrix, states):
    index = {state: i for i, state in enumerate(states)}
    result = np.zeros((len(states), len(states)), complex)
    for column, occupied in enumerate(states):
        for j, old in enumerate(occupied):
            remaining = occupied[:j]+occupied[j+1:]
            for new in range(len(matrix)):
                if new in remaining:
                    continue
                target = tuple(sorted(remaining+(new,)))
                sign = (-1)**(j+target.index(new))
                result[index[target], column] += sign*matrix[new, old]
    return result


def actual_motion(p):
    mass, omega, time = 1.3, 1.1, 1.7
    d, generator, vertex = seed_vertex(p)
    sea = (0, 2, 4, 6)
    states = list(combinations(range(8), 5))
    i0 = states.index(tuple(sorted(sea+(1,))))
    i1 = states.index(tuple(sorted(sea+(3,))))
    off = fock_lift(vertex, states)[i1, i0]
    amplitude = abs(off)
    start = np.zeros((len(states), 2), complex)
    start[i0, :] = 1/np.sqrt(2)
    start[i1, :] = np.array([1., -1.])*off/amplitude/np.sqrt(2)
    levels = 5
    creation = np.diag(np.sqrt(np.arange(1, levels)), -1)
    position = (creation+creation.T)/np.sqrt(2*mass*omega)
    positions, basis = np.linalg.eigh(position)
    oscillator = np.diag(omega*(np.arange(levels)+.5))
    starts = np.kron(start, np.eye(levels)[:, :1])
    readout = np.kron(np.eye(len(states)), position)

    def displacement(coupling):
        total = np.kron(np.eye(len(states)), oscillator).astype(complex)
        for b, v in zip(positions, basis.T):
            shape = expm(.5*np.tanh(coupling*b)*generator)
            total += np.kron(fock_lift(shape @ d @ shape, states), np.outer(v, v))
        evolved = expm_multiply(-1j*time*total, starts)
        measurements = np.sum(evolved.conj()*(readout @ evolved), axis=0).real
        return measurements[0]-measurements[1]

    increment = 1e-4
    slope = (displacement(increment)-displacement(-increment))/(2*increment)
    target = -abs(np.sin(p))*(1-np.cos(omega*time))/(mass*omega**2)
    np.testing.assert_allclose(slope, target, rtol=2e-7)
    return slope


def two_flavor_exchange(p_a, p_b):
    # Positive bands suffice for this connected entry: each flavor is changed once.
    mass, omega = 1.3, 1.1
    da, _, va = seed_vertex(p_a)
    db, _, vb = seed_vertex(p_b)
    positive = np.arange(1, 8, 2)
    va, vb = va[np.ix_(positive, positive)], vb[np.ix_(positive, positive)]
    energies = (np.diag(da)[positive, None]+np.diag(db)[None, positive]).ravel()
    linear = (np.kron(va, np.eye(4))+np.kron(np.eye(4), vb))/np.sqrt(2*mass*omega)
    initial, final = 1, 4
    intermediate = linear[:, initial]/(energies[initial]-energies-omega)
    amplitude = linear[final, :] @ intermediate
    expected = abs(np.sin(p_a)*np.sin(p_b))/(4*mass*omega**2)
    np.testing.assert_allclose(abs(amplitude), expected, rtol=2e-14)
    return abs(amplitude)


def continuum_spectrum(w, q):
    if w <= q:
        return 0.

    def shell(r):
        r_prime = w-r
        angle_dot = (r*r+r_prime*r_prime-q*q)/(2*r*r_prime)
        probability = (1-angle_dot)/2
        vertex_squared = (r_prime-r)**2 * probability/4
        return r*r_prime*vertex_squared/(4*np.pi**2*q)

    return quad(shell, (w-q)/2, (w+q)/2, epsabs=1e-15)[0]


def lattice_spectral_window(spacing, step=.065):
    # q=1, eight identical corner patches; the support of the window is below 2.25.
    # |sin(ap)|/a <= 2.25 restricts each component near its closest Weyl cone.
    points = np.arange(-3.5, 3.5, step)
    x = points[:, None, None]
    y = points[None, :, None]
    z = points[None, None, :]
    sx, sy, sz = [np.sin(spacing*k)/spacing for k in (x, y, z)]
    shifted = np.sin(spacing*(x+1))/spacing
    tang = sy*sy+sz*sz
    r, rp = np.sqrt(sx*sx+tang), np.sqrt(shifted*shifted+tang)
    overlap = (1-(sx*shifted+tang)/(r*rp))/2
    intensity = (rp-r)**2*overlap/4
    window = np.maximum(0, 1-((r+rp-1.8)/.45)**2)**4
    return 8*step**3*np.sum(intensity*window)/(2*np.pi)**3


if __name__ == '__main__':
    for frequency, q in ((1.2, 1.), (1.9, 1.), (5.3, 1.), (.9, .5)):
        np.testing.assert_allclose(continuum_spectrum(frequency, q), q**4/(480*np.pi**2),
                                   rtol=1e-12)
    integral = .45 * quad(lambda t: (1-t*t)**4, -1, 1)[0]
    reference = 8*integral/(480*np.pi**2)
    ratios = [lattice_spectral_window(a)/reference for a in (.4, .2, .1, .05)]
    assert abs(ratios[-1]-1) < .002
    print('lattice vacuum-spectrum ratio to eight continuum cones:',
          ', '.join(f'{ratio:.7f}' for ratio in ratios))
    p = 5*np.pi/24
    print('full quantum displacement slopes for opposed beam directions:',
          f'{actual_motion(p):.9f}, {actual_motion(-p):.9f}')
    print('two-particle exchange magnitudes for parallel and opposed beams:',
          f'{two_flavor_exchange(p, 3*p/5):.9f}, {two_flavor_exchange(p, -3*p/5):.9f}')
