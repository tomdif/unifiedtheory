"""Column translations as an exact Abelian Gauss law on two Weyl momentum sectors."""

from itertools import product

import numpy as np
from scipy.linalg import expm

from tensor_weyl_ball_modular import PAULI


def shear_and_shift_ports():
    q, p = .44, .72
    for direction in (-1, 1):
        px = direction*np.sin(p)
        h1 = px*PAULI[0]-np.sin(q/2)*PAULI[1]
        h2 = px*PAULI[0]+np.sin(q/2)*PAULI[1]
        u = np.linalg.eigh(h1)[1][:, 1]
        v = np.linalg.eigh(h2)[1][:, 1]
        phase = np.vdot(v, u)/abs(np.vdot(v, u))
        cosine = abs(px)/np.hypot(px, np.sin(q/2))
        shear = np.vdot(v, px*PAULI[0] @ u)/phase
        shift = px*np.vdot(v, u)/phase
        translation = direction*p*np.vdot(v, u)/phase
        np.testing.assert_allclose(shear, abs(px), atol=1e-14)
        np.testing.assert_allclose(shift, direction*abs(px)*cosine, atol=1e-14)
        np.testing.assert_allclose(translation, direction*p*cosine, atol=1e-14)


def verify_onsite_classification():
    side, identity = 4, np.eye(2)
    sites = list(product(range(side), repeat=3))
    coefficients = (.5, -.8, 1.2)
    charges = {}
    for x in sites:
        charges[x] = .37*identity+sum(b*(-1)**(sum(x)-x[j])*sigma
                                      for j, (b, sigma) in enumerate(zip(coefficients, PAULI)))
    for x, charge in charges.items():
        for j, sigma in enumerate(PAULI):
            neighbour = list(x)
            neighbour[j] = (neighbour[j]+1) % side
            np.testing.assert_allclose(sigma @ charge @ sigma, charges[tuple(neighbour)])
    # For transfer q between two plane waves differing by q, the residual Fourier
    # coefficient is the zero momentum component. Every staggered term vanishes.
    np.testing.assert_allclose(sum(charges.values())/len(sites), .37*identity, atol=1e-14)


def check_angular_ports_and_boosts():
    # Complex transition matrices are measured before taking the paraxial limit.
    for angle in (.25, .8, 1.7):
        q = .23
        parallel = np.array([.61*np.cos(angle), .61*np.sin(angle), 0.])
        radius = np.linalg.norm(parallel)
        direction = parallel/radius
        other = np.array([0., 0., np.sin(q/2)])
        norm = np.hypot(radius, other[2])
        s1 = np.linalg.eigh(np.einsum('i,ijk->jk', parallel-other, PAULI))[1][:, 1]
        s2 = np.linalg.eigh(np.einsum('i,ijk->jk', parallel+other, PAULI))[1][:, 1]
        overlap = np.vdot(s2, s1)
        phase = overlap/abs(overlap)
        spin = np.array([np.vdot(s2, sigma @ s1)/phase for sigma in PAULI])
        np.testing.assert_allclose(spin.real, direction, atol=1e-14)
        np.testing.assert_allclose(spin.imag, -np.cross(other/norm, direction), atol=1e-14)
        np.testing.assert_allclose(overlap/phase, radius/norm, atol=1e-14)

    beams = np.array([[1., 1., 0.], [1., .5, np.sqrt(.75)]])
    speed = .4
    gamma = 1/np.sqrt(1-speed**2)
    boost = np.array([[gamma, -gamma*speed, 0.], [-gamma*speed, gamma, 0.], [0., 0., 1.]])

    def amplitude(states, angular):
        dot = (states[0, 1:] @ states[1, 1:])/(states[0, 0]*states[1, 0])
        return (states[0, 0]*states[1, 0])**2 * angular(dot)

    moved = beams @ boost.T
    einstein = lambda u: (1-u)**2
    translation = lambda u: u*(1-u)
    np.testing.assert_allclose(amplitude(moved, einstein), amplitude(beams, einstein))
    return amplitude(beams, translation), amplitude(moved, translation)


def physical_chain():
    # One +p and one -p particle (two Weyl spinor components at each column).
    # In this neutral sector every physical rotor E is exactly -1, 0 or +1.
    columns, p, coupling = 3, .43, .7
    single = list(product(range(columns), range(2)))
    matter = list(product(single, repeat=2))
    fluxes = list(product((-1, 0, 1), repeat=columns-1))
    states = list(product(matter, fluxes))
    lookup = {state: i for i, state in enumerate(states)}
    dimension = len(states)
    gauged = np.zeros((dimension, dimension), complex)
    charges = np.zeros((dimension, columns), int)
    chart = np.zeros((dimension, len(matter)))
    electrostatic = np.zeros(len(matter))

    def density(pair):
        q = np.zeros(columns, int)
        q[pair[0][0]] += 1
        q[pair[1][0]] -= 1
        return q

    for index, pair in enumerate(matter):
        field = tuple(np.cumsum(density(pair))[:-1])
        chart[lookup[(pair, field)], index] = 1
        electrostatic[index] = coupling*np.dot(field, field)/2
        assert np.dot(field, field) == abs(pair[0][0]-pair[1][0])

    for i, (pair, field) in enumerate(states):
        charges[i] = np.diff((0, *field, 0))-density(pair)
        gauged[i, i] = coupling*np.dot(field, field)/2
        for species, sign in enumerate((1, -1)):
            y, spin = pair[species]
            for step in (-1, 0, 1):
                new_y = y+step
                if not 0 <= new_y < columns:
                    continue
                new_flux = list(field)
                if step:
                    link = min(y, new_y)
                    new_flux[link] -= sign*step
                    if abs(new_flux[link]) > 1:
                        continue
                    coefficient = step*PAULI[1]/(2j)
                else:
                    coefficient = sign*np.sin(p)*PAULI[0]
                for new_spin in range(2):
                    moved = list(pair)
                    moved[species] = (new_y, new_spin)
                    j = lookup[(tuple(moved), tuple(new_flux))]
                    gauged[j, i] += coefficient[new_spin, spin]

    np.testing.assert_allclose(gauged, gauged.conj().T, atol=1e-14)
    for q in charges.T:
        np.testing.assert_allclose((q[:, None]-q[None, :])*gauged, 0, atol=1e-14)
    assert np.all((charges == 0).all(axis=1) == (chart.sum(axis=1) == 1))
    shift = np.diag(np.ones(columns-1), -1)
    y_hopping = np.kron((shift-shift.T)/(2j), PAULI[1])
    x_hopping = np.kron(np.eye(columns), np.sin(p)*PAULI[0])
    identity = np.eye(len(single))
    bare = np.kron(y_hopping+x_hopping, identity)+np.kron(identity, y_hopping-x_hopping)
    effective = bare+np.diag(electrostatic)
    intertwining_error = np.linalg.norm(gauged @ chart-chart @ effective, 2)
    np.testing.assert_allclose(intertwining_error, 0, atol=1e-13)
    time = 1.3
    evolution_error = np.linalg.norm(expm(-1j*time*gauged) @ chart -
                                     chart @ expm(-1j*time*effective), 2)
    assert evolution_error < 1e-13
    return dimension, len(matter), intertwining_error, evolution_error


if __name__ == '__main__':
    shear_and_shift_ports()
    verify_onsite_classification()
    before, after = check_angular_ports_and_boosts()
    print(f'speed-matched spatial translation residue across a transverse boost: '
          f'{before:.7f} -> {after:.7f}')
    size, reduced, h_error, u_error = physical_chain()
    print(f'{size} states, {reduced} neutral physical states, Hamiltonian intertwining '
          f'error {h_error:.2g}, full-time propagator error {u_error:.2g}')
