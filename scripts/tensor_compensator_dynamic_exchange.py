"""Dynamic massive vector exchange with *actual* lattice momentum-density transitions."""

import numpy as np
from scipy.linalg import eigh


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def mode(k, band=1):
    d, v = eigh(np.einsum("j,jab->ab", np.sin(k), PAULI))
    return d[band], v[:,band]


def transition(k, q, index, band_in=1, band_out=1):
    a, initial = mode(k, band_in)
    b, final = mode(k+q, band_out)
    density_vertex = (np.sin(k[index])+np.sin((k+q)[index]))/2
    density = density_vertex*np.vdot(final, initial)
    flow = np.array([np.vdot(final, s @ initial) for s in PAULI])
    flow *= density_vertex*np.cos(k+q/2)
    return b-a, density, flow


def potential_matrix(q, omega, mass, speed):
    # Quadratic Lagrangian on phi, A in canonical convention [A,E]=i.
    square = np.dot(q, q)
    spatial = ((omega**2-speed**2*(square+mass**2))*np.eye(3)
               +speed**2*np.outer(q, q))
    return np.block([[np.array([[square+mass**2]]), -omega*q[None, :]],
                     [-omega*q[:,None], spatial]])


def check_dynamic():
    rng = np.random.default_rng(129)
    worst_ward = 0
    for _ in range(32):
        k, q = rng.normal(size=(2, 3))*.6
        qhat = 2*np.sin(q/2)
        for a, b in ((0, 0), (0, 1), (1, 1)):
            for index in range(3):
                omega, density, flow = transition(k,q,index,a,b)
                worst_ward = max(worst_ward, abs(omega*density-qhat @ flow))
    assert worst_ward < 3e-14
    q = np.array([.29, 0, 0])
    qhat = 2*np.sin(q/2)
    p_a, p_b = np.array([.42, .37, .19]), np.array([.42, -.37, -.19])
    speed = 1.14
    largest = 0
    bare = []
    physical = []
    for mass in (.4, .12, .04, .012):
        actual = 0
        bare_sum = 0
        for j in range(3):
            omega, rho_a, cur_a = transition(p_a,q,j)
            other, rho_b, cur_b = transition(p_b,q,j)
            assert np.isclose(omega,other)
            normal = np.dot(qhat,qhat)+mass**2-omega**2/speed**2
            matrix = potential_matrix(qhat,omega,mass,speed)
            src_a, src_b = np.r_[rho_a,-cur_a], np.r_[rho_b,-cur_b]
            value = np.vdot(src_a, np.linalg.solve(matrix,src_b))
            comparison = (rho_a.conj()*rho_b-np.vdot(cur_a,cur_b)/speed**2)/normal
            largest = max(largest, abs(value-comparison))
            actual += value
            bare_sum += rho_a.conj()*rho_b*np.linalg.inv(matrix)[0,0]
        bare.append(abs(bare_sum))
        physical.append(abs(actual))
    assert largest < 2.e-11
    assert bare[-1] > 700*bare[0] and physical[-1] < 10*physical[0]
    mass = .18
    zero = np.linalg.inv(potential_matrix(qhat,speed*mass,mass,speed))[0,0]
    assert abs(zero) < 2e-13
    print(f"Ward residual {worst_ward:.3g}; dynamical propagator residual {largest:.3g}; "
          f"bare numerator zero {zero:.2g}")
    print(f"Decreasing mass at on-shell transfer: density-only {np.round(bare,6)}, "
          f"conserved completion {np.round(physical,6)}")


def check_six_beam_bound():
    rng = np.random.default_rng(173)
    rays = np.r_[np.eye(3), -np.eye(3)]
    cosines = rays @ rays.T
    perp = cosines == 0
    assert np.sum(perp) == 24
    for _ in range(32):
        scalar = rng.normal(size=(6, 5))
        baseline = rng.normal(size=4)
        vector = baseline + rays @ rng.normal(size=(3, 4))
        residual = -(scalar @ scalar.T)+(1-cosines)*(vector @ vector.T)
        measured = np.mean(residual[perp])-np.mean(np.diag(residual))
        differences = scalar[:,None,:]-scalar[None,:,:]
        predicted = baseline @ baseline + .5*np.mean(np.sum(differences[perp]**2,axis=1))
        assert np.isclose(measured,predicted) and measured >= 0
    einstein = -(1-cosines)**2
    delta = np.mean(einstein[perp])-np.mean(np.diag(einstein))
    assert delta == -1
    print("Six-axis test: exact positive-square identity; Einstein difference -1.")


if __name__ == "__main__":
    check_dynamic()
    check_six_beam_bound()
