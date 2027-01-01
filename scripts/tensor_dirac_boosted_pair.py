"""Threshold form factors of a Ricci-coupled Dirac field and an onsite flavor drive."""

import numpy as np

from tensor_dirac_density_gradient import dirac_matrices


def transition(positive_hamiltonian, negative_hamiltonian, source):
    ep, pos = np.linalg.eigh(positive_hamiltonian)
    en, neg = np.linalg.eigh(negative_hamiltonian)
    midpoint = len(ep) // 2
    positive = pos[:, midpoint:midpoint+2]
    negative = neg[:, midpoint-2:midpoint]
    return ep[midpoint:midpoint+2], en[midpoint-2:midpoint], positive.conj().T @ source @ negative


def check_ricci_vertex():
    m, coupling, k = 1., .071, .0001
    ax, ay, az, beta = dirac_matrices()
    # A plus shear acting on relative momentum in x probes alpha_x;
    # a cross shear on the same pair probes alpha_y.
    for polarization in (ax, ay):
        values = []
        for longitudinal in (0., .16, .55, 1.1):
            positive = beta*m + k*ax + longitudinal*az
            negative = beta*m + k*ax - longitudinal*az
            ep, en, bare = transition(positive, negative, polarization*k)
            energy = (ep[0]-en[0])/2
            invariant = (2*energy)**2 - 4*longitudinal**2
            np.testing.assert_allclose(invariant, 4*(m*m+k*k), rtol=2e-14)
            dressed = (1-coupling*invariant)*bare
            values.append(energy * np.linalg.norm(dressed) / (np.sqrt(2)*k))
        np.testing.assert_allclose(values, np.full(len(values), values[0]), rtol=1e-13)
        np.testing.assert_allclose(values[0]/m, 1-4*coupling*m*m, rtol=3e-8)
    print("Ricci-dressed plus and cross spin-summed rest-frame coefficient", 1-4*coupling*m*m)


def check_connected_model():
    alpha = dirac_matrices()
    c, d, t, m, heavy, y = .8, .3, 1., 1., 8., 2.4
    cz = np.sqrt(c*c + 2*m*d*d*(m+heavy)/((m+heavy)**2-y*y))
    flip = np.array([[0, 1.], [1., 0.]])
    x1 = np.kron(flip, np.eye(2))
    x2 = np.kron(np.eye(2), flip)
    mixing = np.zeros((4, 4))
    mixing[1, 2] = mixing[2, 1] = 1
    identity = np.eye(4)
    mass = np.kron(alpha[3], np.diag([m, heavy, heavy, heavy])) + y*np.kron(identity, mixing)
    hopz = np.kron(alpha[2], identity)
    source = t*np.kron(identity, x2)
    minus = (heavy-m)**2 - y*y
    plus = (heavy+m)**2 - y*y
    k = .0001
    for direction in [0, 1]:
        sign = 1 if direction == 0 else -1
        hop = np.kron(alpha[direction], c*identity + sign*d*x1)
        b0 = 2*t*d*y/plus
        values = []
        for z in (0., .25, .5, 1.):
            energy = np.hypot(m, z)
            positive = mass + k*hop + z*hopz
            negative = mass + k*hop - z*hopz
            ep, en, matrix = transition(positive, negative, source)
            np.testing.assert_allclose(ep, energy, atol=2e-8)
            np.testing.assert_allclose(en, -energy, atol=2e-8)
            spin_sum = energy * np.linalg.norm(matrix) / (np.sqrt(2)*k*m*b0)
            ratio = (1 - 2*(heavy-m)*z*z/(m*minus)) / (1 - 4*y*y*z*z/(plus*minus))
            np.testing.assert_allclose(spin_sum, abs(ratio), rtol=2e-7)
            values.append(spin_sum)
        print("local-source amplitude ratios, axis", "xy"[direction], "at c_z K=0,.25,.5,1:",
              *(f"{value:.8f}" for value in values))
        assert values[-1] < .75
        zero = np.sqrt(m*minus/(2*(heavy-m)))
        crossing = np.sqrt(minus*plus)/(2*y)
        assert zero < crossing
        ep, en, suppressed = transition(mass + k*hop + zero*hopz,
                                        mass + k*hop - zero*hopz, source)
        energy = np.hypot(m, zero)
        np.testing.assert_allclose((ep-en)**2 - 4*zero**2, 4*m**2, atol=1e-7)
        zero_ratio = energy*np.linalg.norm(suppressed)/(np.sqrt(2)*k*m*b0)
        assert zero_ratio < 4e-8
        print(f"boost zero at {zero:.8f}, ratio {zero_ratio:.3g}, crossing at {crossing:.8f}")
    # A local two-derivative change to the *source*, spatial in the laboratory
    # frame, could independently affect the z² coefficient.
    derivative = -2*(heavy-m)/(m*minus) + 4*y*y/(plus*minus)
    assert derivative < 0
    print("normalized signed curvature in z² at zero boost", derivative, "c_z", cz)


if __name__ == "__main__":
    check_ricci_vertex()
    check_connected_model()
