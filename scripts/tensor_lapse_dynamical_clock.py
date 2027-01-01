#!/usr/bin/env python3
"""Signed static susceptibility of the positive two-domain spin lapse clock."""
import math

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
import scipy.sparse.linalg as sla

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def lowest(matrix):
    initial = np.random.default_rng(981).normal(size=matrix.shape[0])
    if matrix.shape[0] < 150:
        E, v = la.eigh(matrix.toarray(), subset_by_index=[0, 1])
    else:
        E, v = sla.eigsh(matrix, k=2, which="SA", v0=initial, tol=5e-13)
        order = np.argsort(E)
        E, v = E[order], v[:, order]
    assert E[1] - E[0] > 1e-6
    assert la.norm(matrix @ v[:, 0] - E[0]*v[:, 0]) < 2e-10
    return E[0], v[:, 0]


def clock_test(R, delta=1.25, d0=.3, lam=.6, gain=.7):
    C = thin_carrier_constraint()
    D, F, states = finite_parent(R, C)
    H = sp.csr_matrix(R**2 * D + F)
    n = len(states)
    identity = sp.eye(n, format="csr")
    parity = (-1.)**np.sum(states, axis=1)
    pjoint = np.r_[parity, -parity]
    order, lowering = finite_operators(12, 6, R, 2*R)
    assert order == states
    A = [sum((s*op for s, op in zip(row, lowering) if s), sp.csr_matrix(H.shape))
         for row in C[-2:]]
    m = np.array([1., -1.])/math.sqrt(2)
    X = sum(t*(a + a.T) for t, a in zip(m, A))/math.sqrt(2)
    g = R**2 * math.sqrt(2)*d0*lam*gain

    def local(a):
        plus, minus = a + d0*identity, a - d0*identity
        return ((1+gain)*(plus.T @ plus) + (1-gain)*(minus.T @ minus))/2

    measured_offdiag = R**2 * lam * sum(t*local(a) for t, a in zip(m, A))
    assert np.max(abs(lam*m)) < 1
    assert sla.norm(measured_offdiag - g*X) < 5e-13
    Zclock = sp.bmat([[None, identity], [identity, None]], format="csr")
    rod = sp.block_diag((X, X), format="csr")
    joint_rod = Zclock @ rod

    def block(coupling):
        return sp.bmat([[H, coupling*X], [coupling*X, H+delta*identity]], format="csr")

    E0, spin = lowest(H)
    energy, ground = lowest(block(g))
    middle, _ = lowest(block(g/2))
    flipped, flip_state = lowest(block(-g))
    assert energy < middle < E0
    np.testing.assert_allclose(energy, flipped, atol=1e-12)
    np.testing.assert_allclose(abs(ground @ (np.r_[parity, parity]*flip_state)), 1., atol=1e-12)
    psi, eta = np.split(ground, 2)
    resolvent_vector = sla.spsolve(H + (delta-energy)*identity, X @ psi)
    np.testing.assert_allclose(eta, -g*resolvent_vector, atol=3e-12)
    covariance = ground @ (joint_rod @ ground)
    np.testing.assert_allclose(covariance, -2*g*((X @ psi) @ resolvent_vector), atol=1e-12)
    assert g*covariance <= energy-E0 < 0

    def static_cross(coupling):
        Hjoint = block(coupling)
        base, vac = lowest(Hjoint)
        parity_sign = np.sign(vac @ (pjoint*vac))
        np.testing.assert_allclose(pjoint*vac, parity_sign*vac, atol=1e-10)
        opposite = pjoint != parity_sign
        shifted = Hjoint[opposite][:, opposite] - base*sp.eye(opposite.sum())
        return -2*(rod @ vac)[opposite] @ sla.spsolve(shifted, (Zclock @ vac)[opposite])

    spin_sign = np.sign(spin @ (parity*spin))
    opposite = parity != spin_sign
    probe = (X @ spin)[opposite]
    shifted = H[opposite][:, opposite] - E0*sp.eye(opposite.sum())
    susceptibility = 4/delta * (probe @ sla.spsolve(shifted, probe))
    small = .001
    mixed = (static_cross(small)-static_cross(-small))/(2*small)
    np.testing.assert_allclose(mixed, susceptibility, rtol=3e-5)
    if R == 1:
        # Four independent actual energy readings with separate rod and clock fields.
        h = .0007
        qr = sum(i*j*lowest(block(g)+i*h*rod+j*h*Zclock)[0]
                 for i in [-1, 1] for j in [-1, 1])/(4*h**2)
        np.testing.assert_allclose(qr, static_cross(g), rtol=2e-5)
    return g, E0-energy, covariance, susceptibility, mixed


if __name__ == "__main__":
    print("R    g             E(0)-E(g)    signed covariance    exact mixed slope  measured slope")
    for capacity in (1, 2):
        print(f"{capacity} " + " ".join(f"{v:16.9f}" for v in clock_test(capacity)))
