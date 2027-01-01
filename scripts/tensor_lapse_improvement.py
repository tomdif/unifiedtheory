#!/usr/bin/env python3
"""Direct finite-spin test of a positive local lapse improvement and its meter."""
from itertools import product

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

from compact_tensor_constraint_audit import stencil_symbols
from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions


def test_scalar_symbol(length=5):
    evaluate = symbol_functions(stencil_symbols()[0])
    lapse = np.random.default_rng(531).normal(size=(length,) * 3)
    laplace = np.fft.fftn(lapse, norm="ortho")
    measured = predicted = 0.
    for index in product(range(length), repeat=3):
        q = 2 * np.pi * np.array(index) / length
        G, b, _, fast = evaluate(q)
        d = 2 * np.sin(q / 2)
        ell = d @ d
        tensor = np.outer(d, d) - ell * np.eye(3)
        pairs = [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0)]
        physical_row = np.array([tensor[i, j] * (1 if i == j else np.sqrt(2))
                                 for i, j in pairs])
        phase = np.array([np.exp(.5j * (q[i] + q[j])) for i, j in pairs])
        np.testing.assert_allclose(b[0] * phase, physical_row, atol=2e-13)
        np.testing.assert_allclose(b @ G, 0., atol=2e-13)
        normal = b.conj().T * laplace[index]
        np.testing.assert_allclose(fast @ normal, 2 * ell**2 * normal, atol=3e-12)
        measured += .5 * la.norm(normal)**2
        predicted += ell**2 * abs(laplace[index])**2
    np.testing.assert_allclose(measured, predicted)
    return measured


def test_spin_meter(capacity, d0=.30, zeta=.70):
    C = thin_carrier_constraint()
    b = C[-2:]
    fast, wave, states = finite_parent(capacity, C)
    ordered, lowering = finite_operators(12, 6, capacity, 2 * capacity)
    assert states == ordered
    dim = len(states)
    zero = sp.csr_matrix((dim, dim))
    identity = sp.eye(dim, format="csr")
    parity = sp.diags((-1.)**np.sum(states, axis=1))
    A = [sum((c * op for c, op in zip(row, lowering) if c), zero) for row in b]
    norm = sp.linalg.norm
    assert norm(sum(A, zero)) < 1e-13
    H = sp.csr_matrix(capacity**2 * fast + wave)
    assert norm(parity @ H @ parity - H) < 1e-12
    lapse = 1 + np.array([1., -1.]) / np.sqrt(2)
    normal = sum((n*(op+op.T) for n, op in zip(lapse, A)), zero) / np.sqrt(2)

    def density(op, signed_gain):
        plus, minus = op + d0 * identity, op - d0 * identity
        result = ((1 + signed_gain) * (plus.T @ plus)
                  + (1 - signed_gain) * (minus.T @ minus)) / 2
        expanded = op.T @ op + d0**2 * identity + signed_gain*d0*(op + op.T)
        assert norm(result - expanded) < 1e-12
        return result

    pos = [density(op, zeta) for op in A]
    neg = [density(op, -zeta) for op in A]
    assert norm(sum(pos, zero) - sum(neg, zero)) < 1e-13
    for plus, minus in zip(pos, neg):
        assert norm(parity @ plus @ parity - minus) < 1e-12
    read_plus, read_minus = [sum((n*v for n, v in zip(lapse, ports)), zero)
                             for ports in (pos, neg)]
    delta = read_plus - read_minus
    assert norm(delta - 2*np.sqrt(2)*zeta*d0*normal) < 1e-12
    fast_values, fast_vectors = la.eigh(fast)
    kernel = fast_vectors[:, abs(fast_values) < 1e-9]
    assert la.norm(kernel.T @ (normal @ kernel)) < 2e-11

    empty = np.zeros(dim)
    empty[states.index((0,)*12)] = 1.
    normal_state = normal @ empty
    one_particle = np.column_stack([op.T @ empty for op in lowering])
    np.testing.assert_allclose(one_particle.T @ one_particle, np.eye(12))
    np.testing.assert_allclose(normal_state, one_particle @ (b.T @ lapse) / np.sqrt(2))
    signed_read = [((op+op.T) @ empty) @ normal_state / np.sqrt(2) for op in lowering]
    np.testing.assert_allclose(signed_read, b.T @ lapse / 2, atol=1e-14)
    np.testing.assert_allclose(normal_state @ normal_state, 16.)
    np.testing.assert_allclose(fast @ normal_state, 32*normal_state, atol=1e-12)

    values, vectors = la.eigh(H.toarray(), subset_by_index=(0, 1))
    ground = vectors[:, 0]
    assert values[1] - values[0] > 1e-5
    assert abs(abs(ground @ (parity @ ground)) - 1.) < 5e-13
    np.testing.assert_allclose(la.norm(read_plus @ ground), la.norm(read_minus @ ground))
    comm = H @ delta - delta @ H
    measured = ground @ ((comm @ normal - normal @ comm) @ ground)
    probe = normal @ ground
    predicted = -4*np.sqrt(2)*zeta*d0 * (probe @ (H @ probe - values[0]*probe))
    np.testing.assert_allclose(measured, predicted, rtol=1e-12)
    assert measured < -1e-3
    return dim, kernel.shape[1], values[0], normal_state @ normal_state, measured


if __name__ == "__main__":
    print(f"5^3 scalar-meter norm squared {test_scalar_symbol():.9f}")
    print("capacity  dimension  kernel   native E0   empty meter^2   signed double commutator")
    for r in [1, 2]:
        size, kernel, e0, meter, response = test_spin_meter(r)
        print(f"{r:8d} {size:10d} {kernel:7d} {e0:11.7f} {meter:15.8f} {response:25.8f}")
