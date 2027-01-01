"""Recover the affine sampling frame from native TT residues and test its index action."""

from itertools import product

import numpy as np
import sympy as sp
from scipy.linalg import expm, null_space
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


BASIS = np.zeros((6, 3, 3))
for i in range(3):
    BASIS[i, i, i] = 1
for j, (u, v) in enumerate([(0, 1), (1, 2), (2, 0)], start=3):
    BASIS[j, u, v] = BASIS[j, v, u] = 1/np.sqrt(2)


def native_projector(symbol, q):
    columns = null_space(symbol(q)[2])
    assert columns.shape == (6, 2)
    return columns @ columns.conj().T


def records(symbol, side, modes, spatial, tilt):
    samples = []
    for m in modes:
        q = 2*np.pi*np.array(m)/side
        ell = np.sum(abs(np.expm1(1j*q))**2)
        omega = np.sqrt(ell + side**(-4))
        anchor = native_projector(symbol, q)/(2*omega)

        def correlator(t, x):
            return anchor * np.exp(1j*(q @ spatial @ x - omega*(t + tilt @ x)))

        samples.append((anchor, correlator(.25, np.zeros(3)),
                        [correlator(0., e) for e in np.eye(3)]))
    return samples


def decode(samples, reference_spring):
    design, observations, margins = [], [], []
    for anchor, later, adjacent in samples:
        tr = np.trace(anchor)
        omega = -np.angle(np.trace(later)/tr)/.25
        observed_p = np.array([np.angle(np.trace(sample)/tr) for sample in adjacent])
        projector = 2*anchor/tr
        direction = np.eye(3) - np.einsum("jab,jl,lcb->ac", BASIS, projector, BASIS)
        ell = omega**2-reference_spring
        magnitudes = 2*np.arcsin(np.sqrt(np.clip(ell*np.diag(direction).real/4, 0, 1)))
        candidates = []
        for signs in product([-1, 1], repeat=3):
            q = magnitudes * signs
            vector = np.expm1(1j*q)/np.sqrt(ell)
            err = np.linalg.norm(np.outer(vector, vector.conj()) - direction)
            candidates.append((err, q))
        candidates.sort(key=lambda pair: pair[0])
        best, q = candidates[0]
        assert best < 1e-11
        margins.append(candidates[1][0]-best)
        design.append([*q, -omega])
        observations.append(observed_p)
    assert np.linalg.matrix_rank(design) == 4
    fit = np.linalg.lstsq(design, observations, rcond=None)[0]
    return fit[:3], fit[3], np.linalg.cond(design), min(margins)


def check_spectral_recovery(symbol):
    side = 41
    # Integral unimodular spatial map samples actual lattice sites.
    # Time-tilt readings use a patch of the torus.
    spatial = np.array([[1, 1, 0], [0, 1, -1], [0, 0, 1]])
    tilt = np.array([.12, -.09, .07])
    modes = [[1, 2, 4], [-2, 3, 1], [3, -1, -2], [2, -3, 4],
             [4, 3, -2], [-1, -3, 2], [-3, 2, -1]]
    frame, tilt_out, condition, margin = decode(
        records(symbol, side, modes, spatial, tilt), side**(-4))
    metric = frame.T @ frame - np.outer(tilt_out, tilt_out)
    a = np.linalg.solve(frame.T, tilt_out)
    normal = np.r_[1., a]/np.sqrt(1-a@a)
    minkowski = np.diag([-1,1,1,1])
    tangents = np.vstack([tilt_out, frame])
    assert np.linalg.norm(metric - (spatial.T@spatial - np.outer(tilt, tilt))) < 5e-12
    assert np.linalg.norm(normal @ minkowski @ tangents) < 1e-12
    assert abs(normal @ minkowski @ normal + 1) < 1e-12
    error = max(np.linalg.norm(frame-spatial), np.linalg.norm(tilt-tilt_out))
    assert error < 1e-11 and margin > .01
    print(f"finite spin-wave chart inversion: frame/tilt error {error:.3g}, "
          f"direction-sign margin {margin:.4g}, design condition {condition:.4g}")


def check_frozen_trace(symbol):
    q = np.array([0., 0., .61])
    ell = np.sum(abs(np.expm1(1j*q))**2)
    spring = .013
    omega = np.sqrt(ell+spring)
    plus = np.array([1,-1,0,0,0,0])/np.sqrt(2)
    trace = np.array([1,1,0,0,0,0])/np.sqrt(2)
    cross = np.eye(6)[3]
    c = symbol(q)[2]
    np.testing.assert_allclose(c @ plus, 0, atol=1e-13)
    np.testing.assert_allclose(c @ cross, 0, atol=1e-13)
    np.testing.assert_allclose(c.conj().T @ c @ trace, 2*ell**2*trace, atol=1e-13)
    s = .23
    f = np.diag(np.exp([s,-s,0]))
    ambient = np.einsum("mij,ai,nab,bj->mn", BASIS, f, BASIS, f)
    reduced = np.array([plus,cross]) @ ambient @ np.array([plus,cross]).T
    reduced_p = np.array([plus,cross]) @ np.linalg.inv(ambient.T) @ np.array([plus,cross]).T
    canon = reduced @ reduced_p.T - np.eye(2)
    np.testing.assert_allclose(canon, np.diag([np.sinh(2*s)**2, 0]), atol=1e-13)

    # Independent finite Fock unitary for this one real plus/normal trace mode.
    count = 15
    b = np.diag(np.sqrt(np.arange(1, count)), 1)
    annihilator, normal = np.kron(b, np.eye(count)), np.kron(np.eye(count), b)
    qplus, pplus = (annihilator+annihilator.T)/np.sqrt(2*omega), (
        annihilator-annihilator.T)/(1j*np.sqrt(2/omega))
    qtrace, ptrace = (normal+normal.T)/np.sqrt(2), (normal-normal.T)/(1j*np.sqrt(2))
    generator = ptrace@qplus+pplus@qtrace
    vacuum = np.zeros(count**2)
    vacuum[0] = 1
    moved = expm(-2j*s*generator)@vacuum
    occupation = np.linalg.norm(normal@moved)**2
    predicted = np.sinh(2*s)**2*(omega+1/omega+2)/4
    assert abs(occupation-predicted) < 1e-8
    print(f"fixed TT commutator defect {canon[0,0]:.8f}, fast transverse trace occupation "
          f"{occupation:.8f}, finite Fock error {abs(occupation-predicted):.3g}")


def check_direction_independent_map():
    # In these integer coordinates Hzz=-Hxx-Hyy. A matrix preserves each
    # observed TT plane precisely when contraction * matrix * kernel is zero.
    rows = []
    directions = [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1)]
    ranks = []
    for x, y, z in directions:
        contraction = sp.Matrix([[x,0,y,z,0], [0,y,x,0,z], [-z,-z,0,x,y]])
        for polarization in contraction.nullspace():
            for row in contraction.tolist():
                rows.append([row[i]*polarization[j] for i in range(5) for j in range(5)])
        ranks.append(sp.Matrix(rows).rank())
    kernel = sp.Matrix(rows).nullspace()
    assert ranks == [6,12,18,23,24] and kernel == [sp.eye(5).reshape(25,1)]
    print("TT plane-preserver exact rational ranks:", *ranks)


def check_finite_spin_pair_gate():
    shear = .23
    errors, vacuum_exclusions = [], []
    for capacity in [16,40,96]:
        states = [(na, nb) for na in range(capacity+1) for nb in range(capacity+1-na)]
        index = {state:i for i, state in enumerate(states)}
        lowered = []
        for axis in range(2):
            rows, cols, entries = [], [], []
            for column, state in enumerate(states):
                n = state[axis]
                if n:
                    new = list(state)
                    new[axis] -= 1
                    rows.append(index[tuple(new)])
                    cols.append(column)
                    entries.append(np.sqrt(n*(capacity-sum(state)+1)/capacity))
            lowered.append(sparse.csr_matrix((entries, (rows,cols)), shape=(len(states),)*2))
        pair = lowered[0]@lowered[1]
        step = 2*shear*(pair.T-pair)
        vacuum = np.zeros(len(states))
        vacuum[index[0,0]] = 1
        moved = expm_multiply(step, vacuum)
        target = np.array([np.tanh(2*shear)**na/np.cosh(2*shear) if na == nb else 0.
                           for na, nb in states])
        omitted_tail = np.tanh(2*shear)**(2*(capacity//2+1))
        errors.append(np.sqrt(np.linalg.norm(moved-target)**2+omitted_tail))
        vacuum_exclusions.append(np.linalg.norm(lowered[1] @ expm_multiply(-step, vacuum)))
        returned = expm_multiply(-step, moved)
        assert np.linalg.norm(lowered[1] @ returned) < 1e-12
    assert all(later < earlier/1.8 for earlier, later in zip(errors, errors[1:]))
    assert abs(vacuum_exclusions[-1]-np.sinh(2*shear)) < .012
    print("native pair gate, R=16,40,96: oscillator state errors",
          *(f"{v:.4g}" for v in errors), "bare-vacuum row norm", f"{vacuum_exclusions[-1]:.7f}")


def check_periodic_lapse(symbol):
    # Start from h_+(z). The scalar transport along (sin x,-sin y,0) vanishes.
    # For the full tensor, ∂V contributes four sidebands to the two diagonal slots.
    normal, total = 0., 0.
    for axis in [0, 1]:
        for sign in [-1, 1]:
            m = np.array([0, 0, 3])
            m[axis] = sign
            q = 2*np.pi*m/61
            source = np.eye(6)[axis]/np.sqrt(2)
            projector = native_projector(symbol, q)
            leakage = np.linalg.norm((np.eye(6)-projector)@source)**2
            n2 = np.sin(q[axis]/2)**2/np.sum(np.sin(q/2)**2)
            assert abs(leakage - .5*(1-.5*(1-n2)**2)) < 1e-12
            normal += leakage
            total += source@source
    assert 1 < normal < total and abs(total-2) < 1e-12
    print(f"periodic shift from two lapse profiles: frozen-normal squared weight "
          f"{normal:.8f} of {total:.8f}")


if __name__ == "__main__":
    evaluator = symbol_functions(stencil_symbols()[0])
    check_spectral_recovery(evaluator)
    check_direction_independent_map()
    check_frozen_trace(evaluator)
    check_finite_spin_pair_gate()
    check_periodic_lapse(evaluator)
