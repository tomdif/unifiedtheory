"""Microscopic constraint stencils and energy selection for a trace-ordered vacuum."""

from itertools import permutations, product

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh, expm_multiply
import sympy as sy
from scipy.optimize import minimize_scalar

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions


TRACE = sy.Matrix([1, 1, 1, 0, 0, 0])
METRIC = sy.diag(1, 1, 1, 2, 2, 2)
TRACE_PROJECTOR = TRACE * TRACE.T / 3
PAIRS = [(0, 1), (1, 2), (2, 0)]


def trace_stencils():
    phases, forward, _, _, _ = stencil_symbols()[0]
    centered = [(v-1/v)/2 for v in phases]
    gradient = sy.zeros(6, 3)
    for i in range(3):
        gradient[i, i] = 2*centered[i]
    for row, (i, j) in enumerate(PAIRS, start=3):
        gradient[row, i], gradient[row, j] = centered[j], centered[i]
    laplacian = sum(v*v for v in centered)
    curvature = sy.Matrix([[
        *[v*v-laplacian for v in centered],
        *[2*centered[i]*centered[j] for i, j in PAIRS]]])
    forward_laplacian = sum(2-v-1/v for v in phases)
    trace_free = (sy.eye(6)-TRACE_PROJECTOR)*forward
    return [(phases, gradient, curvature, None, None),
            (phases, trace_free, forward_laplacian*TRACE.T, None, None)]


def check_screens(stencils):
    reflection = 2*TRACE_PROJECTOR-sy.eye(6)
    for variant, symbols in enumerate(stencils):
        phases, gradient, scalar, _, _ = symbols
        assert (scalar*gradient).applyfunc(sy.expand).is_zero_matrix
        if variant == 1:
            assert reflection*gradient == -gradient
            assert scalar*reflection == scalar
        adjoint = gradient.xreplace({v: 1/v for v in phases}).T*METRIC
        rows = adjoint.col_join(scalar)
        # Trace belongs to the constraint row span as a Laurent-rational identity.
        if variant == 0:
            diff = sy.Matrix([[(v-1/v)/2 for v in phases]])
            lap = (diff*diff.T)[0]
            assert (scalar + diff*adjoint/2 + lap*TRACE.T).applyfunc(sy.expand).is_zero_matrix
            # Raw coordinates of ss^T for s_i=sin(k_i), with diff=i*s.
            ss = sy.Matrix([-d**2 for d in diff]+[-diff[i]*diff[j] for i, j in PAIRS])
            scalar_adjoint = METRIC.inv()*scalar.xreplace({v: 1/v for v in phases}).T
            mixing = (sy.eye(6)-TRACE_PROJECTOR)*(gradient*adjoint+scalar_adjoint*scalar)*TRACE
            expected = (4+2*lap)*(ss+lap*TRACE/3)
            assert (mixing-expected).applyfunc(sy.expand).is_zero_matrix
        else:
            assert scalar == sum(2-v-1/v for v in phases)*TRACE.T

        evaluate = symbol_functions(symbols)
        trace = np.array(TRACE, dtype=float).ravel()/np.sqrt(3)
        for vector in ((1, -2, 1), (1, 0, 0), (1, 2, 3)):
            k = np.array(vector)*0.32
            constraint = evaluate(k)[2]
            _, values, vh = np.linalg.svd(constraint, full_matrices=True)
            assert min(values) > 1e-5
            screen = vh[4:].conj().T
            assert np.linalg.norm(screen.conj().T @ trace) < 1e-13
            nu = 0.499
            d, e = 1-nu, 1-2*nu
            root = np.sqrt(d)*np.eye(6)+(np.sqrt(e)-np.sqrt(d))*np.outer(trace, trace)
            canonical = np.linalg.svd(constraint @ root, full_matrices=True)[2][4:].conj().T
            speeds = np.linalg.eigvalsh(canonical.conj().T @ (root @ root) @ canonical)
            assert np.allclose(speeds, [d, d], rtol=0, atol=5e-14)
        for corner in product([1, -1], repeat=3):
            rank = rows.subs(dict(zip(phases, corner))).rank()
            assert rank == (0 if variant == 0 or corner == (1, 1, 1) else 4)
    print("exact row identities, trace exclusion, and ranks at all eight zone corners verified")


def check_phase_selection():
    size = 73
    axis = 2*np.pi*np.arange(size)/size
    wave = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1)
    ell = 4*np.sum(np.sin(wave/2)**2, axis=-1)
    empty = 7+np.mean(np.sqrt(ell))
    b = empty+7/4
    critical = 4*b/3
    kappa = 45/4
    endpoint = empty+(3*kappa/4-b)/2
    for guard in [kappa, critical, 16.]:
        for nu in np.linspace(0, 0.5, 101):
            energy = empty+nu*(guard*(1-nu+nu**2)-b)
            at_half = empty+(3*guard/4-b)/2
            assert energy >= min(empty, at_half)-1e-13
    print(f"centered or trace-free stencil, L={size}: trace {endpoint:.8f}, empty {empty:.8f}, "
          f"coexistence guard {critical:.8f}")


def check_shear_cost():
    # The offset avoids the zero of the centered symbol in this quadrature.
    size = 40
    axis = 2*np.pi*(np.arange(size)+0.31)/size
    wave = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1)
    ell = 4*np.sum(np.sin(wave/2)**2, axis=-1)
    direction = np.sin(wave)
    direction /= np.linalg.norm(direction, axis=-1, keepdims=True)
    weight = (np.sqrt(ell)-1)**2/4
    kappa = 45/4
    beta = 35/4+np.mean(np.sqrt(ell))-3*kappa/4
    for shear in [np.diag([1., -1., 0.])/np.sqrt(2),
                  np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])/np.sqrt(2)]:
        vn = direction @ shear
        overlap = 1-2*np.sum(vn**2, axis=-1)+np.sum(vn*direction, axis=-1)**2/2
        assert np.min(overlap) >= -1e-13
        moment = np.mean(weight*overlap)
        predicted = np.sqrt(beta*moment/2)
        for tilt in [1e-3, 1e-4, 1e-5]:
            def cost(ratio):
                e = ratio*tilt
                nu, d = (1-e)/2, (1+e)/2
                return (kappa*nu*e**2/4+beta*e/2
                        +d*nu*tilt**2*np.mean(weight*overlap/(e+nu*tilt**2*overlap)))/tilt

            fit = minimize_scalar(cost, bounds=(1e-3, 8.), method="bounded")
            assert fit.success and abs(fit.fun-predicted) < 2*tilt
            assert abs(fit.x-np.sqrt(moment/(2*beta))) < 3*tilt
        print(f"one-sided shear cost per unit tilt: predicted {predicted:.8f}, minimized {fit.fun:.8f}")


def check_ground_response(stencils):
    # Quotient the cubic translations by x-y and y-z: all three shifts
    # translate one site of a 3-cycle. Keep all 7**3 spin configurations.
    length = 3
    states, annihilators = finite_operators(6*length, 6, 1, length)
    assert len(states) == 7**length
    zero = sp.csr_matrix((len(states), len(states)))
    positions = [(a+a.T)/np.sqrt(2) for a in annihilators]
    momenta = [(a-a.T)/np.sqrt(2) for a in annihilators]
    regulator = 0.4
    slow = sum(((regulator*q.T @ q+p.T @ p)/2 for q, p in zip(positions, momenta)), zero)
    for x, flavor in product(range(length), range(6)):
        delta = positions[6*((x+1) % length)+flavor]-positions[6*x+flavor]
        slow += 1.5*(delta.T @ delta)
    occupation = np.asarray(states).reshape(len(states), length, 6).sum(axis=2)
    slow += sp.diags(regulator*(2.5*occupation+occupation**3).sum(axis=1))
    axis = 2*np.pi*np.arange(length)/length
    e1 = np.array([1., -1., 0.])/np.sqrt(2)
    e2 = np.array([1., 1., -2.])/np.sqrt(6)
    polarizations = [(np.outer(e1, e1)-np.outer(e2, e2))/np.sqrt(2),
                     (np.outer(e1, e2)+np.outer(e2, e1))/np.sqrt(2)]
    probes = []
    for tensor in polarizations:
        coeff = np.r_[tensor.diagonal(), [np.sqrt(2)*tensor[i, j] for i, j in PAIRS]]
        probes.append(sum((np.exp(-1j*axis[1]*x)*coeff[a]*positions[6*x+a]/np.sqrt(length)
                           for x, a in product(range(length), range(6))), zero))
    for symbols in stencils:
        fast = zero.copy()
        evaluate = symbol_functions(symbols)
        for k in axis:
            for row in evaluate([k, k, k])[2]:
                check = sum((row[a]*np.exp(-1j*k*x)*annihilators[6*x+a]/np.sqrt(length)
                             for x, a in product(range(length), range(6))), zero)
                fast += check.conj().T @ check
        full = (fast+slow).toarray()
        assert np.max(np.abs(full.imag)) < 1e-12
        energies, vectors = la.eigh(full.real)
        ground = vectors[:, energies-energies[0] < 1e-9]
        amplitudes = np.stack([vectors.T @ (probe @ ground) for probe in probes], axis=-1)
        starts = np.r_[0, np.flatnonzero(np.diff(energies) > 1e-8)+1, len(energies)]
        largest_weight = largest_error = 0.
        for left, right in zip(starts[:-1], starts[1:]):
            band = amplitudes[left:right].reshape(-1, 2)
            weight = band.conj().T @ band/ground.shape[1]
            largest_weight = max(largest_weight, weight.trace().real/2)
            largest_error = max(largest_error, np.max(np.abs(weight-weight.trace()*np.eye(2)/2)))
        assert largest_weight > 0.1 and largest_error < 1e-11
        print(f"343-state vacuum: largest polarized line {largest_weight:.7f}, "
              f"maximum spectral tensor error {largest_error:.2e}")


def check_conditioned_three_shears(stencils):
    # A five-site translation quotient with x -> +1, y -> +2 and z -> 0.
    # The first and second Fourier modes have different transverse planes.
    size, cell_dim = 5, 7
    dimension = cell_dim**size
    zero = sp.csr_matrix((dimension, dimension))
    ann = []
    for x, a in product(range(size), range(6)):
        local = sp.csr_matrix(([1.], ([0], [a+1])), shape=(cell_dim, cell_dim))
        ann.append(sp.kron(sp.eye(cell_dim**x),
                           sp.kron(local, sp.eye(cell_dim**(size-x-1))), format="csr"))
    pos = [(b+b.T)/np.sqrt(2) for b in ann]
    mom = [(b-b.T)/np.sqrt(2) for b in ann]
    regulator = 0.4
    slow = sum(((regulator*q.T @ q+p.T @ p)/2+3.5*regulator*b.T @ b
                for q, p, b in zip(pos, mom, ann)), zero)
    for x, a, shift in product(range(size), range(6), [1, 2]):
        edge = pos[6*((x+shift) % size)+a]-pos[6*x+a]
        slow += (edge.T @ edge)/2
    frequencies = 2*np.pi*np.arange(size)/size
    wavevectors = [w*np.array([1., 2., 0.]) for w in frequencies]
    trace_order = sum((pos[6*x+a] for x, a in product(range(size), range(3))), zero)/(size*np.sqrt(6))

    reflection = 2*np.asarray(TRACE_PROJECTOR, dtype=float)-np.eye(6)
    cases = [("centered", stencils[0], eta) for eta in [1., 0., -1., 0.5]]
    cases.append(("trace-free", stencils[1], 1.))
    centered_observations = {}
    centered_energies = {}
    for name, symbols, eta in cases:
        evaluate = symbol_functions(symbols)
        stiffness = np.stack([evaluate(k)[3] for k in wavevectors])
        reflected = reflection @ stiffness @ reflection
        stiffness = ((1+eta)*stiffness+(1-eta)*reflected)/2
        kernel = np.fft.ifft(stiffness, axis=0)
        assert np.max(np.abs(kernel.imag)) < 1e-11
        full = slow.copy()
        for x, y, a, b in product(range(size), range(size), range(6), range(6)):
            factor = kernel[(x-y) % size, a, b].real
            if abs(factor) > 1e-12:
                full += factor*(ann[6*x+a].T @ ann[6*y+b])
        start = np.cos(0.013*np.arange(dimension))+.1
        levels, eigenvectors = eigsh(full, k=2, which="SA", v0=start, tol=1e-13)
        assert levels[1]-levels[0] > 1e-7
        vacuum = eigenvectors[:, 0]
        assert np.linalg.norm(full @ vacuum-levels[0]*vacuum) < 1e-10
        probes = []
        local_shears = []
        for p in [1, -2]:
            k = wavevectors[p]
            # Project a fixed z strain into this model's own soft plane.
            basis = la.null_space(evaluate(k)[2])
            seed = np.array([0., 0., 1., 0., 0., 0.])
            shear = basis @ (basis.conj().T @ seed)
            shear /= np.linalg.norm(shear)
            local = [sum((shear[a].conj()*pos[6*x+a] for a in range(6)), zero) for x in range(size)]
            local_shears.append(local)
            probes.append(sum((np.exp(-1j*frequencies[p]*x)*b for x, b in enumerate(local)), zero)/np.sqrt(size))
        first, second = probes

        def third_moment(state):
            f = first @ state
            total = first @ (first @ (second @ state))
            total += first @ (second @ f)+second @ (first @ f)
            return np.vdot(state, total)/(3*np.vdot(state, state))

        plus = third_moment(vacuum+2*(trace_order @ vacuum))
        minus = third_moment(vacuum-2*(trace_order @ vacuum))
        assert abs(plus+minus) < 2e-12 and abs(third_moment(vacuum)) < 2e-12

        # Remove all contacts, including contact with the trace insertion.
        # Translation invariance places its site at zero. Subtract all three
        # pair contractions before taking the momentum sum on distinct sites.
        trace_zero = sum(pos[:3], zero)/np.sqrt(3)
        trace_vector = trace_zero @ vacuum
        connected = 0j
        for x, y, z in permutations(range(1, size), 3):
            b, c, d = local_shears[0][x], local_shears[0][y], local_shears[1][z]
            vb, vc, vd = b @ vacuum, c @ vacuum, d @ vacuum
            bra_b, bra_c = b.conj().T @ vacuum, c.conj().T @ vacuum
            fourth = np.vdot(b.conj().T @ trace_vector, c @ vd)
            fourth -= np.vdot(trace_vector, vb)*np.vdot(bra_c, vd)
            fourth -= np.vdot(trace_vector, vc)*np.vdot(bra_b, vd)
            fourth -= np.vdot(trace_vector, vd)*np.vdot(bra_b, vc)
            connected += np.exp(-1j*frequencies[1]*(x+y-2*z))*fourth/size
        # Second derivative in a genuine unitary shear kick, using exact
        # derivatives at zero kick. Subtract the instantaneous response.
        pulse = (first+first.conj().T)/np.sqrt(2)
        readout = (second+second.conj().T)/np.sqrt(2)
        prepared = vacuum+2*(trace_order @ vacuum)
        prepared /= np.linalg.norm(prepared)
        kicked = pulse @ prepared
        inputs = np.column_stack((prepared, kicked, pulse @ kicked))

        def kick_response(columns):
            state, first_kick, second_kick = columns.T
            return 2*(np.vdot(first_kick, readout @ first_kick)
                      -np.vdot(second_kick, readout @ state)).real

        evolution = -0.37j*full
        evolved = expm_multiply(evolution, inputs, traceA=evolution.diagonal().sum())
        retarded_change = kick_response(evolved)-kick_response(inputs)
        if name == "centered" and eta == 1.:
            strength = 0.002
            preparations = np.column_stack([
                expm_multiply(-1j*s*pulse, prepared, traceA=0.)
                for s in [-strength, 0., strength]])
            outputs = expm_multiply(evolution, preparations, traceA=evolution.diagonal().sum())
            changes = [np.vdot(v, readout @ v).real-np.vdot(u, readout @ u).real
                       for u, v in zip(preparations.T, outputs.T)]
            finite_difference = (changes[0]-2*changes[1]+changes[2])/strength**2
            assert abs(finite_difference-retarded_change) < 1e-6
        observations = np.array([plus.real, connected.real, retarded_change])
        if name == "centered":
            centered_observations[eta] = observations
            centered_energies[eta] = levels[0]
        if name == "trace-free" or eta == 0.:
            assert max(abs(plus), abs(connected), abs(retarded_change)) < 2e-12
        elif abs(eta) == 1.:
            assert np.all(np.abs(observations) > [0.009, 0.002, 0.011])
        print(f"five sites, {name}, eta={eta:+.1f}: sign-filtered three-shear moment "
              f"{plus.real:+.10e}; four distinct sites, connected {connected.real:+.10e}; "
              f"kick response change {retarded_change:+.10e}; first gap {levels[1]-levels[0]:.6f}")
    assert np.max(np.abs(centered_observations[-1.]+centered_observations[1.])) < 2e-12
    assert abs(centered_energies[1.]-centered_energies[-1.]) < 2e-12
    assert centered_energies[1.] < centered_energies[0.5] < centered_energies[0.]
    print(f"five-site vacuum energy lowering at full mixing: {centered_energies[0.]-centered_energies[1.]:.9f}")


if __name__ == "__main__":
    stencils = trace_stencils()
    check_screens(stencils)
    check_phase_selection()
    check_shear_cost()
    check_ground_response(stencils)
    check_conditioned_three_shears(stencils)
