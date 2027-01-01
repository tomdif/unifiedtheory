"""Native clock commutators and conserved-stress exchange on a homogeneous shear."""

from itertools import product
from collections import defaultdict

import numpy as np
import sympy as sy
from scipy import sparse
from scipy.linalg import null_space
from scipy.sparse.linalg import eigsh, norm

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions
from tensor_dense_spin_vacuum import occupation_distribution
from tensor_vacuum_exchange import lattice_source, tt


def check_sheared_spin_clocks(symbols):
    # Four actual R=1 active blocks, periodic on a 2 x 2 x 1 carrier.
    shape = (2, 2, 1)
    sites = list(product(*(range(n) for n in shape)))
    dimension = 7**len(sites)
    zero = sparse.csr_matrix((dimension, dimension))
    identity = sparse.eye(7, format="csr")
    flavor_swap = [0, 2, 1, 3, 4, 6, 5]

    def embed(site, operator):
        result = sparse.csr_matrix([[1.]])
        for cell in sites:
            result = sparse.kron(result, operator if cell == site else identity, format="csr")
        return result

    def moved(site, offset):
        return tuple((x+d) % n for x, d, n in zip(site, offset, shape))

    lowering, q, p2 = {}, {}, {}
    for x in sites:
        for a in range(6):
            b = embed(x, sparse.csr_matrix(([1.], ([0], [a+1])), shape=(7, 7)))
            lowering[x, a] = b
            q[x, a] = (b+b.T)/np.sqrt(2)
            p2[x, a] = -(b-b.T) @ (b-b.T)/2

    _, _, _, gradients, scalar = symbols
    weights = [1., 1., 1., np.sqrt(2), np.sqrt(2), np.sqrt(2)]
    regulator = 0.2
    energies = {}
    for x in sites:
        rows = [zero.copy() for _ in range(4)]
        for a, vector, d, coefficient in gradients:
            rows[vector] += coefficient*weights[a]*lowering[moved(x, -np.array(d)), a]
        for _, a, d, coefficient in scalar:
            rows[3] += coefficient/weights[a]*lowering[moved(x, d), a]
        energy = sum((row.T @ row for row in rows), zero)
        occupation = embed(x, sparse.diags([0.] + [1.]*6))
        energy += (5/2 + 1)*regulator*occupation  # N cubed equals N in this block
        for a in range(6):
            energy += (p2[x, a] + regulator*(q[x, a] @ q[x, a]))/2
            for direction in np.eye(3, dtype=int):
                difference = q[moved(x, direction), a] - q[x, a]
                energy += difference @ difference/2
        energies[x] = energy

    configurations = np.array(list(product(range(7), repeat=len(sites))))
    swapped_sites = [sites.index((y, x, z)) for x, y, z in sites]
    transformed = np.array(flavor_swap)[configurations[:, swapped_sites]]
    images = np.ravel_multi_index(transformed.T, [7]*len(sites))
    signs = (-1.)**np.count_nonzero(configurations, axis=1)
    symmetry = sparse.csr_matrix((signs, (images, np.arange(dimension))), shape=zero.shape)
    hamiltonian = sum(energies.values(), zero)
    shear = sum((q[x, 0]-q[x, 1] for x in sites), zero)/np.sqrt(2)
    metric = transition_metric()
    scalar_profile = dict(zip(sites, [0.2, -0.3, 1.1, 0.6]))

    def matter_potential(x):
        gradient = np.array([scalar_profile[moved(x, d)]-scalar_profile[x] for d in np.eye(3, dtype=int)])
        return embed(x, np.einsum("i,ijab,j->ab", gradient, metric, gradient)/2)

    left, right = (0, 0, 0), (1, 0, 0)
    potential_l, potential_r = matter_potential(left), matter_potential(right)
    mixed = (energies[left] @ potential_r - potential_r @ energies[left]
             - energies[right] @ potential_l + potential_l @ energies[right])
    for x, y, z in sites:
        assert norm(symmetry @ energies[x, y, z] - energies[y, x, z] @ symmetry) < 2e-12
    assert norm(symmetry @ shear - shear @ symmetry) < 1e-13

    rng = np.random.default_rng(847)
    for field in [0., 1.5, -1.5]:
        prepared = hamiltonian - field*shear
        values, vectors = eigsh(prepared, k=2, which="SA", tol=1e-12, v0=rng.normal(size=dimension))
        assert values[1] - values[0] > 1e-4
        state = vectors[:, 0]
        assert np.linalg.norm(prepared @ state - values[0]*state) < 3e-11
        assert abs(abs(state @ (symmetry @ state)) - 1) < 2e-12
        order = state @ (shear @ state)/len(sites)
        reference = energies[0, 0, 0]
        signals = []
        for neighbor in [(1, 0, 0), (0, 1, 0)]:
            pulse = energies[neighbor]
            signals.append(np.linalg.norm(reference @ (pulse @ state) - pulse @ (reference @ state)))
        assert abs(signals[0] - signals[1]) < 3e-10 and min(signals) > 1e-4
        if field == 0:
            assert abs(order) < 1e-10
        else:
            assert field*order > 0.01
        print(f"field {field:+.1f}  shear/site {order:+.8f}  "
              f"bare clock commutator norms {signals[0]:.8f} {signals[1]:.8f}")
        defect = np.linalg.norm(mixed @ state)
        assert defect > 0.1
        print(f"  mixed clock commutator on scalar profile {defect:.8f}")


def check_seven_stresses(symbols):
    # The averaged quartic numerator is quadratic in the squared slope.
    a, b = sy.symbols("a b", positive=True)
    squares = [0, 1, 4, 9]
    weights = [-10, 15, -6, 1]
    for power in range(3):
        assert sum(w*x**power for w, x in zip(weights, squares)) == 0
    signal = sum(w*(1+x)**3/(a+b*x) for w, x in zip(weights, squares))
    expected = 360*(a-b)**3/(a*(a+b)*(a+4*b)*(a+9*b))
    assert sy.factor(signal-expected) == 0
    gr_value = signal.subs({a: sy.Rational(1, 2), b: 2})
    assert gr_value == -sy.Rational(3888, 629)

    evaluate = symbol_functions(symbols)
    tensor = np.array([[0.4, 0.13, -0.28], [0.13, -0.9, 0.7], [-0.28, 0.7, 0.23]])
    force = np.r_[np.diag(tensor), np.sqrt(2)*tensor[[0, 1, 2], [1, 2, 0]]]
    previous = np.inf
    for length in [32, 128, 512, 2048]:
        measured, limiting = 0., 0.
        for slope, weight in enumerate(weights):
            lattice_pair, continuum_pair = [], []
            for y in {-slope, slope}:
                mode = np.array([1, y, 0])
                wave = 2*np.pi*mode/length
                response = lattice_source(evaluate, wave, length**3, 45/(4*length**3), force)
                lattice_pair.append((2*np.pi/length)**2 * np.vdot(force, response).real)
                continuum_pair.append(np.linalg.norm(tt(tensor, mode))**2/(mode @ mode))
            scale = weight*(1+slope**2)**3
            measured += scale*np.mean(lattice_pair)
            limiting += scale*np.mean(continuum_pair)
        assert abs(limiting) < 3e-13 and abs(measured) < previous
        previous = abs(measured)
        print(f"L={length:4d}  seven-stress signal {measured:+.8f}  anisotropic target {float(gr_value):+.8f}")
    assert previous < 0.002


def tensor_flavors(tensor):
    return np.r_[np.diag(tensor), np.sqrt(2)*tensor[[0, 1, 2], [1, 2, 0]]]


def transition_metric():
    axes = np.eye(3)
    transitions = np.zeros((3, 3, 7, 7))
    for i, row in enumerate(axes):
        for a, column in enumerate(axes):
            channels = tensor_flavors((np.outer(row, column) + np.outer(column, row))/2)
            transitions[i, a, 0, 1:] = channels
            transitions[i, a, 1:, 0] = channels
    metric = np.zeros((3, 3, 7, 7))
    for i, j in product(range(3), repeat=2):
        gram = sum(left @ right for left, right in zip(transitions[i], transitions[j]))
        metric[i, j] = (gram + gram.T)/2
    return metric


def check_transition_readout(metric):
    shear = np.diag([1., -1., 0.])/np.sqrt(2)
    trace = np.eye(3)/np.sqrt(3)
    for sign in [-1, 1]:
        background = 0.32*trace + sign*0.08*shear
        radius = np.linalg.norm(background)
        direction = background/radius
        fraction = (1-np.sqrt(1-4*radius**2))/2
        expected = 2*(1-fraction)*np.eye(3) + fraction*(direction @ direction)
        n, distribution = occupation_distribution(20000, radius)
        occupation = distribution @ n / 20000
        density = np.zeros((7, 7))
        density[0, 0] = 1-occupation
        density[1:, 1:] = occupation*np.outer(tensor_flavors(direction), tensor_flavors(direction))
        # Only the diagonal blocks of the one-cell reduced state enter these operators.
        measured = np.einsum("ijab,ba->ij", metric, density)
        assert np.linalg.norm(measured-expected) < 3e-5
        assert sign*(measured[0, 0]-measured[1, 1]) > 0.04
        print(f"spin transition clock: shear {sign*0.08:+.2f}, "
              f"inverse metric {measured[0, 0]:.8f} {measured[1, 1]:.8f} {measured[2, 2]:.8f}")


def check_quantum_clock_bracket(metric):
    # One fluctuating seven-level spin and three fixed reference cells.
    # The input scalar occupations are <=1. Two quadratic operations stay
    # below the top of the oscillator basis, so no cutoff CCR is used.
    levels = 7
    ladder = sparse.diags(np.sqrt(np.arange(1, levels)), 1, shape=(levels, levels))
    position, momentum = (ladder + ladder.T)/np.sqrt(2), (ladder - ladder.T)/(1j*np.sqrt(2))
    nodes = list(product(range(2), repeat=2))
    scalar_identity = sparse.eye(levels, format="csr")
    spin_identity = sparse.eye(7, format="csr")

    def scalar_op(node, operator):
        out = spin_identity
        for at in nodes:
            out = sparse.kron(out, operator if at == node else scalar_identity, format="csr")
        return out

    phi = {x: scalar_op(x, position) for x in nodes}
    pi_op = {x: scalar_op(x, momentum) for x in nodes}
    spin_space = sparse.eye(levels**4, format="csr")
    inverse = {}
    for x in nodes:
        for i, j in product(range(2), repeat=2):
            local = metric[i, j] if x == (0, 0) else (1.+0.2*i if i == j else 0.1)*spin_identity
            inverse[x, i, j] = sparse.kron(local, spin_space, format="csr")
    assert norm(sparse.csr_matrix(metric[0, 0] @ metric[0, 1] - metric[0, 1] @ metric[0, 0])) > 0.1

    def neighbor(x, i):
        y = list(x)
        y[i] = (y[i]+1) % 2
        return tuple(y)

    gradient = {(x, i): phi[neighbor(x, i)]-phi[x] for x in nodes for i in range(2)}
    flux = {(x, i): sum(inverse[x, i, j] @ gradient[x, j] for j in range(2))
            for x in nodes for i in range(2)}
    clock = {x: (pi_op[x] @ pi_op[x] + sum(gradient[x, i] @ flux[x, i] for i in range(2)))/2
             for x in nodes}
    n = dict(zip(nodes, [1., 0.6, -0.4, 0.2]))
    m = dict(zip(nodes, [-0.3, 0.5, 0.9, 0.1]))
    first = sum(n[x]*clock[x] for x in nodes)
    second = sum(m[x]*clock[x] for x in nodes)
    seed = np.zeros(first.shape[0], dtype=complex)
    indices = [np.ravel_multi_index(state, (7,) + (levels,)*4)
               for state in product(range(7), *([range(2)]*4))]
    rng = np.random.default_rng(911)
    seed[indices] = rng.normal(size=len(indices)) + 1j*rng.normal(size=len(indices))
    seed /= np.linalg.norm(seed)
    observed = (first @ (second @ seed) - second @ (first @ seed))/1j
    shift = np.zeros_like(seed)
    for x in nodes:
        terms = []
        for i in range(2):
            previous = neighbor(x, i)  # on this periodic side-two carrier
            terms.append((m[x]*n[previous]-n[x]*m[previous])*flux[previous, i])
        velocity = sum(terms)
        shift += (pi_op[x] @ (velocity @ seed) + velocity @ (pi_op[x] @ seed))/2
    error = np.linalg.norm(shift - observed)
    assert np.linalg.norm(shift) > 0.8 and error < 3e-14
    print(f"operator-valued scalar clock bracket: shift norm {np.linalg.norm(shift):.8f}, error {error:.3g}")


def check_deformed_constraints(symbols):
    evaluate = symbol_functions(symbols)
    rng = np.random.default_rng(191)
    fraction = 0.2
    d = 1-fraction
    direction = tensor_flavors(np.diag([1., -1., 0.])/np.sqrt(2))
    spin_form = (np.eye(6) + fraction/(1-2*fraction)*np.outer(direction, direction))/d
    # A quadratic holomorphic change has a real Jacobian at a real point.
    # Integrability of that Jacobian away from the test point is not needed.
    for _ in range(32):
        wave = rng.uniform(-2, 2, size=3)
        jacobian = np.eye(6) + 0.15*rng.normal(size=(6, 6))
        modes = null_space(evaluate(wave)[2] @ jacobian)
        pulled_back = modes.conj().T @ spin_form @ modes
        speeds = 1/np.linalg.eigvalsh(pulled_back)
        assert modes.shape == (6, 2) and abs(speeds[0]-d) < 2e-14
    tide = np.diag([1., -1., 0.])/np.sqrt(2)
    oblique = np.array([1., 0., 1.])/np.sqrt(2)
    radius = 0.32
    rate_defect = 2*radius/np.sqrt(3) * (tt(tide, oblique) - tide)
    reading = oblique @ rate_defect @ oblique
    assert abs(reading + radius/np.sqrt(6)) < 1e-14
    print(f"32 deformed kernels share speed {d:.8f}; reduced normal metric-rate defect {reading:+.8f}")


def check_spin_metric_identity(metric):
    direction = np.array([1., 0., 1.])/np.sqrt(2)
    probe = np.outer(direction, direction)-np.eye(3)/3
    transition = np.einsum("ij,ijab->ab", probe, metric)[1:, 1:]
    for capacity in [1, 2, 4]:
        states, lower = finite_operators(6, 6, capacity, capacity)
        lookup = {state: i for i, state in enumerate(states)}
        shape = lower[0].shape
        excitation = sparse.dok_matrix(shape, dtype=float)
        for i, state in enumerate(states):
            for a, b in product(range(6), repeat=2):
                if state[b] == 0 or transition[a, b] == 0:
                    continue
                target = list(state)
                target[b] -= 1
                target[a] += 1
                amplitude = np.sqrt(state[b]*target[a])*transition[a, b]/capacity
                excitation[lookup[tuple(target)], i] += amplitude
        excitation = excitation.tocsr()
        empty = 1 - np.sum(states, axis=1)/capacity
        q = [(b+b.T)/np.sqrt(2) for b in lower]
        p = [(b-b.T)/(1j*np.sqrt(2)) for b in lower]
        products = [(a, b, value) for (a, b), value in np.ndenumerate(transition) if value != 0]
        right = sum(value*(q[a] @ q[b] + p[a] @ p[b])/(2*capacity) for a, b, value in products)
        assert norm(sparse.diags(empty+0.5/capacity) @ excitation - right) < 1e-13
        kinetic = sum(v @ v for v in p)/2
        derivative = 1j*(kinetic @ excitation - excitation @ kinetic)
        rate = sum(value*(p[a] @ q[b] + q[b] @ p[a])/(2*capacity) for a, b, value in products)
        assert norm(derivative - rate) < 2e-13
    t, strength = 0.32, 0.6
    tide = np.diag([1., -1., 0.])/np.sqrt(2)
    target = t*strength/(4*np.sqrt(6))
    for length in [5, 9, 17]:
        k = 2*np.pi*np.arange(length)/length
        order = t*np.eye(3)/np.sqrt(3)
        slopes = []
        for z in k:
            packet = order + 1j*tide*np.cos(z)/length
            n, prob = occupation_distribution(length**3, np.linalg.norm(packet))
            state_z = tensor_flavors(packet)
            slopes.append(length*(1-sum(prob[-2:]))*np.imag(state_z @ transition @ state_z))
        rate = np.mean(np.exp(-1j*(k[:, None]+k[None, :])) *
                       (1+strength*np.cos(k[:, None])) * np.asarray(slopes)[None, :])
        assert abs(rate-target) < 3e-9
    print(f"unprojected kinetic rate in oblique Fourier component {rate.real:.8f}; predicted {target:.8f}")


def check_minkowski_normal_flow():
    size = 32
    k = np.fft.fftfreq(size)*size
    x, y = np.meshgrid(2*np.pi*np.arange(size)/size, 2*np.pi*np.arange(size)/size, indexing="ij")
    amplitude = 0.01
    lapse = 1+amplitude*(np.cos(x)+np.cos(y))/2

    def tangent(embedding):
        spectrum = np.fft.fft2(embedding, axes=(1, 2))
        tx, xx, yx = np.fft.ifft2(1j*k[:, None]*spectrum, axes=(1, 2)).real
        ty, xy, yy = np.fft.ifft2(1j*k[None, :]*spectrum, axes=(1, 2)).real
        return tx, ty, xx+1, xy, yx, yy+1

    def velocity(embedding):
        tx, ty, xx, xy, yx, yy = tangent(embedding)
        # These three minors are sqrt(det(q)) times the spacetime unit normal.
        return lapse*np.array([xx*yy-xy*yx, yy*tx-yx*ty, xx*ty-xy*tx])

    order_floor = (7+11*np.sqrt(6)/12 - (1+amplitude)/(1-amplitude)*275/32)/(45/4)
    assert order_floor > 0.04248
    previous = np.inf
    for elapsed in [0.2, 0.1, 0.05]:
        history = np.zeros((3, size, size))
        step = elapsed/16
        for _ in range(16):
            d1 = velocity(history)
            d2 = velocity(history+step*d1/2)
            d3 = velocity(history+step*d2/2)
            d4 = velocity(history+step*d3)
            history += step*(d1+2*d2+2*d3+d4)/6
        tx, ty, xx, xy, yx, yy = tangent(history)
        q11 = xx**2+yx**2-tx**2
        q12 = xx*xy+yx*yy-tx*ty
        q22 = xy**2+yy**2-ty**2
        det = q11*q22-q12**2
        assert np.min(det) > 0.99
        contrasts = np.array([q22-det, q11-det])
        a, b, c = (contrasts[:, i, j] for i, j in [(0, 8), (8, 0), (8, 8)])
        wedge = np.linalg.det(np.stack([a-c, b-c]))
        leading = (elapsed**2*amplitude*(1+amplitude/2)/2)**2
        relative = abs(wedge/leading-1)
        assert relative < previous and wedge > 0
        previous = relative
        print(f"Minkowski normal flow at {elapsed:.2f}: three-region determinant / leading {wedge/leading:.8f}")
    assert previous < 0.002


def check_local_normal_witness(symbols):
    _, _, _, gradients, scalar = symbols
    origin = (0, 0, 0)
    axes = list(map(tuple, np.eye(3, dtype=int)))
    weighted = defaultdict(int)
    # Store W v. This leaves integer coefficients in the Frobenius basis.
    for i, unit in enumerate(axes):
        for center, factor in [(origin, -3), (unit, 4)]:
            for a, row, displacement, coefficient in gradients:
                if row == i:
                    site = tuple(x-y for x, y in zip(center, displacement))
                    weighted[site, a] += factor*coefficient*(1 if a < 3 else 2)
    for center in [origin, *axes]:
        for _, a, displacement, coefficient in scalar:
            site = tuple(x+y for x, y in zip(center, displacement))
            weighted[site, a] -= 2*coefficient
    norm_squared = sum(sy.Rational(c*c, 1 if a < 3 else 2) for (_, a), c in weighted.items())
    trace_overlap = sy.Rational(sum(weighted[origin, a] for a in range(3))**2, 3)
    assert norm_squared == 2460 and trace_overlap == 1452
    fraction = trace_overlap/norm_squared
    critical = (1-fraction)/(3*fraction-1)
    assert critical == sy.Rational(42, 79)
    print(f"local normal witness: squared trace overlap {fraction}, branch threshold {critical}")


if __name__ == "__main__":
    tensor_symbols, _ = stencil_symbols()
    check_sheared_spin_clocks(tensor_symbols)
    check_seven_stresses(tensor_symbols)
    spin_metric = transition_metric()
    check_transition_readout(spin_metric)
    check_quantum_clock_bracket(spin_metric)
    check_deformed_constraints(tensor_symbols)
    check_spin_metric_identity(spin_metric)
    check_minkowski_normal_flow()
    check_local_normal_witness(tensor_symbols)
