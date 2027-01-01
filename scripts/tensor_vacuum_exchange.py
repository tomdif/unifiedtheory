"""Static tensor forces, conserved null streams, and compact reference clocks."""

from itertools import product
from math import pi, sqrt

import numpy as np
import sympy as sy
from scipy.linalg import block_diag, eigh, expm, null_space
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

from compact_tensor_constraint_audit import stencil_symbols
from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions


def tt(tensor, direction):
    unit = direction / np.linalg.norm(direction)
    screen = np.eye(3) - np.outer(unit, unit)
    transverse = screen @ tensor @ screen
    return transverse - np.trace(transverse) * screen / 2


def lattice_source(evaluate, wave, capacity, regulator, force):
    # Work in the singular basis of the four constraint rows. Diagonalizing
    # C*C can lose the two exact zeros when R is large.
    constraint = evaluate(wave)[2]
    _, singular, vh = np.linalg.svd(constraint, full_matrices=True)
    ell = np.sum(4 * np.sin(wave/2)**2)
    costs = ell + regulator + capacity**2 * np.r_[singular**2, 0., 0.]
    return vh.conj().T @ ((vh @ force) / costs)


def check_tensor_response():
    evaluate = symbol_functions(stencil_symbols()[0])
    tensor = np.diag([1., -1., 0.]) / sqrt(2)
    force = np.r_[np.diag(tensor), 0., 0., 0.]
    trace_force = np.r_[np.ones(3)/sqrt(3), 0., 0., 0.]
    for mode in [[0, 0, 1], [1, 0, 0], [1, -1, 0], [2, 3, 1]]:
        mode = np.array(mode)
        target = np.linalg.norm(tt(tensor, mode))**2
        for length in [16, 64, 256]:
            capacity = length**3
            wave = 2*pi*mode/length
            k2 = wave @ wave
            response = k2 * np.vdot(force, lattice_source(
                evaluate, wave, capacity, 45/(4*capacity), force)).real
            trace_response = k2 * np.vdot(trace_force, lattice_source(
                evaluate, wave, capacity, 45/(4*capacity), trace_force)).real
        assert abs(target - response) < 0.0015 and trace_response < 0.003
        print(f"mode {mode}  residue {response:.7f}  continuum {target:.7f}"
              f"  trace residue {trace_response:.7f}")
    # Contract the inverse Fourier distribution along z with a general STF
    # tensor. Rotations of this tensor cover every observation direction.
    x, y, z, d = sy.symbols("x y z d", real=True, positive=True)
    a, b, c, e, f = sy.symbols("a b c e f", real=True)
    tensor = sy.Matrix([[a,c,e], [c,b,f], [e,f,-a-b]])
    radius = sy.sqrt(x*x+y*y+z*z)
    variables = [x, y, z]
    on_axis = {x: 0, y: 0, z: d}
    def derivatives(expr, indices):
        return sy.diff(expr, *(variables[i] for i in indices)).subs(on_axis)
    square = tensor**2
    result = sy.trace(square)/(4*sy.pi*d)
    for i, j in product(range(3), repeat=2):
        result += 2*square[i,j]*derivatives(-radius/(8*sy.pi), (i,j))
        for k, l in product(range(3), repeat=2):
            result += tensor[i,j]*tensor[k,l]*derivatives(
                radius**3/(96*sy.pi), (i,j,k,l))/2
    numerator = 2*sy.trace(square) + 12*square[2,2] + 3*tensor[2,2]**2
    assert sy.simplify(64*sy.pi*d*result - numerator) == 0


def check_streams():
    # Actual 784-state equilibrium response to two Hermitian loads. Use the xx
    # strain and an independently adjustable current-like (imaginary) force.
    capacity = 2
    fast, slow, states = finite_parent(capacity, thin_carrier_constraint())
    energies, vectors = eigh(capacity**2*fast + slow)
    _, ann = finite_operators(12, 6, capacity, 2*capacity)
    difference = ann[0] - ann[6]
    strain = (difference + difference.T)/sqrt(2)
    current_probe = (difference - difference.T)/(1j*sqrt(2))
    columns = np.stack([(strain + sign*current_probe) @ vectors[:,0]
                        for sign in [1, -1]], axis=1)
    spectral = (vectors[:,1:].T @ columns)/np.sqrt(energies[1:,None]-energies[0])
    susceptibility = 2*(spectral.conj().T @ spectral).real
    assert len(states) == 784 and np.min(np.linalg.eigvalsh(susceptibility)) >= -1e-12
    print("finite-spin susceptibility", np.round(susceptibility, 7).tolist())
    eta = np.diag([-1., 1, 1, 1])
    streams = [np.outer([1, sign, 0, 0], [1, sign, 0, 0]) for sign in [1, -1]]
    target = np.array([[np.sum((eta @ left @ eta)*right) -
                        np.trace(eta @ left)*np.trace(eta @ right)/2
                        for right in streams] for left in streams])
    assert np.array_equal(target, [[0., 4.], [4., 0.]])
    best = np.full((2,2), 2.)
    assert np.min(np.linalg.eigvalsh(best)) == 0 and np.max(abs(best-target)) == 2
    print("conserved-stream residue", target.tolist(), "eigenvalues", np.linalg.eigvalsh(target))


def cycle_clocks(sites, order, quantum, imposed):
    # Enumerate all allowed Fourier configurations on the neutral cycle,
    # and independently average the local origin shifts on Fourier states.
    mesh = np.arange(order)
    p = np.stack(np.meshgrid(*([mesh]*sites), indexing="ij"), axis=-1).reshape(-1, sites)
    divergence = p - np.roll(p, 1, axis=1)
    angle = 2*pi*(divergence-imposed)/order
    group_projector = np.prod(np.mean(np.exp(1j*angle[:,:,None]*mesh), axis=2), axis=1)
    allowed = np.max(abs(np.exp(1j*angle)-1), axis=1) < 1e-9
    assert np.max(abs(group_projector-allowed)) < 1e-12
    assert np.count_nonzero(allowed) == order
    hopping = (order*quantum/pi)**2 * np.sin(pi*p[allowed]/order)**2
    direct = np.min(hopping.sum(axis=1))
    trial = (mesh[:,None] + np.cumsum(imposed)[None,:]) % order
    assert abs(direct - np.min(np.sum((order*quantum/pi*np.sin(pi*trial/order))**2, axis=1))) < 1e-12
    return direct


def check_clock_sectors():
    assert cycle_clocks(4, 7, 0.2, np.zeros(4, dtype=int)) < 1e-14
    small = cycle_clocks(4, 7, 0.2, np.array([2, 0, -2, 0]))
    assert small > 0
    sites = 21
    charges = np.zeros(sites, dtype=int)
    charges[[0, 6, 13]] = [2, -3, 1]
    prefix = np.cumsum(charges)
    continuum = np.sum((prefix - prefix.mean())**2)
    for refinement in [2, 8, 32]:
        order = 4*refinement**2 + 1
        quantum = 1/refinement
        p = (np.arange(order)[:,None] + refinement*prefix[None,:]) % order
        energy = np.min(np.sum((order*quantum/pi*np.sin(pi*p/order))**2, axis=1))
        print(f"flux grid {quantum:.5f}  compact energy {energy:.8f}  Poisson {continuum:.8f}")
    assert abs(energy-continuum) < 0.03


def check_integer_cube():
    size = 4
    sites = size**3
    vertices = np.arange(sites).reshape((size,)*3)
    tail = np.tile(vertices.ravel(), 3)
    head = np.concatenate([np.roll(vertices, -1, axis=axis).ravel() for axis in range(3)])
    edges = len(tail)
    d = np.zeros((sites, edges))
    d[tail, np.arange(edges)] = 1
    d[head, np.arange(edges)] = -1
    charge = np.zeros(sites, dtype=int)
    charge[[0, 7, 23, 42]] = [3, -1, -4, 2]
    electric = d.T @ np.linalg.pinv(d @ d.T, hermitian=True) @ charge
    for resolution in [4, 16, 64]:
        ideal = resolution*electric
        nearest = np.rint(ideal)
        ideal = np.where(abs(ideal - nearest) < 1e-10, nearest, ideal)
        lower = np.floor(ideal).astype(int)
        resid = (resolution*charge - d @ lower).astype(int)
        fractional = ideal > lower + 1e-10
        pos, neg = np.flatnonzero(resid > 0), np.flatnonzero(resid < 0)
        capacities = coo_matrix((np.r_[np.ones(fractional.sum(), dtype=int),
                                         resid[pos], -resid[neg]],
                                 (np.r_[tail[fractional], np.full(len(pos), sites), neg],
                                  np.r_[head[fractional], pos, np.full(len(neg), sites+1)])),
                                shape=(sites+2, sites+2)).tocsr()
        flow = maximum_flow(capacities, sites, sites+1)
        assert flow.flow_value == resid[pos].sum()
        rounded = lower + np.asarray(flow.flow[tail, head]).ravel()
        assert np.array_equal(d @ rounded, resolution*charge)
        error = np.sum((rounded/resolution)**2) - electric @ electric
        assert -1e-10 < error <= edges/resolution**2
    size = 128
    axis = 4*np.sin(pi*np.fft.fftfreq(size))**2
    ell = axis[:,None,None] + axis[None,:,None] + axis[None,None,:]
    ell[0,0,0] = np.inf
    green = np.fft.ifftn(1/ell).real[:,0,0]
    distance = 10
    coefficient = 4*pi*distance*(distance+1)*(green[distance]-green[distance+1])
    assert abs(coefficient-1) < 0.02
    print(f"3D integer flux excess {error:.7f}  lattice Coulomb coefficient {coefficient:.6f}")


def clock_response(direction, k, frequency, rho, current_t, trace, shear, stiffness,
                   *, return_action=False):
    # Assemble the Fourier phase-space action before eliminating electric
    # fields. Real conserved sources suffice to test this Hermitian quadratic.
    unit = direction/np.linalg.norm(direction)
    screen = np.eye(3)-np.outer(unit, unit)
    basis = null_space(unit[None,:])
    w = frequency/k
    current = screen @ current_t + w*rho*unit
    transverse_current = screen @ current
    stress = (tt(shear, unit) + trace*screen/2 + w**2*rho*np.outer(unit,unit)
              + w*(np.outer(unit,transverse_current)+np.outer(transverse_current,unit)))
    assert np.allclose(k*stress @ unit, frequency*current)
    four = np.block([[np.array([[rho]]),current[None,:]], [current[:,None],stress]])
    eta = np.diag([-1,1,1,1])
    expected = (np.sum((eta @ four @ eta)*four) - np.trace(eta @ four)**2/2)/(2*(k*k-frequency**2))

    alpha, beta, gamma, inertia = 0.25, 1., 0.5, 0.25
    magnetic = 3*stiffness
    charges = np.r_[rho, current]
    transport = [current, *stress.T]
    matrices, loads = [], []
    for a, current_vector in enumerate(transport):
        electric_cost = alpha+stiffness/2 if a == 0 else beta
        for j in basis.T @ current_vector:
            matrices.append(np.array([[magnetic*k*k, -1j*frequency],
                                      [1j*frequency, 2*electric_cost]]))
            loads.extend([j, 0.])
    # The known charge fixes the longitudinal flux. Keep the full
    # source-square and linear terms of its comparison with the clock.
    matrices.append(np.array([[stiffness*k*k, -1j*frequency],
                              [1j*frequency, 1/(2*inertia)]]))
    loads.extend([stiffness*rho + gamma*(rho+np.trace(stress)), 0.])
    matrices += [np.array([[k*k-frequency**2]])]*2
    projected = basis.T @ stress @ basis
    loads.extend([(projected[0,0]-projected[1,1])/sqrt(2), sqrt(2)*projected[0,1]])
    loads = np.asarray(loads)
    direct = np.vdot(loads, np.linalg.solve(block_diag(*matrices), loads)).real/2
    direct -= ((alpha+stiffness/2)*charges[0]**2 + beta*(current @ current))/k**2
    correction = (gamma*(rho+np.trace(stress)) + 2*inertia*frequency**2*rho/k**2)**2
    correction /= 2*(stiffness*k*k-2*inertia*frequency**2)
    for a, current_vector in enumerate(transport):
        electric_cost = alpha+stiffness/2 if a == 0 else beta
        correction += np.linalg.norm(screen @ current_vector)**2/(2*(
            magnetic*k*k-frequency**2/(2*electric_cost)))
    assert abs(direct-expected-correction) < 3e-8*(1+abs(expected))
    if return_action:
        return direct
    return abs(direct-expected)/(1+abs(expected))


def check_dynamic_exchange():
    rng = np.random.default_rng(141144)
    inputs = []
    for _ in range(18):
        shear = rng.normal(size=(3,3))
        inputs.append((rng.normal(size=3), rng.uniform(0.9,2.1), rng.uniform(0.05,0.75),
                       rng.normal(), rng.normal(size=3), rng.normal(), shear+shear.T))
    previous = np.inf
    for stiffness in [12, 120, 1200, 12000]:
        error = max(clock_response(*data, stiffness) for data in inputs)
        assert error < previous/9
        previous = error
        print(f"reference clock stiffness {stiffness:5d}  maximum scaled exchange error {error:.7g}")


def check_compact_beams():
    # Beams travel along x. Their neutral density modulation lives on z layers.
    shape = np.array([1, 0, -1, 0])
    lap = 2*np.eye(len(shape))
    lap -= np.roll(np.eye(len(shape)), 1, axis=0) + np.roll(np.eye(len(shape)), -1, axis=0)
    inverse = np.linalg.pinv(lap, hermitian=True)
    scale = shape @ inverse @ shape
    for resolution in [4, 12, 36]:
        quantum = 1/(2*resolution)
        order = 8*resolution**2 + 1
        stiffness = 4*resolution

        def allowed_flux(charge):
            labels = np.arange(order)[:,None] + np.cumsum(charge/quantum).astype(int)
            return quantum*((labels + order//2) % order - order//2)

        def hopping(flux):
            return np.sum(((quantum*order/pi)*np.sin(pi*flux/(quantum*order)))**2, axis=1)

        def energy(right, left):
            rho = (right+left)*shape
            current = (right-left)*shape
            force = rho  # gamma*(rho+tau), with tau=rho for the beams
            flux = allowed_flux(rho)
            div = flux - np.roll(flux, 1, axis=1)
            # Exact displaced site-oscillator energy, relative to its
            # source-independent zero point, in every compact flux sector.
            scalar = (hopping(flux)/4 + stiffness*len(shape)*flux.mean(axis=1)**2/2
                      - div @ (inverse @ force) - force @ inverse @ force/(2*stiffness))
            vector = np.min(hopping(allowed_flux(current)))
            tensor = -rho @ inverse @ rho/4
            return np.min(scalar) + vector + tensor

        parallel = -2*energy(1,0)/scale
        opposite = -(energy(1,1)-energy(1,0)-energy(0,1))/scale
        print(f"K={order:5d}  compact parallel {parallel:.7f}  opposite {opposite:.7f}")
    assert abs(parallel) < 0.01 and abs(opposite - 4) < 0.01


def check_matter_clocks():
    first, second = (np.outer(v, v) for v in [np.array([1.,-1,0]), np.array([0.,1,-1])])
    comm = first @ second - second @ first
    assert abs(np.linalg.norm(comm, 2) - sqrt(3)) < 1e-13
    size = 5
    t = 0.1*np.arange(size)
    u = np.array([[expm(-1j*(x*first+y*second)) for y in t] for x in t])
    worst = 0.
    for x, y in product(range(size), repeat=2):
        nx, ny = (x+1) % size, (y+1) % size
        bottom, top = u[nx,y] @ u[x,y].conj().T, u[nx,ny] @ u[x,ny].conj().T
        left, right = u[x,ny] @ u[x,y].conj().T, u[nx,ny] @ u[nx,y].conj().T
        worst = max(worst, np.linalg.norm(right @ bottom - top @ left))
    assert worst < 4e-14
    for x in range(size):
        assert np.allclose(u[x,x], expm(-1j*t[x]*(first+second)))
    delta = 0.01
    raw1, raw2 = expm(-1j*delta*first), expm(-1j*delta*second)
    defect = np.linalg.norm(raw1 @ raw2 - raw2 @ raw1, 2)/delta**2
    assert abs(defect - sqrt(3)) < 0.001
    print(f"matter clock loop: fixed-generator defect/dt^2 {defect:.7f}, dressed defect {worst:.2g}")
    difference = (first-second)/2
    for offset in [-0.81, 0., 0.67]:
        frame = expm(-1j*offset*difference)
        total = frame @ (first+second) @ frame.conj().T
        local1, local2 = total/2 + difference, total/2 - difference
        derivative = -0.5j*(difference @ total - total @ difference)
        current = 1j*(local1 @ local2-local2 @ local1)
        assert np.linalg.norm(current - frame @ (1j*comm) @ frame.conj().T) < 1e-13
        assert np.linalg.norm(2*derivative + current) < 1e-13
        assert abs(np.linalg.norm(derivative, 2) - sqrt(3)/2) < 1e-13

    alpha = 0.7
    period = 4*pi/sqrt(3)
    matter_energy = first + second
    limiting_energy = matter_energy + alpha*difference @ difference
    previous_error = np.inf
    for sites in [5, 13, 31]:
        step = period/sites
        frames = [expm(-1j*k*step*difference) for k in range(sites)]
        embedding = np.vstack(frames)/sqrt(sites)
        shift = np.roll(np.eye(sites), 1, axis=0)
        origin_step = np.kron(shift, frames[1])
        electric = (2*np.eye(sites) - shift - shift.T)/step**2
        stored = block_diag(*(v @ matter_energy @ v.conj().T for v in frames))
        generator = stored + alpha*np.kron(electric, np.eye(3))
        effective = matter_energy + alpha*(2*np.eye(3) - frames[1] - frames[1].conj().T)/step**2

        assert np.linalg.norm(origin_step @ embedding - embedding) < 1e-13
        assert np.linalg.norm(embedding.conj().T @ embedding - np.eye(3)) < 1e-13
        assert np.linalg.norm(generator @ origin_step - origin_step @ generator) < 1e-12
        assert np.linalg.norm(generator @ embedding - embedding @ effective) < 1e-12
        assert np.linalg.eigvalsh(generator)[0] > -1e-12
        error = np.linalg.norm(limiting_energy - effective, 2)
        assert error <= alpha*step**2*np.linalg.norm(difference, 2)**4/12 + 1e-13
        assert error < previous_error
        previous_error = error
        print(f"one-link generator: K={sites:2d}  physical energy error {error:.8f}")


def check_overlapping_clocks():
    basis = np.eye(4)
    bonds = [np.outer(u, u) for u in basis[:-1] - basis[1:]]
    differences = [(a-b)/2 for a, b in zip(bonds, bonds[1:])]
    matter = sum(bonds)
    order = 5
    shift = np.roll(np.eye(order), 1, axis=0)
    origin = [np.kron(shift, np.eye(order)), np.kron(np.eye(order), shift)]
    embedding = np.kron(np.ones((order**2, 1))/order, np.eye(4))
    target = differences[0] @ differences[1] - differences[1] @ differences[0]
    assert np.linalg.norm(target, 2) > 0.5
    for step in [0.16, 0.08, 0.04]:
        twists = [expm(-1j*step*d) for d in differences]
        hops = [np.kron(s, u) for s, u in zip(origin, twists)]
        full = np.kron(np.eye(order**2), matter)
        for hop in hops:
            full = full + (2*np.eye(full.shape[0]) - hop - hop.conj().T)/step**2
        expected = matter + sum((2*np.eye(4) - u - u.conj().T)/step**2 for u in twists)
        assert np.linalg.norm(full @ embedding - embedding @ expected) < 2e-12
        assert np.linalg.eigvalsh(full)[0] > -2e-12
        loop = hops[0] @ hops[1] @ hops[0].conj().T @ hops[1].conj().T
        measured = (embedding.conj().T @ loop @ embedding - np.eye(4))/step**2
        assert np.linalg.norm(measured + target, 2) < 1.5*step

    length = 23
    basis = np.eye(length)
    bonds = [np.outer(u, u) for u in basis - np.roll(basis, -1, axis=0)]
    differences = [(a-bonds[(x+1) % length])/2 for x, a in enumerate(bonds)]

    def total_current(operators):
        current = np.zeros((length, length), dtype=complex)
        for x, a in enumerate(operators):
            b = operators[(x+1) % length]
            current += 1j*(a @ b - b @ a)
        return current

    loop_current = total_current(differences)
    assert np.linalg.norm(loop_current - total_current(bonds)/2) < 1e-13
    worst_error = 0.
    for mode in range(length):
        k = 2*pi*mode/length
        wave = np.exp(1j*k*np.arange(length))/sqrt(length)
        coefficient = 2*(1-np.cos(k))*np.sin(k)
        worst_error = max(worst_error, np.linalg.norm(loop_current @ wave - coefficient*wave))
    assert worst_error < 3e-14
    print(f"overlapping clock links: all {length} momenta, largest residual {worst_error:.3g}")


if __name__ == "__main__":
    check_tensor_response()
    check_streams()
    check_clock_sectors()
    check_integer_cube()
    check_dynamic_exchange()
    check_compact_beams()
    check_matter_clocks()
    check_overlapping_clocks()
