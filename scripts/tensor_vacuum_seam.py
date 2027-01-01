"""Compare a spin vacuum cut, a Gaussian transverse cut and a proposed puncture transfer."""
from itertools import product

import numpy as np
from scipy import linalg as la
from scipy.optimize import brentq
from scipy.special import ellipk, logsumexp

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from microscopic_spin_two_audit import exact_cell


def crossed_cell_modes():
    """Six Cartesian tensor channels and the blank in the original four qubits."""
    cell, _ = exact_cell()
    singlet = np.array([0., 1., -1., 0.]) / np.sqrt(2)
    eta = np.kron(singlet, singlet)
    cartesian = [np.diag(row) for row in np.eye(3)] + cell['basis'][2:]
    modes = [cell['omega']]
    for tensor in cartesian:
        coeff = [np.trace(t.conj().T @ tensor) for t in cell['basis']]
        modes.append(np.trace(tensor)*eta/np.sqrt(3) + cell['states'] @ coeff)
    return cell, singlet, eta, modes


def crossed_block_embedding(local, modes):
    block = []
    for state in local:
        a, b = np.repeat(np.arange(7), [2-sum(state), *state])
        col = np.kron(modes[a], modes[b]) + np.kron(modes[b], modes[a])
        block.append(col / la.norm(col))
    embedding = np.column_stack(block)
    np.testing.assert_allclose(embedding.conj().T @ embedding, np.eye(len(local)), atol=2e-13)
    return embedding


def crossed_qubit_cuts(local, psi):
    cell, singlet, eta, modes = crossed_cell_modes()
    active = np.column_stack(modes)
    triplets = np.array([[1., 0., 0., 0.], [0., 1., 1., 0.], [0., 0., 0., 1.]])
    triplets[1] /= np.sqrt(2)
    for triplet in triplets:
        pair_flip = np.outer(singlet, triplet)
        flip = np.kron(pair_flip, np.eye(4)).reshape((2,)*8)
        flip = flip.transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(16, 16)
        np.testing.assert_allclose(active.conj().T @ flip @ active, 0, atol=2e-15)
        forward = la.norm(flip.conj().T @ cell['omega'])**2
        reverse = la.norm(flip @ cell['omega'])**2
        np.testing.assert_allclose([forward, reverse], [.75, 1/12], atol=1e-14)
    # S and T are normalized coupled singlets on both crossed ports of one cell.
    def swap_cut(w):
        return w.reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).reshape(16)
    s_pair = swap_cut(eta)
    t_pair = swap_cut(cell['omega'])
    y = np.outer(t_pair, s_pair.conj())
    _, p2cell, p1cell, bad = cell['projectors']
    for cost in (2., 4.5):
        hcell = p2cell + 1.5*p1cell + cost*bad
        euclidean = la.expm(-.43*hcell)
        forward = y @ cell['omega']
        reverse = y.conj().T @ cell['omega']
        np.testing.assert_allclose([np.vdot(forward, euclidean @ forward),
                                    np.vdot(reverse, euclidean @ reverse)],
                                   [(3+9*np.exp(-.43*cost))/16,
                                    (3+np.exp(-.43*cost))/16], atol=1e-13)
    embedding = crossed_block_embedding(local, modes)
    ground = (embedding @ psi @ embedding.T).reshape((2,)*16)
    # One crossed qubit pair from the first cell at each site, all other spins traced.
    visible = [0, 2, 8, 10]
    order = visible + [i for i in range(16) if i not in visible]
    mat = ground.transpose(order).reshape(16, -1)
    rho = mat @ mat.conj().T
    ss = np.kron(singlet, singlet)
    tt = cell['omega']  # normalized two-triplet singlet in the pair-pair ordering
    vacuum = np.real(ss @ rho @ ss)
    occupied = np.real(tt.conj() @ rho @ tt)
    single = np.trace(rho.reshape(4, 4, 4, 4), axis1=1, axis2=3)
    p0 = np.real(singlet @ single @ singlet)
    target_cost = 2*np.pi*.274066858232830*np.sqrt(2)
    target_p0 = 1/(1+3*np.exp(-target_cost))
    one = cell['omega'].reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).reshape(4, 4)
    rho0 = one @ one.conj().T
    np.testing.assert_allclose(la.eigvalsh(rho0), [1/12]*3 + [3/4])
    pair = np.kron(rho0, rho0)
    np.testing.assert_allclose((tt.conj() @ pair @ tt)/(ss @ pair @ ss), 1/81)
    assert p0 <= .75 < target_p0 and occupied/vacuum > np.exp(-2*target_cost)
    print(f'crossed qubits: interacting singlet weight {p0:.9f}, required {target_p0:.9f}; '
          f'two-port singlet odds {occupied/vacuum:.9f}, dilute {1/81:.9f}, '
          f'required {np.exp(-2*target_cost):.9f}', flush=True)


def preserving_cut_algebra():
    # Matrices from complementary crossed pairs to visible pairs, in 0 ⊕ 1 bases.
    one = []
    for a, b in [(0, 0), *[(a, b) for a in range(1, 4) for b in range(a, 4)]]:
        matrix = np.zeros((4, 4))
        matrix[a, b] = matrix[b, a] = 1
        one.append(matrix/la.norm(matrix))
    row = []
    for cells, symmetric in [(1, False), (2, False), (2, True)]:
        if cells == 1:
            code = one
        elif symmetric:
            code = []
            for a, left in enumerate(one):
                for right in one[a:]:
                    mat = np.kron(left, right) + np.kron(right, left)
                    code.append(mat/la.norm(mat))
        else:
            code = [np.kron(left, right) for left in one for right in one]
        columns = np.column_stack([m.ravel() for m in code])
        size = 4**cells
        constraints = []
        for symmetric_test in [np.eye(3), np.diag([1., 2., 3.]), np.eye(3)+np.ones((3, 3))/3]:
            cut = la.block_diag(1., symmetric_test)
            test = cut if cells == 1 else np.kron(cut, cut)
            # Vectorize T @ test in row-major order and remove its in-code part.
            action = np.kron(np.eye(size), test.T/la.norm(test))
            constraints.append(action - columns @ (columns.T @ action))
        singular = la.svdvals(np.vstack(constraints))
        nullity = np.count_nonzero(singular < 1e-12)
        assert nullity == (cells+1 if symmetric else 2**cells)
        row.append((cells, symmetric, nullity))
    print(f'one-sided preserving algebra dimensions (cells, symmetric block, dimension): {row}')


def spin_vacuum_cut():
    capacity = 2
    fast, wave, states = finite_parent(capacity, thin_carrier_constraint())
    h = capacity**2 * fast + wave
    energies, vecs = la.eigh(h, subset_by_index=[0, 1])
    v = vecs[:, 0]
    local, lowering = finite_operators(6, 6, capacity, capacity)
    index = {state: i for i, state in enumerate(local)}
    psi = np.empty((len(local), len(local)))
    for state, value in zip(states, v):
        psi[index[state[:6]], index[state[6:]]] = value
    np.testing.assert_allclose(la.norm(psi), 1)
    onsite = np.zeros((len(local), len(local)))
    for annihilator in lowering:
        q = (annihilator + annihilator.T).toarray() / np.sqrt(2)
        ip = (annihilator - annihilator.T).toarray() / np.sqrt(2)
        onsite += (0.4 * q @ q - ip @ ip) / 2
    n = np.array([sum(state) for state in local])
    onsite += np.diag(0.4 * (5*n/(2*capacity) + n**3/capacity**2))
    # Two equal-distance sites. Symmetric bond assignments cancel in the difference.
    defect = la.norm(onsite @ psi - psi @ onsite.T)
    left, singular, vh = la.svd(psi)
    keep = singular > 1e-12
    log_weight = -2*np.log(singular[keep])
    kl = (left[:, keep]*log_weight) @ left[:, keep].T
    kr = (vh[keep].T*log_weight) @ vh[keep]
    modular = la.norm(kl @ psi - psi @ kr.T)
    assert la.norm(h @ v - energies[0]*v) < 1e-10
    assert energies[1] - energies[0] > .049 and defect > 1e-4 and modular < 1e-12
    print(f'784-state ground energy {energies[0]:.10f}, gap {np.diff(energies)[0]:.9f}, '
          f'onsite difference residual {defect:.9g}, Schmidt residual {modular:.2g}', flush=True)
    crossed_qubit_cuts(local, psi)


def chain_cut(mass, half=64):
    # Ground covariance of a finite Dirichlet chain, cut once at its center.
    length = 2*half
    lam, u = la.eigh_tridiagonal(np.full(length, mass**2+2), -np.ones(length-1))
    u = u[half:]
    q = (u*(.5/np.sqrt(lam))) @ u.T
    p = (u*(.5*np.sqrt(lam))) @ u.T
    root = la.cholesky(q, lower=True)
    symplectic = np.sqrt(la.eigvalsh(root.T @ p @ root)[-2:][::-1])
    measured = np.log1p(1/(symplectic-.5))

    k = (2/(np.hypot(mass, 2)+mass))**2
    pref = 2*np.sqrt(k)*ellipk(1-k*k)
    gap = np.pi*ellipk(1-k*k)/ellipk(k*k)
    np.testing.assert_allclose(measured, gap*np.array([1, 3]), rtol=2e-8)

    # The exact half-line angular generator, truncated at the far end.
    # Gibbs covariance is inferred independently of the preceding spatial cut.
    sites = np.arange(1, half+1)
    kinetic = pref*(2*sites-1)
    bonds = pref*2*sites
    diagonal = kinetic*mass**2 + bonds + np.r_[0., bonds[:-1]]
    omega2, w = la.eigh_tridiagonal(kinetic*diagonal,
                                  -bonds[:-1]*np.sqrt(kinetic[:-1]*kinetic[1:]))
    omega = np.sqrt(omega2)
    tip = w[:6]
    temp = .5/np.tanh(omega/2)
    dq = np.sqrt(kinetic[:6])[:, None]*tip
    dp = tip/np.sqrt(kinetic[:6])[:, None]
    mismatch = max(abs((dq*(temp/omega)) @ dq.T - q[:6, :6]).max(),
                   abs((dp*(temp*omega)) @ dp.T - p[:6, :6]).max())
    assert mismatch < 5e-9
    print(f'wave mass {mass}: cut gaps {measured}, weighted energy covariance error {mismatch:.3g}')


def rare_modular_transition():
    # The smallest reference weights shrink even though their log gaps stay on a lattice.
    cost = 2*np.pi*.274066858232830*np.sqrt(2)
    period = 2*np.pi/np.log(9)
    target_factor = np.exp(-cost)
    rng = np.random.default_rng(1324)
    for cells in [1, 2, 3]:
        ref = np.array([1.])
        for _ in range(cells):
            ref = np.kron(ref, [3/4, 1/12, 1/12, 1/12])
        vals = ref.copy()
        vals[-1] *= target_factor
        vals /= vals.sum()
        # A small noncommuting change of eigenbasis relative to the reference.
        unitary = np.eye(len(ref))
        angle = min(ref)
        unitary[0, 0] = unitary[-1, -1] = np.cos(angle)
        unitary[-1, 0] = np.sin(angle)
        unitary[0, -1] = -np.sin(angle)
        diff = (unitary*vals) @ unitary.T - np.diag(ref)
        delta = abs(la.eigvalsh(diff)).sum()
        phase = np.exp(1j*period*np.log(vals))
        c = np.exp(1j*period*np.log(ref[0]))
        residual = vals @ abs(phase-c)**2
        assert residual <= (1+np.hypot(1, 2*period))**2*delta
        flip = np.zeros((len(ref), len(ref)))
        flip[-1, -2] = 1.
        random = rng.normal(size=flip.shape)
        selected = abs(np.log(vals[None, :]/vals[:, None])-cost) < .01
        for op in [flip, random/la.svdvals(random)[0]]:
            weight = (abs(op)**2 * vals[None, :])[selected].sum()
            chord = abs(phase[:, None]-phase[None, :])[selected].min()
            assert weight*chord**2 <= 2*(1+np.exp(cost+.01))*residual
        np.testing.assert_allclose((abs(flip)**2*vals)[selected].sum(), vals[-2])
    print(f'rare transition: exact gap {cost:.7f}, three-cell absolute weight {vals[-2]:.5g}')


def exchange_register_transfer():
    # Three distinguishable cells with a blank and an SU(2) doublet in each.
    count = 3
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    c2 = np.zeros((3**count, 3**count), complex)
    for spin in pauli:
        operator = np.zeros_like(c2)
        for site in range(count):
            factors = [np.eye(3) for _ in range(count)]
            factors[site] = la.block_diag(0., spin/2)
            term = factors[0]
            for factor in factors[1:]:
                term = np.kron(term, factor)
            operator += term
        c2 += operator @ operator
    states = list(product(range(3), repeat=count))
    modes, labels = [], []
    for n in range(1, count+1):
        for up in range(n+1):
            v = np.array([s.count(1)==up and s.count(2)==n-up for s in states], float)
            modes.append(v/la.norm(v))
            labels.append(n/2)
    modes = np.column_stack(modes)
    labels = np.array(labels)
    spring = np.real_if_close(modes.T @ c2 @ modes)
    np.testing.assert_allclose(c2 @ modes, modes* (labels*(labels+1)), atol=1e-14)
    speed = .37
    energies = speed*np.sqrt(labels*(labels+1))
    previous = None
    for slices in [12, 24, 48]:
        step = 2*np.pi/slices
        shift = np.roll(np.eye(slices), 1, axis=0)
        angular = (2*np.eye(slices)-shift-shift.T)/step**2
        precision = np.kron(angular, np.eye(len(labels))) + np.kron(np.eye(slices), speed**2*spring)
        source = np.zeros((slices, len(labels), len(labels)))
        source[0] = np.eye(len(labels))
        corr = la.solve(precision, source.reshape(len(precision), -1),
                        assume_a='pos').reshape(source.shape)
        ratio = np.diag(corr[1]+corr[3])/(2*np.diag(corr[2]))
        gaps = np.arccosh(ratio)/step
        np.testing.assert_allclose(gaps, 2*np.arcsinh(step*energies/2)/step, atol=2e-12)
        error = max(abs(gaps-energies))
        if previous is not None:
            assert 3.8 < previous/error < 4.1
        previous = error
    print(f'angular two-point function: spin multiplicities 2,3,4; '
          f'48-slice dispersion error {error:.4g} before continuum extrapolation')


def puncture_transfer():
    # Mehler kernel diagonalized in coordinate space, independent of the spectrum formula.
    grid = np.linspace(-12, 12, 481)
    step = grid[1] - grid[0]
    worst = 0.
    for n, angular_step in product([1, 2, 5, 12], [.24, .48]):
        j = n/2
        freq = .31*np.sqrt(j*(j+1))
        left, right = grid[:, None], grid[None, :]
        kernel = (step/np.sqrt(2*np.pi*angular_step) *
                  np.exp(-(left-right)**2/(2*angular_step)
                         -angular_step*freq**2*(left**2+right**2)/4))
        first, vacuum = la.eigvalsh(kernel, subset_by_index=[len(grid)-2, len(grid)-1])
        gap = np.log(vacuum/first)/angular_step
        expected = 2*np.arcsinh(angular_step*freq/2)/angular_step
        worst = max(worst, abs(gap-expected))
        assert 0 <= freq-expected <= angular_step**2*freq**3/24
    assert worst < 2e-11
    spins = np.arange(1, 201)/2
    casimirs = np.sqrt(spins*(spins+1))
    def word_weight(speed, mass=0.):
        return (2*spins+1) @ np.exp(-2*np.pi*np.hypot(speed*casimirs, mass))
    critical = brentq(lambda speed: word_weight(speed)-1, .2, .5, xtol=5e-16)
    shifted = brentq(lambda speed: word_weight(speed, .12)-1, .1, .5)
    assert abs(critical-.274066858232830) < 5e-15
    assert abs(shifted-critical) > .001
    for ratio in [.83, 1., 1.19]:
        exponents = np.arange(401)*np.log(ratio)
        ends = np.exp(exponents[[0,-1]]-logsumexp(exponents))
        if ratio == 1:
            np.testing.assert_allclose(ends, np.full(2, 1/401))
        else:
            assert max(ends) > .15 and min(ends) < 1e-25
    print(f'puncture transfer gap error {worst:.2g}, critical speed {critical:.12f}, '
          f'with squared mass 0.12² {shifted:.12f}')


if __name__ == '__main__':
    spin_vacuum_cut()
    preserving_cut_algebra()
    for mass in (.2, .45, .8):
        chain_cut(mass)
    rare_modular_transition()
    exchange_register_transfer()
    puncture_transfer()
