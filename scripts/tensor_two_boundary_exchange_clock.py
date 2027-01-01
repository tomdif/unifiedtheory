"""Exact small-cell checks of exchange energy matching on two boundaries."""
from itertools import permutations
from math import comb

import numpy as np
from scipy.linalg import eigh, eigvalsh
from tensor_five_bond_relational_ground import cell


def rank_one(ket):
    return np.outer(ket, ket.conj())


def difference(h):
    identity = np.eye(len(h))
    return np.kron(h, identity) - np.kron(identity, h.T)


def cell_comparison():
    spin, h, total, eta, omega, cross = cell()
    identity = np.eye(len(eta))

    def bond(i, j):
        return sum(s @ t for s, t in zip(spin[i], spin[j]))

    bonds = [bond(i, j) for i in range(4) for j in range(i + 1, 4)
             if (i, j) != (2, 3)]
    pin = bond(0, 1) + bond(2, 3) + 1.5 * identity
    np.testing.assert_allclose(pin @ h, h @ pin, atol=1e-13)
    constraint = difference(h)
    clock = (np.kron(h, identity) + np.kron(identity, h.T)) / 2
    strength = .3
    prep = constraint @ constraint + strength * (np.kron(pin, identity) +
                                                 np.kron(identity, pin.T))
    spectrum = eigvalsh(prep)
    ground = np.kron(eta, eta.conj())
    np.testing.assert_allclose(prep @ ground, 0, atol=2e-14)
    assert abs(spectrum[0]) < 2e-14 and spectrum[1] >= strength - 1e-13
    casimir = sum(j @ j for j in total)
    spins, states = eigh(casimir)
    quintet = states[:, abs(spins - 6) < 1e-10]
    pair = np.kron(quintet, quintet.conj())
    pair_spin = [pair.conj().T @ difference(j) @ pair for j in total]
    angles, basis = eigh(sum(j @ j for j in pair_spin))
    tensors = pair @ basis[:, abs(angles - 6) < 1e-10]
    assert tensors.shape[1] == 5
    targets = np.column_stack([np.kron(omega, omega.conj()), tensors])
    np.testing.assert_allclose(constraint @ targets, 0, atol=2e-14)
    strengths, prep_strengths = [], []
    for target in targets.T:
        transition = np.outer(target, ground.conj())
        rod = transition + transition.conj().T
        for generator, results in [(clock, strengths), (prep, prep_strengths)]:
            comm = generator @ rod - rod @ generator
            results.append((ground.conj() @ (rod @ comm - comm @ rod) @ ground / 2).real)
    np.testing.assert_allclose(strengths, [-1] + [2]*5, atol=3e-12)
    np.testing.assert_allclose(prep_strengths, 4*strength, atol=3e-12)

    # Build operational rods from native spin bilinears and a finite phase average.
    stf = [np.diag([1, -1, 0])/np.sqrt(2), np.diag([1, 1, -2])/np.sqrt(6)]
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        e = np.zeros((3, 3))
        e[i, j] = e[j, i] = 1/np.sqrt(2)
        stf.append(e)
    f = [4 * sum(e[i, j] * spin[0][i] @ spin[2][j]
                 for i in range(3) for j in range(3)) for e in stf]
    shear_intertwiner = np.sqrt(12/7)*np.einsum("aij,bjk,cki->abc", stf, stf, stf)
    np.testing.assert_allclose(np.einsum("abc,dbc->ad", shear_intertwiner, shear_intertwiner),
                               np.eye(5), atol=1e-13)
    b = 2*(cross-bond(0, 3))/np.sqrt(3)
    raw_rods = [np.kron(b, b.T)]
    for c in shear_intertwiner:
        raw_rods.append(sum(c[i, j]*np.kron(f[i], f[j].T)
                            for i, j in zip(*np.nonzero(c))))
    one_e, levels = eigh(h)
    rotation = np.kron(levels, levels.conj())
    g_values = np.subtract.outer(one_e, one_e).ravel()
    gaps = np.subtract.outer(g_values, g_values)
    shifts = np.exp(2j*np.pi*np.arange(7)[:, None, None]*gaps/7)
    average = shifts.mean(axis=0)
    np.testing.assert_allclose(average, abs(gaps) < 1e-8, atol=2e-14)
    native_targets = []
    for rod in raw_rods:
        neutral = average * (rotation.conj().T @ rod @ rotation)
        assert np.linalg.norm(gaps * neutral) < 1e-11
        reached = rotation @ neutral @ rotation.conj().T @ ground
        np.testing.assert_allclose(reached, rod @ ground, atol=2e-13)
        native_targets.append(reached)
    native_targets = np.column_stack(native_targets)
    np.testing.assert_allclose(native_targets.conj().T @ native_targets, np.eye(6), atol=2e-13)
    np.testing.assert_allclose(native_targets[:, 0], targets[:, 0], atol=2e-13)
    np.testing.assert_allclose(tensors @ (tensors.conj().T @ native_targets[:, 1:]),
                               native_targets[:, 1:], atol=2e-13)
    print("seven physical clock phases, native rods reach one trace and five orthonormal spin-two states")

    gs = [difference(b) for b in bonds]
    energies, modes = eigh(sum(g @ g for g in gs))
    zero = modes[:, abs(energies) < 1e-11]
    assert zero.shape[1] == comb(7, 3)
    imbalance = rank_one(eta) - rank_one(omega)
    y = 1j * (np.outer(omega, eta.conj()) - np.outer(eta, omega.conj()))
    b = cross - bond(0, 3)
    np.testing.assert_allclose(-1j * (b @ y - y @ b),
                               np.sqrt(3) * imbalance, atol=3e-14)
    worst = np.linalg.norm(zero.conj().T @ np.kron(imbalance, identity) @ zero, 2)
    assert worst < 1e-12
    matching_central_clock(spin, h, casimir, total, zero, stf)
    print(f"energy-only ground gap {spectrum[1]:.6g}, "
          f"clock responses {np.round(strengths, 8)}, prep responses {prep_strengths[0]:.6g}")
    print(f"independent bonds give dimension {zero.shape[1]}, "
          f"largest compressed singlet imbalance {worst:.3g}")


def matching_central_clock(spin, h, casimir, total, zero, stf):
    identity = np.eye(len(h))
    # Work directly in the measured simultaneous-bond zero eigenspace.
    def compressed(a):
        return zero.conj().T @ a @ zero

    jl2 = compressed(np.kron(casimir, identity))
    jd2 = compressed(sum(difference(j) @ difference(j) for j in total))
    k = compressed((np.kron(h, identity) + np.kron(identity, h.T))/2)
    unity = np.eye(k.shape[0])
    np.testing.assert_allclose(k, unity/2 + (5/12)*jl2, atol=3e-14)
    pin = 2 * (jl2 - 2*unity) @ (jl2 - 2*unity) + jd2
    pvals, pvecs = eigh(pin)
    assert abs(pvals[0]) < 1e-13 and pvals[1] > 1
    ground = pvecs[:, 0]
    cspin, modes = eigh(jl2)

    def subspace(s):
        basis = modes[:, abs(cspin - s*(s+1)) < 1e-9]
        return basis @ basis.conj().T

    isotropic = np.eye(3)/np.sqrt(3)
    rods, filtered_sums = [], []
    time = 2/np.sqrt(15)
    energies, clock_basis = eigh(k)
    gaps = np.subtract.outer(energies, energies)
    for e, target in zip([isotropic] + stf, [0] + [2]*5):
        paired = sum(e[i, j] * np.kron(site[i], site[j].T)
                     for site in spin for i, j in zip(*np.nonzero(e)))
        # Pair exchange invariance holds on the full Hilbert space.
        assert np.linalg.norm(paired @ zero - zero @ compressed(paired)) < 1e-12
        raw = compressed(paired) @ ground
        filtered = (clock_basis.conj().T @ compressed(paired) @ clock_basis)/(1+1j*time*gaps)
        raw_filtered = clock_basis @ filtered @ clock_basis.conj().T @ ground
        filtered_sums.append(np.vdot(raw_filtered, (k - (4/3)*unity) @ raw_filtered).real)
        weights_by_spin = np.array([np.linalg.norm(subspace(s) @ raw)**2 for s in range(3)])
        if len(rods) < 2:
            print(f"raw native port {len(rods)}, weights by S {weights_by_spin.round(9)}, "
                  f"f-sum {np.dot(weights_by_spin, [-5/6, 0, 5/3]):.9g}")
        rods.append(subspace(target) @ raw)
    np.testing.assert_allclose(filtered_sums, np.array([-.5, 1, 1, 1, 1, 1])*105/752,
                               atol=3e-13)
    print(f"common causal filter at tau={time:.10f}, "
          f"scalar/shear {filtered_sums[0]/filtered_sums[1]:.12g}")
    rods = np.column_stack(rods)
    gram = rods.conj().T @ rods
    weights = np.diag(gram).real
    assert weights.min() > .01
    np.testing.assert_allclose(gram, np.diag(weights), atol=3e-13)
    np.testing.assert_allclose(weights[1:], weights[1], atol=3e-13)
    rods /= np.sqrt(weights)
    np.testing.assert_allclose(jd2 @ rods, rods * [0, 6, 6, 6, 6, 6], atol=2e-13)
    relative = rods.conj().T @ k @ rods - unity[:6, :6] * np.vdot(ground, k @ ground)
    np.testing.assert_allclose(relative, np.diag([-5/6]+[5/3]*5), atol=2e-13)
    print(f"all-bond joint scalar/shear line weights {weights[0]:.12g}, {weights[1]:.12g}, "
          f"physical steps {relative[0,0].real:.12g}, {relative[1,1].real:.12g}")


def exact_line_weights():
    import sympy as sy

    axes = (sy.Matrix([[0, 1], [1, 0]])/2, sy.Matrix([[0, -sy.I], [sy.I, 0]])/2,
            sy.diag(1, -1)/2)
    spin = [[sy.kronecker_product(*(axis if site == r else sy.eye(2) for site in range(4)))
             for axis in axes] for r in range(4)]
    zero = sy.zeros(16)
    unit = sy.eye(16)
    casimir = sum((sum(components, zero)**2 for components in zip(*spin)), zero)
    projectors = [(casimir-2*unit)*(casimir-6*unit)/12, casimir*(6*unit-casimir)/8,
                  casimir*(casimir-2*unit)/24]
    for diagonal, norm_sq, expect in [
        ((1, 1, 1), 3, [sy.Rational(2, 3), sy.Rational(3, 4), sy.Rational(5, 12)]),
        ((1, -1, 0), 2, [0, sy.Rational(3, 16), sy.Rational(7, 48)]),
    ]:
        result = sum((diagonal[a]*site[a]*projectors[1]*site[a] for site in spin
                      for a in range(3)), zero)/3
        weights = []
        for projector in projectors:
            block = projector * result * projector
            weights.append((block.H * block).trace()/norm_sq)
        assert weights == expect
        down, up = -sy.Rational(5, 6), sy.Rational(5, 3)
        low_frequency = weights[0]/down + weights[2]/up
        assert low_frequency == (sy.Rational(-11, 20) if norm_sq == 3 else sy.Rational(7, 80))
        nu_sq = sy.Rational(15, 4)
        response = weights[0]*down/(down**2+nu_sq) + weights[2]*up/(up**2+nu_sq)
        assert nu_sq*response == sy.Rational(105, 752)*(-sy.S.Half if norm_sq == 3 else 1)
        print(f"exact squared line weights {weights}")


def spatial_clock():
    n = 6
    eye = np.eye(n)
    edges = [(x, (x + 1) % n) for x in range(n)]
    for mass, expect in [(0., 2), (.8, 1)]:
        stars = []
        for x in range(n):
            incident = [rank_one(eye[a] - eye[b]) for a, b in edges if x in (a, b)]
            stars.append(mass * rank_one(eye[x]) + sum(incident))
        energies = eigvalsh(sum(difference(s) @ difference(s) for s in stars))
        code = np.count_nonzero(abs(energies) < 1e-10)
        assert code == expect
        print(f"site clock mass {mass:.1f} at n={n}, spatial commutant dimension {code}")
    adjacent = np.array([((g[0] - g[1]) % n in (1, n-1)) for g in permutations(range(n))])
    probability = 2 / (n-1)
    np.testing.assert_allclose([adjacent.mean(), adjacent.var()],
                               [probability, probability*(1-probability)])
    print(f"regular tags at n={n}, allowed gate {probability:.6g}, "
          f"outgoing variance {adjacent.var():.6g}")


if __name__ == "__main__":
    cell_comparison()
    exact_line_weights()
    spatial_clock()
