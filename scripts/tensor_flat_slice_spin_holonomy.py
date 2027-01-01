"""Flat slice Gauss curvature from three physical spins and a gapped Bose doublet."""

import itertools
import numpy as np
from scipy.linalg import eigh, expm, norm, polar


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
AXES = np.eye(3)


def dagger(a):
    return a.conj().T


def direction(vector, generators):
    return sum(v * g for v, g in zip(vector, generators))


def comm(a, b):
    return a @ b - b @ a


def three_spin_probe():
    spins = []
    for site in range(3):
        local = []
        for pauli in PAULI:
            factors = [pauli/2 if site == k else np.eye(2) for k in range(3)]
            local.append(np.kron(np.kron(*factors[:2]), factors[2]))
        spins.append(np.array(local))
    total = sum(spins)
    couple = lambda a, b: sum(x @ y for x, y in zip(a, b))
    h0 = couple(spins[0] + spins[1], spins[2]) - .8 * couple(spins[0], spins[1])
    levels, basis = eigh(h0)
    gap = levels[2] - levels[0]
    rest = basis[:, :2]
    _, split = eigh(dagger(rest) @ total[2] @ rest)
    up = rest @ split[:, -1]
    down = (total[0] - 1j * total[1]) @ up
    rest = np.column_stack([up, down])
    ground = rest @ dagger(rest)
    quartet = basis[:, 2:6] @ dagger(basis[:, 2:6])
    hopping = []
    for s in spins[2]:
        transition = quartet @ s @ ground
        bare = comm(h0, comm(h0, s)) / gap**2
        np.testing.assert_allclose(transition + dagger(transition), bare, atol=2e-14)
        hopping.append(3 * bare / np.sqrt(2))
    maps = [o @ rest for o in hopping]
    for i, j in itertools.product(range(3), repeat=2):
        gram = dagger(maps[i]) @ maps[j]
        target = (i == j) * np.eye(2) - .5j * direction(np.cross(AXES[i], AXES[j]), PAULI)
        np.testing.assert_allclose(gram, target, atol=2e-14)

    def affine_frame(momentum):
        _, eigenstates = eigh(h0 - gap * direction(momentum, hopping) / np.sqrt(2))
        frame = eigenstates[:, :2]
        align, _ = polar(dagger(frame) @ rest)
        return frame @ align

    return affine_frame, rest


def intrinsic_scalar(hessian, step):
    # At zero slope the first derivatives of the induced metric vanish.
    def metric(x):
        slope = hessian @ x
        return np.eye(3) - np.outer(slope, slope)

    scalar = 0.
    for i, j in itertools.product(range(3), repeat=2):
        di, dj = step * AXES[i], step * AXES[j]
        mixed = (metric(di+dj) - metric(di-dj) - metric(-di+dj) + metric(-di-dj))
        pure = metric(di) - 2 * metric(0*di) + metric(-di)
        scalar += mixed[i, j] / (4 * step**2) - pure[j, j] / step**2
    return scalar


def plaquette_curvature(hessian, step, frame):
    def corner(x):
        slope = hessian @ x
        return frame(slope / np.sqrt(1 - slope @ slope))

    scalar = 0.
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        di, dj = step * AXES[i], step * AXES[j]
        corners = [corner(x) for x in [0*di, di, di+dj, dj, 0*di]]
        holonomy = np.eye(2)
        for left, right in zip(corners[:-1], corners[1:]):
            advance, _ = polar(dagger(right) @ left)
            holonomy = advance @ holonomy
        area_axis = direction(np.cross(AXES[i], AXES[j]), PAULI)
        scalar -= 2 * np.imag(np.trace(area_axis @ holonomy)) / step**2
    return scalar


def slice_tests():
    frame, rest = three_spin_probe()
    h = 1e-4
    for v in AXES:
        link = dagger(rest) @ frame(h * v)
        cost = (1 - norm(link, "fro")**2 / 2) / h**2
        np.testing.assert_allclose(cost, .5, atol=2e-7)
    rotation, _ = np.linalg.qr(np.array([[1.,2.,-1.],[2.,1.,3.],[-3.,1.,1.]]))
    for principal in [[.8, 0, 0], [.7, .9, 0], [.7, -.9, 0], [.9, -.4, .6]]:
        hessian = rotation @ np.diag(principal) @ rotation.T
        measured = [plaquette_curvature(hessian, step, frame) for step in [.08, .04, .02]]
        intrinsic = intrinsic_scalar(hessian, .125)
        exact = np.sum(hessian*hessian) - np.trace(hessian)**2
        np.testing.assert_allclose(intrinsic, exact, atol=1e-12)
        assert abs(measured[-1] - intrinsic) < .002
        if abs(intrinsic) > 1e-8:
            assert abs(measured[-1]-intrinsic) < .28*abs(measured[-2]-intrinsic)
        print(f"Principal bends {principal}: intrinsic {intrinsic:+.7f}, "
              f"spin loop at a=.02 {measured[-1]:+.7f}")
    print(f"True doublet overlap deficit / tilt² {cost:.8f}")


def bose_operators():
    # Original CCR matrices in the unreduced basis, tested away from its cutoff.
    states = [(n-k, k) for n in range(10) for k in range(n+1)]
    indexes = {state: i for i, state in enumerate(states)}
    lowers = []
    for s in range(2):
        a = np.zeros((len(states), len(states)))
        for j, state in enumerate(states):
            if state[s]:
                prev = list(state)
                prev[s] -= 1
                a[indexes[tuple(prev)], j] = np.sqrt(state[s])
        lowers.append(a)
    js, boosts, velocities = [], [], []
    energy = np.diag([(sum(s)+1)/2 for s in states])
    for sigma in PAULI:
        m = sigma @ (1j*PAULI[1])
        j = sum(sigma[i,k] * lowers[i].T @ lowers[k] for i,k in itertools.product(range(2), repeat=2))/2
        f = sum(m[i,k] * lowers[i].T @ lowers[k].T for i,k in itertools.product(range(2), repeat=2))/2
        js.append(j)
        boosts.append((f + dagger(f))/2)
        velocities.append(1j*(f - dagger(f))/2)
    interior = np.array([sum(s) <= 5 for s in states])
    for i,j in itertools.product(range(3), repeat=2):
        cross = direction(np.cross(AXES[i], AXES[j]), js)
        np.testing.assert_allclose((comm(boosts[i], boosts[j])+1j*cross)[:, interior], 0, atol=1e-13)
        np.testing.assert_allclose((-1j*comm(boosts[i], velocities[j])-(i==j)*energy)[:, interior], 0, atol=1e-13)
    for k, v in zip(boosts, velocities):
        np.testing.assert_allclose(-1j*comm(k, energy), v, atol=1e-13)
    print("Full Fock CCR checked on all occupations through five")
    # Use noncollinear controls on the same mobile carrier. Track the two lowest
    # odd-number states and quantify effects from the cutoff in this calculation.
    odd = np.flatnonzero([sum(s) % 2 for s in states])
    p, q = np.array([.05,-.03,.04]), np.array([-.04,.06,.03])
    gx, gy = np.sqrt(1+p@p), np.sqrt(1+q@q)
    hx = (gx*energy+direction(p, velocities))[np.ix_(odd, odd)]
    hy = (gy*energy+direction(q, velocities))[np.ix_(odd, odd)]
    s = gx*gy-p@q
    link = expm(comm(hy,hx) * np.arccosh(s)/np.sqrt(s*s-1))
    _, vx = eigh(hx, subset_by_index=[0,1])
    _, vy = eigh(hy, subset_by_index=[0,1])
    bare_defect = norm(vx-vy@(dagger(vy)@vx))
    corrected = link@vx
    defect = norm(corrected-vy@(dagger(vy)@corrected))
    assert defect < 2e-5 and bare_defect > .05
    print(f"Independent normal pair: bare leakage {bare_defect:.3g}, "
          f"transport from clock commutator {defect:.2e} at occupation cutoff nine")


def axial_bose_spectrum(gamma, cutoff):
    # m_z=+1/2 block, |r+1,r>. The opposite block is its rotational partner.
    r = np.arange(cutoff)
    z = (gamma-1)/(gamma+1)
    energy = np.diag(gamma * (r+1.)).astype(complex)
    velocity = .5j * np.sqrt(gamma**2-1) * np.sqrt((r[:-1]+1)*(r[:-1]+2))
    energy += np.diag(velocity, -1) + np.diag(velocity.conj(), 1)
    vals, vecs = eigh(energy, subset_by_index=[0,1])
    probs = abs(vecs[:, 0])**2
    law = (r+1) * (1-z)**2 * z**r
    return vals, probs @ (r+1), np.sum(abs(probs-law))


def moving_probe():
    # Exactly conditioned Bloch k=0 on the developable slice, reduced to m_z=1/2.
    a, hopping, gap = .4, .8, 1.5
    r = np.arange(50)
    offdiag = np.sqrt((r[:-1]+1)*(r[:-1]+2))/2
    boost = np.diag(offdiag, 1) + np.diag(offdiag, -1)
    ev, frame = eigh(boost)
    for kappa in [.20, .10, .05, .025]:
        kinetic = (frame*(4*hopping*np.sin(.5*a*kappa*ev)**2/a**2))@frame.T
        h = gap*np.diag(r)+kinetic
        low = eigh(h, eigvals_only=True, subset_by_index=[0,0])[0]
        upper = 2*hopping*np.tanh(a*kappa/2)**2/a**2
        lower = upper-hopping**2*kappa**4/(gap-upper)
        assert lower < low <= upper+1e-13
        print(f"Rank-one bend {kappa:g}: true bare band shift / kappa² "
              f"{low/kappa**2:.8f}, predicted limit {hopping/2:g}")


def alignment_bond():
    # All operations here conserve total number, or act on vectors whose
    # created particles fit in the explicitly chosen degree-six cutoff.
    states = [n for n in itertools.product(range(7), repeat=4) if sum(n)<=6]
    indexes = {n: i for i,n in enumerate(states)}
    lowers = []
    for j in range(4):
        a = np.zeros((len(states), len(states)))
        for col, n in enumerate(states):
            if n[j]:
                prev = list(n)
                prev[j] -= 1
                a[indexes[tuple(prev)], col] = np.sqrt(n[j])
        lowers.append(a)
    a,b,c,d = lowers
    l = -1j*(a.T@c+b.T@d-c.T@a-d.T@b)
    l2 = l@l
    # At degree four this polynomial is 192 times the |L|>=4 projector.
    detect = l2@(l2-4*np.eye(len(l)))
    order = [(1,0,1,0),(1,0,0,1),(0,1,1,0),(0,1,0,1)]
    source = np.eye(len(l))[:, [indexes[s] for s in order]]
    boost_x = (a.T@b.T+a@b)/2
    response = source.T@boost_x@detect@boost_x@source/192
    expected = np.array([[36,0,0,0],[0,24,24,0],[0,24,24,0],[0,0,0,36]])/192
    np.testing.assert_allclose(response,expected,atol=2e-15)
    print("Relative-boost alignment eigenvalues", np.round(np.linalg.eigvalsh(response),6))
    # The identical rank-one squeeze is manifestly outside the real boost family.
    # Each finite homogeneous piece of the product lies in the bond kernel.
    common_pair = (a.T@a.T+c.T@c.T)/4
    seed = source[:,0]
    nonboost = seed + common_pair@seed + common_pair@(common_pair@seed)/2
    assert norm(detect@nonboost) < 1e-11
    # At lambda=1/2 the extra product ground can be distinguished by its clock invariant.
    lam = .5
    coeff = [1.]
    for j in range(1,45):
        coeff.append(lam*np.sqrt((2*j+1)/(2*j))*coeff[-1])
    coeff = np.asarray(coeff)
    coeff /= norm(coeff)
    numbers = 2*np.arange(len(coeff))+1
    nbar = (coeff**2)@numbers
    a2 = (coeff[1:]*coeff[:-1])@np.sqrt(numbers[1:]*(numbers[1:]-1))
    mu2 = ((1+nbar)/2)**2-(a2/2)**2
    np.testing.assert_allclose(mu2,1.25,atol=3e-13)
    print(f"False common-normal product, reconstructed mu² {mu2:.9f}")


if __name__ == "__main__":
    slice_tests()
    bose_operators()
    moving_probe()
    alignment_bond()
    for gamma in [1., 1.8, 3., 5., 10.]:
        energies, gamma_readout, law_error = axial_bose_spectrum(gamma, 180)
        np.testing.assert_allclose(energies, [1, 2], atol=2e-10)
        np.testing.assert_allclose(gamma_readout, gamma, atol=2e-8)
        assert law_error < 1e-9
        print(f"Bose tilt gamma={gamma:g}: ground {energies[0]:.10f}, "
              f"angular readout {gamma_readout:.10f}, law L1 error {law_error:.2e}")
