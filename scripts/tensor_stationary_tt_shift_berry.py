"""Mixed shear–shift ground-state curvature of the stationary scalar–Proca ports.

The shear is (+,-,0) and the shift is (1,-1,0), both with sqrt(2) cos(z)
on a torus of side 2 pi. Berry curvature convention: 2 Im <d_sigma|d_beta>.
All results are per coordinate volume and use hbar=1.
"""
from itertools import combinations, product
from math import pi

import numpy as np
from scipy.linalg import block_diag, eigh, solve

from tensor_static_proca_clock_ports import cell, counts
from tensor_stationary_signed_vacuum import positive_root

PLANES = list(combinations(range(3), 2))
SHAPE = np.diag([-1., 1., 0.])
SHAPE2 = np.diag([0., -1., 1.])
SHIFT = np.array([1., -1., 0.])
WEIGHTS = (-1, 3, -3, 1)


def wedge(v):
    a = np.zeros((3, 3), dtype=np.asarray(v).dtype)
    for t, (i, j) in enumerate(PLANES):
        a[t, j], a[t, i] = v[i], -v[j]
    return a


def flat(s, m, vector):
    d = 3 if vector else 1
    identity = np.eye(d)
    zero = np.zeros_like(identity)
    der = wedge(s) if vector else s[:, None]
    tail = np.hstack((der, np.zeros_like(der)))
    if vector:
        div = s.conj()[None, :] / m
        tail = np.vstack((tail, np.hstack((np.zeros_like(div), div))))
    L = np.vstack((np.hstack((m * identity, zero)), np.hstack((zero, identity)), tail))
    J = np.block([[zero, identity], [-identity, zero]])
    h = 1j * L @ J @ L.conj().T
    p2 = np.vdot(s, s).real
    omega = np.sqrt(m**2 + p2)
    proj = h @ h / omega**2
    neg = (proj - h/omega)/2
    pos = (proj + h/omega)/2
    dark = np.eye(len(h)) - proj
    kinetic_root = identity.astype(complex)
    if vector:
        kinetic_root += np.outer(s, s.conj())/(m*(omega+m))
    invroot = np.linalg.inv(kinetic_root)
    q = kinetic_root / np.sqrt(2*omega)
    p = 1j * invroot * np.sqrt(omega/2)
    return L, J, omega, neg, pos, dark, np.vstack((q, -p)), np.vstack((q, p))


def dL(s, t, m, vector):
    """Fourier matrix derivatives output t, input s, divided by fhat."""
    d = 3 if vector else 1
    zero = np.zeros((d, d), dtype=complex)
    if vector:
        d_curl = SHAPE2 @ wedge(s) - wedge(t) @ SHAPE
        d_div = t.conj()[None, :] @ SHAPE / m
        strain = np.block([[zero, zero], [zero, zero], [d_curl, zero],
                           [np.zeros((1, d)), d_div]])
        shift = np.block([[zero, zero], [wedge(SHIFT).T @ wedge(s), zero],
                          [zero, zero], [m*SHIFT[None, :], np.zeros((1, d))]])
    else:
        ds = SHAPE @ s[:, None]
        strain = np.block([[zero, zero], [zero, zero], [ds, np.zeros_like(ds)]])
        shift = np.zeros_like(strain)
        shift[1, 0] = SHIFT @ s
    return strain, shift


def single_pair(s, t, m, vector, coordinate):
    Ls, J, es, neg, _, _, _, create = flat(s, m, vector)
    Lt, _, et, _, pos, dark, annih, _ = flat(t, m, vector)
    forward, reverse = dL(s, t, m, vector), dL(t, s, m, vector)
    mode_pairs, bands = [], []
    for index, (df, dr) in enumerate(zip(forward, reverse)):
        bands.append(1j * (df @ J @ Ls.conj().T + Lt @ J @ dr.conj().T))
        if vector and coordinate and index == 0:
            # A_phys=S_1 A_coord; pi_phys=S_1^{-T} pi_coord.
            frame = block_diag(SHAPE, -SHAPE)
            df, dr = df + Lt @ frame, dr + Ls @ frame
        dG = dr.conj().T @ Ls + Lt.conj().T @ df
        mode_pairs.append(annih.conj().T @ dG @ create)
    gap = es + et
    bos = np.vdot(mode_pairs[0], mode_pairs[1]).imag / gap**2
    car = np.array([2*np.trace(neg @ bands[0].conj().T @ P @ bands[1]).imag/g**2
                    for P, g in ((pos, gap), (dark, es))])
    scalar_prediction = np.linalg.norm(mode_pairs[0])**2 / (4*gap)
    return np.array([bos, *car, scalar_prediction])


def species(n, m, vector, coordinate=True, sign=1):
    a = 2*pi/n
    smode = np.expm1(sign*2j*pi*np.arange(n)/n)/(sign*a)
    total = np.zeros(4)
    for i, j, l in product(range(n), repeat=3):
        s = smode[[i, j, l]]
        for k in (-1, 1):
            t = smode[[i, j, (l+k)%n]]
            total += .5 * single_pair(s, t, m, vector, coordinate)
    total /= (2*pi)**3
    if not vector:
        np.testing.assert_allclose(total[0], sign*a*total[3], atol=2e-13)
    return total[:3]


def scan(n, base, coordinate=True, sign=1):
    total = np.zeros(3)
    rows = []
    for j, w in enumerate(WEIGHTS, 1):
        m = base*np.sqrt(j)
        for vector, weight in ((False, -3*w), (True, w)):
            b, f = counts(weight)
            r = species(n, m, vector, coordinate, sign)
            total += r * np.array([b, f, f])
            rows.append(r)
    return total, np.array(rows)


def filled_vectors(grid, f, mass, strain, shift, vector, eta):
    """Occupied eigenvectors of the complete real-space port on a finite parameter loop."""
    d0, d1 = grid
    n = len(f)
    s1 = np.diag(np.exp(strain*(f[:, None]*np.diag(SHAPE)).ravel()))
    s2 = np.diag(np.exp(strain*(f[:, None]*np.diag(SHAPE2)).ravel()))
    der = s1 @ d0
    curl = s2 @ d1 @ np.diag(1/np.diag(s1))
    i1 = shift * np.kron(np.diag(f), SHIFT[None, :]) @ np.diag(1/np.diag(s1))
    i2 = shift * s1 @ np.kron(np.diag(f), wedge(SHIFT).T) @ np.diag(1/np.diag(s2))
    if vector:
        k = 3*n
        I = np.eye(k)
        Z = np.zeros_like(I)
        top = np.block([[mass*positive_root(I-i1.T@i1), Z], [i2@curl, I]])
        rest = np.block([[positive_root(I-i2.T@i2)@curl, Z], [mass*i1, der.T/mass]])
    else:
        k = n
        I = np.eye(k)
        Z = np.zeros_like(I)
        top = np.block([[mass*I, Z], [i1@der, I]])
        lower = positive_root(np.eye(3*n)-i1.T@i1)@der
        rest = np.hstack([lower, np.zeros_like(lower)])
    L = np.vstack([top, rest])
    J = np.block([[Z, I], [-I, Z]])
    W = np.hstack([-solve(top.T, rest.T).T, np.eye(len(rest))])
    h = 1j*L@J@L.T + eta*W.T@W
    energies, vectors = eigh(h, subset_by_index=[0,k])
    assert energies[-2] < 0 < energies[-1]
    return vectors[:, :-1]


def overlap_loop(n, m, vector, step, guard):
    d0, d1, _, _ = cell(n, curved=False, variable_lapse=False)
    z = np.tile(np.arange(n)*2*pi/n, n*n)
    f = np.sqrt(2)*np.cos(z)
    loop = [filled_vectors((d0, d1), f, m, u*step, v*step, vector, guard)
            for u, v in ((-1,-1), (1,-1), (1,1), (-1,1))]
    phase = np.prod([np.linalg.slogdet(u.conj().T@v)[0] for u,v in
                     zip(loop,loop[1:]+loop[:1])])
    return np.angle(phase)/(4*step**2*(2*pi)**3)


def ultraviolet_check():
    """Direct matrix limit and an elementary certified sign for the Brillouin average."""
    for theta in ((1.2, -.4, .23), (1.7, .8, -1.3), (-2.2, 1.3, .7)):
        step = 2e-5
        s = np.expm1(1j*np.array(theta))
        t = s.copy()
        t[2] = np.expm1(1j*(theta[2]+step))
        m = .8*step
        x = abs(s)**2
        r, d, p = np.linalg.norm(s), x[0]-x[1], x[0]+x[1]
        expected_boson = d*d/(8*r**3)
        expected_guard = -p/(2*r)+d*d/(2*r**3)
        np.testing.assert_allclose(single_pair(s,t,m,True,True)[:3],
                                   [expected_boson,0.,expected_guard],atol=2e-5)
        # Individual complex Fourier blocks may retain an odd imaginary-momentum term.
        np.testing.assert_allclose(single_pair(s,t,m,False,True)[:3],
                                   [expected_boson,0.,0.],atol=2e-5)
    n = 256
    x2 = 4*np.sin(pi*(.5+np.arange(n))/n)**2
    xx, yy = x2[:, None], x2[None, :]
    means = []
    for zz in x2:
        r = np.sqrt(xx+yy+zz)
        means.append(np.mean(4*(xx-yy)**2/r**3-1.5*(xx+yy)/r))
    avg = np.mean(means)
    error = 32.5*np.sqrt(3)*pi/n
    assert avg+error < 0
    print(f"UV mean {avg:.10f}; conservative deterministic midpoint error {error:.5f}")


def main():
    ultraviolet_check()
    for n in (3, 5):
        total, rows = scan(n, .8)
        print(f"n={n}, m=.8, coordinate-form oscillator, columns boson, CAR active, CAR dark")
        print("light scalar", rows[0], "light Proca", rows[1])
        print("all carriers", total, "sum", total.sum())
        assert abs(total.sum()) > 1e-4
    reverse, _ = scan(3, .8, sign=-1)
    reference, _ = scan(3, .8)
    np.testing.assert_allclose(reverse, -reference, atol=5e-13)
    half_density, _ = scan(3, .8, coordinate=False)
    print("n=3, orthonormal cochain identification", half_density, "sum", half_density.sum())
    np.testing.assert_allclose(half_density[1:], reference[1:])
    expected = species(3, .8, True)[1:].sum()
    for guard in (.47, 2.3):
        measured = overlap_loop(3, .8, True, .0007, guard)
        np.testing.assert_allclose(measured, expected, rtol=8e-6)
        print(f"Proca finite loop, guard {guard}, curvature {measured:.10g}, Kubo {expected:.10g}")
    print("Changing forward to backward on all bonds reverses the mixed curvature.")


if __name__ == '__main__':
    main()
