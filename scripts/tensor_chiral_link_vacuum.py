"""Separate link frames, the scalar vacuum pinching gap and a flat-frame twist."""
from itertools import product

import numpy as np


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
EYE = np.eye(2)


def frame_operators(links):
    n = round(links.shape[0]**(1/3))
    indices = list(product(range(n), repeat=3))
    momenta = np.zeros((3, n**3, n**3), dtype=complex)
    for x, loc in enumerate(indices):
        for j in range(3):
            dst = list(loc)
            dst[j] = (dst[j]+1) % n
            y = indices.index(tuple(dst))
            momenta[:, x, y] = -.5j*links[x, j]
            momenta[:, y, x] = .5j*links[x, j]
    d = sum(np.kron(s, p) for s, p in zip(PAULI, momenta))
    scalar = sum(p @ p for p in momenta)
    commutator_norm = sum(np.linalg.norm(momenta[i] @ momenta[j]-momenta[j] @ momenta[i])**2
                           for i in range(3) for j in range(i))
    return d, scalar, commutator_norm


def pinching_test():
    n, mass = 3, .8
    flat = np.broadcast_to(np.eye(3), (n**3, 3, 3)).copy()
    rng = np.random.default_rng(203)
    one = flat+.17*rng.uniform(-1, 1, flat.shape)
    for first, second in [(flat,flat), (one,one), (one,flat)]:
        left, left_q, left_c = frame_operators(first)
        right, right_q, right_c = frame_operators(second)
        cross = mass*np.eye(len(left))
        h = np.block([[left,cross],[cross,-right]])
        levels = np.linalg.eigvalsh(h)
        e = (np.sqrt(mass**2+np.linalg.eigvalsh(left_q)).sum()
             +np.sqrt(mass**2+np.linalg.eigvalsh(right_q)).sum()+levels[levels < 0].sum())
        mismatch = np.linalg.norm(left-right)**2
        np.testing.assert_allclose(mismatch, np.sum((first-second)**2), atol=1e-12)
        bound = (mass**2*mismatch+left_c+right_c)/(8*max(abs(levels))**3)
        assert e >= bound-1e-11
        assert (abs(e) < 1e-10) == (abs(bound) < 1e-10)
        print(f'vacuum excess {e:.9g}, lower bound {bound:.9g}')


def twist_check():
    n, mass, winding = 10, .7, 1
    kappa = 4*np.pi*winding/n
    angles = np.arange(n)*kappa
    cx = np.diag(np.cos(angles))
    sx = np.diag(np.sin(angles))
    px = (np.roll(np.eye(n), -1, axis=0)-np.roll(np.eye(n), 1, axis=0))/(2j)
    grid = 2*np.pi*np.arange(n)/n
    momentum = np.sin(grid)
    excess = 0.
    for ky, kz in product(momentum, repeat=2):
        d = (np.kron(PAULI[0], px)
             +np.kron(PAULI[1], ky*cx+kz*sx)+np.kron(PAULI[2], -ky*sx+kz*cx))
        evals = np.linalg.eigvalsh(d)
        r = np.sqrt(np.cos(kappa/2)**2*momentum**2+ky**2+kz**2)
        shift = np.sin(kappa/2)*np.cos(grid)
        predicted = np.sort(np.r_[shift+r, shift-r])
        np.testing.assert_allclose(evals, predicted, atol=1e-10)
        excess += 2*np.sqrt(mass**2+momentum**2+ky**2+kz**2).sum()-np.hypot(evals,mass).sum()
    assert excess > 0.
    print(f'flat common metric, rotating raw frame: vacuum excess/site {excess/n**3:.9g}')


def helicity_modulus():
    n, mass = 64, .8
    angles = 2*np.pi*np.arange(n)/n
    sx, sy, sz = np.meshgrid(np.sin(angles), np.sin(angles), np.sin(angles), indexing='ij')
    cx = np.cos(angles)[:, None, None]
    radius = np.sqrt(sx**2+sy**2+sz**2+mass**2)
    expected = np.mean(cx**2*(sy**2+sz**2)/radius**3)/4
    h = .0003
    shift = np.sin(h/2)*cx
    r = np.sqrt(np.cos(h/2)**2*sx**2+sy**2+sz**2)
    actual = np.mean(2*radius-np.hypot(r+shift, mass)-np.hypot(r-shift, mass))/h**2
    np.testing.assert_allclose(actual, expected, rtol=2e-7)
    print(f'unit-spacing twist δ² coefficient {actual:.9g}, predicted {expected:.9g}')


def staggered_branch():
    mass, amp = .7, .45
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1., -1.])
    for mom, d in [((0., 0., 0.), amp), ((1.4, -.3, .52), -.2)]:
        x, y, z = mom
        left = np.kron(PAULI[0], x*sz)+np.kron(y*PAULI[1]+z*PAULI[2], EYE)
        right = left+np.kron(sx, d*sy)
        h = np.block([[left, mass*np.eye(4)], [mass*np.eye(4), -right]])
        r2 = mass**2+x*x+y*y+z*z
        split = np.sqrt(d**4/4+mass**2*d*d)
        expected = np.repeat([r2+d*d/2-split, r2+d*d/2+split], 4)
        np.testing.assert_allclose(np.linalg.eigvalsh(h @ h), expected)
    nodes, weights = np.polynomial.legendre.leggauss(90)
    # All four reflected quadrants along each axis give the same integrand.
    theta = (nodes+1)*np.pi/4
    weights = weights/2
    weight3 = weights[:, None, None]*weights[None, :, None]*weights[None, None, :]
    uu, vv, ww = np.meshgrid(np.sin(theta)**2, np.sin(theta)**2,
                             np.sin(theta)**2, indexing='ij')
    q = uu+vv+ww
    d2 = amp**2*np.cos(theta)[:, None, None]**2
    def density(a):
        r2 = mass**2+q/a**2
        root_p = np.sqrt(r2*(r2+d2))
        root_q = np.sqrt(r2*(r2+d2)-mass**2*d2)
        filled_trace = np.sqrt(2*r2+d2+2*root_q)
        scalar_trace = np.sqrt(r2)+np.sqrt(r2+d2)
        gap = 2*mass**2*d2/((root_p+root_q)*(filled_trace+scalar_trace))
        return np.sum(weight3*gap)/a**3
    slope = (density(.0125)-density(.025))/np.log(2.)
    expected = mass**2*amp**2/np.pi**2
    np.testing.assert_allclose(slope, expected, rtol=.002)
    print('staggered extra-gap log coefficient', round(slope, 8),
          'expected', round(expected, 8))


if __name__ == '__main__':
    pinching_test()
    twist_check()
    helicity_modulus()
    staggered_branch()
