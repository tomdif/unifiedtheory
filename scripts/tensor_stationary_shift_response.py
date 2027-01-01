"""Stationary Proca minus three scalar shift response on a periodic cochain grid."""
from itertools import product

import numpy as np
from scipy.integrate import quad
from scipy.special import dawsn


WEIGHTS = np.array([-1, 3, -3, 1])


def continuum(mass_scale, wave):
    def integrand(t):
        x = t*wave**2
        f = 2*dawsn(np.sqrt(x)/2)/np.sqrt(x)
        return np.exp(-t*mass_scale**2)*(-np.expm1(-t*mass_scale**2))**3/t**2*((2+x/2)*f-1)
    return -wave**2/(4*(4*np.pi)**2)*quad(integrand, 0., np.inf, epsabs=1e-12)[0]


def matrix_element(src, dst, mass, axis):
    ident = np.eye(3)
    b = ident[axis]
    def matrices(v):
        omega = np.sqrt(mass**2+np.vdot(v, v).real)
        # These forms are regular even at the zero momentum.
        outer = v[:,None]*v.conj()[None,:]
        return (omega, ident+outer/(mass*(omega+mass)),
                ident-outer/(omega*(omega+mass)))
    e, root, inv = matrices(src)
    ep, rootp, invp = matrices(dst)
    v, vp = src[axis], dst[axis]
    c = v*ident+np.outer(dst-src,b)
    cp = vp*ident+np.outer(src-dst,b)
    fwd = np.sqrt(ep/e)*invp @ c @ root
    rev = np.sqrt(e/ep)*rootp @ cp.conj().T @ inv
    scalar = abs(np.sqrt(ep/e)*v+np.sqrt(e/ep)*vp.conj())**2
    proca = np.sum(abs(fwd+rev)**2)
    diff = proca-3*scalar
    predicted = (0. if axis == 0 else
                 2*abs(dst[0]-src[0])**2*(mass**2+abs(src[2])**2)/(e*ep))
    np.testing.assert_allclose(diff, predicted, atol=2e-10, rtol=5e-13)
    return np.array([scalar, proca])/(e+ep)


def gridsum(n, length, mass_scale, wave):
    a = length/n
    nshift = round(wave*length/(2*np.pi))
    assert np.isclose(nshift*2*np.pi/length, wave)
    s2 = (2*np.sin(np.pi*np.arange(n)/n)/a)**2
    yz = s2[:,None]+s2[None,:]
    kz2 = s2[None,:]
    total = 0.
    for ix, sx in enumerate(s2):
        sxp = s2[(ix+nshift)%n]
        filtered = np.zeros_like(yz)
        for j, coef in enumerate(WEIGHTS, 1):
            m2 = j*mass_scale**2
            e = np.sqrt(yz+sx+m2)
            ep = np.sqrt(yz+sxp+m2)
            filtered += coef*(m2+kz2)/(e*ep*(e+ep))
        total += filtered.sum()
    return -(2*np.sin(wave*a/2)/a)**2*total/(4*length**3)


def direct_check():
    counts, a, mass = (3, 2, 2), .8, .91
    size = np.prod(counts)
    i0 = np.eye(size)
    axes = [np.roll(i0.reshape(counts+(size,)), -1, axis=i).reshape(size,size)
            for i in range(3)]
    d = [(u-i0)/a for u in axes]
    z = np.zeros_like(i0)
    grad = np.vstack(d)
    curl = np.block([[-d[1],d[0],z],[-d[2],z,d[0]],[z,-d[2],d[1]]])
    kinetic = np.eye(3*size)+grad @ grad.T/mass**2
    stiff = mass**2*np.eye(3*size)+curl.T @ curl
    shape = np.array(list(product(*(range(n) for n in counts))))
    f = np.diag(np.cos(2*np.pi*shape[:,0]/counts[0]))

    def vacuum(g, k, coupling, b):
        gfull = np.block([[g, b*coupling.T],[b*coupling, k]])
        val, vec = np.linalg.eigh(gfull)
        assert val.min() > 0
        root = (vec*np.sqrt(val)) @ vec.T
        zero, ident = np.zeros_like(k), np.eye(len(k))
        j = np.block([[zero, ident],[-ident, zero]])
        return np.linalg.eigvalsh(1j*(root @ j @ root))[len(k):].sum()/2

    for axis in (0, 1):
        base = [z,z,z]
        base[axis] = f
        i1 = np.hstack(base)
        fx, fy, fz = base
        i2 = np.block([[-fy,-fz,z],[fx,z,-fz],[z,fx,fy]])
        c_scalar = f @ d[axis]
        c_proca = i2 @ curl + grad @ i1
        def raw(b):
            return np.array([vacuum(mass**2*i0+grad.T @ grad, i0, c_scalar, b),
                             vacuum(stiff, kinetic, c_proca, b)])
        reference = raw(0.)
        if axis == 0:
            for amplitude in (.1, .3, .6):
                shifted = raw(amplitude)-reference
                assert abs(shifted[1]-3*shifted[0]) < 1e-10
        def hessian(b):
            return (raw(b)+raw(-b)-2*reference)/b**2
        actual = (4*hessian(.012)-hessian(.024))/3
        freq = np.array([2*np.pi/counts[0],0.,0.])
        predicted = np.zeros(2)
        for index in shape:
            k = 2*np.pi*index/np.array(counts)
            src = np.expm1(1j*k)/a
            dst = np.expm1(1j*(k+freq))/a
            predicted -= matrix_element(src, dst, mass, axis)/8
        np.testing.assert_allclose(actual, predicted, rtol=8e-7, atol=2e-8)
        print('single-mass direct symplectic test, axis', axis,
              'scalar/proca', np.round(actual, 7), 'max discrepancy',
              f'{np.max(np.abs(actual-predicted)):.2g}')


def longitudinal_forms():
    # Nonzero temporal Fourier frequency and a non-sinusoidal periodic profile.
    n, a = 7, .61
    ident = np.eye(n)
    shift = np.roll(ident, -1, axis=0)
    d = (shift-ident)/a
    clock = np.arange(n)*2*np.pi/n
    b = np.diag(.4*np.cos(clock)+.1*np.sin(2*clock)+.08)
    g1 = np.block([[ident, -b],[-b, ident+b @ b]])
    for z in (0j, .73j, 1.8j):
        d0 = np.vstack([z*ident, d])
        d1 = np.hstack([-d, z*ident])
        scalar = d0.conj().T @ g1 @ d0
        top = d1 @ np.linalg.solve(g1, d1.conj().T)
        np.testing.assert_allclose(top, shift @ scalar @ shift.T, atol=5e-13)


def check():
    longitudinal_forms()
    direct_check()
    length = 4*np.pi
    for k in (1., 2.):
        expected = continuum(1., k)
        print(f'M=1, k={k:g}, continuum infinite-volume E″/V {expected:.11g}')
        table = []
        for n in (16, 32, 64, 128, 256):
            result = gridsum(n, length, 1., k)
            table.append(result)
            print(f'  L=4π, N={n:3d}, a={length/n:.6f}, transverse {result:.11g}')
        extrapolation = (4*table[-1]-table[-2])/3
        print(f'  linear extrapolation in a² {extrapolation:.11g}')
        # The table retains the independently finite physical box.
        assert abs(table[-1]-expected) < .004*abs(expected)
        assert abs(extrapolation-expected) < .001*abs(expected)


if __name__ == '__main__':
    check()
