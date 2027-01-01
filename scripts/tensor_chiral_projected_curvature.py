"""Projected clock density on the Wilson chiral lattice, with two coframe couplings."""
from itertools import product

import numpy as np


PAULI = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.])]


def momenta(n, half=False):
    axes = 2*np.pi*(np.arange(n)+.5*half)/n
    return np.stack(np.meshgrid(*([axes]*3), indexing='ij'), axis=-1)


def symbols(k, mass, wilson=1.):
    p, c = np.sin(k), np.cos(k)
    w = mass+wilson*(3-c.sum(axis=-1))
    s = np.concatenate((p, w[...,None]), axis=-1)
    tangents = np.zeros(k.shape[:-1]+(3,4))
    for i in range(3):
        tangents[...,i,i] = c[...,i]
    tangents[..., :,3] = wilson*p
    b = np.einsum('...a,...ia->...i', s, tangents)/(1+mass*wilson)
    return s, tangents, b


def projected(k, q, strain, mass, repaired):
    src, _, b0 = symbols(k, mass)
    dst, _, b1 = symbols(k+q, mass)
    mean = (src+dst)/2
    delta = dst-src
    if repaired:
        _, tangents, _ = symbols(k+q/2, mass)
        vertex = np.einsum('ij,...j,...ia->...a', strain, (b0+b1)/2, tangents)
    else:
        vertex = np.zeros_like(src)
        vertex[..., :3] = np.einsum('ij,...j->...i', strain, mean[..., :3])
    omega0 = np.linalg.norm(src, axis=-1)
    omega1 = np.linalg.norm(dst, axis=-1)
    transverse = np.sum(delta**2, axis=-1)[...,None]*mean
    transverse -= np.sum(mean*delta, axis=-1)[...,None]*delta
    return np.sum(transverse*vertex, axis=-1)/(omega0*omega1*(omega0+omega1))


def dense_test(n, cell_q, strain, mass):
    q = 2*np.pi*np.array(cell_q)/n
    sites = np.array(list(product(range(n), repeat=3)))
    ident = np.eye(n**3)
    shifts = [np.roll(ident.reshape(n,n,n,n**3), -1, axis=j).reshape(n**3, n**3)
              for j in range(3)]
    p = [(t-t.T)/(2j) for t in shifts]
    c = [(t+t.T)/2 for t in shifts]
    w = mass*ident+3*ident-sum(c)
    b = [(pi @ ci+w @ pi)/(1+mass) for pi,ci in zip(p,c)]
    f = np.diag(np.cos(sites @ q))
    f4 = np.kron(np.eye(4), f)
    # A finite displacement orbit preserves all four commuting flat ports.
    # Directly test its local scalar/filled cancellation at a nonconstant clock.
    values, vecs = np.linalg.eigh((f @ b[0]+b[0] @ f)/2)
    move = (vecs*np.exp(-.4j*values)) @ vecs.conj().T
    np.testing.assert_allclose(move.imag, 0., atol=3e-14)
    transported = [move @ pp @ move.conj().T for pp in (*p, w)]
    moved_omega = sum(pp @ pp for pp in transported)
    vals, vv = np.linalg.eigh(moved_omega)
    inv = (vv/np.sqrt(vals)) @ vv.conj().T
    mean_density = sum(pp @ inv @ pp for pp in transported)-(vv*np.sqrt(vals)) @ vv.conj().T
    np.testing.assert_allclose(mean_density, 0., atol=4e-13)
    for repaired in (False, True):
        dp = [np.zeros_like(p[0]) for _ in range(3)]
        dw = np.zeros_like(p[0])
        for i, j in product(range(3), repeat=2):
            if repaired:
                hf = np.diag(np.cos(sites @ q+q[i]/2)*strain[i,j]) @ shifts[i]
                ch, sh = (hf+hf.T)/2, (hf-hf.T)/(2j)
                dp[i] += (ch @ b[j]+b[j] @ ch)/2
                dw += (sh @ b[j]+b[j] @ sh)/2
            else:
                dp[i] += strain[i,j]*(f @ p[j]+p[j] @ f)/2

        def read(scale):
            ports = [pi+scale*di for pi,di in zip(p,dp)]
            wm = w+scale*dw
            d = sum(np.kron(matrix, op) for matrix,op in zip(PAULI,ports))
            mspin = np.kron(np.eye(2), wm)
            h = np.block([[d, mspin],[mspin, -d]])
            spectrum, basis = np.linalg.eigh(h)
            occ = basis[:, spectrum < 0]
            fermion = np.trace(occ.conj().T @ ((h @ f4+f4 @ h)/2) @ occ)
            ports.append(wm)
            lam, v = np.linalg.eigh(sum(port @ port for port in ports))
            omega = (v*np.sqrt(lam)) @ v.conj().T
            inv = (v/np.sqrt(lam)) @ v.conj().T
            boson = np.trace(f @ omega+sum(port @ f @ port for port in ports) @ inv)
            return (fermion+boson).real/n**3

        step = 3e-5
        # Real cosine readout times real cosine strain has mean-square factor 1/2.
        direct = (read(step)-read(-step))/step
        predicted = projected(momenta(n), q, strain, mass, repaired).mean()
        np.testing.assert_allclose(direct, predicted, rtol=2e-6, atol=3e-9)
        print('physical ground,', 'tangent' if repaired else 'fixed Wilson',
              f'density response {direct:.9g}, predicted {predicted:.9g}')


def infrared_test():
    q = np.array([.012, -.009, .006])
    x = np.array([.2, -.6, .9])
    k = momenta(39, half=True)
    gauge = np.outer(2*np.sin(q/2), x)
    assert np.abs(projected(k, q, gauge, .43, True)).max() < 1e-15
    s, tan, b = symbols(k, .43)
    omega = np.linalg.norm(s, axis=-1)
    sx = np.sum(s*tan[...,0,:], axis=-1)
    sy = np.sum(s*tan[...,1,:], axis=-1)
    product = sy[...,None]*tan[...,0,:]-sx[...,None]*tan[...,1,:]
    coeff = np.mean(np.sum(product**2, axis=-1)/omega**3)/(4*(1+.43))
    strain = np.array([[.7, -.3, .2], [.06, .1, -.44], [.32, .41, .5]])
    kernel = projected(k, q, strain, .43, True).mean()
    target = coeff*(q @ q*np.trace(strain)-q @ strain @ q)
    np.testing.assert_allclose(kernel, target, rtol=.001)
    print(f'tangent finite-q prediction {kernel:.10g}, curvature approximation {target:.10g}')
    for mass in (.43, .08, 0.):
        k = momenta(72, half=True)
        s, _, _ = symbols(k, mass)
        omega = np.linalg.norm(s, axis=-1)
        sx,sy,sz,w = np.moveaxis(s, -1, 0)
        cx,cy,cz = np.moveaxis(np.cos(k), -1, 0)
        long = np.mean(sx**2*(1-(mass+3-cy-cz)*cx)/omega**3)/2
        transverse = np.mean(sy**2/omega**3)/2
        assert long > 0 and transverse > 0
        print(f'ma={mass:g}, fixed-Wilson longitudinal/transverse {long:.9g}/{transverse:.9g}')


if __name__ == '__main__':
    dense_test(3, [1,1,0], np.array([[.5,.4,0],[.2,-.3,0],[0,0,.6]]), .6)
    infrared_test()
