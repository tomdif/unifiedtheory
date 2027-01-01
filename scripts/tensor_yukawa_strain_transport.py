"""A dynamical pinned auxiliary realizes a Yukawa shear-velocity connection."""
import numpy as np
from math import comb
from numpy.polynomial.legendre import leggauss
from tensor_static_proca_clock_ports import cell, weighted_matrices


def pair_inertia(omega, force, connection):
    u, v = omega[:, None], omega[None, :]
    corrected = force+(u+v)*(u*connection+v*connection.T)
    terms = .25*corrected**2/(u*v*(u+v)**3)
    return terms


def heavy_modes(omega, r, eps, stiffness):
    """Columns are two low modes followed by the two fast modes, all mass normalized."""
    size = len(omega)
    frequencies = np.zeros(2*size)
    vectors = np.zeros((2*size, 2*size))
    for i, physical in enumerate(omega):
        kappa = physical**2+r
        pin = np.array([-1., kappa/np.sqrt(eps)])
        block = np.diag([physical**2, 0])+stiffness**2*np.outer(pin, pin)
        eigen, basis = np.linalg.eigh(block)
        high = eigen[1]
        low = physical**2*stiffness**2*kappa**2/(eps*high)
        frequencies[[i, i+size]] = np.sqrt([low, high])
        vectors[np.ix_([i, i+size],[i, i+size])] = basis
    return frequencies, vectors


def finite_pair():
    omega = np.array([1.3, 2.2])
    v = np.array([[.8, .85], [.85, -.23]])
    r = .4
    a = -.25*v/(omega[None, :]**2+r)
    expected = pair_inertia(omega, v, a).sum()
    print(f"Reduced pair inertia {expected:.10f}")
    gaps = []
    for eps in (.2, .02, .002, .0002):
        freq, basis = heavy_modes(omega, r, eps, 100./np.sqrt(eps))
        force = np.zeros((4, 4))
        force[:2, :2] = v
        connection = np.zeros((4, 4))
        connection[:2, 2:] = -.25*v/np.sqrt(eps)
        terms = pair_inertia(freq, basis.T@force@basis, basis.T@connection@basis)
        high = terms.sum()-terms[:2, :2].sum()
        gaps.append(abs(terms.sum()-expected))
        print(f"auxiliary inertia {eps:g}  total {terms.sum():.10f}  "
              f"heavy contribution {high:.9g}  minimum heavy frequency {freq[2:].min():.3f}")
    assert gaps[-1] < .003*gaps[0]


def continuum(mass, transfer, r):
    # Real transverse wave sqrt(2)cos(kz), plus strain diag(1,-1,0).
    radial, wr = leggauss(90)
    angle, wa = leggauss(36)
    t, wr = (radial+1)/2, wr/2
    p = (mass*t/(1-t))[:, None]
    jacobian = (mass/(1-t)**2)[:, None]
    z = angle[None, :]
    u = np.sqrt(mass**2+p**2+transfer**2/4+p*transfer*z)
    v = np.sqrt(mass**2+p**2+transfer**2/4-p*transfer*z)
    diff2 = (2*p*transfer*z/(u+v))**2
    residual = (-diff2*(u*u+3*u*v+v*v)+r*(4*u*v+3*diff2)+4*r*r)/(4*(u*u+r)*(v*v+r))
    integrand = p**6*(1-z**2)**2*jacobian*residual**2/(u*v*(u+v)**3)
    return (wr@integrand@wa)/(8*np.pi**2)


def native_velocity_port():
    d0, d1, lapse, weights = cell(3, curved=False, variable_lapse=False)
    f = np.sqrt(2)*np.cos((2*np.pi/3)*np.indices((3, 3, 3))[2].ravel())
    mass = 1.1
    def geometry(strain):
        v = np.exp(2*strain*f)
        def diagonal(entries):
            return np.stack(entries, axis=-1)[:, :, None]*np.eye(3)[None, :, :]
        return (d0, d1, lapse, (weights[0], diagonal([1/v, v, np.ones_like(v)]),
                                diagonal([np.ones_like(v), 1/v, v])))
    def hopping(vector, strain):
        _, _, a, b = weighted_matrices(geometry(strain), mass, vector)
        fmat = np.vstack(a)@np.vstack(b).T
        rows, cols = fmat.shape
        return np.block([[np.eye(rows)*mass/2, fmat], [fmat.T, np.eye(cols)*mass/2]])

    for vector in (False, True):
        h = hopping(vector, 0.)
        e, u = np.linalg.eigh(h)
        assert abs(e).min() >= mass/2-1e-12
        step = 1e-5
        force = (hopping(vector, step)-hopping(vector, -step))/(2*step)
        w = 1.01*(e.max()-e.min())
        # n=3, p=2 has response w(z)=(1-4z²/(3W²))⁴.
        nested = force.copy()
        gauge = np.zeros_like(h, dtype=complex)
        for degree in range(1, 8):
            nested = h@nested-nested@h
            if degree % 2:
                j = (degree+1)//2
                gauge -= 1j*(-1)**(j+1)*comb(4, j)*(4/(3*w*w))**j*nested
        residual = u.T@(force-1j*(h@gauge-gauge@h))@u
        in_eigen = u.T@force@u
        gaps = e[:, None]-e[None, :]
        expected = (1-4*gaps**2/(3*w*w))**4*in_eigen
        np.testing.assert_allclose(residual, expected, atol=8e-12, rtol=2e-12)
        active = (e[:, None]>0)&(e[None, :]<0)
        def inertia(v):
            return (2*abs(v[active])**2/gaps[active]**3).sum()
        before, after = inertia(in_eigen), inertia(residual)
        assert 0 < after < before
        print(f"{'Proca' if vector else 'Scalar'} fermion proxy inertia "
              f"{before:.8f} to {after:.8f} under seven nested local commutators")


def main():
    finite_pair()
    native_velocity_port()
    lam = .7
    target = lam**2/(420*np.pi**2)
    print(f"Continuum target {target:.10g}")
    for mass in (2., 20., 200., 2000.):
        soft = continuum(mass, 1., lam*mass)
        transported = continuum(mass, 1., 0.)
        print(f"mass={mass:g}  finite-inertia response {soft:.10g}  "
              f"fully transported response {transported:.10g}")
    np.testing.assert_allclose(soft, target, rtol=.002)
    np.testing.assert_allclose(continuum(22., 0., 0.), 0., atol=1e-25)


if __name__ == "__main__":
    main()
