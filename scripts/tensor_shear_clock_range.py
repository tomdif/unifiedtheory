"""Finite-range clock connections for a sheared Dirac cone."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq
from tensor_dirac_strain_holonomy import cliff


def comm(a, b):
    return a @ b-b @ a


def symbols(p, mu, wilson):
    s = np.sin(p)
    d = np.r_[s, mu+wilson*np.sum(1-np.cos(p))]
    v = np.r_[s*np.array([-1,1,0]), 0.]
    return d, v


def random_controller(rng, radius):
    hops = rng.integers(-radius,radius+1,(9,3))
    coeff = rng.normal(size=(9,4,4))+1j*rng.normal(size=(9,4,4))
    def evaluate(p):
        factors = np.exp(1j*(hops @ p))
        return np.einsum("n,nij->ij",factors,coeff)+np.einsum(
            "n,nij->ij",1/factors,coeff.conj().transpose(0,2,1))
    return evaluate


def test_identity_and_witness():
    rng = np.random.default_rng(161)
    for radius in (2, 8, 32):
        controller = random_controller(rng, radius)
        L = radius+2
        mu, t = .61/L, 1/(4*L)
        for wilson in (0., .85):
            p = rng.uniform(-1.2,1.2,3)
            d,v = symbols(p,mu,wilson)
            D, V, B = cliff(d),cliff(v),controller(p)
            e = np.sqrt(d @ d)
            P = (np.eye(4)-D/e)/2
            A = 1j*comm(V,D)/(4*e**2)
            residual = comm(D,comm(D,B))-1j*comm(V,D)
            direct = np.linalg.norm((np.eye(4)-P)@(B-A)@P)**2/e
            np.testing.assert_allclose(direct,np.linalg.norm(residual)**2/(32*e**5),rtol=2e-14)
            def point(y):
                return np.array([1j*y,np.arcsin(t),0.])
            def shell(y):
                vector,_ = symbols(point(y),mu,wilson)
                return (vector @ vector).real
            y = brentq(shell,0.,2/L,xtol=1e-15)
            z = point(y)
            d,v = symbols(z,mu,wilson)
            D,V,B = cliff(d),cliff(v),controller(z)
            residual = comm(D,comm(D,B))-1j*comm(V,D)
            fixed = (-2j*(d @ v))*D
            np.testing.assert_allclose(D@residual,fixed,rtol=5e-9,atol=5e-14)
            assert np.linalg.norm(residual,2) >= 2*t*t
            print(f"range {radius}, Wilson {wilson:g}, scaled shell distance {L*y:.6f}, "
                  f"forced matrix component {2*abs(d@v)*L**2:.6f}")


def test_wave_slice():
    """Test the unlike-band identity and the forced component at nonzero transfer."""
    rng = np.random.default_rng(811)
    gamma_x = cliff([1, 0, 0, 0])
    eye = np.eye(4)
    for radius in (2, 8, 32):
        M = radius + 2
        mu, t, half_q = .61/M, .25/M, .38/M
        delta = np.sin(half_q)
        first = random_controller(rng, radius)
        second = random_controller(rng, radius)
        for wilson in (0., .85):
            def pair(px, py):
                plus, v = symbols(np.array([px, py, half_q]), mu, wilson)
                minus, _ = symbols(np.array([px, py, -half_q]), mu, wilson)
                return plus, minus, v

            def matrices(px, py):
                d1, d2, v = pair(px, py)
                D1, D2, V = map(cliff, (d1, d2, v))
                p = np.array([px, py, 0.])
                # An individual spatial Fourier transfer need not be Hermitian.
                B = first(p) + 1j*second(p)
                def difference(x):
                    return D1 @ x - x @ D2
                residual = difference(difference(B)) + 1j*difference(V)
                return D1, D2, V, B, residual

            px, py = rng.uniform(-1., 1., 2)
            D1, D2, V, B, residual = matrices(px, py)
            d1, d2, _ = pair(px, py)
            esq = d1 @ d1
            np.testing.assert_allclose(esq, d2 @ d2)
            e = np.sqrt(esq)
            P1, P2 = (eye + D1/e)/2, (eye + D2/e)/2
            A = -1j*(D1 @ V - V @ D2)/(4*esq)
            off = P1 @ (B-A) @ (eye-P2) + (eye-P1) @ (B-A) @ P2
            np.testing.assert_allclose(residual, 4*esq*off, rtol=2e-13, atol=2e-13)

            py = np.arcsin(t)
            def shell(y):
                d1, _, _ = pair(1j*y, py)
                return (d1 @ d1).real
            y = brentq(shell, 0., 2/M, xtol=1e-15)
            D1, D2, V, B, residual = matrices(1j*y, py)
            d1, _, v = pair(1j*y, py)
            fixed = -1j*D1 @ V @ D2
            np.testing.assert_allclose(D1 @ residual, fixed, rtol=1e-8, atol=2e-13)
            component = np.trace(gamma_x @ (1j*fixed))/4
            prediction = 2*d1[0]*(d1 @ v - delta**2)
            np.testing.assert_allclose(component, prediction, rtol=2e-11)
            bound = abs(component)/np.linalg.norm(D1, 2)
            assert bound >= .49*(2*t*t + d1[3].real**2)
            print(f"TT slice, range {radius}, Wilson {wilson:g}, "
                  f"scaled lower witness {M*M*bound:.6f}")


def filtered_slice_cost(n, order):
    """Return n times the two-dimensional central-slice inertia in lattice units."""
    mu = 1/n**2
    delta = np.sin(mu)
    uv, w = leggauss(order)
    u, wu = (uv+1)/2, w/2
    radial, wr = leggauss(16)
    lower, upper = 0., mu
    total = 0.
    while lower < np.pi/2:
        for s, ws in zip((upper+lower+(upper-lower)*radial)/2, (upper-lower)*wr/2):
            x, y = np.sin(s)**2, np.sin(s*u)**2
            esq = x+y+mu**2+delta**2
            theta_half = np.arcsin(np.sqrt(esq/4))
            filt = (np.sinc(n*theta_half/np.pi)/np.sinc(theta_half/np.pi))**2
            # Rearranged to avoid cancellation along an axis.
            numerator = (4*x*y + (x+y)*mu**2)/esq
            total += ws*s*np.sum(wu*numerator*filt**2/(2*esq**1.5))
        lower, upper = upper, min(2*upper, np.pi/2)
    return n*total*2*(2/np.pi)**2


def filtered_cost(N, order):
    """Integrate over all eight cones using scaled radial coordinates on each pyramid."""
    mu = 1/N**2
    radial, wr = leggauss(12)
    uv, w = leggauss(order)
    u,v = np.meshgrid((uv+1)/2,(uv+1)/2,indexing="ij")
    wu = np.outer(w,w)/4
    total = 0.
    lower,upper = 0.,mu
    while lower < np.pi/2:
        for s,ws in zip((upper+lower+(upper-lower)*radial)/2,(upper-lower)*wr/2):
            px,py,pz = np.broadcast_arrays(s,s*u,s*v)
            x,y,z = np.sin([px,py,pz])**2
            esq = x+y+z+mu*mu
            theta_half = np.arcsin(np.sqrt(esq/4))
            window = (np.sinc(N*theta_half/np.pi)/np.sinc(theta_half/np.pi))**2
            # Sum over the three choices of dominant coordinate, X,Y,Z denote sin².
            summed = 2*(x+y+z)-((x-y)**2+(y-z)**2+(z-x)**2)/esq
            total += ws*s*s*np.sum(wu*summed*window**2/(2*esq**1.5))
        lower,upper = upper,min(2*upper,np.pi/2)
    return N**2*total*(2/np.pi)**3


if __name__ == "__main__":
    test_identity_and_witness()
    test_wave_slice()
    slice_results = np.array([filtered_slice_cost(n, 32) for n in (8,16,32,64,128)])
    print("Finite-wave central slice, N times lattice inertia:", slice_results)
    np.testing.assert_allclose(slice_results[-1],filtered_slice_cost(128,48),rtol=.001)
    assert np.all(slice_results > .01) and abs(slice_results[-1]/slice_results[-2]-1) < .025
    results = np.array([filtered_cost(n,18) for n in (8,16,32,64,128)])
    print("Filtered connection, N² a² I at am=1/N²:",results)
    assert np.all(results>.01) and abs(results[-1]/results[-2]-1)<.025
    np.testing.assert_allclose(results[-1],filtered_cost(128,26),rtol=.008)
