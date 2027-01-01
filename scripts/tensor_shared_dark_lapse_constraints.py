"""Actual finite-gap lapse tests for the shared two-orbital dark-band model."""

from itertools import product
from math import pi

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh, eigvalsh, norm
from numpy.polynomial import Chebyshev


def geometry():
    # Connected nearest-neighbor torus, with independently weighted physical edges.
    dim = (3, 3, 2)
    rng = np.random.default_rng(142)
    sites = list(product(*(range(n) for n in dim)))
    a = np.eye(len(sites)) * 1.3
    for i, site in enumerate(sites):
        for axis in range(3):
            neighbor = list(site)
            neighbor[axis] = (neighbor[axis] + 1) % dim[axis]
            j = sites.index(tuple(neighbor))
            edge = np.eye(len(a))[i] - np.eye(len(a))[j]
            a += rng.uniform(.2, .6) * np.outer(edge, edge)
    return a


def original_rows(a, epsilon):
    eye = np.eye(len(a))
    return np.hstack([a, epsilon*eye]), np.hstack([eye, 0*eye])


def operator(rows, profile, stiff, gain):
    b, z = rows
    return stiff*b.T@(profile[:, None]*b) - gain*z.T@(profile[:, None]*z)


def divided_densities(u, stiff, eps, gain):
    t = stiff*(u*u+eps**2)-gain
    positive = (t+np.hypot(t, 2*eps*np.sqrt(stiff*gain)))/2
    hole = stiff*gain*eps**2/positive
    phi = .5*np.arctanh(2*np.sqrt(gain/stiff)*u/(u*u+eps**2+gain/stiff))
    weight = (positive[:, None]*hole[None, :])*np.sinh(phi[:, None]-phi[None, :])**2
    return weight, weight/(positive[:, None]+hole[None, :])


def finite_lapse_test(a, eps, gain, stiff):
    m = len(a)
    profile = .8*np.cos(np.arange(m)*.43)+.4*np.sin(np.arange(m)*1.13)
    u, basis = eigh(a)
    weights, relaxed = divided_densities(u, stiff, eps, gain)
    f = basis.T@(profile[:, None]*basis)
    variance = np.sum(weights*f**2)
    hessian = -2*np.sum(relaxed*f**2)
    rows = original_rows(a, eps)
    energy, states = eigh(operator(rows, np.ones(m), stiff, gain))
    outgoing = states[:, m:].T@operator(rows, profile, stiff, gain)@states[:, :m]
    np.testing.assert_allclose(norm(outgoing)**2, variance, rtol=5e-10)
    trial = .004
    def filled(s):
        return eigvalsh(operator(rows, 1+s*profile, stiff, gain))[:m].sum()
    finite_difference = (filled(trial)+filled(-trial)-2*energy[:m].sum())/trial**2
    np.testing.assert_allclose(finite_difference, hessian, rtol=2e-4, atol=5e-9)
    factors = np.array([(basis[i, :, None]*basis[i, None, :]).ravel() for i in range(m)])
    negative_hessian = 2*(factors*relaxed.ravel())@factors.T
    levels = eigvalsh(negative_hessian)
    assert abs(levels[0]) < 1e-13 and levels[1] > 1e-7
    print(f"Filled Fock variance {variance:.8f}, exact lapse Hessian {hessian:.8f}, "
          f"direct curvature {finite_difference:.8f}, rank {sum(levels>1e-10)}/{m}")
    limiting = ((u[:, None]-u[None, :])**2*(u[:, None]*u[None, :]-eps**2)**2 /
                ((u[None, :]**2+eps**2)**3*(u[:, None]**2+eps**2)))
    target = gain**2*eps**2*np.sum(limiting*f**2)
    for factor in [1, 100, 10000]:
        w, response = divided_densities(u, stiff*factor, eps, gain)
        actual = np.sum(w*f**2)
        print(f"Stiff gain {stiff*factor:g}: variance {actual:.9f}, "
              f"limiting {target:.9f}, Hessian {-2*np.sum(response*f**2):.3g}")
    np.testing.assert_allclose(actual, target, rtol=3e-5)


def orthogonal_test(a, eps, gain, stiff):
    size = len(a)
    eye = np.eye(size)
    values, basis = eigh(a)
    lo, hi = values.min(), values.max()
    transform = lambda x: (2*x-hi-lo)/(hi-lo)
    fast, _ = original_rows(a, eps)
    complement = np.hstack([-eps*eye, a])
    dark = np.vstack([-eps*eye, a])@((basis/np.sqrt(values**2+eps**2))@basis.T)
    profile = 1+.3*np.sin(np.arange(size))
    target = -gain*eps**2*np.sum((basis.T@(profile[:,None]*basis)).diagonal()/(values**2+eps**2))
    for order in [2,4,8,16]:
        cheb = Chebyshev.basis(order)
        residual = cheb(transform(values))/cheb(transform(1j*eps))
        poly = abs(1-residual)**2/(values**2+eps**2)
        slow_row = eps*((basis*poly)@basis.T)@complement
        hj = operator((fast,slow_row),profile,stiff,gain)
        energies, modes = eigh(hj)
        outgoing = modes[:,size:].T@operator((fast,slow_row),np.cos(np.arange(size)),stiff,gain)@modes[:,:size]
        error = energies[:size].sum()-target
        np.testing.assert_allclose(fast@slow_row.T,0,atol=1e-14)
        np.testing.assert_allclose(modes[:, :size]@modes[:, :size].T, dark@dark.T, atol=2e-13)
        assert norm(outgoing) < 4e-13
        print(f"Chebyshev k={order:2}: E curvature-trace error {error:.3g}, "
              f"actual nonuniform outgoing norm {norm(outgoing):.2g}")
    assert abs(error) < 2e-7


def continuum_variance():
    eps, gain_coefficient, k = .7, .06, .55
    for m in [3., 8., 20.]:
        # Integrate in x=|p|/M with the angular direction integrated separately.
        eta = 96*pi*gain_coefficient*m**3/eps**2
        mu, weights = np.polynomial.legendre.leggauss(32)
        def integrand(x):
            u = m*m*(1+x*x)
            diff = 2*m*x*k*mu+k*k
            v = u+diff
            correction = (1-eps**2/(u*v))**2/((1+eps**2/u**2)**3*(1+eps**2/v**2))
            return m**3*x**2*(weights@(diff**2*correction/u**4))/(4*pi**2)
        variance = eta**2*eps**2*quad(integrand,0,np.inf,epsabs=1e-16)[0]
        leading = eta**2*eps**2*(k*k/(48*pi*m**3)+k**4/(64*pi*m**5))
        print(f"M={m:g}: variance per unit volume {variance:.7g}, "
              f"ratio to asymptotic {variance/leading:.9f}")
    np.testing.assert_allclose(variance/leading, 1., rtol=2e-5)


def on_shell_bracket():
    # Derive each curvature vertex from the actual finite-epsilon trace,
    # using its exact divided difference in a conformal metric direction.
    nodes, weights = np.polynomial.legendre.leggauss(100)
    p = ((1+nodes)/(1-nodes))[:, None]
    mu = nodes[None, :]
    measure = (weights*2/(1-nodes)**2)[:, None]*p**2*weights[None, :]/(4*pi**2)
    def form(k, eps):
        u = 1+p**2
        r2 = p**2+2*p*k*mu+k*k
        v = 1+r2
        curved = (p**2+r2+k*k/2)*(u+v)/((u*u+eps**2)*(v*v+eps**2))
        uniform = 4*p**2*u/(u*u+eps**2)**2
        return 24*pi*np.sum(measure*(curved-uniform))/k**2
    k,l = np.array([1.,0.,0.]), np.array([0.,2.,0.])
    e,z = np.array([2.,-1.,0.])/np.sqrt(5), np.eye(3)[2]
    plus,cross = np.outer(e,e)-np.outer(z,z),np.outer(e,z)+np.outer(z,e)
    axis = np.arange(25)*2*pi/25
    x,y = np.meshgrid(axis,axis,indexing="ij")
    arg = x+2*y
    pmat = (plus*np.cos(arg)[...,None,None]+cross*np.sin(arg)[...,None,None]
            +2*np.eye(3)/np.sqrt(3))
    scalar = (pmat**2).sum(axis=(-1,-2))-np.trace(pmat,axis1=-2,axis2=-1)**2/2
    div = ((-plus*np.sin(arg)[...,None,None]+cross*np.cos(arg)[...,None,None])@(k+l))
    assert np.max(abs(scalar)) < 3e-15 and np.max(abs(div)) < 2e-15
    for eps in [0., .2, .5]:
        fk,fl = form(1.,eps),form(2.,eps)
        result = 2*np.mean(np.cos(x)*np.cos(2*y)*(fk*(k@pmat@k)-fl*(l@pmat@l)))
        np.testing.assert_allclose(result, .4*(fk-fl),atol=2e-15)
        assert result > .10
        print(f"epsilon/M²={eps:g}: all constraints zero, actual continuum "
              f"two-lapse bracket per volume {result:.9f}")


if __name__ == "__main__":
    matrix = geometry()
    finite_lapse_test(matrix,.6,.85,9.)
    orthogonal_test(matrix,.6,.85,9.)
    continuum_variance()
    on_shell_bracket()
