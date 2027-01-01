"""Absolute one-setting curved-product and finite Wilson-ring matter responses."""
from math import cos, log, pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.special import ive


def sphere_moments(t, radius):
    """For each S² spectrum return K, d_log r K, d_log r² K."""
    z = np.longdouble(t)/np.longdouble(radius)**2
    n = np.arange(int(np.ceil(np.sqrt(58/z)))+1, dtype=np.longdouble)
    def heat(lambdas, multiplicities):
        y = z*lambdas
        weights = multiplicities*np.exp(-y)
        return np.array([weights.sum(), 2*(weights*y).sum(), 4*(weights*y*(y-1)).sum()])
    return heat(n*(n+1), 2*n+1), heat(n*n, 4*n)


def heat_shape(t, a, b):
    """Independent shape and half of scale-shape variation, before the proper-time integral."""
    A, P = sphere_moments(t, a)
    B, Q = sphere_moments(t, b)
    def product(left, right):
        return np.array([left[1]*right[0], (left[2]*right[0]+left[1]*right[1])/2])
    scalar = product(A, B)
    spinor = product(P, Q)
    one_form = 4*scalar-2*np.array([A[1], A[2]/2])
    return 4*scalar-spinor, 4*(one_form-spinor)


def ultrastatic_heat_shape(t, a, b):
    """Heat per infinite proper time on S²(a) × S¹(b) with periodic spatial spin."""
    scalar, spinor = sphere_moments(t, a)
    wind = np.arange(-int(np.ceil(sqrt(58*t)/(pi*b))),int(np.ceil(sqrt(58*t)/(pi*b)))+1)
    z = (pi*b*wind)**2/t
    weights = np.exp(-z)*b/(2*t)
    k1 = sum(weights*(1-2*z))
    k2 = sum(weights*(1-8*z+4*z*z))
    def multiply(base):
        return np.array([base[0]*k1, ((base[0]+base[1])*k1+base[0]*k2)/2])
    A = 4*scalar-2*spinor
    AB = 4*(4*scalar-2*spinor-np.array([2,0,0]))
    return multiply(A), multiply(AB)


def product_forces(a, b, center, epsilon, kernels=heat_shape):
    split = sqrt(center)
    t_upper = 45/(center-split)
    nodes, weights = leggauss(90)
    log_span = log(t_upper/epsilon)
    tt = epsilon*np.exp((1+nodes)*log_span/2)
    total = np.zeros(2, dtype=np.longdouble)
    for t, weight in zip(tt, weights):
        A, AB = kernels(t, a, b)
        second_difference = np.exp(-(center-split)*t)*np.expm1(-split*t)**2
        total += weight*(second_difference*A+2*np.exp(-center*t)*AB)
    return -total*log_span/4


def check_local_force():
    for a,b in ((2.,3.), (2.,2.)):
        center = 80.
        small, large = 1.e-5,4.e-5
        flo = product_forces(a,b,center,small)
        fhi = product_forces(a,b,center,large)
        uv_drift = (8/3)*(a*a/(b*b)-b*b/(a*a))
        np.testing.assert_allclose((fhi[0]-flo[0])/log(large/small), uv_drift, atol=.04)
        assert abs((fhi[1]-flo[1])/log(large/small)) < .018
        by_mass = []
        for center in (20.,80.,320.):
            d = sqrt(center)
            b_e = sum((center+j*d)*np.log1p(j*d/center) for j in (-1,1))/(32*pi*pi)
            expected = -b_e*64*pi*pi*a*a
            # At a UV-finite port the cutoff error starts at order epsilon.
            # Extrapolate from two well-resolved small-time sums.
            cut = .008/center
            force = 2*product_forces(a,b,center,cut)-product_forces(a,b,center,2*cut)
            by_mass.append(float(force[1]/expected))
            if a==b:
                np.testing.assert_allclose(force[0]/expected, 1, atol=.02)
        assert abs(by_mass[-1]-1) < .003
        print(f'S²({a:g})×S²({b:g}) absolute cutoff drift {(fhi[0]-flo[0])/log(4):.6f}'
              f' (predicted {uv_drift:.6f}); projected ratios {np.round(by_mass,7)}')
    a,b = 2.,3.
    ratios = []
    for center in (20.,80.,320.):
        d = sqrt(center)
        b_e = sum((center+j*d)*np.log1p(j*d/center) for j in (-1,1))/(32*pi*pi)
        f = lambda cutoff: product_forces(a,b,center,cutoff,ultrastatic_heat_shape)
        cut = .008/center
        extrapolated = 2*f(cut)-f(2*cut)
        ratios.append(float(extrapolated[1]/(-16*pi*pi*b*b_e)))
    assert abs(ratios[-1]-1)<.003
    print(f'physical ultrastatic S²×S¹ ground-state force ratios {np.round(ratios,7)}')


def ring_ricci(K, m, v, theta):
    angles = (2*pi*np.arange(K)+theta)/K
    x = m*m+2*v*(1-np.cos(angles))
    return (x*np.log(x)).sum()/(32*pi*pi)


def ring_potential(t, K, theta, m, v):
    # Real scalar quartet determinant: [(−1/8π²) ∫t^{-3} ΔK] per four-volume.
    # e^{-2vt} I_n(2vt) is exponentially scaled by scipy.
    terms = (1-np.cos(np.arange(1,50)*theta))*ive(K*np.arange(1,50), 2*v*t)
    return K*np.exp(-m*m*t)*terms.sum()/(4*pi*pi*t**3)


def check_wilson_vacuum():
    K, m, v = 5, .7, 1.2
    root = 2*v/(m*m+2*v+sqrt(m**4+4*v*m*m))
    ell = np.arange(1,12,2)
    n = ell*K
    modes = v*root**(n-1)/n*(1/(n-1)-root**2/(n+1))
    scale = 4*K/(32*pi*pi)
    b0 = scale*modes.sum()
    curvature_hessian = scale*(ell**2)@modes
    assert b0 > 0 and np.all(modes>0)
    assert curvature_hessian > b0
    grid = np.linspace(0,2*pi,33)
    for angle in grid:
        b = ring_ricci(K,m,v,angle)-ring_ricci(K,m,v,angle+pi)
        np.testing.assert_allclose(b, scale*(modes*np.cos(ell*angle)).sum(),atol=2e-16)
    potential = [quad(lambda t: ring_potential(t,K,theta,m,v),0,np.inf,
                      epsabs=1e-13)[0] for theta in grid]
    assert min(potential[1:-1]) > 0
    # Canonical zero-point sum in one setting, with common neutral fermion modes.
    angles = 2*pi*np.arange(K)/K
    x_off = m*m+2*v*(1-np.cos(angles))
    x_on = m*m+2*v*(1-np.cos(angles+pi/K))
    def shell(p):
        return np.sum((x_on-x_off)/(np.sqrt(p*p+x_on)+np.sqrt(p*p+x_off)))
    assert all(shell(p)>0 for p in (0,.3,.9,2.,4.))
    energy_shells = quad(lambda p: p*p*shell(p)/(pi*pi),0,20,epsabs=2e-13)[0]
    np.testing.assert_allclose(energy_shells,potential[16],rtol=5e-6)
    # Twice-differentiated, absolutely convergent shear dispersion at θ=0.
    # Three unshifted four-scalar/Dirac towers and one half-twisted one coexist.
    all_x = np.r_[x_off,x_off,x_off,x_on]
    z_uv = 1e7
    def normalized_shear(x):
        edge = 4*x/(4*x+z_uv)
        return quad(lambda u: u*max(1-4*x*(1-u)/(z_uv*u),0.)**1.5,
                    edge,1,epsabs=1e-11)[0]
    uv_ratio = 2*np.mean([normalized_shear(x) for x in all_x])
    assert .9999 < uv_ratio < 1
    m1 = (sqrt(m*m+4*v)-m)/2
    m0 = m1 + m
    angles = (2*pi*np.arange(K)+.37)/K
    np.testing.assert_allclose(abs(m0-m1*np.exp(1j*angles))**2,
                               m*m+2*v*(1-np.cos(angles)))
    # Positive adiabatic rotor about the same one-loop potential.
    flux = np.arange(-22,23)
    nu = np.arange(1,45)
    d = np.array([quad(lambda t: K*np.exp(-m*m*t)*ive(K*l,2*v*t)/(4*pi*pi*t**3),
                       0,np.inf,epsabs=2e-14)[0] for l in nu])
    assert d[0]>0 and np.all(d>=0)
    delta = np.abs(flux[:,None]-flux[None,:])
    toeplitz = np.r_[d.sum(),-d/2][delta]
    b_operator = np.zeros_like(toeplitz)
    for l, coeff in zip(ell,modes):
        b_operator[delta==l] = scale*coeff/2
    ratios = []
    for inertia in (1e3, 1e5, 1e7):
        energy, states = eigh(toeplitz+np.diag(flux**2/(2*inertia)))
        gs=states[:,0]
        assert energy[0]>=0
        ratios.append(float(gs@b_operator@gs/b0))
    assert 0<ratios[0]<ratios[1]<ratios[2]<1 and ratios[2]>.98
    print(f'positive Wilson vacuum b(0)={b0:.12g}, −b″(0)={curvature_hessian:.12g}, '
          f'V(π)−V(0)={potential[16]:.12g}, '
          f'rotor fractions {np.round(ratios,7)}')
    print(f'absolute normalized ultraviolet zF₂″(z) / positive stress limit {uv_ratio:.10f}')
    # Holding the induced low-energy curvature scale fixed in the heavy limit.
    kappa = 1.0
    b_star = kappa**K/(8*pi*pi*(K-1))
    for X in (1e15, 1e30):
        v = kappa*X**(1-1/K)
        r = 2*v/(X+2*v+sqrt(X*X+4*v*X))
        b_first = scale*v*r**(K-1)/K*(1/(K-1)-r*r/(K+1))
        d_scaled = quad(lambda u: K*X*np.exp(-u)*ive(K,2*(v/X)*u)/(4*pi*pi*u**3),
                        0,np.inf,epsabs=1e-14)[0]
        assert abs(b_first/b_star-1) < 12*v/X
        assert abs(d_scaled/(2*b_star/(K-2))-1) < 12*v/X
    print(f'heavy ring first curvature and potential harmonics / predicted limits '
          f'{b_first/b_star:.9f}, {d_scaled/(2*b_star/(K-2)):.9f}')


if __name__ == '__main__':
    check_local_force()
    check_wilson_vacuum()
