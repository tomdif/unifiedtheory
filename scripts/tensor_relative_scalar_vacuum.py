"""Physical scalar vacuum comparisons in real time and on a curved Euclidean background."""
import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre


I0 = 22*np.log(2.)-13.5*np.log(3.)
I1 = 9*np.log(3.)-14*np.log(2.)


def scalar_force_matrix():
    h = np.diag([.3,-.7,.8])
    k = np.array([.52,.31,-.92])
    omega = np.sqrt(k@k+2)
    lower = np.diag(np.sqrt(np.arange(1,12)),1)
    x = (lower+lower.T)/np.sqrt(2*omega)
    p = (lower-lower.T)*np.sqrt(omega/2)/1j
    dilation = np.trace(h)/2
    force = (-dilation*(p@p)+(dilation*omega**2-k@h@k)*(x@x))/2
    exact = np.sqrt(2)*(np.trace(h)*omega**2-k@h@k)/(4*omega)
    np.testing.assert_allclose(force[2,0],exact,atol=1e-14)
    assert np.count_nonzero(force[1:,0])==1


def spectral_inertia(h, m):
    # Integrate the spectral sum over all physical spatial momenta. Use the
    # integral form of the third finite difference to avoid UV cancellation.
    nodes, weights = roots_legendre(12)
    u = (nodes+1)/2
    a,b,c = np.meshgrid(u,u,u,indexing='ij')
    mass2 = m*(1+a+b+c)
    weights = np.einsum('i,j,k->ijk',weights/2,weights/2,weights/2)
    tr2 = np.trace(h)**2
    norm2 = np.trace(h@h)
    def integrand(k):
        def mass_difference(s):
            return s*(s+1)*(s+2)*m**3*np.sum(weights/(k*k+mass2)**(s+3))
        average = tr2*mass_difference(.5)-(2/3)*tr2*k*k*mass_difference(1.5)
        average += ((tr2+2*norm2)/15)*k**4*mass_difference(2.5)
        return k*k*average/(64*np.pi**2)
    return quad(integrand,0,np.inf,epsabs=1e-13)[0]


def relative_sphere(m,r,xi=0.):
    cutoff = max(120000,256*m)
    l = np.arange(cutoff+1,dtype=float)
    x = (l*(l+3)+12*xi)/(m*r*r)
    density = (2*l+3)*(l+1)*(l+2)/6
    # Exact logarithm of (x+1)(x+3)^3 / ((x+2)^3(x+4)).
    energy = .5*np.dot(density,np.log1p(-(2*x+5)/((x+2)**3*(x+4))))
    volume = 8*np.pi**2*r**4/3
    return -192*np.pi**2/(m*I1)*(energy/volume+m**2*I0/(32*np.pi**2))


if __name__ == '__main__':
    scalar_force_matrix()
    for h in (np.diag([1.,-1.,0.])/np.sqrt(2), np.eye(3)/np.sqrt(3),
              np.array([[.12,.3,.1],[.3,-.4,.21],[.1,.21,.75]])):
        m = 2.3
        observed = spectral_inertia(h,m)
        units = m*I1/(384*np.pi**2)
        target = np.trace(h@h)-np.trace(h)**2
        np.testing.assert_allclose(observed/units,target,atol=3e-12)
        print(f'real-time relative vacuum inertia, measured {observed/units:.10f}, '
              f'Einstein {target:.10f}')
    for m in (16,64,256,1024):
        out = relative_sphere(m,1.)
        print(f'm={m}, curvature inferred from two ordinary scalar vacua {out:.6f}, geometric 12')
    assert abs(out-12.)<.04
    conformal = relative_sphere(1024,1.,xi=1/6)
    assert abs(conformal)<.04
    print(f'same flat spectrum, conformal curvature coupling, inferred linear term {conformal:.6f}')
