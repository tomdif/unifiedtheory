"""Finite-duration Weyl lapse: actual lattice vertex, local improvements and signed controls."""
import numpy as np
from scipy.integrate import quad

SIGMA = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
IDENTITY = np.eye(2)
TWO_PI = 2*np.pi


def slash(vec):
    return np.einsum('...i,ijk->...jk', vec, SIGMA)


def project(v, sign):
    return (IDENTITY + sign*slash(v/np.linalg.norm(v,axis=-1)[...,None]))/2


def particle_hole(vertex, pminus, pplus):
    channel = pplus @ vertex @ pminus
    return abs(channel)**2


def continuum_improvements():
    q = 1.13
    nodes, weights = np.polynomial.legendre.leggauss(12)
    axis = np.array([0,0,1.])
    coeff = np.array([.17+.14j, .38j, -.19+.1j, .06, .85, -.24j])
    a,b,c,d,e,f = coeff
    for nu in (1.32, 2.45, 11.):
        actual = 0.
        for t, wt in zip(nodes, weights):
            v = q*t
            r, out = (nu-v)/2, (nu+v)/2
            kz = nu*v/(2*q)
            radius = np.sqrt(r*r-(kz-q/2)**2)
            angle = .413
            k = np.array([radius*np.cos(angle), radius*np.sin(angle), kz])
            u, w = k-q*axis/2, k+q*axis/2
            vertex = ((a+c*kz)*IDENTITY + (b+d*kz)*SIGMA[2]
                      + e*slash(k) + f*slash(np.cross(axis,k)))
            norm = np.sum(particle_hole(vertex, project(u,-1), project(w,1)))
            actual += wt * np.pi * r*out * norm / TWO_PI**3
        even = a+b*nu/q + 1j*f*(nu**2-q**2)/(2*q)
        odd = e+c*nu/q+d*nu**2/q**2
        exact = q**2*abs(even)**2/(24*np.pi**2)+q**4*abs(odd)**2/(480*np.pi**2)
        np.testing.assert_allclose(actual, exact,rtol=2e-12)
        print(f"General first-order Weyl vertex at frequency {nu:g}, "
              f"direct shell {actual:.10g}, polynomial {exact:.10g}")


def finite_lattice_onsite():
    size, spacing = 14, .37
    angle = TWO_PI*(np.arange(size)+.5)/size
    k = np.stack(np.meshgrid(angle,angle,angle,indexing="ij"),axis=-1)
    transfer = TWO_PI*np.array([2,-1,1])/size
    u, w = np.sin(k)/spacing, np.sin(k+transfer)/spacing
    r, out = np.linalg.norm(u,axis=-1), np.linalg.norm(w,axis=-1)
    pminus,pplus = project(u,-1),project(w,1)
    bare = ((out-r)/2)[...,None,None]*IDENTITY
    onsite = np.array([[.7+.1j,-.2+.12j],[.33-.58j,.02+.06j]])
    for spectral_filter in (np.exp(-(.11*(out+r))**2), (out+r<7).astype(float)):
        def norm(vertex):
            arr = particle_hole(vertex,pminus,pplus)
            return (np.sum(arr,axis=(-1,-2))*spectral_filter).mean()/spacing**3
        defect = norm(bare+onsite)-norm(bare)-norm(onsite)
        assert abs(defect) < 1e-12
        print(f"Full {size}³ lattice onsite improvement interference {defect:.2g}")


def two_scale_coefficient():
    # Study fixed d/a in the full zone. The predicted coefficient is a separate
    # derivative at each momentum. Offset quadrature avoids all exact nodes.
    size = 104
    angle = TWO_PI*(np.arange(size)+.5)/size
    k = np.stack(np.meshgrid(angle,angle,angle,indexing="ij"),axis=-1)
    u = np.sin(k)
    ru = np.linalg.norm(u,axis=-1)
    n = u/ru[...,None]
    q = np.array([.6,-.8,0.])
    shift = np.cos(k)*q
    longitudinal = np.sum(n*shift,axis=-1)
    transverse = np.sum((shift-n*longitudinal[...,None])**2,axis=-1)
    for ratio in (0., .5, 1.):
        expected = np.mean(longitudinal**2*transverse*np.exp(-(2*ratio*ru)**2)
                           /(16*ru**2))
        errors = []
        for spacing in (.08,.01,.001):
            w = np.sin(k+spacing*q)
            rw = np.linalg.norm(w,axis=-1)
            nw = w/rw[...,None]
            # Numerically stable rank-one overlap and frequency difference.
            gap_difference = (np.sum((w-u)*(w+u),axis=-1)/(rw+ru))/spacing
            overlap2 = np.sum((n-nw)**2,axis=-1)/4
            measured = np.mean(gap_difference**2*overlap2*np.exp(-(ratio*(ru+rw))**2)
                               /(4*spacing**2))
            errors.append(abs(measured-expected))
        assert errors[-1] < 2e-4*expected and errors[-1]<errors[0]
        print(f"d/a={ratio:g}, a times bare variance {measured:.8f}, "
              f"zone coefficient {expected:.8f}")


def signed_gate():
    eps = .05
    q = np.array([0,0,1.])
    p = np.array([1.1,0,.9])
    def energy(x):
        return np.linalg.norm(np.sin(eps*x))/eps
    wanted = energy(p+q)-energy(p)
    threshold = np.linalg.norm(np.sin(eps*q))/eps
    edge = 2*np.sqrt(3)/eps
    assert 0<wanted<threshold<edge
    # Bound on all frequencies, using (1-x)^m <= exp(-m*x).
    xmin = threshold**2*(threshold**2-wanted**2)**2/edge**6
    degree = int(np.ceil(35/xmin))
    dur = .03
    def bump(s):
        return np.exp(-1/(1-4*s*s)) if abs(s)<.5 else 0
    norm = quad(bump,-.5,.5)[0]
    response = quad(lambda s:bump(s)*np.cos(dur*s*wanted),-.5,.5)[0]/norm
    assert np.exp(-degree*xmin)<1e-14 and response>.9999
    print(f"Signed compact gate, retained intraband frequency {wanted:.6f}, gain "
          f"{response:.8f}; largest possible pair gain {np.exp(-degree*xmin):.2g}; "
          f"polynomial factor power {degree}")


if __name__ == '__main__':
    continuum_improvements()
    finite_lattice_onsite()
    two_scale_coefficient()
    signed_gate()
