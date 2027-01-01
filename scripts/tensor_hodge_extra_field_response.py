"""Independent spectral checks for the wedge density and separable volume weight."""

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import roots_jacobi, roots_legendre


def curvature_weight(s):
    return sum(c*(1+j+s)**mp.mpf("1.5") for j,c in enumerate((1,-3,3,-1)))/(24*mp.pi**2)


def susceptibility(q):
    """Positive magnitude per unit volume for a real cosine, mass and weight one."""
    f = lambda x: float(curvature_weight(mp.mpf(x)*(1-x)*q*q))
    return 1.5*q*q*quad(f,0,1,epsabs=1e-15)[0]


def momentum_integral(q):
    """Integrate the original divided difference over directions and unbounded |k|.

    Evaluate the four mass contributions before angular integration with 48
    digits. This avoids cancellation in the ultraviolet tail of the raw formula.
    """
    radial, rw = roots_legendre(72 if q<=3 else 160)
    angle, aw = roots_jacobi(42 if q<=3 else 96, 1.5, 1.5)  # extra sin² from the vertex
    total = mp.mpf(0)
    for u,weight in zip(radial,rw):
        x = (1+mp.mpf(u))/2
        k = x/(1-x)
        n = k*k
        first = [mp.sqrt(n+j) for j in (1,2,3,4)]
        angular = mp.mpf(0)
        for z,w in zip(angle,aw):
            other = n+2*k*q*z+q*q
            dd = mp.mpf(0)
            for j,(p,sign) in enumerate(zip(first, (1,-3,3,-1)),1):
                pp = mp.sqrt(other+j)
                dd += sign/(2*p*pp*(p+pp))
            angular += w*dd
        total += weight*k**5*angular/(2*(1-x)**2)
    return float(q*q*total/(4*mp.pi**3))


def torus_cosine_check():
    """Keep all modes of a finite Fourier projection in one transverse fiber."""
    k = np.arange(-14,15)
    sin = np.diag(np.ones(len(k)-1)/(2j),-1)
    sin = sin+sin.conj().T
    def trace_f(eig):
        return sum(c*np.sqrt(eig+j) for j,c in enumerate((-1,3,-3,1),1)).sum()
    for transverse in (1,3):
        # Both remaining polarizations are unchanged. Signs ± are unitarily
        # equivalent by a half-period translation for this cosine preparation.
        base = k*k+transverse**2
        v = transverse*sin
        def contrast(epsilon):
            return 2*trace_f(base)-sum(trace_f(np.linalg.eigvalsh(np.diag(base)+s*epsilon*v))
                                       for s in (-1,1))
        dd = np.zeros((len(k),len(k)))
        for j,sign in enumerate((1,-3,3,-1),1):
            root = np.sqrt(base+j)
            pair = root[:,None]*root[None,:]
            dd += sign/(2*pair*(root[:,None]+root[None,:]))
        predicted = -2*np.sum(dd*abs(v)**2)
        c1,c2 = [2*contrast(e)/e**2 for e in (.04,.02)]
        actual = (4*c2-c1)/3
        assert contrast(.6) < 0 and abs(predicted-actual) < 4e-9
        print(f"torus transverse momentum {transverse}: "
              f"finite-spectrum Hessian={actual:.10g}, perturbation={predicted:.10g}")


def dark_weights():
    """Check actual twisted, weighted discrete exterior derivatives in four factors."""
    scalar, vector = [], []
    for i,n in enumerate((4,5,6,7),1):
        x = 2*np.pi*np.arange(n)/n
        phi = .3*np.cos(x+.2*i)+.15*np.sin(2*x)
        shift = np.roll(np.eye(n,dtype=complex),1,axis=1)
        shift[-1,0] = np.exp(1j*.3*i)
        d = np.diag(np.exp(-phi)) @ (shift-np.eye(n)) @ np.diag(np.exp(phi))
        scalar.append(np.linalg.eigvalsh(d.conj().T@d))
        vector.append(np.linalg.eigvalsh(d@d.conj().T))
    def total_spectrum(factors):
        result = np.array([0.])
        for values in factors:
            result = np.add.outer(result,values).ravel()
        return np.sort(result)
    s0 = total_spectrum(scalar)
    err = max(np.max(abs(total_spectrum(scalar[:i]+[vector[i]]+scalar[i+1:])-s0))
              for i in range(4))
    assert err < 2e-14
    print(f"separable inhomogeneous weights with twists: "
          f"{len(s0)} levels per polarization, maximal spectral mismatch {err:.2g}")
    angle = 2*np.pi*np.arange(24)/24
    x,y = np.meshgrid(angle,angle)
    cross = np.sin(x+y)
    gradient_squared = (np.sin(x)+cross)**2+(np.sin(y)+cross)**2
    laplacian = -np.cos(x)-np.cos(y)-2*np.cos(x+y)
    assert abs(-2*np.mean(gradient_squared*laplacian)-2) < 1e-14


if __name__ == "__main__":
    mp.mp.dps = 48
    for q in (.4,1.,3.,8.):
        actual, predicted = momentum_integral(q), susceptibility(q)
        assert abs(actual-predicted) < 3e-8*predicted
        print(f"|p|/M={q:g}: direct momentum Hessian={-actual:.10g}, "
              f"heat integral={-predicted:.10g}")
    asymptote = (31+12*np.sqrt(2)-27*np.sqrt(3))/(20*np.pi**2)
    assert abs(susceptibility(1000.)-asymptote) < 1e-5*asymptote
    torus_cosine_check()
    dark_weights()
