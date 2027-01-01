"""Homogeneous shear pulse acting on the true filled band of the coframe hopping."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import BSpline

PAULI = np.array([[[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]])
PULSE = BSpline.basis_element(np.arange(11), extrapolate=False)
PLUS = np.diag([1.,-1.,0.])/np.sqrt(2)


def squared_derivative(order):
    # Piecewise polynomial on ten unit intervals. This quadrature is exact.
    x,w = np.polynomial.legendre.leggauss(12)
    return sum(np.dot(w,PULSE.derivative(order)(j+(x+1)/2)**2)/2 for j in range(10))


def fourier2(freq):
    return np.sinc(freq/(2*np.pi))**20


def exact_spinor_pulses():
    k = np.array([.81,.44,-.32])
    a = .51
    d, c = np.sin(a*k)/a, np.cos(a*k)
    r = np.linalg.norm(d)
    flat = np.einsum('i,ijk->jk',d,PAULI)
    _,basis = np.linalg.eigh(flat)
    for title,v in (('shear',c*(PLUS@(c*d))),('trace, native',c**2*d),
                    ('trace, scalar multiplier',d)):
        vertex = np.einsum('i,ijk->jk',v,PAULI)
        born = fourier2(2*r)*abs(basis[:,1].conj()@vertex@basis[:,0])**2
        samples = []
        for eps in (.04,.012,.003):
            def rhs(t,state):
                return -1j*(flat+eps*PULSE(t)*vertex)@state
            result = solve_ivp(rhs,(0.,10.),basis[:,0],method='DOP853',atol=1e-13,rtol=1e-12)
            assert result.success
            samples.append(abs(basis[:,1].conj()@result.y[:,-1])**2/eps**2)
        if born>1e-15:
            assert abs(samples[-1]/born-1)<.008
            assert abs(samples[-1]-born)<abs(samples[0]-born)
        else:
            assert max(samples)<1e-20
        print(f"{title}: exact probability/epsilon² {samples[-1]:.9g}, Born {born:.9g}")


def lattice_densities():
    norm2,norm4=(squared_derivative(n) for n in (2,4))
    shear_limit = 8*norm2/(320*np.pi)
    trace_limit = 8*norm4/(26880*np.pi)
    # The eight nodal cells and the coordinate octants give equal integrals here.
    # Physical BZ measure after these averages is simply a^{-3}.
    for a in (.25,.125,.0625,.03125):
        n = int(np.ceil(np.pi/(2*a*.125)))
        theta = (np.arange(n)+.5)*np.pi/(2*n)
        u = np.sin(theta)/a
        ux,uy = np.meshgrid(u,u,indexing='ij')
        x2,y2 = ux**2,uy**2
        vx = np.cos(theta)[:,None]**2 * ux/np.sqrt(2)
        vy = -np.cos(theta)[None,:]**2 * uy/np.sqrt(2)
        shear,trace = 0.,0.
        for uz in u:
            z2=uz**2
            r2=x2+y2+z2
            weight=fourier2(2*np.sqrt(r2))
            shear_perp = vx**2+vy**2-(vx*ux+vy*uy)**2/r2
            # C²d=d−a²d^{cube}; this evaluates the perpendicular part divided by a⁴.
            trace_perp=x2**3+y2**3+z2**3-(x2**2+y2**2+z2**2)**2/r2
            shear+=np.sum(shear_perp*weight)
            trace+=np.sum(trace_perp*weight)
        shear /= (n*a)**3
        trace /= (n*a)**3
        print(f"a={a:g} eight-cone shear/continuum {shear/shear_limit:.8f}, "
              f"native trace light-pair density/a⁴ divided by limit {trace/trace_limit:.8f}")
    assert abs(shear/shear_limit-1)<.003 and abs(trace/trace_limit-1)<.004
    print(f"Continuum predictions, eight cones: shear {shear_limit:.10g}, "
          f"native trace coefficient after division by a⁴ {trace_limit:.10g}")


if __name__=='__main__':
    exact_spinor_pulses()
    lattice_densities()
