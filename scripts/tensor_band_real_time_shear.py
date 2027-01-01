"""Retarded shear absorption of the occupied microscopic two-orbital band."""

import numpy as np
from scipy.integrate import quad, solve_ivp


def test_shear_spectrum():
    mass, stiff, mix, gain = 1., 2., .5, .25
    def gaps(u):
        d = stiff*(u*u+mix**2)-gain
        return np.hypot(d,2*mix*np.sqrt(gain*stiff))
    def vertex_squared(u):
        return (stiff*mix*(stiff*(u*u+mix**2)+gain)/gaps(u))**2
    def orbital(u):
        return np.array([[stiff*u*u-gain,stiff*u*mix],
                         [stiff*u*mix, stiff*mix*mix]])
    def density(omega):
        edge = gaps(mass*mass)
        if omega <= edge:
            return 0.
        d = np.sqrt(omega*omega-4*gain*stiff*mix**2)
        u = np.sqrt((gain+d)/stiff-mix**2)
        slope = 2*stiff*u*d/omega
        return (u-mass*mass)**2.5*vertex_squared(u)/(15*np.pi**2*slope)
    edge = gaps(mass**2)
    dx = np.geomspace(.0001,.001,20)
    exponent = np.polyfit(np.log(dx),np.log([density(edge+t) for t in dx]),1)[0]
    assert abs(exponent-2.5)<.001
    # Compare the frequency-space density to a direct momentum sum in a window.
    window = lambda omega: np.exp(-omega)
    direct = quad(lambda p: 2*p**6*window(gaps(mass**2+p*p))
                  *vertex_squared(mass**2+p*p)/(15*np.pi**2),0,4,epsabs=1e-15)[0]
    integrated = quad(lambda omega: window(omega)*density(omega),edge,100,epsabs=1e-15)[0]
    np.testing.assert_allclose(integrated,direct,rtol=2e-9)

    # A resonant real-time pulse starts in the filled lower orbital.
    px,py,pz = .7,.2,.1
    u0 = mass**2+px**2+py**2+pz**2
    energies,basis = np.linalg.eigh(orbital(u0))
    omega = energies[1]-energies[0]
    derivative = stiff*np.array([[2*u0,mix],[mix,0]])
    np.testing.assert_allclose((basis[:,1]@derivative@basis[:,0])**2,vertex_squared(u0))
    period = 8*np.pi/omega
    amplitude = .0002
    def rhs(t,state):
        shear = amplitude*np.sin(omega*t)
        u = mass**2+np.exp(-shear)*px**2+np.exp(shear)*py**2+pz**2
        return -1j*(orbital(u)@state)
    sol = solve_ivp(rhs,(0,period),basis[:,0].astype(complex),method='DOP853',
                    atol=1e-13,rtol=1e-12)
    assert sol.success
    measured = abs(basis[:,1]@sol.y[:,-1])**2
    predicted = amplitude**2*(px**2-py**2)**2*vertex_squared(u0)*period**2/4
    np.testing.assert_allclose(measured,predicted,rtol=2e-6)
    print(f"Microscopic threshold {edge:.8f}, covariant threshold {2*mass:.8f}; "
          f"microscopic onset exponent {exponent:.6f}")
    print(f"Direct resonant transition/linear-response probability {measured/predicted:.9f}; "
          f"integrated spectral weight {integrated:.10e}")


def test_induced_inertia():
    mass = 1.2
    def coefficients(stiff,mix):
        gain = 3/(20*stiff*mass**2)
        def integrand(p):
            u = mass**2+p*p
            drive = stiff*(u*u+mix*mix)
            gap = np.hypot(drive-gain,2*mix*np.sqrt(gain*stiff))
            return p**6 * ((drive+gain)/gap)**2 / gap**3
        # Rescale inside the integral to keep its magnitude stable as the gap grows.
        value = quad(lambda p: integrand(p)*stiff**3,0,np.inf,epsabs=1e-13)[0]
        inertia = 4*mix**2*value/(15*np.pi**2*stiff)
        spatial = gain*mix**2/(96*np.pi*mass**3)
        return inertia/spatial
    ratios = [coefficients(stiff,mix) for stiff,mix in [(4,.2),(16,.05),(64,.0125)]]
    assert abs(ratios[-1]-1)<1e-4
    assert abs(ratios[-1]-1)<abs(ratios[0]-1)
    # Independent spherical integral of the metric-derivative vertex.
    nodes,weights = np.polynomial.legendre.leggauss(8)
    angles = 2*np.pi*np.arange(16)/16
    moment = 0.
    for z,w in zip(nodes,weights):
        moment += w/2*np.mean(((1-z*z)*np.cos(2*angles))**2)
    np.testing.assert_allclose(4/moment,15.)
    print(f"Microscopic shear inertia / calibrated Einstein coefficient {ratios}; "
          f"conformal/shear inertia {4/moment:.6f} (Einstein -12)")


def test_volume_reference():
    # Both Ramsey arms start in a true ground. The volume-sensitive arm returns
    # to its initial Hamiltonian after a smooth closed source cycle.
    gap,lapse,excursion = 1.7,1.15,.51
    ratios = []
    for duration in (45.,90.,180.):
        def rhs(t,state):
            theta = excursion*(1-np.cos(2*np.pi*t/duration))
            excited = np.array([-np.sin(theta),np.cos(theta)])
            return -1j*lapse*gap*excited*(excited@state)
        evolution = solve_ivp(rhs,(0,duration),np.array([1.+0j,0j]),
                              method='DOP853',rtol=1e-11,atol=1e-13)
        assert evolution.success
        # The measured coherence uses the adjoint evolution of the reference arm.
        coherence = np.conj(evolution.y[0,-1])
        expected = -2*np.pi**2*excursion**2/(lapse*gap*duration)
        ratios.append(np.angle(coherence)/expected)
        assert np.abs(coherence)>.999
    assert abs(ratios[-1]-1)<4e-4
    print(f"Ground-reference interference phase / required signed term {ratios}; "
          f"final visibility {np.abs(coherence):.10f}")


if __name__=='__main__':
    test_shear_spectrum()
    test_induced_inertia()
    test_volume_reference()
