"""Homogeneous momentum-controlled Gowdy energy meter, ħ=1, nonzero modes.

The clock gain k is a prescribed function of conserved pointer momentum p.
All pair Hamiltonians below use the canonical massless normal ordering.
The first derivative of the compensating scalar is zero at k=1.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.special import hankel2
from tensor_york_gowdy_fock import flow


def compose(second, first):
    a,b = second
    c,d = first
    return a*c+b*np.conj(d), a*d+b*np.conj(c)


def inverse(pair):
    a,b = pair
    return np.conj(a),-b


def endpoints(n, k, a, b):
    def shear(t):
        r = 1j*(k-1)/(4*k*t*n)
        return 1+r,r
    return compose(shear(b),compose(flow(k*n,b,a),inverse(shear(a))))


def ward(n,a,b):
    # Canonical normalization of one positive outgoing Hankel solution and
    # the exact boundary primitives of t(P_t²+n²P²).
    def hankel(t):
        x = n*t
        h0,h1 = hankel2(0,x),hankel2(1,x)
        q = np.sqrt(np.pi*t)/2*h0
        pi = q/(2*t)-n*np.sqrt(np.pi*t)/2*h1
        aa = (np.sqrt(n)*q+1j*pi/np.sqrt(n))/np.sqrt(2)
        bb = (np.sqrt(n)*np.conj(q)+1j*np.conj(pi)/np.sqrt(n))/np.sqrt(2)
        energy = np.pi/2*(x*x*(abs(h0)**2+abs(h1)**2)-x*(h0*h1.conj()).real)
        pair = np.pi/2*(x*x*(h0*h0+h1*h1)-x*h0*h1)
        return (aa,bb),energy,pair
    start,d0,b0 = hankel(a)
    end,d1,b1 = hankel(b)
    def relative(k):
        return np.array(compose(inverse(end),compose(endpoints(n,k,a,b),start)))
    dk = 4e-6
    slope = 1j*(relative(1+dk)-relative(1-dk))/(2*dk)
    expected = np.array([(d1-d0)/2,(b1-b0).conj()/2])
    error = max(abs(slope-expected))
    print(f"mode {n} response to k at 1 vs half integrated Hankel stress: {error:.2g}")
    assert error < 2e-8


def finite_phase(n,k,a,b,cap=16):
    # Full complex amplitudes in neutral |j,j> basis, including vacuum phase.
    j = np.arange(cap+1)
    lowering = np.diag(j[1:],1)
    q_squared = (2*np.diag(j)+lowering+lowering.T)/n
    def shear(t):
        h = (k-1)/(2*k*t)
        return expm(.5j*h*q_squared)
    def evolve(initial, transformed):
        def rhs(t,psi):
            mu = 1/(4*t*t)
            g = mu/(2*k*n) if transformed else k*mu/(2*n)
            make_pair = g if transformed else g-1j*(k-1)/(2*t)
            action = (k*n+g)*2*j*psi
            action[1:] += make_pair*j[1:]*psi[:-1]
            action[:-1] += np.conj(make_pair)*j[1:]*psi[1:]
            return -1j*action
        result = solve_ivp(rhs,(a,b),initial,method='DOP853',rtol=1.5e-12,atol=2e-13)
        assert result.success
        return result.y[:,-1]
    blank = np.eye(cap+1,dtype=complex)[:,0]
    naive = evolve(blank,False)
    factored = shear(b) @ evolve(shear(a).conj().T@blank,True)
    correction = (k-1)**2*(1/a-1/b)/(8*k*n)
    error = np.linalg.norm(np.exp(-1j*correction)*naive-factored)
    alpha,beta = endpoints(n,k,a,b)
    z = beta/alpha.conj()
    np.testing.assert_allclose(factored[1]/factored[0],z,atol=2e-11,rtol=0)
    print(f"mode {n}, added action {correction:.8g}, factored vs corrected error {error:.2g}")
    assert error < 3e-11


def smooth_state(n,p,a,b,eps,initial=None):
    # w=sin²(π(t−a)/Δ); both endpoint shears vanish. After the shear use
    # the rotating-frame Riccati equation, retaining all time ordering.
    amplitude = eps*np.tanh(p)
    duration = b-a
    def profile(t):
        x = (t-a)/duration
        k = 1+amplitude*np.sin(np.pi*x)**2
        kdot = amplitude*np.pi/duration*np.sin(2*np.pi*x)
        time = (t-a)*(1+amplitude/2)-amplitude*duration*np.sin(2*np.pi*x)/(4*np.pi)
        return k,kdot,time
    def rhs(t,z):
        k,kdot,time = profile(t)
        potential = 1/(4*k*t*t)+kdot/(2*k*k*t)
        rotation = np.exp(2j*n*time)
        return -.5j*potential/n*(rotation+2*z+z*z*np.conj(rotation))
    if initial is None:
        initial = np.zeros(len(n),complex)
    result = solve_ivp(rhs,(a,b),initial,method='DOP853',
                       rtol=1e-11,atol=3e-14,max_step=duration/(3*n[-1]))
    assert result.success
    return result.y[:,-1]*np.exp(-2j*n*profile(b)[2])


def smooth_ward(a,b,eps):
    from scipy.integrate import quad_vec
    n = np.array([1.,3.,7.])
    def hankel(t):
        u = np.sqrt(np.pi)/2*hankel2(0,n*t)
        ut = -n*np.sqrt(np.pi)/2*hankel2(1,n*t)
        q,pi = np.sqrt(t)*u,np.sqrt(t)*(ut+u/(2*t))
        return (np.sqrt(n)*q+1j*pi/np.sqrt(n))/np.sqrt(2), (
            np.sqrt(n)*q.conj()+1j*pi.conj()/np.sqrt(n))/np.sqrt(2), t*(ut*ut+n*n*u*u)
    start_a,start_b,_ = hankel(a)
    end_a,end_b,_ = hankel(b)
    def relative_ray(p):
        z = smooth_state(n,p,a,b,eps,start_b/start_a.conj())
        return (end_a.conj()*z-end_b)/(end_a-end_b.conj()*z)
    dp = 2e-5
    actual = 1j*(relative_ray(dp)-relative_ray(-dp))/(2*dp)
    expected = eps*quad_vec(lambda t: np.sin(np.pi*(t-a)/(b-a))**2*
                            hankel(t)[2].conj(),a,b,epsabs=1e-12)[0]
    error = max(abs(actual-expected))
    print(f"smooth weak pointer response vs weighted pair integral: {error:.2g}")
    assert error < 1e-8


def pointer_metric(a,b):
    eps,p,dp = .55,.8,2e-5
    n = np.arange(1,257,dtype=float)
    def abrupt(p):
        k = 1+eps*np.tanh(p)
        alpha,beta = endpoints(n,k,a,b)
        return beta/np.conj(alpha)
    def sums(fn):
        z = fn(p)
        derivative = (fn(p+dp)-fn(p-dp))/(2*dp)
        return np.cumsum(abs(derivative)**2/(1-abs(z)**2)**2)
    abrupt_sum = sums(abrupt)
    smooth_sum = sums(lambda x:smooth_state(n,x,a,b,eps))
    k = 1+eps*np.tanh(p)
    kp = eps/np.cosh(p)**2
    rate = ((k-1)/(2*k*a)*(b-a)*kp)**2
    for cap in (16,64,128,256):
        print(f"N={cap:3d} projective pointer metric: sharp {abrupt_sum[cap-1]:.8f}, "
              f"smooth {smooth_sum[cap-1]:.8f}")
    slope = (abrupt_sum[-1]-abrupt_sum[127])/128
    print(f"sharp rate per additional mode {slope:.8f}, expected {rate:.8f}")
    np.testing.assert_allclose(slope,rate,rtol=.003)
    assert smooth_sum[-1]-smooth_sum[127] < 3e-5
    assert smooth_sum[-1] > 1e-5
    # Finite N smooths the cusp at very small dp. Increase the aperture
    # to resolve the regime N*dp >> 1 before comparing its coefficient.
    n = np.arange(1,131073,dtype=float)
    z = abrupt(p)
    predicted = np.pi/2*((k-1)/(2*k*a))**2*(b-a)*abs(kp)
    for delta in (.008,.004,.002):
        w = abrupt(p+delta)
        log_overlap = -.5*np.log1p(abs(z-w)**2/((1-abs(z)**2)*(1-abs(w)**2))).sum()
        measured = -2*np.expm1(log_overlap)/delta
        print(f"step in p {delta:g}, squared ray distance / step {measured:.8f}, "
              f"continuum cusp {predicted:.8f}")
    np.testing.assert_allclose(measured,predicted,rtol=.012)


if __name__ == "__main__":
    start,end = .75,1.9
    for mode in (1,3,7):
        ward(mode,start,end)
        finite_phase(mode,1.36,start,end)
    smooth_ward(start,end,.55)
    pointer_metric(start,end)
