"""Area measurements using the two-fiber Gaussian field and null-history scattering."""
from math import cos, exp, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import coshm, expm, logm, sqrtm


def measured_precision(stiffness, delta=1e-5):
    """Real-time displacement response obtained from the elementary Gaussian transfer."""
    n = len(stiffness)
    unit, zero = np.eye(n), np.zeros((n,n))
    half_potential = np.block([[unit, zero], [stiffness/2, unit]])
    gaussian_hopping = np.block([[unit, unit], [zero, unit]])
    euclidean_flow = half_potential @ gaussian_hopping @ half_potential
    logarithm = logm(euclidean_flow).real
    np.testing.assert_allclose(logarithm[:n,:n], zero, atol=3e-14)
    generator = logarithm.copy()
    generator[n:,:n] *= -1
    response = (expm(delta*generator)-expm(-delta*generator))/(2*delta)
    inertia, potential = response[:n,n:], -response[n:,:n]
    theta = sqrtm(inertia@potential).real
    return 2*(coshm(theta)-unit)


def slice_test():
    n, a, m = 7, .41, .83
    phase = 2*pi*np.arange(n)/n
    inverse_metrics = []
    for z in phase:
        orientation = np.array([[cos(.8*z),-sin(.8*z)],[sin(.8*z),cos(.8*z)]])
        stretch = exp(.5*cos(z))
        inverse_metrics.append(exp(.21*sin(z))*orientation@np.diag([stretch,1/stretch])@orientation.T)
    inverse_metrics = np.array(inverse_metrics)
    lap = 2*np.eye(n)-np.roll(np.eye(n),1,axis=0)-np.roll(np.eye(n),-1,axis=0)
    measured = []
    for p in np.array([[0.,0.],[1.,0.],[0.,1.],[1.,1.]]):
        k = lap + a*a*np.diag(m*m + np.einsum('i,nij,j->n',p,inverse_metrics,p))
        measured.append(np.diag(measured_precision(k)))
    x,y,xy = [(v-measured[0])/a**2 for v in measured[1:]]
    recovered = np.stack([x,(xy-x-y)/2,(xy-x-y)/2,y],axis=-1).reshape(n,2,2)
    residual = np.max(np.abs(recovered-inverse_metrics))
    np.testing.assert_allclose(recovered,inverse_metrics,atol=2e-8)
    print(f"Seven-site Hamiltonian readout, maximum inverse-metric error {residual:.2g}")


def cutoff_and_derivative(u):
    # A C-infinity step supported to the future of the shear, equal to one near the final cut.
    x = (u-.55)/.3
    if x<=0: return 0.,0.
    if x>=1: return 1.,0.
    a, b = exp(-1/x),exp(-1/(1-x))
    w = a/(a+b)
    return w,w*(1-w)*(x**-2+(1-x)**-2)/.3


def inverse_metric(u, eta):
    shape = sin(pi*(u-.10)/.35)**4 if .10 < u < .45 else 0.
    # h is the derivative of cutoff(u)*(1-u)^2, so its integral to the cut is zero.
    chi, dchi = cutoff_and_derivative(u)
    h = dchi*(1-u)**2-2*chi*(1-u)
    return np.diag([exp(-.48*shape),exp(.48*shape)]) + eta*h*np.eye(2)


def amplitude(p, kappa, eta, end):
    def equation(u, phase):
        slope = (.8**2 + p@inverse_metric(u,eta)@p)/(4*kappa)
        return -1j*slope*phase
    sol = solve_ivp(equation,(0,end),[1.+0j],rtol=2e-12,atol=1e-14,max_step=.009)
    assert sol.success
    return sol.y[0,-1]


def null_test():
    eta = .16
    p = np.array([.8,-.46])
    rng = np.random.default_rng(19)
    differences = []
    for _ in range(10):
        beam = rng.normal(size=2)
        kappa = rng.uniform(.4,2.)
        differences.append(abs(amplitude(beam,kappa,0.,1.)-amplitude(beam,kappa,eta,1.)))
    residual = max(differences)
    assert residual < 2e-10
    extra_cut = abs(amplitude(p,.5,0.,1.1)-amplitude(p,.5,eta,1.1))
    assert extra_cut > 5e-4
    def radius(u,e):
        return np.linalg.det(inverse_metric(u,e))**(-.25)
    h = 1e-5
    slopes = [(radius(1+h,e)-radius(1-h,e))/(2*h) for e in (0.,eta)]
    np.testing.assert_allclose(slopes,[0.,-eta],atol=2e-10)
    delay = quad(lambda u: np.trace(inverse_metric(u,0.))-2.,0.,1.,points=[.1,.45])[0]
    assert delay>0
    print(f"Single-cut complex amplitude discrepancy {residual:.2g}; second-cut difference {extra_cut:.8f}")
    print(f"Trace of shear-induced inverse-metric integral {delay:.8f}; outgoing radius slopes {slopes}")


if __name__ == '__main__':
    slice_test()
    null_test()
