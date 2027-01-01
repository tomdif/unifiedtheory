"""Refine physical geometry wavefunctions using the original unsqueezed fast packets."""

import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from scipy.stats import binom

from tensor_lorentz_packet_transport import PAULI, left_matrix, real_coordinates


def log_active(row, a, boost):
    """Coefficients of the exact temporal log overlap in the two physical rod scales."""
    j,k = (row+1)%3,(row+2)%3
    q,p = real_coordinates(PAULI[j]),real_coordinates(-1j*PAULI[k])
    t = left_matrix(expm(a*boost*PAULI[row]/2))
    inv = np.linalg.inv(t)
    B = inv.T@inv
    C = np.eye(8)+B
    q1,p1 = t@q,inv.T@p
    center0,center1 = np.linalg.solve(C,q),np.linalg.solve(C,B@q1)
    def linear_norm(left,right):
        center = left*center0+right*center1
        dp = right*p1-left*p
        ds = center-right*q1
        return (-.5*((center-left*q)@(center-left*q)+ds@B@ds+dp@np.linalg.solve(C,dp))
                +1j*(dp@center))
    xx,yy = linear_norm(1,0),linear_norm(0,1)
    return 4*np.log(2)-np.linalg.slogdet(C)[1]/2,xx,yy,linear_norm(1,1)-xx-yy


class IsotropicCell:
    def __init__(self,cells,boosts):
        self.a = 1/cells
        self.w = self.a**2
        self.N = cells**3
        self.coefficients = [log_active(i,self.a,b) for i,b in enumerate(boosts)]
        self.minimum = int(np.ceil(cells/2))
        self.log_survival = binom.logsf(self.minimum-1,self.N,self.w)

    def tagged_log(self,active):
        return self.N*np.log1p(self.w*np.expm1(active))

    def stationary_log(self,delta):
        # Three side pins, plus three spatial pins with one fixed time rod.
        side = -delta**2
        posterior = self.w*np.exp(side)/(1+self.w*np.expm1(side))
        tail = binom.logsf(self.minimum-1,self.N,posterior)
        return 3*self.tagged_log(side)+3*self.tagged_log(side/2)+tail-self.log_survival

    def overlap(self,x,y):
        left,right = 1+x,1+y
        log = self.stationary_log(x-y).astype(complex)
        for base,xx,yy,xy in self.coefficients:
            # Regroup the large cancelling terms near x=y on small meshes.
            diff = right-left
            active = base + (xx+yy+xy)*left**2+(2*yy+xy)*left*diff+yy*diff**2
            log += self.tagged_log(active)
        return np.exp(log)

    def bare(self,delta):
        return np.exp(self.stationary_log(delta)+3*self.tagged_log(-delta**2))


def quadrature(lower,upper,n):
    nodes,weights = roots_legendre(n)
    return (upper+lower)/2+(upper-lower)*nodes/2,(upper-lower)*weights/2


def wave(x):
    # Physical coframe stays nondegenerate throughout this compact support.
    u = np.maximum(0,1-(x/.68)**2)
    return u**5*np.exp((.4+2.2j)*x)


def check_physical_wave():
    boosts = np.array([.5,-.17,.42])
    x,weights = quadrature(-.68,.68,112)
    ref_norm = weights@abs(wave(x))**2
    phase = np.exp(1j*boosts.sum()*(1+x)**2)
    errors = []
    for cells in [16,64,256,1024]:
        model = IsotropicCell(cells,boosts)
        z,wz = quadrature(-9,9,152)
        diff = np.sqrt(model.a)*z
        mass = wz@model.bare(diff)
        y = x[:,None]+diff
        bare = model.bare(diff)
        carried = model.overlap(x[:,None],y)
        left = wave(x)
        target = phase*left
        prepared = wave(y)
        target_y = np.exp(1j*boosts.sum()*(1+y)**2)*prepared
        def element(bra,kernel,ket):
            return weights@(np.conj(bra)*((kernel*ket)@wz))/mass
        norm = element(left,bare,prepared).real
        target_norm = element(target,bare,target_y).real
        cross = element(target,carried,prepared)
        squared_error = norm+target_norm-2*cross.real
        assert squared_error > 0
        errors.append(np.sqrt(squared_error/ref_norm))
        print('Cells/axis',cells,'physical wave norm / target',norm/ref_norm,
              'relative boost-vector error',errors[-1])
    assert abs(norm/ref_norm-1)<.003
    assert errors[-1] < .065 and errors[-1] < .16*errors[0]



def check_two_mode_phase():
    theta = .9
    x,y = .38,-.57
    target = theta*x*y
    # Two transverse, traceless standing coframe modes with mutually perpendicular
    # wave vectors. The only carried port is the third, with a diagonal boost.
    from tensor_lorentz_packet_transport import packet_increment
    test_b = .23
    group = expm(test_b*PAULI[2]/2)
    e1 = np.array([0,1.31,0,0])
    e2 = np.array([0,0,.71,0])
    s = 1/np.cosh(test_b/2)
    active_log = 4*np.log(s)-(1-s)*(1.31**2+.71**2)+2j*np.tanh(test_b/2)*1.31*.71
    np.testing.assert_allclose(np.expm1(active_log),packet_increment(e1,e2,group),atol=2e-15)
    for cells in [16,32,64,128,256]:
        a = 1/cells
        wave = np.sqrt(2)*np.cos(2*np.pi*np.arange(cells)/cells)
        f,g = wave[:,None],wave[None,:]
        u = 1+y*g/np.sqrt(2)
        v = 1+x*f/np.sqrt(2)
        rapidity = a*theta*f*g
        sech = 1/np.cosh(rapidity)
        log_mark = (4*np.log(sech)-(1-sech)*(u*u+v*v)
                    +2j*np.tanh(rapidity)*u*v)
        log_return = cells*np.sum(np.log1p(a*a*np.expm1(log_mark)))
        print('Two TT modes, cells/axis',cells,'phase',log_return.imag,
              'log modulus',log_return.real,'target phase',target)
    np.testing.assert_allclose(log_return.imag,target,atol=1e-4)
    # Test the induced gate on two normalized Gaussian inputs by tracing out Y.
    from numpy.polynomial.hermite import hermgauss
    nodes,weights = hermgauss(48)
    weights /= np.sqrt(np.pi)
    sigma = 1/np.sqrt(4*np.pi)
    q = np.sqrt(2)*sigma*nodes
    gate = np.exp(2j*np.pi*np.outer(q,q))
    amplitudes = np.sqrt(np.outer(weights,weights))*gate
    rho = amplitudes @ amplitudes.conj().T
    purity = np.trace(rho @ rho).real
    np.testing.assert_allclose(purity,1/np.sqrt(2),atol=2e-14)
    print('Two-mode reduced purity for the continuum pulse',purity)



def check_log_shape_chart():
    # Global nonlinear coordinate on the determinant-one diagonal transverse metric.
    x,wx = quadrature(-2,2,128)
    z,wz = quadrature(-10,10,180)
    psi = lambda u: np.maximum(0,1-(u/2)**2)**5*np.exp(.65j*u)
    rods = lambda u: [np.exp(u/(2*np.sqrt(2))),np.exp(-u/(2*np.sqrt(2))),np.ones_like(u)]
    metric = lambda u: 5*np.cosh(u/np.sqrt(2))/4
    beta = .84
    ref = wx@abs(psi(x))**2
    for cells in [16,64,256]:
        a = 1/cells
        left = x[:,None]
        right = left+np.sqrt(a)*z
        l,r = rods(left),rods(right)
        diff2 = [(s-t)**2 for s,t in zip(l,r)]
        tag = lambda mark:cells**3*np.log1p(a*a*np.expm1(mark))
        side = [-(diff2[(i+1)%3]+diff2[(i+2)%3])/2 for i in range(3)]
        bare = sum(2*tag(v) for v in side)+sum(tag(-v/2) for v in diff2)
        rapidity = a*beta/2
        sech = 1/np.cosh(rapidity)
        mark = (side[0]+4*np.log(sech)-(1-sech)*(l[1]*r[1]+l[2]*r[2])
                +1j*np.tanh(rapidity)*(l[1]*l[2]+r[1]*r[2]))
        carried = np.exp(bare-tag(side[0])+tag(mark))
        scale = (metric(left)*metric(right))**.25/np.sqrt(2*np.pi)
        target = lambda v:np.exp(1j*beta*rods(v)[1])*psi(v)
        def integral(f,g,k):
            return wx@((f(left).conj()*g(right)*scale*k)@wz)
        norm = integral(psi,psi,np.exp(bare)).real
        out = integral(target,target,np.exp(bare)).real
        mismatch = np.sqrt((norm+out-2*integral(target,psi,carried).real)/ref)
        print('Log shape cells/axis',cells,'norm ratio',norm/ref,'relative boost error',mismatch)
    assert abs(norm/ref-1)<.003 and mismatch<.1



def check_area_pulse_cutoff():
    from scipy.integrate import solve_ivp
    strength = 1.3
    duration = .16
    order = (np.sqrt(1+2*strength*duration)-1)/2
    def smooth_number(k):
        return (np.sin(np.pi*order)/np.sinh(np.pi*duration*k))**2
    for cutoff in [8,16,32,64]:
        grid = np.arange(-cutoff,cutoff+1)
        k2 = grid[:,None,None]**2+grid[None,:,None]**2+grid[None,None,:]**2
        modes = np.sqrt(k2[(k2>0)&(k2<=cutoff**2)])
        kick = strength**2/(4*modes**2)
        n = 2*kick.sum()
        log_fidelity = np.log1p(kick).sum()
        finite_time = 2*smooth_number(modes).sum()
        print('Cutoff',cutoff,'instant particles/cutoff',n/cutoff,
              'negative log vacuum probability/cutoff',log_fidelity/cutoff,
              'finite-time particle count',finite_time)
    np.testing.assert_allclose(n/cutoff,2*np.pi*strength**2,rtol=.02)
    np.testing.assert_allclose(log_fidelity/cutoff,np.pi*strength**2,rtol=.025)
    # Direct scattering dynamics, also checking the reflectionless integer-order pulse.
    for omega,T in [(1.,duration),(3.,duration),(1.,4/strength)]:
        start,end = -15*T,15*T
        init = np.array([1.,-1j*omega])*np.exp(-1j*omega*start)
        def rhs(t,y):
            return [y[1],-(omega**2+strength/(2*T*np.cosh(t/T)**2))*y[0]]
        wave,velocity = solve_ivp(rhs,(start,end),init,method='DOP853',
                                  rtol=2e-11,atol=1e-12).y[:,-1]
        beta = (wave+velocity/(1j*omega))*np.exp(-1j*omega*end)/2
        nu = (np.sqrt(1+2*strength*T)-1)/2
        analytic = 1j*np.sin(np.pi*nu)/np.sinh(np.pi*omega*T)
        np.testing.assert_allclose(beta,analytic,atol=2e-9)
        print('Smooth pulse omega/duration',omega,T,'pair amplitude',beta)


if __name__ == '__main__':
    check_physical_wave()
    check_two_mode_phase()
    check_log_shape_chart()
    check_area_pulse_cutoff()
