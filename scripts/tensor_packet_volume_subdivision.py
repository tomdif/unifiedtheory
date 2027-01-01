"""Local Ward variation, native volume mark, and exact Gaussian-clock subdivision."""

from math import cosh, gamma, log, pi, sqrt, tanh

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.optimize import brentq
from scipy.special import betaln, gammaln, ndtr


RATE = 0.75


def mark_check():
    power = 3
    density = lambda u: 1/cosh(u/3)**(2*power)
    w = lambda u: 2+2*cosh(u)
    # With power 3 the slow weighted tail decays as exp(-|u|).
    norm = quad(density,-55,55)[0]
    weight = quad(lambda u: density(u)*w(u),-55,55)[0]/norm
    derivative = quad(lambda u: density(u)*w(u)*(power/3*tanh(u/3))**2,-55,55)[0]/norm
    moment = gamma(power+1.5)*gamma(power-1.5)/gamma(power)**2
    np.testing.assert_allclose(weight,2+2*moment,rtol=3e-13)
    closed = 2*power**2/(9*(2*power+1))*(1+moment*(2*power+9)/(2*power))
    np.testing.assert_allclose(derivative,closed,rtol=3e-13)
    fixed = RATE*derivative/(weight-1)-RATE/4
    print(f"two volume marks: W={weight:.8f}, relative kinetic={derivative:.8f}, fixed d={fixed:.8f}")
    for offset in [2.25,-1,15/16]:
        effective = (offset+RATE/4)*weight-RATE*derivative-RATE/4
        print(f"  daughter d={offset:g}, compressed d={effective:.8f}")

    def gaussian_ratio(width):
        moment = np.exp(width**2/2)
        deriv = (1+(1+width**2)*moment)/(2*width**2)
        return RATE*deriv/(1+2*moment)-RATE/4
    width = brentq(lambda s: gaussian_ratio(s)-2.25,0.1,1)
    print(f"Gaussian log-volume relative rms needed for d=+9/4: {width:.8f}")


def spatial_ward():
    x = np.arange(4096)*2*pi/4096
    def count(x):
        return 1+0.18*np.sin(2*x)
    def volume(x):
        return 1+0.23*np.cos(x+0.1)
    def lapse(x):
        return 1+0.4*np.cos(x)
    xi, dx = np.sin(x),np.cos(x)
    step = 1e-5
    def observable(s, carry_count):
        move, jac = x+s*xi,1+s*dx
        rho = count(move)*jac if carry_count else count(x)
        return np.mean(lapse(x)*rho**2/(volume(move)*jac))
    transported = np.mean((count(x)**2/volume(x))*xi*(-0.4*np.sin(x)))
    fixed = (observable(step,False)-observable(-step,False))/(2*step)+transported
    carried = (observable(step,True)-observable(-step,True))/(2*step)+transported
    expected = -2*np.mean(lapse(x)*(count(x)/volume(x))*(dx*count(x)+0.36*np.cos(2*x)*xi))
    np.testing.assert_allclose(fixed,expected,atol=1e-9)
    assert abs(carried)<1e-9
    print(f"Ward residual fixed/carrying cell density: {fixed:.9f}, {carried:.2g}")


def dirichlet_split():
    alpha = np.array([1.5,2.,2.5])
    total = np.sum(alpha)
    def log_relative(fractions, parameters):
        return (np.dot(parameters,np.log(fractions))+gammaln(sum(parameters))
                -sum(gammaln(parameters)))/2
    def offset(a):
        return -RATE*(a-1)**2/4
    def test(t):
        return np.exp(-0.2*t*t+0.31j*t)
    def test_second(t):
        return ((-0.4*t+0.31j)**2-0.4)*test(t)
    def point(logs):
        vols = np.exp(logs)
        volume = sum(vols)
        return volume, vols/volume
    def embedded(logs):
        v,f = point(logs)
        return test(log(v))*np.exp(log_relative(f,alpha))
    # Derivatives act on actual fine log volumes, using the undensitized sandwich.
    def fine(logs):
        result = 0j
        for i in range(3):
            def weighted(s):
                z=logs.copy()
                z[i]+=s
                return np.exp(-z[i]/2)*embedded(z)
            h=0.0008
            second=(-weighted(2*h)+16*weighted(h)-30*weighted(0)
                    +16*weighted(-h)-weighted(-2*h))/(12*h*h)
            result+=np.exp(-logs[i]/2)*(RATE*second+offset(alpha[i])*weighted(0))
        return result
    for logs in [np.array([-.7,.2,-.35]),np.array([.13,-1.3,.7]),np.array([.4,.45,.67])]:
        v,frac=point(logs)
        tau=log(v)
        chi=np.exp(log_relative(frac,alpha))
        # e^(-tau/2) d²[e^(-tau/2) psi]/d tau²
        coarse=chi/v*(RATE*(test_second(tau)-(-0.4*tau+.31j)*test(tau)+test(tau)/4)
                      +offset(total)*test(tau))
        np.testing.assert_allclose(fine(logs),coarse,atol=5e-8)
        f12 = sum(frac[:2])
        tree = log_relative(np.array([f12,frac[2]]),[sum(alpha[:2]),alpha[2]])
        tree += log_relative(frac[:2]/f12,alpha[:2])
        np.testing.assert_allclose(tree,log_relative(frac,alpha),atol=1e-14)
    print(f"three daughter radial offsets {offset(alpha)}, parent {offset(total):.7f}; "
          "independent Hamiltonian and both split orders agree")
    rng=np.random.default_rng(784)
    samples=np.stack([np.sum(rng.normal(size=(75000,int(2*p)))**2,axis=1) for p in alpha],axis=1)
    fractions=samples/samples.sum(axis=1)[:,None]
    np.testing.assert_allclose(fractions.mean(axis=0),alpha/total,atol=.003)
    variance=alpha[0]*(total-alpha[0])/(total**2*(total+1))
    np.testing.assert_allclose(fractions[:,0].var(),variance,atol=.0004)
    # Exchange-even daughters alpha=2. Distinct lapse gives an unavoidable odd principal piece.
    weight=np.exp(-betaln(2,2))
    odd_norm=sqrt(quad(lambda f: (f-.5)**2*f*(1-f)*weight,0,1)[0])
    np.testing.assert_allclose(odd_norm,1/sqrt(20),atol=1e-14)
    print(f"rms odd principal part for a unit daughter lapse difference: {odd_norm:.8f}")


def native_rod_split():
    rng=np.random.default_rng(127044)
    center=np.diag([.9,.66,.32])
    count=1
    sigma=1/sqrt(8*count)
    count_samples=120000
    noise=rng.normal(size=(count_samples,3,3))*sigma
    left=np.linalg.det(center+noise)
    right=np.linalg.det(center-noise)
    cofactor=np.stack([np.cross(noise[:,:,(i+1)%3],noise[:,:,(i+2)%3]) for i in range(3)],axis=2)
    expected=np.linalg.det(center)+np.einsum("ij,bij->b",center,cofactor)
    np.testing.assert_allclose((left+right)/2,expected,atol=2e-15)
    predicted=2*sigma**4*np.sum(center**2)
    np.testing.assert_allclose(expected.var(),predicted,rtol=.022)
    print(f"native signed aggregate variance {expected.var():.8f}, exact {predicted:.8f}")

    # Integrate the third column analytically, including right-positive orientation.
    standard=noise[:,:,:2]/sigma
    def density_function(width):
        first=center[:,:2]+width*standard
        other=2*center[:,:2]-first
        h=np.cross(first[:,:,0],first[:,:,1])
        g=np.cross(other[:,:,0],other[:,:,1])
        length=np.linalg.norm(h,axis=1)
        hmean, gmean=h@center[:,2], g@center[:,2]
        corr=np.einsum("bi,bi->b",h,g)/length**2
        hsd=width*length
        conditional_sd=width*np.linalg.norm(np.cross(h,g),axis=1)/length
        def read(t):
            normal=np.exp(-0.5*((t-hmean)/hsd)**2)/(np.sqrt(2*pi)*hsd)
            return np.mean(normal*ndtr((gmean-corr*(t-hmean))/conditional_sd))
        return read
    pdf=density_function(sigma)
    zero=pdf(0)
    near=np.mean((abs(left)<0.006)&(right>0))/0.012
    np.testing.assert_allclose(near,zero,rtol=.07)
    pts,wts=np.polynomial.legendre.leggauss(6)
    for eps in [1e-3,1e-5,1e-7]:
        # log-spaced quadrature gives the inverse-moment contribution per unit log interval.
        shell=sum(w*pdf(eps*10**((p+1)/2)) for p,w in zip(pts,wts))/2
        print(f"delta={eps:g}  right-positive inverse-moment shell/log(10)={shell:.7f}, "
              f"zero-density prediction={zero:.7f}")
    np.testing.assert_allclose(shell,zero,rtol=1e-4)
    rates=[]
    for count in [8,16,32,64,128]:
        invvar=8*count
        pzero=density_function(1/sqrt(invvar))(0.)
        rates.append((invvar,log(pzero)))
    slope=-2*(rates[-1][1]-rates[-2][1])/(rates[-1][0]-rates[-2][0])
    print(f"last small-noise log-density slope {slope:.7f}, limiting squared distance {0.32**2:.7f}")
    np.testing.assert_allclose(slope,.32**2,atol=.003)


def exact_pin_domain_check():
    # One orthogonal active fluctuation guards an unused oscillator coordinate.
    w, delta, clock = .18, 2.3, .49
    vacuum=np.array([sqrt(1-w),sqrt(w),0.])
    pin=delta*(np.eye(3)-np.outer(vacuum,vacuum))
    at=expm(-1j*clock*pin)
    np.testing.assert_allclose(abs(at[0,1])**2,4*w*(1-w)*np.sin(clock*delta/2)**2)
    np.testing.assert_allclose(at[:,2],np.exp(-1j*clock*delta)*np.eye(3)[:,2],atol=1e-14)
    sites=3
    projector=np.outer(vacuum,vacuum)
    def tensor_power(a,n):
        matrix=a
        for _ in range(n-1):
            matrix=np.kron(matrix,a)
        return matrix
    avg=sum(tensor_power(expm(-2j*pi*t*pin/((sites+1)*delta)),sites)
            for t in range(sites+1))/(sites+1)
    error=np.linalg.norm(avg-tensor_power(projector,sites))
    assert error<3e-14
    print(f"active to inactive probability {abs(at[0,1])**2:.8f}; "
          f"native ground time-average error {error:.2g}")


def redundant_frame_check():
    rng=np.random.default_rng(641)
    replicas=3
    n=3*replicas
    noise=rng.normal(size=(85000,3,n))
    gram=noise@noise.swapaxes(1,2)/replicas
    inverse_det=np.linalg.det(gram)**-1
    expected=replicas**3/((n-2)*(n-3)*(n-4))
    np.testing.assert_allclose(inverse_det.mean(),expected,rtol=.018)
    inverse_metric=np.linalg.inv(gram)[:,2,2]**2
    metric_target=replicas**2/((n-4)*(n-6))
    np.testing.assert_allclose(inverse_metric.mean(),metric_target,rtol=.035)
    print(f"three-frame E[V^-2]={inverse_det.mean():.7f}, exact {expected:.7f}; "
          f"E[(G^-1)_33²]={inverse_metric.mean():.7f}, exact {metric_target:.7f}")
    rank_two=np.tile(np.diag([.9,.66,0.]),(1,replicas))
    predicted=.9*.66/sqrt(replicas)*sqrt(2)*gamma((n-1)/2)/gamma((n-2)/2)
    for width in [.1,.04,.015]:
        data=rank_two+width*noise
        gram=data@data.swapaxes(1,2)/replicas
        measured=np.mean(np.sqrt(np.linalg.det(gram)))/width
        print(f"width={width:g}  rank-two boundary mean volume/width={measured:.7f}, "
              f"limit={predicted:.7f}")
    np.testing.assert_allclose(measured,predicted,rtol=.005)
    for r in [2,3,5]:
        last=np.diag([-(r-1),-.5,2.])
        a=np.sqrt(np.linalg.det(last))*np.linalg.inv(last.T)
        measured=(np.linalg.det(a)*np.linalg.inv(a.T)+(r-1)*np.eye(3))/r
        assert np.linalg.det(a)>0 and np.linalg.matrix_rank(measured,tol=1e-12)==2
        # The first diagonal flow at this point crosses det B=0 transversely.
        direction=np.diag([1.,0.,0.])/r
        eps=.001
        derivative=(np.linalg.det(measured+eps*direction)-np.linalg.det(measured-eps*direction))/(2*eps)
        assert derivative>.05
    print("cofactor-preserving pool: regular rank-two crossing for r=2,3,5")


if __name__ == "__main__":
    spatial_ward()
    mark_check()
    dirichlet_split()
    native_rod_split()
    exact_pin_domain_check()
    redundant_frame_check()
