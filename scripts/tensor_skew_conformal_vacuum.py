"""Which cone does a finite mass contrast see in a skew spatial frame?"""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigvalsh
from scipy.integrate import quad
from tensor_dirac_conformal_hessian import ALPHA, BETA


FRAME = np.array([[1., .54, 0.], [0., .92, 0.], [0., 0., 1.12]])


def finite_reflection():
    """Compare whole spectra with a generic mass profile and its site reflection."""
    shape = (6, 4, 2)
    count = np.prod(shape)
    sites = np.arange(count).reshape(shape)
    rng = np.random.default_rng(217)
    profile = .3+rng.random(shape)
    reflected = np.take(profile, (-np.arange(shape[0])) % shape[0], axis=0)
    base = np.zeros((4*count,4*count), complex)
    wilson = np.zeros_like(base)
    for i in range(3):
        neighbor = np.roll(sites, -1, axis=i).ravel()
        shift = np.eye(count)[neighbor]
        base += np.kron((shift-shift.T)/(2j), np.einsum("c,cst->st",FRAME[:, i],ALPHA))
        wilson += np.kron(np.eye(count)-(shift+shift.T)/2, BETA)
    for strength in (0., .8):
        spectra = [eigvalsh(base+strength*wilson+np.kron(np.diag(m.ravel()), BETA))
                   for m in (profile, reflected)]
        err = max(abs(spectra[0]-spectra[1]))
        print(f"Wilson coefficient {strength:g}, reflection spectrum difference {err:.8g}")
        assert (err < 5e-14) if strength == 0 else (err > 1e-4)


def dot(a,b):
    return np.sum(a*b, axis=-1)


def coefficient(p, direction, mu, wilson):
    """Second-order coefficient of the beta-vertex particle-hole bubble."""
    s, c = np.sin(p), np.cos(p)
    v = s @ FRAME.T
    dv = (c*direction) @ FRAME.T
    d2v = (-s*direction**2) @ FRAME.T
    mass = mu+wilson*np.sum(1-c,axis=-1)
    dm = wilson*np.sum(s*direction,axis=-1)
    d2m = wilson*np.sum(c*direction**2,axis=-1)
    r2 = dot(v,v)+mass**2
    r = np.sqrt(r2)
    first = (dot(v,dv)+mass*dm)/r2
    second = (dot(dv,dv)+dm**2+dot(v,d2v)+mass*d2m)/r2-first**2
    overlap = (dot(v,v)-mass**2)/r2
    grad = (dot(v,dv)-mass*dm)/r2
    curve = (dot(v,d2v)-mass*d2m)/r2
    doverlap = grad-overlap*first
    d2overlap = curve-2*grad*first+overlap*(2*first**2-second)
    return -(d2overlap-doverlap*first+(1+overlap)*(first**2-second)/2)/(2*r)


def finite_q_check():
    p = np.random.default_rng(33).uniform(-2.5,2.5,(24,3))
    mu, wilson = .37,.8
    n = np.array([1.,1.,0.])/np.sqrt(2)
    def components(v):
        vec = np.sin(v) @ FRAME.T
        mass = mu+wilson*np.sum(1-np.cos(v),axis=-1)
        return vec, mass, np.sqrt(dot(vec,vec)+mass**2)
    a,m,r = components(p)
    def bubble(q):
        b,l,s = components(p+q*n)
        return -2*(1+(dot(a,b)-m*l)/(r*s))/(r+s)
    def finite_difference(k):
        return (bubble(k)+bubble(-k)-2*bubble(0))/(2*k**2)
    measured = (4*finite_difference(.0005)-finite_difference(.001))/3
    np.testing.assert_allclose(measured,coefficient(p,n,mu,wilson),atol=3e-8)


def integral(mu, order=13):
    n1,n2 = (np.array([1.,k,0.])/np.sqrt(2) for k in (1.,-1.))
    grid, weights = leggauss(order)
    z, wz = leggauss(7)
    u,v = np.meshgrid(grid,grid,indexing="ij")
    left = 0.
    right = mu
    total = np.zeros(2)
    while left < np.pi:
        r = (left+right+(right-left)*z)/2
        radial = r[:,None,None]
        points = np.stack(np.broadcast_arrays(radial,radial*u,radial*v),axis=-1)
        weight = (wz*r*r*(right-left)/2)[:,None,None]*np.outer(weights,weights)
        for j in range(3):
            p = np.roll(points,j,axis=-1)
            # Negative opposite pyramid gives the same even derivative under p -> -p.
            for i,n in enumerate((n1,n2)):
                summed = np.zeros(weight.shape)
                for mult,c in ((1,4),(2,-5),(4,1)):
                    summed += c*mult**2*coefficient(p,n,mult*mu,.8)
                total[i] += 2*np.sum(weight*summed)
        left = right
        right = min(np.pi,2*right)
    return total/((2*np.pi)**3*12*np.log(2))


def temporal_crossover():
    """Subtracted, convergent spectral integral in the continuum conformal sector."""
    for nu in (.8,.4,.2):
        shift = 0.
        for mass, c in ((1.,4),(2.,-5),(4.,1)):
            def integrand(p):
                energy2 = p*p+mass*mass
                return p**4*nu**2/(energy2**2.5*(4*energy2+nu**2))
            value, _ = quad(integrand, 0., np.inf, epsabs=1e-14)
            shift -= 8*c*mass**2*value/(48*np.pi**2*np.log(2))
        prediction = 3/(1792*np.pi**2*np.log(2))
        ratio = shift/(nu**4*prediction)
        print(f"Conformal frequency / light mass {nu:g}, first dispersion coefficient ratio {ratio:.7f}")
    assert abs(ratio-1) < .01


if __name__ == "__main__":
    finite_reflection()
    finite_q_check()
    metric = FRAME.T @ FRAME
    directions = [np.array([1.,s,0.])/np.sqrt(2) for s in (1.,-1.)]
    target = np.array([-n @ metric @ n/(4*np.pi**2*abs(np.linalg.det(FRAME)))
                       for n in directions])
    print("Single measured cone prediction",target)
    for mu in (.04,.01,.0025,.000625,.00015625,.0000390625):
        result = integral(mu)
        print(f"Wilson am={mu:g}, directional mass-contrast Hessians {result}")
    np.testing.assert_allclose(result,target,rtol=.003,atol=.00002)
    np.testing.assert_allclose(result,integral(mu,17),atol=8e-6)
    temporal_crossover()
