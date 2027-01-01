"""Finite normal Cauchy graphs, curvature-adapted vacua and the two-lapse bracket."""

from math import pi

import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.interpolate import CubicSpline
from scipy.linalg import block_diag, eigh, expm
from scipy.sparse import diags, eye, kron
from scipy.special import jv


def bessel_column(p, cosine, tilt):
    bound = int(tilt*p + 12*(1 + (tilt*p)**(1/3)) + 16)
    n = np.arange(-bound, bound+1)
    x = n/p
    r = np.sqrt(1 + 2*cosine*x + x*x)
    amplitude = (r-1-cosine*x)/(2*np.sqrt(r))
    return np.sum((amplitude*jv(n, tilt*p))**2)


def limiting_column(cosine, tilt):
    theta = np.arange(4096)*2*pi/4096
    x = tilt*np.cos(theta)
    r = np.sqrt(1+2*cosine*x+x*x)
    return np.mean((r-1-cosine*x)**2/(4*r))


def check_flat_chart():
    tilt = 0.35
    target = limiting_column(0., tilt)
    for p in [8, 16, 32, 64, 128]:
        col = bessel_column(p, 0., tilt)
        print(f"fixed chart p={p:3}  pair number={col:.8g}  UV target={target:.8g}")
    assert abs(col/target-1) < 0.002
    roots, weights = np.polynomial.legendre.leggauss(40)
    small = 0.04
    angular = sum(w*limiting_column(c,small) for w,c in zip(weights,roots))/2
    assert abs(80*angular/small**4-1) < 0.001
    for c in np.linspace(-1,1,17):
        s = np.sqrt(1-c*c)
        # Two orthonormal TT tensors for each direction in the shared xz plane.
        def polarizations(r):
            y = np.array([0.,1.,0.])
            return [(np.outer(r,r)-np.outer(y,y))/np.sqrt(2),
                    (np.outer(r,y)+np.outer(y,r))/np.sqrt(2)]
        left = polarizations(np.array([1.,0.,0.]))
        right = polarizations(np.array([c,0.,s]))
        overlap = sum(np.sum(u*v)**2 for u in left for v in right)
        np.testing.assert_allclose(overlap,(1+6*c*c+c**4)/4)


def check_arclength():
    tilt = 0.35
    nodes = 4096
    x = np.linspace(0,2*pi,nodes+1)
    s = cumulative_simpson(np.sqrt(1-(tilt*np.cos(x))**2), x=x, initial=0)
    length = s[-1]
    x = CubicSpline(s,x)(np.arange(nodes)*length/nodes)
    slope = tilt*np.cos(x)
    d = np.sqrt(1-slope**2)
    curvature = -tilt*np.sin(x)/d**3
    longitudinal = 2*pi*np.fft.fftfreq(nodes, d=length/nodes)
    lam = 1/d
    target = length/(2*pi)*np.mean(curvature**2/lam**5)/16
    estimates = []
    for p in [8,16,32,64,128]:
        field = np.exp(-1j*p*tilt*np.sin(x))
        omega = np.sqrt(p*p+longitudinal**2)
        transform = lambda v: np.fft.fft(v)/nodes
        evaluate = lambda v: np.fft.ifft(v)*nodes
        proj = p*p/omega**2
        correction = (curvature*evaluate(proj*transform(field))
                      + evaluate(proj*transform(curvature*field)))/4
        residual = omega*transform(field) - p*transform(lam*field)
        def pairs(v):
            return length/(2*pi)*np.sum(abs(v)**2/omega)/(4*p)
        intrinsic, adapted = pairs(residual), pairs(residual-1j*transform(correction))
        estimates.append(adapted*p**4)
        print(f"proper graph p={p:3}  p² intrinsic={intrinsic*p*p:.8g}  "
              f"p⁴ corrected={adapted*p**4:.8g}")
    assert abs(intrinsic*p*p/target-1) < 0.002
    assert abs(estimates[-1]/estimates[-2]-1) < 0.02


def fourier_derivative(n):
    frequencies = np.fft.fftfreq(n,1/n)
    return np.fft.ifft(1j*frequencies[:, None]*np.fft.fft(np.eye(n),axis=0),axis=0).real


def check_two_axis_graph():
    # In the transverse Fourier-p sector the curved Laplacian is p²+L_2.
    n = 37
    x,y = np.meshgrid(np.arange(n)*2*pi/n,np.arange(n)*2*pi/n,indexing="ij")
    f = (0.22*np.sin(x)+0.14*np.cos(y)).ravel()
    slope = np.stack([0.22*np.cos(x).ravel(),-0.14*np.sin(y).ravel()],axis=1)
    d = np.sqrt(1-np.sum(slope*slope,axis=1))
    gi = np.eye(2)+slope[:,:,None]*slope[:,None,:]/d[:,None,None]**2
    lower = np.zeros_like(gi)
    lower[:,0,0] = -0.22*np.sin(x).ravel()/d
    lower[:,1,1] = -0.14*np.cos(y).ravel()/d
    upper = gi@lower@gi
    trace = np.einsum("xij,xji->x",gi,lower)
    ds = fourier_derivative(n)
    grad = [kron(ds,eye(n),format="csr"),kron(eye(n),ds,format="csr")]
    sqrt_weight = diags(1/np.sqrt(d))

    def divergence_form(tensor):
        form = sum(grad[i].T@diags(d*tensor[:,i,j])@grad[j] for i in range(2) for j in range(2))
        return (sqrt_weight@form@sqrt_weight).toarray()

    energy, basis = eigh(divergence_form(gi),check_finite=False)
    curvature_matrix = divergence_form(upper)
    lam = 1/d
    khat = -np.einsum("xij,xj->xi",gi,slope)/lam[:,None]
    directional = trace - np.einsum("xi,xij,xj->x",khat,lower,khat)
    target = np.mean(d*directional**2/lam)/16
    for p in [4,8,16,32]:
        omega = np.sqrt(p*p+energy)
        def apply(power,field):
            return basis @ ((basis.T@field)*omega**power)
        field = np.sqrt(d)*np.exp(-1j*p*f)
        correction = (trace*field - apply(-1,curvature_matrix@apply(-1,field)))/2
        res = apply(1,field) - p*lam*field
        pairs = lambda v: np.mean(abs(apply(-0.5,v))**2)/(4*p)
        intrinsic, adapted = pairs(res), pairs(res-1j*correction)
        print(f"two-axis p={p:2}  p² intrinsic={intrinsic*p*p:.8g}  "
              f"target={target:.8g}  p⁴ corrected={adapted*p**4:.8g}")
    assert abs(intrinsic*p*p/target-1) < 0.012
    assert adapted < intrinsic/500


def check_lapses():
    u,v = np.array([1,0,0]),np.array([0,1,0])
    norm = np.linalg.norm
    k = np.array([2,1,0])
    r = k+u
    p,s = norm(k),norm(r)
    d = p*s - k@r
    corrected = d - (u@u-(r@u)*(k@u)/(s*p))/2
    np.testing.assert_allclose(corrected, -d*((s-p)**2+d)/(2*s*p), atol=1e-14)
    exact_curvature = ((s-p)**2-u@u)/2
    np.testing.assert_allclose(d+exact_curvature,0,atol=1e-14)
    frozen = np.sqrt(norm(k)*norm(k+u+v))*(norm(k+v)-norm(k+u))
    shift = (v-u)@(k+(u+v)/2)
    print(f"two frozen normal generators={frozen:.8f}  required spatial shift={shift:.8f}  "
          f"off-diagonal difference={frozen-shift:.8f}")
    assert abs(frozen-shift) > 0.04
    # Two actual local spring and momentum pulses on the field, before changing vacuum basis.
    # The sum Fourier channel for these equal-length lapse wave vectors preserves volume.
    for sites in [32,64,128,256]:
        spacing = 2*pi/sites
        delta = lambda w: 2*np.sin(spacing*w/2)/spacing
        microscopic = (delta(k+v)-delta(k+u))@delta(k)
        print(f"local two-pulse field commutator {sites} sites/axis: {microscopic:.9f}")
    assert abs(microscopic-shift) < 0.001


def check_microscopic_covariance():
    sites, mass = 7, 0.4
    spacing = 2*pi/sites
    x,y = np.meshgrid(np.arange(sites)*spacing,np.arange(sites)*spacing,indexing="ij")
    x,y = x.ravel(),y.ravel()
    identity = np.eye(sites*sites)
    # Right shifts acting on a plane wave have eigenvalue exp(ik_i a).
    shift = np.roll(np.eye(sites),-1,axis=0)
    ds = [(np.kron(shift,np.eye(sites))-identity)/spacing,
          (np.kron(np.eye(sites),shift)-identity)/spacing]
    freq2, vectors = eigh(sum(d.T@d for d in ds)+mass**2*identity)
    omega = (vectors*np.sqrt(freq2))@vectors.T
    qq = (vectors/np.sqrt(freq2))@vectors.T/2
    initial = block_diag(qq, omega/2)
    f = lambda u,v: 1 + 0.3*np.cos(u) + 0.2*np.cos(v)
    lapse = np.diag(f(x,y))
    bonds = [f(x+spacing/2,y),f(x,y+spacing/2)]
    spring = sum(d.T@(bf[:,None]*d) for d,bf in zip(ds,bonds))+mass**2*lapse
    zero = np.zeros_like(lapse)
    generator = np.block([[zero,lapse],[-spring,zero]])
    delta_t = 2e-5
    def regression(t):
        move = expm(t*generator)
        cov = move@initial@move.T
        h = len(lapse)
        return -np.linalg.solve(cov[:h,:h],cov[h:,:h].T).T
    observed = (regression(delta_t)-regression(-delta_t))/(2*delta_t)
    target = spring-omega@lapse@omega
    np.testing.assert_allclose(observed,target,atol=4e-8)
    k, r = np.array([1,1]),np.array([1,0])
    j = k+r
    plane = lambda n: np.exp(1j*(n[0]*x+n[1]*y))/sites
    measured = (plane(j).conj()@observed@plane(k)).real/0.15
    delta = lambda n: np.r_[2*np.sin(spacing*n/2)/spacing,mass]
    expected = delta(k)@delta(j)-np.linalg.norm(delta(k))*np.linalg.norm(delta(j))
    np.testing.assert_allclose(measured,expected,atol=4e-8)
    print(f"mixed vacuum covariance per lapse component={measured:.9f}; "
          f"local lattice expression={expected:.9f}")
    r = np.array([1,-1,1])
    direction = np.array([3,4,0])/5
    target = -(r@r-(direction@r)**2)/2
    for size in [8,16,32,64,128]:
        k = size*np.array([3,4,0])
        spacing = 2*pi/(8*size**2)
        delta = lambda n: 2*np.sin(spacing*n/2)/spacing
        d,e = delta(k),delta(k+r)
        # Algebraically equal expression stable at large k.
        signal = -(np.linalg.norm(e-d)**2-(np.linalg.norm(e)-np.linalg.norm(d))**2)/2
        print(f"joint-limit |k|={5*size:4}  readout={signal:.8f}  direction target={target:.8f}")
    assert abs(signal-target) < 0.001


if __name__ == "__main__":
    check_flat_chart()
    check_arclength()
    check_two_axis_graph()
    check_lapses()
    check_microscopic_covariance()
