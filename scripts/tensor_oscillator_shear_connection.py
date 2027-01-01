"""A vacuum-following oscillator clock, its finite-range filters, and propagation tails."""

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import expm
from numpy.polynomial.legendre import leggauss


def check_sylvester():
    rng = np.random.default_rng(771)
    z = rng.normal(size=(5,5))
    omega=z.T@z+np.eye(5)
    v=rng.normal(size=(5,5))
    change=v+v.T
    b=-.5*np.linalg.solve(omega,change)
    defect=np.linalg.norm(omega@b+b.T@omega+change)
    assert defect < 1e-13
    # Verify the full normalized Gaussian derivative at noncommuting precisions.
    x=rng.normal(size=5)
    expected=.25*np.trace(np.linalg.solve(omega,change))-.5*x@change@x
    generated=(b@x)@(omega@x)-np.trace(b)/2
    assert abs(expected-generated)<1e-12
    print(f"general Gaussian transport residual {defect:.3g}")


def check_fast_motion():
    count=40
    b=np.diag(np.sqrt(np.arange(1,count)),1)
    q=(b+b.T)/np.sqrt(2)
    p=(b-b.T)/(1j*np.sqrt(2))
    q2=q@q
    p2=p@p
    dilation=(q@p+p@q)/2
    x,y,z,mass=.45,1.15,.31,.29
    def parameters(t):
        shear=.54*np.sin(1.8*t)
        speed=.54*1.8*np.cos(1.8*t)
        xx,yy=x*x*np.exp(-2*shear),y*y*np.exp(2*shear)
        e2=mass*mass+xx+yy+z*z
        return e2,speed*(yy-xx)/e2
    def ground(t):
        e=np.sqrt(parameters(t)[0])
        return expm(.5j*np.log(e)*dilation)[:,0]
    samples=np.linspace(0.,2.3,25)
    for correction in [False,True]:
        def derivative(t,psi):
            e2,log_rate=parameters(t)
            h=(p2+e2*q2)/2
            if correction:
                h=h-log_rate*dilation/2
            return -1j*h@psi
        solution=solve_ivp(derivative,(0.,samples[-1]),ground(0),method="DOP853",
                           t_eval=samples,rtol=2e-11,atol=3e-13)
        errors=[1-abs(ground(t).conj()@v)**2 for t,v in zip(samples,solution.y.T)]
        worst=max(errors)
        assert worst<4e-9 if correction else worst>.01
        print("finite-speed occupation loss, correction", correction, f"{worst:.6g}")


def response_integrals(mu, degree, order):
    # Independent sine BZ quadrature, in unit-spacing Hamiltonian units.
    v,w=leggauss(order)
    v=(v+1)/2
    p=np.pi*v*v/2
    weights=w*v
    x,y,z=np.sin(p[:,None,None]),np.sin(p[None,:,None]),np.sin(p[None,None,:])
    energy2=mu**2+x*x+y*y+z*z
    energy=np.sqrt(energy2)
    c=y*y-x*x
    limit=3+mu**2
    angle=np.arcsin(np.minimum(1.,energy/np.sqrt(limit)))
    factor=(np.sin(degree*angle)/(degree*np.sin(angle)))**2
    integral=weights[:,None,None]*weights[None,:,None]*weights[None,None,:]
    bare_metric_density = integral * (c / energy2)**2 / 8
    metric = np.sum(bare_metric_density * factor**2)
    inertia = np.sum(bare_metric_density * factor**2 / (2 * energy))
    required_variance = np.sum(bare_metric_density * (1 - factor)**2)
    return inertia, metric, np.sum(bare_metric_density), required_variance


def check_filter():
    # One real auxiliary oscillator per momentum, summed over all eight cones.
    # Unit physical mass and fixed physical filtering scale a*N=1.
    def integrand(r):
        e=np.hypot(r,1.)
        c2=4*r**4/15
        envelope=np.sinc(e/(np.sqrt(3)*np.pi))**4
        return 8/(2*np.pi**2)*r*r*c2*envelope/(16*e**5)
    # The omitted coefficient tail is bounded by C/radius^2.
    exact=quad(integrand,0,2400,limit=650,epsabs=1e-10)[0]
    # Convert the action weight to the Gaussian norm weight by multiplying
    # by the two-oscillator-quantum excitation gap in physical units.
    exact_metric = quad(lambda r: 2*np.hypot(r,1)*integrand(r),
                        0,2400,limit=800,epsabs=1e-8)[0]
    sequence=[]
    metric_sequence=[]
    for n in [8,16,32,64]:
        a=1/n
        coefficient,metric,bare,variance=response_integrals(a,n,140)
        sequence.append(coefficient/a**2)
        metric_sequence.append(metric/a**3)
        bound = max(0, np.sqrt(bare)-np.sqrt(2*np.sqrt(3+a*a)*coefficient))**2
        assert variance >= bound - 5e-15
    assert abs(sequence[-1]/exact-1)<.004
    assert abs(metric_sequence[-1]/exact_metric-1)<.025
    assert abs(bare-0.02015058)<2e-5 and variance>.019
    print("residual physical one-oscillator inertia for aN=1:",
          *(f"{v:.8f}" for v in sequence), f"continuum {exact:.8f}")
    print("Gaussian metric density:",
          *(f"{v:.8f}" for v in metric_sequence), f"continuum {exact_metric:.8f}")


def check_history_connection():
    # The vertex matrix element V_n0 is divided out. A past Heisenberg
    # operator carries exp(-i*gap*t) on a ground-to-excited transition.
    def history_weight(t):
        return 1 - 10*t**3 + 15*t**4 - 6*t**5

    def derivative_weight(t):
        return 30*t**2*(1-t)**2

    def transform(fun, gap):
        cosine = quad(fun,0,1,weight="cos",wvar=gap)[0]
        sine = quad(fun,0,1,weight="sin",wvar=gap)[0]
        return cosine - 1j*sine

    residuals = []
    for gap in [.03, .9, 5.1, 100, 1000]:
        connection = transform(history_weight, gap)
        defect = transform(derivative_weight, gap)
        assert abs(1j*gap*connection - (1-defect)) < 8e-13
        assert abs(defect) <= min(1., 350/gap**3) + 1e-13
        residuals.append(abs(defect))
    print("one-sided filter residual amplitudes:",
          *(f"{v:.7g}" for v in residuals))


def best_local_inertia(radius, mu, order=36):
    # Imaginary two-particle form factors of all local Hermitian operators
    # are supported on D-D for D=[-radius,radius]^3. Symmetrizing the least
    # squares problem by individual reflections, pi shifts and x/y exchange
    # gives this complete (and much smaller) projected real basis.
    roots, weights = leggauss(order)
    momenta = np.pi * (roots + 1) / 4
    weights = weights / 2
    s = np.sin(momenta)**2
    x = mu**2 + s[:,None,None] + s[None,:,None] + s[None,None,:]
    target = (s[None,:,None] - s[:,None,None]) / x
    scale = np.sqrt(weights[:,None,None] * weights[None,:,None] *
                    weights[None,None,:] / (16*np.sqrt(x)))
    cosine = [np.cos(2*j*momenta) for j in range(radius+1)]
    columns = []
    for i in range(radius+1):
        for j in range(i):
            antisymmetric = (np.outer(cosine[i],cosine[j]) -
                             np.outer(cosine[j],cosine[i]))
            for k in range(radius+1):
                columns.append((scale*antisymmetric[:,:,None]*cosine[k]).ravel())
    design = np.array(columns).T
    response = (target*scale).ravel()
    fitted = np.linalg.lstsq(design,response,rcond=None)[0]
    return np.sum((response - design@fitted)**2)


def check_local_inertia():
    values = [best_local_inertia(radius,0) for radius in (1,2,3)]
    assert 0 < values[2] < values[1] < values[0]
    for radius, value in enumerate(values,1):
        assert abs(best_local_inertia(radius,.002)/value-1) < .002
    print("best local dimensionless action costs for stencil radii 1,2,3:",
          *(f"{value:.7g}" for value in values))


def check_range_witness():
    # Construct a periodic test function with frequencies strictly outside
    # the support of all local oscillator responses. Its pairing bounds
    # the full least-squares optimum without constructing a design matrix.
    sides = 128
    shifts = np.fft.fftfreq(sides) * sides
    j2 = shifts**2
    norm2 = j2[:, None, None] + j2[None, :, None] + j2[None, None, :]
    harmonic = (j2[:, None, None] - j2[None, :, None]) / np.maximum(norm2, 1)
    waves = np.sin(2*np.pi*shifts/sides)**2
    frequency2 = waves[:, None, None] + waves[None, :, None] + waves[None, None, :]
    numerator = waves[None, :, None] - waves[:, None, None]
    bounds = []
    for radius in [3, 5, 7]:
        mass = 1/radius**2
        energy = np.sqrt(frequency2 + mass**2)
        radial = np.sqrt(norm2) / radius
        bump = np.maximum((radial-5)*(6-radial), 0)**4
        fourier = bump * harmonic
        allowed = np.flatnonzero(np.abs(shifts) <= 2*radius)
        assert np.max(abs(fourier[np.ix_(allowed, allowed, allowed)])) == 0
        witness = np.fft.ifftn(fourier).real * sides**3
        pairing = np.mean(witness * numerator / energy**2)
        cost = np.mean(energy * witness**2)
        bounds.append(radius**2 * pairing**2 / (16*cost))
    assert min(bounds)>0 and max(bounds)/min(bounds)<12
    print("finite torus dual lower bounds on R²a²F for stencil radii 3,5,7:",
          *(f"{value:.7g}" for value in bounds))


def check_position_tail():
    # The exact connection multiplier is (sin^2 ky - sin^2 kx)/(mu^2 + sum sin^2 k).
    cells=80
    s=np.sin(2*np.pi*np.arange(cells)/cells)**2
    diagonal=.13**2+s[:,None,None]+s[None,:,None]+s[None,None,:]
    kernel=np.fft.ifftn((s[None,:,None]-s[:,None,None])/diagonal).real
    assert abs(kernel[16,0,0])>3e-5 and abs(kernel[0,16,0]+kernel[16,0,0])<1e-14
    assert np.max(abs(kernel[1::2]))<1e-13
    print(f"nonlocal exact connection, distance 16: {kernel[16,0,0]:.7g}")


if __name__=="__main__":
    check_sylvester()
    check_fast_motion()
    check_filter()
    check_position_tail()
    check_history_connection()
    check_local_inertia()
    check_range_witness()
