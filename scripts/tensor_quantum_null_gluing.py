"""Tests of affine shear quantization, optical gluing and the sharp clock."""

from math import pi

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.special import eval_legendre
from mpmath import hyp2f1


def radiative_packets():
    # G=hbar=1. Two frequency modes on an affine circle of period 2*pi.
    # Retain occupations 0,1,2 of each mode. This suffices for the one-particle
    # matrix elements of a quadratic current, including its vacuum contraction.
    frequencies = np.array([1, 3])
    period = 2*pi
    lowering = np.diag(np.sqrt([1., 2.]), k=1)
    modes = np.array([np.kron(lowering, np.eye(3)), np.kron(np.eye(3), lowering)])
    indices = [3, 1]
    amplitudes = np.sqrt(16*pi/(period*frequencies))
    integrated = np.zeros((2, 2), dtype=complex)
    raw = 0.
    for u in period*np.arange(32)/32:
        derivatives = -.5j*frequencies*amplitudes*np.exp(-1j*frequencies*u)
        positive_frequency = np.einsum('k,kij->ij', derivatives, modes)
        shear = positive_frequency + positive_frequency.conj().T
        square = shear @ shear
        vac = square[0,0].real
        normal = square[np.ix_(indices, indices)]-vac*np.eye(2)
        np.testing.assert_allclose(normal, 2*np.outer(derivatives.conj(), derivatives), atol=1e-13)
        integrated += normal*period/32
        raw += vac*period/32
    np.testing.assert_allclose(integrated/(8*pi), np.diag(frequencies), atol=1e-13)
    np.testing.assert_allclose(raw/(8*pi), sum(frequencies)/2)
    u, R = sp.symbols("u R", positive=True)
    x = sp.Function("X")(u)
    W = 1+u/R
    difference = W**2*sp.diff(x/W, u)**2-sp.diff(x,u)**2+sp.diff(x**2/(R+u), u)
    assert sp.factor(difference) == 0
    print("Shear squares on two distinct graviton modes give the diagonal null momentum", frequencies)


def horizon_geometry():
    # Directly trace the second fundamental form of the graph V=f(theta,phi)
    # at U=0, with A(0)=1 and r_U(0,V)=-V/(2R).
    U, V, theta, phi = sp.symbols("U V theta phi", real=True)
    R = sp.Symbol("R", positive=True)
    coords = [U,V,theta,phi]
    f = sp.Function("f")(theta,phi)
    # These first jets suffice. The unfixed derivative of the lapse cancels.
    lapse = 1+sp.Symbol("c")*U*V
    r = R-U*V/(2*R)
    metric = sp.diag(0,0,r**2,r**2*sp.sin(theta)**2)
    metric[0,1] = metric[1,0] = -lapse
    graph = {U: 0, V: f}
    inverse = metric.subs(graph).inv()
    derivatives = [metric.diff(coord).subs(graph) for coord in coords]
    tangent = [sp.Matrix([0, f.diff(theta), 1, 0]), sp.Matrix([0, f.diff(phi), 0, 1])]
    # Covariant null normal with contravariant U component one.
    gradient2 = (f.diff(theta)**2+f.diff(phi)**2/sp.sin(theta)**2)/R**2
    normal = sp.Matrix([-gradient2/2,-1,f.diff(theta),f.diff(phi)])
    assert sp.simplify((normal.T*inverse*normal)[0]) == 0
    assert all(normal.dot(t) == 0 for t in tangent)
    raised = inverse*normal
    trace = 0
    for a, t in enumerate(tangent):
        angle = coords[2+a]
        contraction = sum(raised[d]*t[i]*t[j]*
                          (derivatives[i][d,j]+derivatives[j][d,i]-derivatives[d][i,j])/2
                          for i in range(4) for j in range(4) for d in range(4))
        trace -= (normal.dot(t.diff(angle))+contraction)*inverse[2+a,2+a]
    sphere_laplacian = (sp.diff(sp.sin(theta)*f.diff(theta), theta)/sp.sin(theta)
                        +f.diff(phi,2)/sp.sin(theta)**2)
    assert sp.trigsimp(sp.expand(R**2*trace-sphere_laplacian+f)) == 0
    print("Schwarzschild cut shift gives (sphere Laplacian - 1) f / R^2")


def quadrupole_scattering():
    x, angle = sp.symbols("x z", real=True)
    # Norm density of the l=2, m=0 real tensor harmonic with integral one.
    density = sp.Rational(15, 32)*(1-x**2)**2/sp.pi
    moments = [2*sp.pi*sp.integrate(density*sp.legendre(l,x),(x,-1,1))
               for l in range(5)]
    assert moments == [1,0,-sp.Rational(2,7),0,sp.Rational(1,21)]
    overlap = sum((2*l+1)*moments[l]**2*sp.legendre(l,angle)/(l*(l+1)+1)
                  for l in range(5))
    expected = 1+sp.Rational(20,343)*sp.legendre(2,angle)+sp.legendre(4,angle)/1029
    assert sp.expand(overlap-expected) == 0
    # Independent angular quadrature of the shifted cut against a rotated
    # graviton packet. The angular Green kernel has already acted on the first.
    nodes, weights = np.polynomial.legendre.leggauss(16)
    phi = 2*pi*np.arange(32)/32
    kernel = sum(float((2*l+1)*moments[l]/(1+l*(l+1)))*
                 np.polynomial.legendre.Legendre.basis(l)(nodes) for l in range(5))
    for cosine in (-.8,.1,1.):
        rotated = nodes[:,None]*cosine+np.sqrt((1-nodes**2)*(1-cosine**2))[:,None]*np.cos(phi)
        values = (15/(32*pi))*(1-rotated**2)**2
        result = 2*pi*np.dot(weights, kernel*values.mean(axis=1))
        np.testing.assert_allclose(result, float(expected.subs(angle,cosine)), rtol=1e-13)
    p, q, G = sp.symbols("p q G", positive=True)
    s = 2*p*q
    assert sp.expand(2*s*(8*sp.pi*G*p*q)-8*sp.pi*G*s**2) == 0
    print("Rotated quadrupole-packet coefficient verified, including the monopole")


def phase_kernel_and_residue():
    # Change variables x=1-2 exp(-t) to integrate the forward logarithm.
    # Only the four real angular moments below are needed for these checks.
    a = (1+1j*np.sqrt(3))/2
    norm = 4*np.cosh(pi*np.sqrt(3)/2)
    decay = lambda t: np.exp(-t)
    nodes, weights = np.polynomial.legendre.leggauss(100)
    times, jacobian = 16*(1+nodes), 16*weights
    cosines = 1-2*decay(times)
    green = np.array([float(hyp2f1(a,a.conjugate(),1,1-decay(t)).real)/norm for t in times])
    for l in (0,1,2,4):
        eigenvalue = 4*pi*np.dot(jacobian,decay(times)*eval_legendre(l,cosines)*green)
        np.testing.assert_allclose(eigenvalue, 1/(1+l*(l+1)), atol=5e-12)
    z = .4
    density = sum((2*l+1)*moment**2*eval_legendre(l,z)*eval_legendre(l,cosines)
                  for l,moment in ((0,1), (2,-2/7), (4,1/21)))
    measure = jacobian*decay(times)*density
    np.testing.assert_allclose(measure.sum(), 1, atol=2e-13)
    coupling = 1.7
    phases = np.exp(1j*coupling*green)
    elastic = np.dot(measure,phases)
    assert abs(elastic) < 1 and abs(np.dot(measure, abs(phases)**2)-1) < 2e-13
    print("Elastic amplitude of two rotated quadrupoles in the impulse model", elastic)

    # Use the previously derived full-action diagrams as an independent target.
    from tensor_null_plane_scattering import diagrams
    ratios = []
    for angle in (.32,.22,.16,.12):
        ray = np.array([np.cos(angle),0.,np.sin(angle)])
        axis = np.array([1.,0.,0.])
        waves = np.column_stack(([-1.,-1.,1.,1.], [-axis,axis,ray,-ray]))
        contact, parts = diagrams(waves, (-1,-1,1,1))
        s, transfer = 4., 2*(1-np.cos(angle))
        # kappa_std=1 in that action, hence 8*pi*G=1/4.
        ratios.append(abs(contact+parts.sum())*transfer/(s**2/4))
    assert all(1 < b < a for a,b in zip(ratios,ratios[1:])) and ratios[-1] < 1.004
    print("Full Einstein diagrams / null impulse pole at decreasing angles", np.array(ratios))


def clock_resolution():
    x = sp.symbols("x", real=True)
    # Smooth test pairs can be used in the proof. This polynomial pair and
    # its first derivatives vanish at the ends, and can be approximated there.
    f0 = sp.diff(x**4*(1-x)**4,x)
    norm2 = sp.integrate(f0**2,(x,0,1))
    fn = f0/sp.sqrt(norm2)
    derivative_norm = sp.sqrt(sp.integrate(fn.diff(x)**2,(x,0,1)))
    curvature_norm = sp.sqrt(sp.integrate(fn.diff(x,2)**2,(x,0,1)))
    gn = fn.diff(x)/derivative_norm
    pairs = [fn,gn]
    assert sp.Matrix([[sp.integrate(a*b,(x,0,1)) for a in pairs] for b in pairs]) == sp.eye(2)
    assert all(sp.integrate(a,(x,0,1)) == 0 for a in pairs)
    assert sp.simplify(sp.integrate(fn*gn.diff(x),(x,0,1))+derivative_norm) == 0
    # Build the vacuum-pullback Schwarzian with a compact change of coordinates.
    # f(0)=f'(0)=0 and f''(0)=2. The piecewise polynomial has five continuous
    # derivatives. A smooth bump with the same jets gives the same divergence.
    bump = x**2*(1-x**2)**6
    eps = sp.Rational(1, 20)
    slope = 1+eps*bump.diff(x)
    assert not sp.Poly(slope,x).count_roots(-1,1) and slope.subs(x,0) == 1
    log_derivative = eps*bump.diff(x,2)/slope
    schwarz = log_derivative.diff(x)-log_derivative**2/2
    integrand = sp.lambdify(x,schwarz,"numpy")
    total = quad(integrand,-1,0)[0]
    square = sp.lambdify(x,log_derivative**2,"numpy")
    np.testing.assert_allclose(total, float(2*eps)-quad(square,-1,0)[0]/2)
    # Certify a uniform lower bound on the slope for this example.
    assert not sp.Poly(slope-sp.Rational(1,2),x).count_roots(-1,1)
    square_bound = 4*eps**2*sp.integrate(bump.diff(x,2)**2,(x,-1,0))
    assert 2*eps-square_bound/2 > 0
    # Weighted sharp cut ending at b=1, lower end a=1/4. The expectation
    # in units c_f is -integral of u times the Schwarzian divided by six.
    values = []
    for delta in (.08, .04, .02, .01):
        energy = -quad(lambda t: (1+delta*t)*integrand(t), -1, 0)[0]/(6*delta)
        values.append(energy)
    assert all(b < a < 0 for a,b in zip(values,values[1:]))
    print("Commutator bound on N cells has coefficient 2*pi*c_f times", derivative_norm)
    print("Sharp horizon cut in smooth-limit reparametrized packets", np.array(values))
    cutoff_clock(float(derivative_norm), float(curvature_norm))


def cutoff_clock(first_norm, second_norm):
    # Round, one-polarization cone with R=G=hbar=T=1. The canonical field
    # X=v h has periodic Fourier modes, while the optical integral is local
    # on [a,b]. Diagonalize that integral on the full oscillator phase space.
    a, b = .25, .75
    length = b-a
    ell_over_R = 2.
    nodes, weights = np.polynomial.legendre.leggauss(256)
    v, quadrature = a+length*(nodes+1)/2, length*weights/2
    for n in (12,24,48,96):
        k = 2*pi*np.arange(1,n+1)
        # Bound the fraction of the interval-test commutator retained by the cutoff.
        cells = int(k[-1]*length*first_norm/(np.sqrt(2)*second_norm))
        fraction = 1-(cells*second_norm/(k[-1]*length*first_norm))**2
        assert fraction >= .5 and cells > 0
        smear_bound = 4*pi*first_norm*cells**2*fraction/(length*(b+length)**2)
        # Each row is the coefficient of canonical Q,P in (X/v)' / 2.
        amplitude = np.sqrt(8*pi/k)
        angles = np.outer(v,k)
        aa = amplitude*(-k*np.sin(angles)/v[:,None]-np.cos(angles)/v[:,None]**2)
        bb = amplitude*(k*np.cos(angles)/v[:,None]-np.sin(angles)/v[:,None]**2)
        modes = np.column_stack((aa,bb))
        # sqrt(B) in rectangular form gives the same nonzero symplectic spectrum.
        # Work with singular values of the weighted coefficient matrix to avoid
        # taking square roots of small negative roundoff eigenvalues of B.
        _, singular, vt = np.linalg.svd(np.sqrt(quadrature[:,None])*modes, full_matrices=False)
        comm = vt[:,:n] @ vt[:,n:].T - vt[:,n:] @ vt[:,:n].T
        spectrum = np.linalg.eigvalsh(1j*singular[:,None]*comm*singular)
        infimum = spectrum[len(spectrum)//2:].sum()
        vacuum = np.dot(singular,singular)/2
        assert smear_bound <= infimum <= vacuum*(1+1e-12)
        clock_log_bound = np.log(1-b) + a*smear_bound/(8*pi)
        if n >= 48:
            assert clock_log_bound > np.log(ell_over_R)
        print("radial modes, cells, bound on local square, oscillator infimum, lower log(clock/R)",
              n,cells,round(smear_bound,3),round(infimum,3),round(clock_log_bound,3))
    epsilon = .25
    leakage_bounds = []
    for n in (4, 16, 64, 256):
        radius = 50*n**1.5
        k = 2*pi*np.arange(1,n+1)
        y2 = 15/(32*pi)  # maximum squared norm of the normalized tensor packet
        V = 2*pi*y2/radius**2*(np.log(1/epsilon)*k.sum()
                                +.5*(epsilon**-2-1)*(1/k).sum())
        assert 4*V < 1
        # Upper bound for every state with at most two quanta and ell/R=2.
        excess = (1-epsilon)*np.expm1(-4*np.log1p(-4*V))
        leakage_bounds.append(excess/(ell_over_R-(1-epsilon)))
    assert all(0 < b < a for a,b in zip(leakage_bounds,leakage_bounds[1:]))
    print("Growing-radius upper bounds on low-particle clock rejection", leakage_bounds)


if __name__ == "__main__":
    radiative_packets()
    horizon_geometry()
    quadrupole_scattering()
    phase_kernel_and_residue()
    clock_resolution()
