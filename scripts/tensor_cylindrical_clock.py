"""Squeezed vacuum clocks for polarized cylindrical waves. Run directly."""
from itertools import combinations, product

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.linalg import eigh, expm


def matrix_function(matrix, function):
    values, vectors = eigh(matrix)
    return (vectors * function(values)) @ vectors.T


def paired_return(letter, gain):
    return matrix_function(letter, lambda x: 1 / np.cosh(gain*x))


def vacuum_and_clock():
    # Integrate the normalized, real wave functions of one oscillator.
    for x in (-1.3, .2, .8):
        overlap = quad(lambda q: np.exp(-x/2-(1+np.exp(-2*x))*q*q/2)
                       / np.sqrt(np.pi), -np.inf, np.inf)[0]
        np.testing.assert_allclose(overlap**2, 1/np.cosh(x), atol=1e-13)

    first = np.array([[.6, .7], [.7, -.1]])
    second = np.array([[1.1, -.2], [-.2, .3]])
    gain = .63
    beta = 2*gain**2
    hamiltonian = (first@first + second@second)/2
    assert np.linalg.norm((first@first)@(second@second)-(second@second)@(first@first)) > .1
    exact = expm(-beta*hamiltonian)
    errors = []
    for n in (2, 8, 32, 128):
        a, b = (paired_return(letter, gain/np.sqrt(n)) for letter in (first, second))
        kernel = np.linalg.matrix_power(a@b@b@a, n)
        errors.append(np.linalg.norm(kernel-exact, 2))
    assert np.max(np.array(errors[1:])/errors[:-1]) < .28
    print("Noncommuting vacuum-return errors at 2, 8, 32, 128 sweeps", errors)

    # A separate exact two-level dilation for each vacuum block reproduces
    # every fresh-oscillator return on the finite history tree.
    nbits = 4
    blank = np.eye(2**nbits)[:, :1]
    injection = np.kron(np.eye(2), blank)
    dimension = len(injection)

    def gate(letter, index):
        amp = paired_return(letter, gain)
        leak = matrix_function(amp, lambda x: np.sqrt(np.maximum(1-x*x, 0)))
        swap = np.array([[0., -1.], [1., 0.]])
        local = np.kron(np.eye(2**index), np.kron(swap, np.eye(2**(nbits-index-1))))
        return np.kron(amp, np.eye(2**nbits)) + np.kron(leak, local)

    branches = [[first, second, second, first], [second, second]]
    vertices = 1+sum(map(len, branches))
    history = np.zeros((vertices*dimension, vertices*dimension))
    encoded = np.zeros((vertices*dimension, 2))
    identity = np.eye(dimension)

    def slot(index):
        return slice(dimension*index, dimension*(index+1))

    history[slot(0), slot(0)] += identity-injection@injection.T
    encoded[slot(0)] = injection
    endpoint = []
    vertex = 0
    for path in branches:
        previous = 0
        for index, letter in enumerate(path):
            vertex += 1
            step = gate(letter, index)
            np.testing.assert_allclose(step.T@step, identity, atol=1e-14)
            for i in (previous, vertex):
                history[slot(i), slot(i)] += identity/2
            history[slot(vertex), slot(previous)] -= step/2
            history[slot(previous), slot(vertex)] -= step.T/2
            encoded[slot(vertex)] = step @ encoded[slot(previous)]
            previous = vertex
        endpoint.append(vertex)
    encoded /= np.sqrt(vertices)
    np.testing.assert_allclose(history@encoded, 0, atol=2e-15)
    np.testing.assert_allclose(encoded.T@encoded, np.eye(2), atol=2e-15)
    assert eigh(history, eigvals_only=True)[2] > .025
    g = .7
    global_link = np.zeros_like(history)
    for i in (0, endpoint[0]):
        global_link[slot(i), slot(i)] = g*identity
    global_link[slot(0), slot(endpoint[0])] = -g*identity
    global_link[slot(endpoint[0]), slot(0)] = -g*identity
    a, b = (paired_return(letter, gain) for letter in (first, second))
    target = 2*g/vertices*(np.eye(2)-a@b@b@a)
    np.testing.assert_allclose(encoded.T@global_link@encoded, target, atol=2e-15)
    exterior_link = np.zeros_like(history)
    exterior_link[slot(0), slot(endpoint[1])] = identity/2
    exterior_link[slot(endpoint[1]), slot(0)] = identity/2
    np.testing.assert_allclose(vertices*encoded.T@exterior_link@encoded, b@b, atol=2e-15)
    penalties = (100., 400., 1600.)
    errors = [np.max(abs(eigh(x*history+global_link, subset_by_index=(0,1),
                              eigvals_only=True)-eigh(target, eigvals_only=True))) for x in penalties]
    assert np.max(np.array(errors[1:])/errors[:-1]) < .29
    print("Autonomous low-energy spectral errors at penalties 100, 400, 1600", errors)

    # Absorption at fixed wave number with the other mode occupied.
    frequency, spectator = .19, .7
    f = lambda energy: -np.expm1(-beta*energy)/beta
    measured = (f(spectator+frequency)-f(spectator))/f(frequency)
    np.testing.assert_allclose(measured, np.exp(-beta*spectator), rtol=1e-14)
    print(f"Absorption gap with a spectator divided by the empty-mode gap {measured:.8f}")


def pulse(t, r):
    """s, s_t, s_r for a superposition of regular cylindrical pulses."""
    s = st = sr = 0.
    for amplitude, width, center in ((.75, .9, -.2), (-.24, .54, .66)):
        v = width-1j*(t-center)
        den = r*r+v*v
        s += amplitude*np.real(den**-.5)
        st += amplitude*np.real(1j*v*den**-1.5)
        sr += amplitude*np.real(-r*den**-1.5)
    return s, st, sr


def gamma(t, radius):
    def integrand(r):
        _, st, sr = pulse(t, r)
        return r*(st*st+sr*sr)
    return quad(integrand, 0, radius, epsabs=2e-12, epsrel=2e-12)[0]


def grid_and_geometry():
    t, radius, outer = .29, 1.37, 12.
    energy = gamma(t, np.inf)
    np.testing.assert_allclose([gamma(x, np.inf) for x in (-1.1, 0, .7, 2.)], energy,
                               atol=2e-12, rtol=2e-12)
    s, st, sr = pulse(t, radius)
    gt = (gamma(t+1e-5, radius)-gamma(t-1e-5, radius))/2e-5
    np.testing.assert_allclose(gt, 2*radius*st*sr, atol=3e-9)
    inside = gamma(t, radius)
    radial = np.exp(-energy)
    axial = np.exp(inside-energy-2*s)
    angular = np.exp(inside-energy)
    curvature = -np.exp(-2*(inside-s))*(st*st+sr/radius-sr*sr)
    assert min(abs(radial-axial), abs(radial-angular), abs(curvature)) > .015

    # Annular vacuum return, with momenta at centers and differences on bonds.
    wanted = gamma(t, outer)-inside
    errors = []
    for cells in (32, 64, 128, 256):
        edges = np.linspace(radius, outer, cells+1)
        centers = (edges[1:]+edges[:-1])/2
        width = edges[1]-edges[0]
        gradients = np.diff(pulse(t, edges)[0])/width
        velocities = pulse(t, centers)[1]
        record = np.sqrt(centers*width)*np.array([gradients, velocities])
        n = cells
        # 2n individual paired-oscillator returns per energy letter.
        x = record/np.sqrt(n)
        log_return = 2*n*np.sum(np.log1p(2*np.sinh(x/2)**2))
        errors.append(abs(log_return-wanted))
    assert np.max(np.array(errors[1:])/errors[:-1]) < .28
    print("Exterior vacuum log-return errors on four radial meshes", errors)
    print(f"Pulse gamma(infinity) {energy:.8f}, radial speed {radial:.8f}, "
          f"metric axial/azimuthal speeds {axial:.8f}, {angular:.8f}, "
          f"orthonormal R_zφzφ {curvature:.8f}")


def vacuum_ricci():
    # Construct Christoffel symbols and the covariant Ricci tensor directly
    # from the four measured metric entries. No field equations in this step.
    t, r, z, phi = sp.symbols('t r z phi', real=True, positive=True)
    coords = (t, r, z, phi)
    s, g = (sp.Function(name)(t, r) for name in ('s', 'g'))
    q = sp.exp(2*(g-s))
    diagonal = (-q, q, sp.exp(2*s), r*r*sp.exp(-2*s))
    def dg(i, j, k):
        return sp.diff(diagonal[i], coords[k]) if i == j else 0
    conn = {(k,i,j): sp.simplify((dg(j,k,i)+dg(i,k,j)-dg(i,j,k))/(2*diagonal[k]))
            for k,i,j in product(range(4), repeat=3)}
    st, sr = s.diff(t), s.diff(r)
    equations = {s.diff(t,2): s.diff(r,2)+sr/r,
                 g.diff(t): 2*r*st*sr, g.diff(r): r*(st**2+sr**2),
                 g.diff(t,2): g.diff(r,2)+sr**2-st**2}
    for i in range(4):
        for j in range(i,4):
            ricci = sum(sp.diff(conn[k,i,j],coords[k])-sp.diff(conn[k,i,k],coords[j])
                        +sum(conn[k,i,j]*conn[m,k,m]-conn[k,i,m]*conn[m,j,k]
                             for m in range(4)) for k in range(4))
            assert sp.simplify(sp.expand(ricci).xreplace(equations)) == 0, (i,j)
    # The two second-derivative substitutions for g are consequences of the wave equation.
    mixed = sp.diff(equations[g.diff(r)],t)-sp.diff(equations[g.diff(t)],r)
    difference = sp.diff(equations[g.diff(t)],t)-sp.diff(equations[g.diff(r)],r)
    assert sp.simplify(mixed.xreplace(equations)) == 0
    assert sp.simplify(difference.xreplace(equations)-(sr**2-st**2)) == 0
    print("All ten symbolic vacuum Ricci components and both flux identities vanish")


def unpolarized_cylinder():
    # Differential algebra on a generic jet of the two vacuum shape coordinates.
    # y = exp(2s), s0,s1 = s_t,s_r and c0,c1 = chi_t,chi_r.
    r, y, w, s0, s1, c0, c1 = sp.symbols("r y w s0 s1 c0 c1", nonzero=True)
    s01, s11, c01, c11 = sp.symbols("s01 s11 c01 c11")
    s00 = s11+s1/r-(c0*c0-c1*c1)/(2*y*y)
    c00 = c11+c1/r+4*(s0*c0-s1*c1)
    wt, wr = r*c1/y**2, r*c0/y**2
    variables = (r,y,w,s0,s1,c0,c1)
    jets = [(0, 2*y*s0, wt, s00, s01, c00, c01),
            (1, 2*y*s1, wr, s01, s11, c01, c11)]
    def diff(expr, direction):
        return sp.factor(sum(expr.diff(v)*dv for v,dv in zip(variables, jets[direction])))
    assert diff(wr,0) == diff(wt,1)
    gt = 2*r*(s0*s1+c0*c1/(4*y**2))
    gr = r*(s0**2+s1**2+(c0**2+c1**2)/(4*y**2))
    assert sp.factor(diff(gr,0)-diff(gt,1)) == 0
    # The exact fiber and base Ricci formulas for a metric block independent of z,phi.
    fiber = sp.Matrix([[y, y*w], [y*w, y*w*w+r*r/y]])
    currents = []
    for direction in (0,1):
        currents.append((fiber.inv()*fiber.applyfunc(lambda v: diff(v,direction))).applyfunc(sp.factor))
    div = (r*currents[1]).applyfunc(lambda v: diff(v,1))-(r*currents[0]).applyfunc(lambda v: diff(v,0))
    assert div.applyfunc(sp.factor) == sp.zeros(2)
    ft, fr = gt-s0, gr-s1
    flat_box_f = diff(fr,1)-diff(ft,0)
    # In two conformal dimensions Ric[h]_ab = -eta_ab box(F).
    base_ric = ((flat_box_f, 0), (0, -flat_box_f))
    for i,j in ((0,0), (0,1), (1,1)):
        hessian_logr = -(ft if i != j else fr)/r - int(i == j == 1)/r**2
        ric = base_ric[i][j]-hessian_logr-(currents[i]*currents[j]).trace()/4
        assert sp.factor(ric) == 0, (i,j)
    print("Generic two-polarization shape jet: axial holonomy, energy flux and all Ricci blocks agree")


def momentum_transfer():
    # Opposite pairs with unit frequency at right angles. Mix the occupation
    # basis to check functional calculus even on an exactly degenerate eigenspace.
    rng = np.random.default_rng(371)
    basis = np.linalg.qr(rng.normal(size=(5,5)))[0]
    initial, final = basis[:,1], basis[:,2]
    h0 = (basis*np.array([0.,2.,2.,3.,4.]))@basis.T
    beta = .54
    clock = (np.eye(5)-expm(-beta*h0))/beta
    for time in (0., .3, 5., 29.):
        assert abs(final@expm(-1j*time*clock)@initial) < 2e-14
    # With kappa_grav^2/4 factored out, the nonzero tree MHV magnitude is s^3/|tu|.
    s, t, u = 4., -2., -2.
    assert s**3 / abs(t*u) == 16.
    # Classically a remote oscillator changes local response before any
    # geometric signal could have arrived. Work at momenta p_A=p_B=1.
    e = 1.
    expected = -beta*np.exp(-beta*e)
    def local_rate(remote_momentum):
        return np.exp(-beta*(1+remote_momentum**2)/2)
    h = 1e-5
    np.testing.assert_allclose((local_rate(1+h)-local_rate(1-h))/(2*h), expected,
                               rtol=2e-10)
    print("Right-angle transition exactly forbidden by occupations; Einstein tree kinematic factor 16")


def three_direction_weyl_probe():
    # Standing TT waves at their time-symmetric slice. E_i denotes the
    # spatial derivative of the electric Weyl tensor in direction i.
    ax = sp.diag(0,1,-1)
    ay = sp.diag(1,0,-1)
    az = sp.Matrix([[0,1,0], [1,0,0], [0,0,0]])
    gradients = [ax, ay, az]
    for i, e in enumerate(gradients):
        assert e.trace() == 0 and e[:,i] == sp.zeros(3,1)
    electric = 2*ax+ay
    curl = sp.Matrix(3,3,lambda i,j: sum(sp.LeviCivita(i,k,l)*gradients[k][l,j]
                                          for k,l in product(range(3), repeat=2)))
    assert curl == curl.T
    di = [0]+[2*(electric*d).trace() for d in gradients]
    dj = [(electric*curl).trace(),0,0,0]
    dk = [0]+[3*(electric**2*d).trace() for d in gradients]
    values = sp.Matrix([di,dj,dk])
    square = 0
    for inds in combinations(range(4),3):
        component = values[:,inds].det()
        square += 6*(-1 if 0 in inds else 1)*component**2
    assert square == -86400
    # Every rank-two local curvature record is blind, at arbitrary amplitude.
    slopes = sp.Matrix(3,2,sp.symbols("a:6"))
    plane = sp.Matrix(2,3,sp.symbols("v:6"))
    assert sp.expand((slopes*plane).det()) == 0
    print("Three independent TT waves: (dI wedge dJ wedge dK)^2 =", square)


def rare_domains():
    # Verify actual chain eigenvalues by enumerating all spin configurations.
    mass, wall = 1.3, 2.2
    for n in range(1,11):
        states = np.array(list(product((0,1), repeat=n)))
        blank = mass*states[:,0]+wall*np.abs(np.diff(states, axis=1)).sum(axis=1)
        assert blank[1:].min() >= mass
        for drive in (0., .13, .22, .71):
            spectrum = blank-drive*states.sum(axis=1)
            np.testing.assert_allclose(spectrum.min(), min(0., mass-n*drive), atol=2e-15)
    for drive in (.3,.1,.05,.016):
        first = int(mass/drive)+1
        formula = -2.**(-first)*((first+1)*drive-mass)
        direct = -sum(2.**(-n-1)*max(0.,n*drive-mass) for n in range(1,300))
        np.testing.assert_allclose(direct, formula, atol=1e-80, rtol=1e-12)
    print("All blank-vacuum chain gaps and the exact rare-domain ground-energy sum agree")


if __name__ == '__main__':
    vacuum_and_clock()
    grid_and_geometry()
    vacuum_ricci()
    unpolarized_cylinder()
    momentum_transfer()
    three_direction_weyl_probe()
    rare_domains()
