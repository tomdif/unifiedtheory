"""Measure the released spin velocity and the periodic CMC volume response."""
from itertools import product

import numpy as np
import sympy as sy
from scipy.integrate import quad, solve_bvp
from scipy.linalg import eigh, expm, null_space
from scipy.optimize import root
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
from scipy.special import softmax

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from tensor_conformal_vacuum_guard import pin_response
from compact_tensor_constraint_audit import stencil_symbols


def native_release():
    # The spatial y circle has two sites. Its nonzero wave has xx-zz polarization.
    constraint = thin_carrier_constraint()
    fast, slow, states = finite_parent(2, constraint)
    hamiltonian = csr_matrix(4*fast + slow)
    _, lowering = finite_operators(12, 6, 2, 4)
    tensor = np.array([1., 0., -1., 0., 0., 0.])/np.sqrt(2)
    shear = np.r_[tensor, -tensor]
    trace = np.tile([1., 1., 1., 0., 0., 0.], 2)/np.sqrt(3)
    np.testing.assert_allclose(constraint @ shear, 0, atol=1e-13)
    np.testing.assert_allclose(constraint @ trace, 0, atol=1e-13)

    def quadratures(profile):
        a = sum(c*b for c, b in zip(profile, lowering))
        return (a+a.T)/np.sqrt(2), (a-a.T)/(1j*np.sqrt(2))

    readouts = [quadratures(shear), quadratures(trace)]
    drive = .31*readouts[0][1]
    rng = np.random.default_rng(110)
    values, vectors = eigsh(hamiltonian-drive, k=2, which="SA", tol=2e-13,
                            v0=rng.normal(size=len(states)))
    state = vectors[:, np.argmin(values)]
    assert np.ptp(values) > 1e-3
    rates = []
    for position, _ in readouts:
        def released_rate(generator):
            return -2*np.vdot(generator @ state, position @ state).imag/2
        rate = released_rate(hamiltonian)
        np.testing.assert_allclose(rate, released_rate(drive), atol=2e-12)
        rates.append(rate)
    print(f"784-state release, shear {rates[0]:.9f}, normalized trace {rates[1]:.2e}")
    assert abs(rates[0]) > .1 and abs(rates[1]) < 2e-12


def seed(x):
    # Entries in the orthonormal transverse plus/cross basis for an x-directed wave.
    return (1+.38*np.cos(x))**2 + (.28*np.sin(2*x))**2


def bias_wave(x):
    return np.cos(2*x) + .3*np.sin(x)


def periodic_pin(phi, spacing, intensity, bias):
    right = np.roll(phi, -1)
    difference = right**2/phi - phi
    pin, slope = pin_response(2*difference**2/3)
    factor = 4*difference*slope/(3*spacing)
    gradient = (-1-(right/phi)**2)*factor + np.roll(2*(right/phi)*factor, 1)
    energy = pin.sum()/spacing + spacing*np.sum(intensity/phi**6 + bias*phi**6)/6
    gradient += spacing*(bias*phi**5 - intensity*phi**(-7))
    return energy, gradient


def finite_vacuum():
    # Exact diagonalization of the same local comparison rule on a three-site ring.
    grid = np.linspace(.86, 1.15, 4)
    labels = list(product(range(len(grid)), repeat=3))
    lookup = {key: i for i, key in enumerate(labels)}
    phi = grid[np.array(labels)]
    width = 4.
    bias = .8
    x = 2*np.pi*np.arange(3)/3
    force = bias_wave(x)
    observable = np.log(phi[:, 0])
    volume = phi**6 @ force
    energies = np.array([periodic_pin(p, 1., seed(x), bias)[0] for p in phi])
    parent = np.zeros((len(labels), len(labels)))
    faster = np.zeros_like(parent)
    for i, label in enumerate(labels):
        for axis, level in enumerate(label):
            if level+1 < len(grid):
                other = list(label)
                other[axis] += 1
                j = lookup[tuple(other)]
                direction = np.array([np.exp(-width*(energies[j]-energies[i])), -1.])
                direction /= np.linalg.norm(direction)
                edge = np.outer(direction, direction)
                parent[np.ix_([i, j], [i, j])] += edge
                faster[np.ix_([i, j], [i, j])] += (3 if level==0 else 1)*edge
    eigenvalues, vectors = eigh(parent)
    probabilities = vectors[:, 0]**2
    np.testing.assert_allclose(probabilities, softmax(-2*width*energies), atol=1e-14)
    assert abs(eigenvalues[0]) < 1e-13 and eigenvalues[1] > .01
    covariance = probabilities @ ((volume-probabilities@volume)*(observable-probabilities@observable))

    def reweighted(change):
        weights = softmax(np.log(probabilities)-width*change*volume/3)
        return weights @ observable

    step = 1e-4
    derivative = (reweighted(step)-reweighted(-step))/(2*step)
    np.testing.assert_allclose(derivative, -width*covariance/3, atol=2e-10)
    assert abs(derivative) > 1e-3
    print(f"Finite vacuum bias derivative {derivative:.10f}, covariance {-width*covariance/3:.10f}")
    state = np.sqrt(probabilities)
    np.testing.assert_allclose(faster@state, 0., atol=5e-14)
    ratios = []
    for threshold in (0, 1):
        count = (phi>grid[threshold]).sum(axis=1)
        observed = (count-probabilities@count)*state
        ratios.append((observed@faster@observed)/(observed@parent@observed))
    np.testing.assert_allclose(ratios, [3., 1.], atol=1e-13)
    print(f"Two spectral-weight ratios at identical vacuum probabilities {np.array(ratios)}")
    interference_clock(phi, x, width)


def interference_clock(phi, x, width):
    # Equal physical volumes carry equal numbers of identical spin records.
    volumes = np.sum(phi**6, axis=1)
    signal = np.sum(seed(x)*phi**(-6), axis=1)/6
    pins = np.array([periodic_pin(p, 1., 0., 0.)[0] for p in phi])
    noise = 1/8
    epsilon = .7

    def vector(scale, y):
        bias = 3*noise*y**2
        weights = softmax(-2*width*(pins + scale*signal + bias*volumes/6))
        return np.sqrt(weights)*np.exp(1j*y*volumes/epsilon)

    errors = []
    y = .93
    expected = np.exp(1j*y*volumes/epsilon-noise*width*y**2*volumes/2)
    for density in (400, 1600, 6400, 25600):
        counts = np.rint(density*phi**6).astype(int).sum(axis=1)
        # Return amplitude of one |+x> spin, followed by the product over records.
        angle = y*np.sqrt(noise*width/density)
        single = np.exp(1j*y/(density*epsilon))*(np.exp(1j*angle)+np.exp(-1j*angle))/2
        errors.append(np.max(abs(single**counts-expected)))
    assert errors[-1] < 1e-4 and errors[-1] < .05*errors[0]

    s0, s1, y0, y1 = .45, 1.9, .4, 1.2
    def volume(scale, phase):
        return abs(vector(scale, phase))**2 @ volumes
    predicted = -quad(lambda phase: (volume(s1, phase)-volume(s0, phase))/epsilon, y0, y1)[0]
    corners = np.array([[s0,y0], [s1,y0], [s1,y1], [s0,y1], [s0,y0]])
    phases = []
    for steps in (16, 64, 256, 1024):
        path = np.vstack([np.linspace(a, b, steps, endpoint=False) for a,b in zip(corners, corners[1:])])
        states = [vector(*point) for point in path]
        phases.append(sum(np.angle(np.vdot(after, before)) for before,after in zip(states, states[1:]+states[:1])))
    print(f"Identical-spin return errors {np.array(errors)}")
    print(f"Closed-loop phase {phases[-1]:.9f}, integrated volume {predicted:.9f}")
    assert abs(predicted) > .05 and abs(phases[-1]-predicted) < 2e-6


def homogeneous_histories():
    # Only the pressure and local phase rule enter these eigenvectors.
    # The tracefree log-length shifts come from the measured relative phases.
    volumes = np.linspace(.25, 3.0, 651)
    momentum = np.array([1.1, -.2, -.9])
    y = np.linspace(.85, 1.4, 200)
    step = .001
    epsilon = .7
    for noise in (1/8, .2):
        for width in (400., 4000.):
            def transport(p):
                energy = (np.dot(p, p)/(4*volumes) + 3*noise*y[:, None]**2*volumes)/6
                probability = softmax(-2*width*energy, axis=1)
                states = np.sqrt(probability)*np.exp(1j*y[:, None]*volumes/epsilon)
                overlaps = np.sum(states[1:].conj()*states[:-1], axis=1)
                return np.angle(overlaps).sum(), probability[[0,-1]] @ volumes

            _, endpoints = transport(momentum)
            shape = []
            for direction in np.eye(3)-np.ones((3, 3))/3:
                high, _ = transport(momentum+step*direction)
                low, _ = transport(momentum-step*direction)
                shape.append(-epsilon*(high-low)/(2*step))
            powers = (np.log(endpoints[1]/endpoints[0])/3 + np.array(shape))/np.log(y[0]/y[-1])
            exact = 1/3 - momentum/(2*np.sqrt(3*noise)*np.linalg.norm(momentum))
            if width == 4000.:
                np.testing.assert_allclose(powers, exact, atol=.0015)
                print(f"Clock noise {noise}, length exponents {powers}, sum of squares {powers@powers:.7f}")
            np.testing.assert_allclose(exact@exact, 1/3+1/(12*noise))


def vacuum_fidelity():
    # A harmonic rotation contributes its zero-point phase. The dilation
    # changes the log precision by s; the coordinate squeeze is s/2.
    dimension = 36
    a = np.diag(np.sqrt(np.arange(1, dimension)), 1)
    generator = (a@a - a.T@a.T)/4
    z = .68
    for s in (.2, .7, 1.05):
        squeezed = expm(s*generator)[:, 0]
        rotated = np.exp(-1j*z*(np.arange(dimension)+.5))*squeezed
        np.testing.assert_allclose(rotated[0], np.exp(-1j*z/2)/np.sqrt(np.cosh(s/2)), atol=1e-13)
    y = 1.3
    asymptotic = np.exp(-y**2/8)
    overlaps = []
    for length in (4, 12, 36, 108):
        sites = length**3
        s = y/np.sqrt(sites)
        # log cosh(s/2) in a form stable near zero.
        log_cosh = np.log1p(2*np.sinh(s/4)**2)
        overlaps.append(np.exp(-(2*sites+4)*log_cosh/2))
    assert abs(overlaps[-1]-asymptotic) < 5e-7
    print(f"Native common-spring vacuum overlap {overlaps[-1]:.9f}, two-mode limit {asymptotic:.9f}")
    print(f"One real mode at the same unit log-precision drive {np.exp(-y**2/16):.9f}")


def massive_scalar_clock():
    # A fixed site count and nonuniform bonds. The collective momentum
    # explores only the true uniform scalar eigenmode on either geometry.
    rng = np.random.default_rng(114)
    size = 9
    diff = np.roll(np.eye(size), -1, axis=0)-np.eye(size)
    stiffness = diff.T @ (rng.uniform(.3, 2., size)[:,None]*diff)
    mass, epsilon, width = .82, .7, 3.1
    pump = 2/np.sqrt(width*epsilon*mass)
    y = .39
    kick = y/(mass*pump)
    a = np.diag(np.sqrt(np.arange(1, 38)), 1)
    for cell in [rng.uniform(.15, .45, size), rng.uniform(.3, .85, size)]:
        volume = cell.sum()
        b = stiffness+mass**2*np.diag(cell)
        mass_root = np.sqrt(cell)
        square = b/np.outer(mass_root, mass_root)
        modes, basis = eigh(square)
        precision = np.outer(mass_root, mass_root)*((basis*np.sqrt(modes)) @ basis.T)
        np.testing.assert_allclose(precision.sum(axis=1), mass*cell, atol=1e-13)
        # Heisenberg evolution of each canonical coordinate per unit initial data.
        zeros = np.zeros_like(b)
        evolution = expm(np.pi/(2*mass)*np.block([[zeros, np.diag(1/cell)], [-b, zeros]]))
        total_momentum = np.r_[np.zeros(size), np.ones(size)]
        np.testing.assert_allclose(total_momentum@evolution, np.r_[-mass*cell, np.zeros(size)], atol=1e-13)
        # Direct vacuum expectation of the three noncommuting zero-mode pulses.
        position = np.sqrt(epsilon/(2*mass*volume))*(a+a.T)
        momentum = np.sqrt(epsilon*mass*volume/2)*(a-a.T)/1j
        rotate_kick = expm(1j*mass*volume*pump*position/epsilon)
        translate = expm(-1j*kick*momentum/epsilon)
        returned = (rotate_kick @ translate @ rotate_kick.conj().T)[0,0]
        predicted = np.exp(1j*y*volume/epsilon-width*y**2*volume/16)
        np.testing.assert_allclose(returned, predicted, atol=1e-10)
        print(f"Scalar vacuum echo at volume {volume:.5f}: {returned.real:.9f} {returned.imag:+.9f}i")
        f = rng.normal(size=size)
        excess = f@(precision/mass-np.diag(cell))@f
        assert 0 < excess < f@stiffness@f/(2*mass**2)
        t = .003
        sym_difference = ((y+t*f)@precision@(y+t*f)-(y-t*f)@precision@(y-t*f))/(4*t)
        np.testing.assert_allclose(sym_difference, mass*y*(cell@f), atol=1e-12)


def spatial_clock_phase():
    # Nonconstant mean curvature, exact flat intrinsic geometry.
    x = np.arange(192)*2*np.pi/192
    flux = .83
    transverse = np.stack([1.1+.4*np.cos(x), .21*np.sin(2*x)])
    intensity = np.sum(transverse**2, axis=0)
    y = flux+2*intensity/(3*flux)
    sigma_xx = y/2-flux
    tau = 3*y/4
    np.testing.assert_allclose(intensity+1.5*sigma_xx**2, 2*tau**2/3)

    def slope(change, longitudinal):
        # Pull back the metric by x -> x + change*sin(x). The shape register
        # reads q/(det q)^(1/3), and the scalar echo reads the physical volume.
        volume = 1+change*np.cos(x)
        shape_phase = -longitudinal*(volume**(4/3)-volume**(-2/3))
        return np.mean(y*(volume-1)+shape_phase)

    step = 1e-5
    def centered(longitudinal):
        return (slope(step, longitudinal)-slope(-step, longitudinal))/(2*step)
    coherent = centered(sigma_xx)
    uncompensated = centered(0.)
    assert abs(coherent) < 2e-10 and abs(uncompensated) > .1
    print(f"Relabeling phase slope {coherent:.2e}, TT-only shape {uncompensated:.9f}")


def minkowski_bend():
    # Spacelike graph T=.29 cos(X)+.03 sin(2X) in Minkowski spacetime.
    x = 2*np.pi*np.arange(64)/64
    slope = -.29*np.sin(x)+.06*np.cos(2*x)
    second = -.29*np.cos(x)-.12*np.sin(2*x)
    proper = np.sqrt(1-slope**2)
    tau = -second/proper**3
    assert abs(np.mean(tau*proper)) < 1e-14
    # Interpolate the curvature to equal proper-length cells.
    lengths = np.r_[0, np.cumsum((proper+np.roll(proper, -1))*np.pi/len(x))]
    uniform = lengths[-1]*np.arange(len(x))/len(x)
    tau = np.interp(uniform, lengths, np.r_[tau, tau[0]])
    intensity = 2*tau**2/3
    y = 4*tau/3
    for noise in (1/8, 1/4, .09):
        profile = pin_profile(uniform, intensity, 3*noise*y**2)
        ratio = np.mean(profile**6)
        np.testing.assert_allclose(ratio, 1/np.sqrt(8*noise), atol=1e-9)
        print(f"Bent flat-spacetime volume / rod volume, noise {noise}: {ratio:.9f}")


def translating_lapse_loop():
    # Assemble the actual staggered constraint from its two real stencils.
    (_, _, _, gauge_stencil, scalar_stencil), _ = stencil_symbols()
    frobenius = np.array([1, 1, 1, np.sqrt(2), np.sqrt(2), np.sqrt(2)])

    def kernel(p):
        gauge = np.zeros((6, 3), complex)
        scalar = np.zeros((1, 6), complex)
        for i,j,offset,c in gauge_stencil:
            gauge[i,j] += c*np.exp(1j*np.dot(p,offset))*frobenius[i]
        for i,j,offset,c in scalar_stencil:
            scalar[i,j] += c*np.exp(1j*np.dot(p,offset))/frobenius[j]
        u = null_space(np.vstack([gauge.conj().T, scalar]))
        assert u.shape == (6, 2)
        return u

    def loop(length, incoming, project):
        h = 2*np.pi/length
        k = h*np.array([1, 0, 0])
        p = h*np.array(incoming)
        points = [p-k, p, p+k]
        bases = [kernel(point) if project else np.eye(6) for point in points]
        rank = bases[0].shape[1]
        # The middle-to-middle block of a two-step pulse uses exactly these three momenta.
        size = 3*rank
        maps = []
        for direction in (1, -1):
            generator = np.zeros((2*size, 2*size), complex)
            for i, start in enumerate(points):
                j = i+direction
                if 0 <= j < 3:
                    a = bases[j].conj().T @ bases[i]
                    end = points[j]
                    bond = np.sum(np.expm1(-1j*end)*np.expm1(1j*start)*(1+np.exp(1j*(end-start)))/2)
                    weight = length**(-4)+bond
                    generator[j*rank:(j+1)*rank, size+i*rank:size+(i+1)*rank] = a
                    generator[size+j*rank:size+(j+1)*rank, i*rank:(i+1)*rank] = -weight*a
            maps.append(generator)
        cosine, sine = (maps[0]+maps[1])/2, (maps[0]-maps[1])/(2j)
        target = np.sin(k)@np.sin(p)
        block = ((cosine@sine-sine@cosine)/(1j*target))[rank:2*rank,rank:2*rank]
        np.testing.assert_allclose(block, block.conj().T, atol=1e-13)
        return np.linalg.eigvalsh(block)

    spectrum = []
    for length in (24, 96, 384, 1536):
        spectrum.append(loop(length, [1, 1, 0], True))
        np.testing.assert_allclose(loop(length, [1, 1, 0], False), 1., atol=1e-12)
        np.testing.assert_allclose(loop(length, [2, 0, 0], True), 1., atol=1e-12)
    np.testing.assert_allclose(spectrum[-1], [429/400, 11/10], atol=1e-5)
    print(f"Oblique native projected clock loop {spectrum[-1]}, unprojected translation 1")

    # Independently solve the two translation equations with arbitrary scalar
    # intermediate weights, then take a soft, oblique lapse at fixed momentum.
    p2, k2, dot = sy.symbols('P K d', positive=True)
    wp, wm = sy.symbols('w_plus w_minus')
    rp, rm = p2+k2+2*dot, p2+k2-2*dot
    cp, cm = (p2+dot)**2/(p2*rp), (p2-dot)**2/(p2*rm)
    equations = [wp*cp-wm*cm-2*dot, wp*(1+cp)**2-wm*(1+cm)**2-8*dot]
    solution = sy.solve(equations, [wp, wm])
    for weight, norm in [(wp, rp), (wm, rm)]:
        expected = p2*norm**2/(2*(2*p2**2+p2*k2+dot**2))
        assert sy.factor(solution[weight]-expected) == 0
        assert sy.simplify(expected.subs({dot: 0, k2: 0})-p2/4) == 0
    print("Two-polarization translation requires scalar weight p^2/4 in the soft-lapse limit")


def moving_tensor_plane():
    # The nine Cartesian matrix entries use the Frobenius inner product,
    # so no component weights need to be inferred in this test.
    axes = np.eye(3)
    def frame(n):
        ref = axes[np.argmin(abs(n))]
        u = np.cross(n, ref)
        u /= np.linalg.norm(u)
        v = np.cross(n,u)
        return np.column_stack([((np.outer(u,u)-np.outer(v,v))/np.sqrt(2)).ravel(),
                                ((np.outer(u,v)+np.outer(v,u))/np.sqrt(2)).ravel()])

    def arc(n, r, pieces):
        angle = np.arccos(np.clip(n@r, -1, 1))
        vertex = frame(n)
        transported = vertex.copy()
        for j in range(1,pieces+1):
            t = j/pieces
            direction = (np.sin((1-t)*angle)*n+np.sin(t*angle)*r)/np.sin(angle)
            plane = frame(direction/np.linalg.norm(direction))
            transported = plane@(plane.T@transported)
        return frame(r).T@transported

    p = np.array([1.,1.,0.])
    k = axes[0]
    norm = lambda v: v/np.linalg.norm(v)
    loops = []
    for pieces in (8, 32, 128, 512):
        plus = arc(norm(p), norm(p+k), pieces)
        minus = arc(norm(p), norm(p-k), pieces)
        translated = (3*plus.T@plus-minus.T@minus)/2
        loops.append(np.linalg.eigvalsh(translated))
    assert np.max(abs(loops[-1]-1)) < .001 and np.max(abs(loops[-1]-1)) < .03*np.max(abs(loops[0]-1))
    # Isometries of three great-circle arcs around the positive octant.
    rotations = []
    for n, r in zip(axes, np.roll(axes,-1,axis=0)):
        u, _, vh = np.linalg.svd(arc(n,r,12))
        rotations.append(u@vh)
    np.testing.assert_allclose(rotations[2]@rotations[1]@rotations[0], -np.eye(2), atol=1e-13)
    a,b,c = rotations
    identity = np.eye(2)
    gram = np.block([[identity, a.T, c], [a, identity, b.T], [c.T,b,identity]])
    np.testing.assert_allclose(np.linalg.eigvalsh(gram), [-1,-1,2,2,2,2], atol=1e-13)
    print(f"Subdivided native-plane transport {loops[-1]}, three-arc Gram minimum {np.linalg.eigvalsh(gram)[0]:.3f}")

    def transported(n, r):
        left, _, right = np.linalg.svd(arc(n, r, 8))
        return left@right

    readings = []
    for s in (1, 2):
        first, last = axes[2], norm(np.array([2., 0., 1.]))
        paths = []
        for sign in (1, -1):
            middle = norm(np.array([1., sign*s, 1.]))
            paths.append(transported(middle,last)@transported(first,middle))
        reading = np.linalg.norm(paths[0]-paths[1], ord=2)/s
        denominator = (np.sqrt(5)+1)*np.sqrt(2+s*s)+np.sqrt(5)+3
        solid_angle = 2*np.arctan(2*s/denominator)
        np.testing.assert_allclose(reading, 2*np.sin(2*solid_angle)/s, atol=1e-13)
        readings.append(reading)
    assert abs(readings[0]-readings[1]) > .1
    print(f"Non-backtracking loops for the same normalized spatial shift {np.array(readings)}")


def continuum(bias, force):
    def equations(x, fields):
        phi, slope, lapse, flux = fields
        tidal = seed(x)*phi**(-12)+bias/2
        return np.array([slope, (bias*phi**5-seed(x)*phi**(-7))/8,
                         flux/phi**2, phi**6*(tidal*lapse-force(x))])

    x = np.linspace(0, 2*np.pi, 97)
    initial = np.array([np.ones_like(x), 0*x, force(x), 0*x])
    fit = solve_bvp(equations, lambda left, right: left-right, x, initial, tol=1e-9, max_nodes=6000)
    assert fit.success and fit.y[0].min() > .7
    return fit.sol


def pin_profile(x, intensity, bias):
    spacing = 2*np.pi/len(x)
    fit = root(lambda p: periodic_pin(p, spacing, intensity, bias)[1], np.ones(len(x)), tol=1e-11)
    assert fit.success and np.max(abs(fit.fun)) < 2e-10 and fit.x.min() > .7
    return fit.x


def compact_response():
    bias = .8
    step = 5e-5
    unit = lambda x: np.ones_like(x)
    uniform_reference = continuum(bias, unit)
    shaped_reference = continuum(bias, bias_wave)
    errors = []
    for size in (16, 32, 64, 128):
        x = 2*np.pi*np.arange(size)/size
        intensity = seed(x)
        center = pin_profile(x, intensity, bias)
        row = [np.max(abs(center-uniform_reference(x)[0]))]
        for force, reference in [(unit, uniform_reference), (bias_wave, shaped_reference)]:
            high = pin_profile(x, intensity, bias+step*force(x))
            low = pin_profile(x, intensity, bias-step*force(x))
            response = -8*(np.log(high)-np.log(low))/(2*step)
            row.append(np.max(abs(response-reference(x)[2])))
        # Variation of the volume Hamiltonian at fixed mean curvature.
        ds = np.sin(x)+np.cos(x)
        high = pin_profile(x, intensity+step*ds, bias)
        low = pin_profile(x, intensity-step*ds, bias)
        inferred = (4/3)*np.mean(high**6-low**6)/(2*step)
        expected = np.mean(uniform_reference(x)[2]*uniform_reference(x)[0]**(-6)*ds)
        row.append(abs(inferred-expected))
        errors.append(row)
    errors = np.array(errors)
    assert np.all(errors[-1] < .002) and np.all(errors[-1] < .27*errors[-3])
    print("Periodic pin errors, profile / uniform lapse / shaped lapse / volume derivative")
    print(np.array2string(errors, precision=6))
    print(f"Volume derivative (mean per reference volume) {inferred:.9f}, continuum {expected:.9f}")


if __name__ == "__main__":
    native_release()
    finite_vacuum()
    compact_response()
    homogeneous_histories()
    vacuum_fidelity()
    massive_scalar_clock()
    spatial_clock_phase()
    minkowski_bend()
    translating_lapse_loop()
    moving_tensor_plane()
