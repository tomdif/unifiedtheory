"""Boundary-return energy, shared momentum, and vacuum shear on a grounded slab."""

import numpy as np
from scipy.linalg import eigh, solve_banded
from scipy.optimize import brentq
from scipy.special import ive, logsumexp


def check_completed_walks():
    # One boundary port can start a walk and absorb it again. Every completed
    # walk carries two half-clock endpoints, independent of its duration.
    step = np.array([[.13, .35], [.35, .08]])
    ports = np.array([.9, .53])
    states = [("empty", ())]
    weights = [1.]
    moves = []
    tip_weight, dt, slots = .001, .31, 200
    def add(old, state, ratio):
        index = len(states)
        states.append(state)
        weights.append(weights[old]*ratio)
        moves.append((old, index, ratio))
        return index
    def grow(index, path):
        end = path[-1]
        add(index, ("complete", path), ports[end]*dt/tip_weight)
        if len(path) < 5:
            for dest, continuation in enumerate(step[end]):
                next_path = path+(dest,)
                next_index = add(index, ("open", next_path), continuation)
                grow(next_index, next_path)
    for site, launch in enumerate(ports):
        grow(add(0, ("open", (site,)), tip_weight*launch/slots), (site,))
    incidence = np.zeros((len(moves), len(states)))
    for i, (a, b, weight) in enumerate(moves):
        incidence[i, a], incidence[i, b] = -np.sqrt(weight), 1.
    complete = np.array([state == "complete" for state, _ in states])
    weights = np.array(weights)
    ground = np.sqrt(weights/sum(weights))
    assert np.linalg.norm(incidence @ ground) < 2e-14
    green = dt*sum(np.linalg.matrix_power(step, j) for j in range(5))
    predicted = ports @ green @ ports
    assert abs(slots*weights[complete].sum()-predicted) < 1e-13
    expected = slots*sum(weights[complete])/sum(weights)
    fast = incidence.T @ incidence
    levels = eigh(1e7*fast+np.diag(complete.astype(float)), eigvals_only=True,
                  subset_by_index=[0, 0])
    # Avoid subtracting the large eigenvalues when measuring the count.
    assert abs(slots*levels[0]-expected) < 3e-4
    print(f"finite path register: {len(states)} states, return intensity {predicted:.7f}")


def check_loop_transform():
    conductance = np.array([[0., .48, 0.], [.48, 0., .36], [0., .36, 0.]])
    diagonal = np.array([.94, 1.33, .82])
    potential = np.array([.17, -.09, .21])
    ports = np.array([.62, 0., .39])
    rate = 1.7
    def contributions(diag):
        step = conductance/diag[:, None]
        power = np.eye(3)
        loops = 0.
        returns = 0.
        for j in range(1, 120):
            returns += (ports @ power) @ (ports/diag)
            power = power @ step
            loops += np.trace(power)/j
        return loops+rate*returns
    counted = (sum(np.log(diagonal/(diagonal+potential)))
               +contributions(diagonal+potential)-contributions(diagonal))
    k = np.diag(diagonal)-conductance
    gv = np.linalg.inv(k+np.diag(potential))
    g = np.linalg.inv(k)
    gaussian = (np.linalg.slogdet(k)[1]-np.linalg.slogdet(k+np.diag(potential))[1]
                +rate*ports @ (gv-g) @ ports)
    assert abs(gaussian-counted) < 2e-14
    # One compulsory marker of each kind: its partner is a boundary or the
    # opposite marker. The covariance is the directed internal pairing weight.
    x, y = 0, 2
    mean = gv @ ports
    odds = (mean[x]*mean[y], gv[x, y]/rate)
    step = 1e-5
    def insertion(b):
        return np.log(b*b*mean[x]*mean[y]+gv[x, y]/rate)
    measured_ends = (insertion(1+step)-insertion(1-step))/(2*step)
    assert abs(measured_ends-2*odds[0]/sum(odds)) < 2e-10
    print(f"mixed-sign local residence potential: closed and returning walk "
          f"transform error {abs(gaussian-counted):.2g}")


def one_site_moments(n, k, z, alpha, lam, p, order=48):
    # A compound Poisson sum of exponential holding times plus the no-jump
    # loop residence (one exponential per stream). This evaluates the
    # finite-color integral directly without solving a nonlinear field equation
    # inside the integrand. The stationary point only centres the quadrature.
    s0 = brentq(lambda s: k*s-z-3*lam*p*p/s**7, z/k, z/k+3)
    rate = n/(3*alpha)
    width = 8/np.sqrt(rate*k)
    low, high = max(0., s0-width), s0+width
    nodes, weights = np.polynomial.legendre.leggauss(order)
    s = low+(nodes+1)*(high-low)/2
    arg = 2*rate*z*s
    log_weights = (np.log(weights*(high-low)/2*2*rate*k*s*ive(0, arg))
                   -rate*(z/np.sqrt(k)-np.sqrt(k)*s)**2)
    log_joint = log_weights[:, None, None]+log_weights[None, :, None]+log_weights[None, None, :]
    residence = s*s+1/n
    product = residence[:, None, None]*residence[None, :, None]*residence[None, None, :]
    log_joint -= n*lam/alpha*p*p/product+.5*np.log(product)
    marginal = np.exp(logsumexp(log_joint, axis=(1, 2))-logsumexp(log_joint))
    conditional_count = rate*z*s*ive(1, arg)/ive(0, arg)
    return 3*(marginal @ conditional_count)/n, marginal @ s**2, s0


def check_residence():
    k, z, alpha, lam, p = 1.36, .98, .87, .34, .58
    errors = []
    for n in (120, 480, 1920):
        count, length, s = one_site_moments(n, k, z, alpha, lam, p)
        errors.append(abs(count-z*s/alpha)+abs(length-s*s))
    fine = one_site_moments(1920, k, z, alpha, lam, p, order=76)
    assert max(abs(fine[0]-count), abs(fine[1]-length)) < 8e-9
    assert errors[-1] < errors[0]/14 and errors[-1] < .003
    print(f"three residence records: boundary energy {count:.7f} vs {z*s/alpha:.7f}; "
          f"length {length:.7f} vs {s*s:.7f} at 1920 colors")


def two_shapes(x, eps):
    # Rotating eigenvectors give a genuinely noncommuting shape profile.
    u = eps*np.sin(np.pi*x)**2
    theta = .53*np.sin(2*np.pi*x)
    rot = np.array([[np.cos(theta), -np.sin(theta)], [np.sin(theta), np.cos(theta)]])
    return rot @ np.diag([np.exp(2*u), np.exp(-2*u)]) @ rot.T


def slab_operators(nodes, strength):
    grid = np.linspace(0., 1., nodes+2)
    h = grid[1]
    matrices = [two_shapes(x, strength) for x in grid]
    gains = []
    for left, right in zip(matrices, matrices[1:]):
        ratios = eigh(right, left, eigvals_only=True)
        gains.append(np.mean(ratios**.25))
    gains = np.array(gains)
    bands = np.zeros((3, nodes))
    bands[1] = 2/h**2
    bands[0, 1:] = bands[2, :-1] = -gains[1:-1]/h**2
    boundary = np.zeros(nodes)
    boundary[0], boundary[-1] = gains[0]/h**2, gains[-1]/h**2
    return grid[1:-1], h, bands, boundary


def tri_apply(bands, vector):
    result = bands[1]*vector
    result[:-1] += bands[0, 1:]*vector[1:]
    result[1:] += bands[2, :-1]*vector[:-1]
    return result


def solve_packet(nodes, amplitude, moment, lam, alpha, b=1., matter=None):
    x, h, bands, boundary = slab_operators(nodes, amplitude)
    p = moment*np.sin(2*np.pi*x)**2
    profile = np.sin(np.pi*x)**2
    psi = solve_banded((1, 1), bands, b*boundary)
    for _ in range(10):
        linearized = bands.copy()
        linearized[1] += 21*lam*p**2/psi**8
        residual = tri_apply(bands, psi)-b*boundary-3*lam*p**2/psi**7
        if matter is not None:
            mass, momentum = matter
            energy = profile*np.sqrt(mass**2+momentum**2/psi**4)
            stress = (profile*momentum)**2/(psi**4*energy)
            linearized[1] += alpha*(energy+2*stress)/psi**2
            residual -= alpha*energy/psi
        correction = solve_banded((1, 1), linearized, residual)
        psi -= correction
        if max(abs(correction)) < 8e-13:
            break
    else:
        raise AssertionError("packet Newton iteration failed")
    w = solve_banded((1, 1), linearized, boundary)
    energy = (b*np.dot(boundary, psi)*h-2*b*b/h)/alpha
    return x, psi, w/psi, energy


def check_slab():
    alpha, lam = .81, .38
    result = []
    for n in (47, 95, 191, 383):
        x, psi, lapse, energy = solve_packet(n, .29, .47, lam, alpha)
        # Independent continuum curvature for dz^2+S_ab(z) dx^a dx^b.
        u = .29*np.sin(np.pi*x)**2
        up = .29*np.pi*np.sin(2*np.pi*x)
        theta_prime = 1.06*np.pi*np.cos(2*np.pi*x)
        curvature = -2*(up**2+np.sinh(2*u)**2*theta_prime**2)
        p = .47*np.sin(2*np.pi*x)**2
        h = 1/(n+1)
        psi2 = np.diff(np.r_[1., psi, 1.], 2)/h**2
        residual = -psi2+curvature*psi/8-3*lam*p**2/psi**7
        result.append(np.max(abs(residual)))
    assert all(b < .26*a for a, b in zip(result, result[1:])) and result[-1] < .00023
    delta = 2e-5
    plus = solve_packet(n, .29, .47, lam, alpha, 1+delta)[1]
    minus = solve_packet(n, .29, .47, lam, alpha, 1-delta)[1]
    assert np.max(abs((plus-minus)/(2*delta)/psi-lapse)) < 3e-8
    print(f"two-polarization slab: ground energy/area {energy:.7f}, lapse min {min(lapse):.6f}, "
          f"constraint residual {result[-1]:.2g} on {n} sites")


def check_empty_wave():
    alpha = .8
    # Diagonal shear s gives two tensor components of size 2s at the origin.
    # Use one mixed-polarization shape coordinate exactly as in slab_operators.
    nodes = 191
    d = .001
    e0 = solve_packet(nodes, 0., 0., .4, alpha)[3]
    eig = lambda x: np.sin(np.pi*x)**2
    grid = np.linspace(0., 1., nodes+2)
    t = .53*np.sin(2*np.pi*grid)
    sx, sy = eig(grid)*np.cos(2*t), eig(grid)*np.sin(2*t)
    shear_gradient = (np.sum(np.diff(sx)**2)+np.sum(np.diff(sy)**2))*(nodes+1)
    stiffness = (solve_packet(nodes, d, 0., .4, alpha)[3]-e0)/d**2/shear_gradient
    assert abs(stiffness-1/(4*alpha)) < 2e-5
    for lam in (.4, 1.1):
        kinetic = (solve_packet(nodes, 0., d, lam, alpha)[3]-e0)/d**2
        assert abs(kinetic-3*lam/alpha*(3/8)) < 2e-5
    print(f"empty-wave stiffness {stiffness:.7f} vs {1/(4*alpha):.7f}; "
          "momentum width changes inertia at fixed stiffness")


def check_quantum_release():
    # A completed return crosses a sheared link twice. Giving it an additional
    # momentum-sharing channel increases its odds at nonzero total momentum.
    # D=(-T,I) has an exact graph kernel also for noncommuting s and p.
    size = 320
    coord = 2*np.pi*np.arange(size)/size-np.pi
    k = np.fft.fftfreq(size, 1/size)
    base = .73
    # Smooth periodic patch with one minimum and local gain cosh(s/2)^2.
    shape = np.sqrt(base)*np.cosh(np.sin(coord/2))
    theta = .65
    exact_frequency = base*np.sqrt(theta)/(1+base)**2
    errors = []
    for hbar in (.08, .04, .02, .01):
        momentum2 = (hbar*k)**2
        # Squared transfer, whose eigenvalues give the exact projected count.
        sym = np.exp(theta*momentum2/(1+momentum2))
        multiplier = np.fft.ifft(sym).real
        indices = np.arange(size)
        gram = shape[:, None]*multiplier[(indices[:, None]-indices)%size]*shape[None, :]
        values = eigh(gram, subset_by_index=[0, 1], eigvals_only=True)
        band = values/(1+values)
        observed = (band[1]-band[0])/hbar
        errors.append(abs(observed-exact_frequency))
    assert errors[-1] < .15*errors[0] and errors[-1] < .003
    print(f"quantized return-register frequency {observed:.7f}, "
          f"small-action limit {exact_frequency:.7f}")


def check_moving_marks():
    mass, momentum, ell = .64, .82, 1.13
    expected = np.sqrt(mass**2+(momentum/ell)**2)
    nodes, weights = np.polynomial.legendre.leggauss(90)
    errors = []
    for n in (40, 160, 640):
        center = np.log(ell*(mass+expected))
        half = 11/np.sqrt(n*expected)
        y = center+half*nodes
        t = np.exp(y)
        expense = (t+momentum**2/t)/(2*ell)
        log_density = np.log(weights)+n*(mass*y-expense)-.5*(y+np.log(ell))
        probability = np.exp(log_density-logsumexp(log_density))
        measured = probability @ expense-1/(2*n)
        errors.append(abs(measured-expected))
    assert errors[-1] < .067*errors[0] and errors[-1] < .001
    alpha, lam = .81, .38
    def state(p, j, b=1.):
        return solve_packet(127, .19, p, lam, alpha, b, matter=(mass, j))
    p0 = .29
    x, psi, lapse, _ = state(p0, momentum)
    marker = np.sin(np.pi*x)**2
    shear = np.sin(2*np.pi*x)**2
    velocity = np.mean(lapse*marker*momentum/(psi**4*np.sqrt(mass**2+momentum**2/psi**4)))*127/128
    shape_rate = np.sum(lapse*6*lam/alpha*p0*shear**2/psi**6)/128
    delta = 2e-4
    velocity_direct = (state(p0, momentum+delta)[3]-state(p0, momentum-delta)[3])/(2*delta)
    shape_direct = (state(p0+delta, momentum)[3]-state(p0-delta, momentum)[3])/(2*delta)
    assert max(abs(velocity-velocity_direct), abs(shape_rate-shape_direct)) < 3e-7
    print(f"moving marks: finite-count local energy {measured:.6f} vs {expected:.6f}; "
          f"boundary velocity error {abs(velocity-velocity_direct):.2g}, shear-rate error {abs(shape_rate-shape_direct):.2g}")


def polarized_band(s, p, lam, clock_bias=0., stretch=None, stretch_momentum=0.,
                   pin_strength=0., pin_target=1.):
    n = len(s)
    h = 1/(n+1)
    gains = np.cosh(np.diff(np.r_[0., s, 0.])/2)
    # In the conformal representative with unit transverse area the longitudinal
    # proper interval is exp(3b/2) dz. Pull its stiffness back to det(qbar)=1.
    b = np.zeros(n+2) if stretch is None else np.r_[0., stretch, 0.]
    dtype = np.result_type(gains, p, b, clock_bias, stretch_momentum, pin_target, float)
    bands = np.zeros((3, n), dtype=dtype)
    factor = np.exp(-b/4)
    conductance = np.exp(-.75*(b[1:]+b[:-1]))/h**2
    links = gains*conductance*factor[1:]*factor[:-1]
    bands[1] = factor[1:-1]**2*(conductance[1:]+conductance[:-1])
    bands[0, 1:] = bands[2, :-1] = -links[1:-1]
    z = np.zeros(n, dtype=dtype)
    z[0], z[-1] = links[0], links[-1]
    bands[1] += pin_strength
    z += pin_strength*pin_target
    source = 3*lam*(p**2/8 + stretch_momentum**2/6)
    psi = np.ones(n, dtype=dtype)
    for _ in range(12):
        linear = bands.copy()
        linear[1] += 7*source/psi**8 + 15*clock_bias*psi**4
        residual = z + source/psi**7 - 3*clock_bias*psi**5 - tri_apply(bands, psi)
        correction = solve_banded((1, 1), linear, residual)
        psi += correction
        if max(abs(correction)) < 5e-13:
            return psi, linear, gains
    raise AssertionError("clock background failed to converge")


def check_boundary_advances():
    n, alpha = 18, .8
    h = 1/(n+1)
    x = h*np.arange(1, n+1)
    unit_shape = np.sin(np.pi*x)**2
    unit_momentum = np.sin(2*np.pi*x)*np.sin(np.pi*x)**2
    padded = np.r_[0., unit_shape, 0.]
    translation = np.dot(unit_momentum, padded[2:]-padded[:-2])/2
    assert translation > .1
    def clock_energies(s, p, lam):
        psi, _, gains = polarized_band(s, p, lam)
        ends = (gains[[0, -1]]*psi[[0, -1]]-1)/(alpha*h)
        return np.array([sum(ends), ends[1]])
    for lam in (.7, 8*alpha**2/3):
        speeds = []
        for amplitude in (.025, .0125):
            s, p = amplitude*unit_shape, amplitude*unit_momentum
            ds, dp = [], []
            for direction in np.eye(n)*2e-5:
                ds.append((clock_energies(s+direction, p, lam)-clock_energies(s-direction, p, lam))/4e-5)
                dp.append((clock_energies(s, p+direction, lam)-clock_energies(s, p-direction, lam))/4e-5)
            ds, dp = np.array(ds), np.array(dp)
            bracket = (ds[:, 0]@dp[:, 1]-ds[:, 1]@dp[:, 0])/h
            speeds.append(bracket/(amplitude**2*translation))
        target = 3*lam/(8*alpha**2)
        assert abs(speeds[-1]-target) < .00035
        print(f"boundary count bracket: translation coefficient {speeds[-1]:.6f} vs {target:.6f}")


def check_reference_units():
    k = np.array([[2.4, -.71, -.38], [-.71, 1.62, -.44], [-.38, -.44, 1.57]])
    ports = np.array([.7, 0., .91])
    scale = np.array([1.23, .81, 1.13])
    volumes = np.array([1.1, .86, .91])
    squared_momentum = np.array([.36, .42, .15])
    def nonlinear(k, z, v, p2):
        source = .24*v*p2
        s = np.linalg.solve(k, z)
        for _ in range(40):
            ds = np.linalg.solve(k+np.diag(7*source/s**8), z+source/s**7-k@s)
            s += ds
            if max(abs(ds)) < 1e-14:
                return s
        raise AssertionError("finite reference-unit solve failed")
    original = nonlinear(k, ports, volumes, squared_momentum)
    transformed = nonlinear(scale[:, None]*k*scale[None, :], ports*scale,
                            volumes*scale**6, squared_momentum/scale**12)
    assert max(abs(original/scale-transformed)) < 1e-13
    assert abs(ports@original-(ports*scale)@transformed) < 1e-13
    print("changed local units preserve the nonlinear count and measured physical rods")


def check_origin_shifts():
    errors, neutral_cost, other_cost = [], [], []
    for size in (40, 80, 160):
        h = 2*np.pi/size
        z = h*np.arange(size)
        s = .32*np.sin(z)+.11*np.sin(2*z)
        qxx, qyy = np.exp(2*s), np.exp(-2*s)
        def derivative(v):
            return (np.roll(v, -1)-np.roll(v, 1))/(2*h)
        def momentum_density(c):
            a, b = (1-c)/2, (-1-c)/2
            return a*derivative(qxx)/qxx+b*derivative(qyy)/qyy-2*derivative(c)
        neutral = momentum_density(s)
        other = momentum_density(np.zeros(size))
        errors.append(max(abs(neutral)))
        neutral_cost.append(-np.mean(np.expm1(-neutral**2/2))/h**2)
        other_cost.append(-np.mean(np.expm1(-other**2/2))/h**2)
    assert errors[-1] < errors[0]*.065
    assert neutral_cost[-1] < neutral_cost[0]*.065 and other_cost[-1] > 15*other_cost[0]
    print(f"unrecorded origin displacement: selected state's cost {neutral_cost[-1]:.3g}, "
          f"unbalanced state's cost {other_cost[-1]:.3g} on 160 sites")


def check_nonlinear_clock_bracket():
    alpha = .8
    lam = 8*alpha**2/3
    speed2 = 3*lam/(8*alpha**2)
    errors = []
    for n in (23, 47, 95):
        h = 1/(n+1)
        x = np.arange(1, n+1)*h
        s = .46*np.sin(np.pi*x)**2
        p = 1.4*np.sin(2*np.pi*x)*np.sin(np.pi*x)**2
        taps = np.stack([15*np.exp(-((x-center)/.19)**2) for center in (.23, .69)])
        def sample(s, p):
            psi, _, _ = polarized_band(s, p, lam)
            return h/alpha*(taps @ psi)
        psi, linear, _ = polarized_band(s, p, lam)
        lapse = solve_banded((1, 1), linear, taps.T).T/psi
        def derivative(values):
            padded = np.r_[0., values, 0.]
            return (padded[2:]-padded[:-2])/(2*h)
        shift = (lapse[0]*derivative(lapse[1])-lapse[1]*derivative(lapse[0]))/psi**4
        predicted = speed2*h*np.dot(shift, p*derivative(s))
        step = .0001
        ds, dp = [], []
        for direction in step*np.eye(n):
            ds.append((sample(s+direction, p)-sample(s-direction, p))/(2*step))
            dp.append((sample(s, p+direction)-sample(s, p-direction))/(2*step))
        ds, dp = np.array(ds), np.array(dp)
        observed = (ds[:, 0]@dp[:, 1]-ds[:, 1]@dp[:, 0])/h
        errors.append(abs(observed-predicted)/abs(predicted))
    assert abs(predicted) > .1 and max(psi) > 1.04
    assert errors[-1] < .1*errors[0] and errors[-1] < .002
    print(f"nonlinear interior clocks: bracket {observed:.7f}, curved shift {predicted:.7f}, "
          f"relative error {errors[-1]:.2g}; peak conformal factor {max(psi):.4f}")


if __name__ == "__main__":
    check_completed_walks()
    check_loop_transform()
    check_residence()
    check_slab()
    check_empty_wave()
    check_quantum_release()
    check_moving_marks()
    check_boundary_advances()
    check_reference_units()
    check_origin_shifts()
    check_nonlinear_clock_bracket()
