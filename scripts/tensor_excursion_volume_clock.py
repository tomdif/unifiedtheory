"""A volume readout and two independent local time displacements of the excursion vacuum."""

import numpy as np
from scipy.integrate import cumulative_trapezoid, solve_ivp
from scipy.linalg import expm, solve_banded
from scipy.optimize import brentq
from scipy.special import gammaln, i0e
from scipy.sparse.linalg import expm_multiply

from tensor_excursion_vacuum import polarized_band
from microscopic_spin_two_audit import exact_cell


def check_records():
    alpha, time, subdivisions = .8, .43, 4096
    for occupation in (.5, .3):
        angle = alpha*time/(occupation*np.sqrt(subdivisions))
        amplitude = 1-occupation + occupation*np.exp(1j*angle)
        bias = -2*subdivisions*np.log(abs(amplitude))
        reading = np.sqrt(subdivisions)*np.angle(amplitude)/alpha
        target = (1-occupation)/occupation*(alpha*time)**2
        assert abs(bias-target) < 8e-6 and abs(reading-time) < 2e-5
    # One site, zero shear momentum. An intra-stream triple makes the three
    # radial quadratures independent. Use the exact complex Gaussian radial law.
    bias, stiffness, port = .12, 1.1, 1.4
    root = brentq(lambda r: stiffness*r + 3*bias*r**5-port, .1, 2.)
    radius = np.linspace(.001, 2., 16001)
    errors = []
    for n in (60, 240, 960, 1920):
        nu = n/(3*alpha)
        log_weight = (np.log(radius*i0e(2*nu*port*radius))
                      - nu*(stiffness*radius**2-2*port*radius+bias*radius**6))
        prob = np.exp(log_weight-np.max(log_weight))
        volume = np.dot(prob, radius**6)/sum(prob)
        errors.append(abs(volume-root**6))
    assert errors[-1] < errors[0]/12 and errors[-1] < .004
    print(f"one-site clock volume {volume:.7f}, saddle {root**6:.7f}; "
          f"binary return checked at balanced and biased occupations")


def check_coincidence():
    # Recover the shear energy cost from the binomial histogram at finite,
    # nonzero momentum. Normalize to the central bin of the same register.
    alpha, n, volume, momentum = .8, 16, .75, .25
    for arity in (1, 2, 3):
        r = .5**arity
        errors = []
        for m in (64, 1024, 16384):
            slots = round(m*n*volume/alpha)
            center = round(slots*r)
            k = center+round(n*momentum*np.sqrt(m))
            log_ratio = (gammaln(center+1)+gammaln(slots-center+1)
                         -gammaln(k+1)-gammaln(slots-k+1)
                         +(k-center)*np.log(r/(1-r)))
            action = -alpha*log_ratio/n
            lam = alpha**2/(2*r*(1-r))
            target = lam*momentum**2/volume
            errors.append(abs(action-target))
        assert errors[-1] < errors[0]/8 and errors[-1] < .002
        print(f"{arity}-click shear records: binomial action {action:.7f}, "
              f"Gaussian limit {target:.7f}, shear speed squared {3*lam/(8*alpha**2):.7f}")


def derivative(values, h):
    padded = np.r_[0., values, 0.]
    return (padded[2:]-padded[:-2])/(2*h)


def canonical_bracket(readings, fields, h, clock_translation=None):
    jac = []
    step = 2e-5
    for i in range(len(fields)):
        partial = []
        for direction in step*np.eye(len(fields[i])):
            plus, minus = fields.copy(), fields.copy()
            plus[i], minus[i] = fields[i]+direction, fields[i]-direction
            partial.append((readings(*plus)-readings(*minus))/(2*step))
        jac.append(np.asarray(partial))
    if clock_translation is not None:
        jac.append(h*clock_translation.T)
    return sum((a[:, 0]@k[:, 1] - a[:, 1]@k[:, 0])/h
               for a, k in zip(jac[::2], jac[1::2]))


def test_clocks(n, neutral, bias_quartic, speed2=1.):
    alpha = .8
    lam = speed2*8*alpha**2/3
    h = 1/(n+1)
    x = np.arange(1, n+1)*h
    pulse = np.sin(np.pi*x)**2
    time = .45*pulse
    s, ps = .35*pulse, np.sin(2*np.pi*x)*pulse
    b, pb = .15*np.sin(2*np.pi*x)*pulse, .22*pulse
    taps = np.stack([12*np.exp(-((x-center)/.2)**2) for center in (.15, .52)])

    def bias(t):
        return (alpha*t)**2 + bias_quartic*t**4

    if neutral:
        # In flat reference rods J_z = -(2/3) p_b' + volume*T'.
        # Reflection about 1/2 lets p_b vanish at both ends.
        s, ps, b, pb = np.zeros((4, n))
        full_x = np.r_[0., x, 1.]
        time_prime = .45*np.pi*np.sin(2*np.pi*full_x)
        for _ in range(60):
            psi, _, _ = polarized_band(s, ps, lam, bias(time), b, pb)
            integrand = np.r_[1., psi**6, 1.]*time_prime
            updated = 1.5*cumulative_trapezoid(integrand, full_x, initial=0)[1:-1]
            if max(abs(updated-pb)) < 1e-13:
                pb = updated
                break
            pb = updated
        else:
            raise AssertionError("neutral initial data failed to converge")

    psi, linear, _ = polarized_band(s, ps, lam, bias(time), b, pb)
    lapse = solve_banded((1, 1), linear, (6*alpha*taps*psi**5).T).T/psi
    shift = np.exp(-2*b)*(lapse[0]*derivative(lapse[1], h)
                           -lapse[1]*derivative(lapse[0], h))/psi**4
    shape_density = ps*derivative(s, h) + pb*derivative(b, h) - 2*derivative(pb, h)/3
    clock_density = psi**6*derivative(time, h)
    susceptibility = 1 + 6*bias_quartic*time**2/alpha**2
    spatial_charge = h*shift @ (shape_density+clock_density)
    expected = h*shift @ (speed2*shape_density + susceptibility*clock_density)
    # Differentiate the two volume readings directly, keeping the descriptors
    # fixed. No lapse solver or discrete momentum expression enters this bracket.
    def constraint_readings(s, ps, b, pb, t):
        value, _, _ = polarized_band(s, ps, lam, bias(t), b, pb)
        return -h*(taps @ value**6)

    measured = canonical_bracket(constraint_readings, [s, ps, b, pb, time], h, taps)
    return measured, expected, spatial_charge


def check_brackets():
    for neutral, quartic, speed in ((False, .7, 1.), (True, 0., 1.),
                                   (True, .7, 1.), (True, 0., .75)):
        runs = [test_clocks(n, neutral, quartic, speed) for n in (23, 47, 95)]
        measured, expected, spatial = runs[-1]
        errors = [abs(m-e) for m, e, _ in runs]
        assert errors[-1] < errors[0]*.12 + 5e-7
        if neutral:
            assert abs(spatial) < .0025 and abs(spatial) < .1*abs(runs[0][2])+1e-7
            if quartic or speed != 1.:
                assert abs(measured) > .02
        print(f"neutral={neutral}, quartic={quartic:g}, shear speed squared={speed:g}: "
              f"clock bracket {measured:.7f}, predicted {expected:.7f}, "
              f"spatial charge {spatial:.7f}, error {errors[0]:.2g} -> {errors[-1]:.2g}")


def check_force_lapse():
    # The spring's signed extension is an actual local observable. Compare its
    # limiting energy with an analytic curvature calculation at a freely set
    # conformal volume, away from solutions of the scalar constraint.
    alpha = .8
    lam = 8*alpha**2/3
    errors = []
    for n in (47, 95, 191, 383):
        h = 1/(n+1)
        x = np.arange(1, n+1)*h
        k = 2*np.pi
        u = (1-np.cos(k*x))/2
        du, ddu = k*np.sin(k*x)/2, k**2*np.cos(k*x)/2
        s, b, phi = .26*u, -.15*u, 1+.12*u
        time, ps, pb = .4*u, .3*np.sin(k*x)*u, -.22*u
        bias = (alpha*time)**2
        lapse = u**2*(1+.2*np.sin(k*x))
        strength = 1/h**2
        residence, _, _ = polarized_band(s, ps, lam, bias, b, pb, strength, phi)
        observed = h/alpha*lapse @ (strength*phi*(residence-phi))
        db, ds, dphi = -.15*du, .26*du, .12*du
        ref_curvature = np.exp(-2*b)*(-.3*ddu-3.5*db**2-2*ds**2)
        laplace_phi = np.exp(-2*b)*(.12*ddu-2*db*dphi)
        physical_curvature = (ref_curvature*phi-8*laplace_phi)/phi**5
        density = (3*lam*(ps**2/8+pb**2/6)/phi**6-3*bias*phi**6
                   -phi**6*physical_curvature/8)/alpha
        target = h*lapse @ density
        errors.append(abs(observed-target))
    assert abs(target) > .4 and errors[-1] < errors[0]/50 and errors[-1] < .001
    print(f"prescribed local lapse on off-shell data: spring force {observed:.8f}, "
          f"curvature Hamiltonian {target:.8f}; errors {errors[0]:.2g} -> {errors[-1]:.2g}")


def check_force_bracket():
    errors = []
    alpha = .8
    for n in (23, 47, 95, 191):
        h = 1/(n+1)
        x = np.arange(1, n+1)*h
        u = np.sin(np.pi*x)**2
        v = np.sin(2*np.pi*x)*u
        s, ps, b, pb, t, volume = .3*u, .55*v, .1*v, -.27*u, .3*u, (1+.12*u)**6
        lapses = np.stack([u*(1+.4*np.cos(np.pi*x)), u*(.3+x*x)])
        strength = 1/h**2
        def spring(s, ps, b, pb, t, volume):
            target = volume**(1/6)
            r, _, _ = polarized_band(s, ps, 8*alpha**2/3, (alpha*t)**2, b, pb,
                                     strength, target)
            return h*strength/alpha*lapses @ (target*(r-target))
        measured = canonical_bracket(spring, [s, ps, b, pb, t, volume], h)
        shift = (np.exp(-2*b)/volume**(2/3)
                 *(lapses[0]*derivative(lapses[1], h)-lapses[1]*derivative(lapses[0], h)))
        charge = h*shift @ (ps*derivative(s, h) + pb*derivative(b, h)
                            - 2*derivative(pb, h)/3 + volume*derivative(t, h))
        errors.append(abs(measured-charge))
    assert abs(charge) > .005 and errors[-1] < .001 and errors[-1] < errors[0]/38
    print(f"two prescribed lapses, independently varied springs: bracket {measured:.8f}, "
          f"spatial momentum {charge:.8f}; errors {errors[0]:.2g} -> {errors[-1]:.2g}")


def check_kasner_trajectory():
    alpha = .8
    momenta = np.array([.17, -.21, .04])
    norm = np.linalg.norm(momenta)
    lam = 8*alpha**2/3
    initial = np.r_[0., 0., 0., np.sqrt(2/3)*norm, 1.]
    duration = .7
    slope = 2*np.sqrt(6)*alpha*norm
    target_volume = 1+slope*duration
    target_logs = (1/3+np.sqrt(2/3)*momenta/norm)*np.log(target_volume)
    errors = []
    for strength in (25., 100., 400., 1600.):
        def motion(_, state):
            time, volume = state[3:]
            phi = volume**(1/6)
            # Homogeneous torus after removal of the small uniform killing.
            shear = 3*lam*np.dot(momenta, momenta)/4
            trace = 3*(alpha*time)**2
            def residual(r):
                return strength*(r-phi)-shear/r**7+trace*r**5
            r = brentq(residual, phi/4, 4*phi, xtol=5e-15)
            linear = strength + 7*shear/r**8 + 5*trace*r**4
            # Differentiate the measured spring force, retaining its finite gain.
            factor = strength*phi/(alpha*linear)
            beta_rate = factor*(1.5*lam/r**7)*momenta
            volume_rate = factor*(6*alpha**2*time*r**5)
            time_rate = (strength/alpha*(r-phi+phi*(strength/linear-1))*phi/(6*volume))
            return np.r_[beta_rate, time_rate, volume_rate]
        sol = solve_ivp(motion, (0., duration), initial, rtol=2e-11, atol=2e-13)
        assert sol.success
        final = sol.y[:, -1]
        log_lengths = np.log(final[-1])/3 + final[:3]
        errors.append(max(abs(log_lengths-target_logs)))
    assert errors[-1] < errors[0]/45 and errors[-1] < .0003
    print(f"Kasner evolution from finite-gain force: proper log-length error "
          f"{errors[0]:.2g} -> {errors[-1]:.2g}, final volume {final[-1]:.7f} vs {target_volume:.7f}")


def check_plane_wave_rates():
    # Exact vacuum metric -dt^2+dz^2+cosh(k(t-z))^2 dx^2+cos(k(t-z))^2 dy^2.
    # A smooth cutoff embeds an interior portion in the Dirichlet slab.
    # Vary the Hamiltonian in all six canonical directions at an interior site.
    alpha, k = .8, 1.15
    rate_errors = []
    def fields(x, t):
        u = k*(t-x)
        a, d = np.cosh(u), np.cos(u)
        A, D = k*np.tanh(u), -k*np.tan(u)
        v = a*d
        return np.array([.5*np.log(a/d), v*(A-D)/(4*alpha), -np.log(v)/3,
                         -v*(A+D)/(8*alpha), (A+D)/(6*alpha), v])
    for n in (47, 95, 191, 383):
        h = 1/(n+1)
        x = h*np.arange(1, n+1)
        i = (n-1)//2
        time = .21
        local = fields(x, time)
        edge = np.clip((np.minimum(x,1-x)-.04)/.17, 0, 1)
        taper = edge**3*(10-15*edge+6*edge**2)
        local[:-1] *= taper
        local[-1] = 1 + taper*(local[-1]-1)
        strength = 1/h**2
        def force(args):
            s, ps, b, pb, t, v = args
            phi = v**(1/6)
            r, _, _ = polarized_band(s, ps, 8*alpha**2/3, (alpha*t)**2, b, pb, strength, phi)
            return h*strength/alpha*taper @ (phi*(r-phi))
        grad = []
        for j in range(6):
            perturbed = local.astype(complex)
            perturbed[j, i] += 1e-22j
            grad.append(np.imag(force(perturbed))/(1e-22*h))
        rates = np.array([grad[1], -grad[0], grad[3], -grad[2], grad[5], -grad[4]])
        expected = np.imag(fields(x[i], time+1e-22j))/1e-22
        rate_errors.append(max(abs(rates-expected)))
    assert rate_errors[-1] < .004 and rate_errors[-1] < rate_errors[0]/40
    print(f"propagating Rosen wave: maximum error among six Hamiltonian rates "
          f"{rate_errors[0]:.2g} -> {rate_errors[-1]:.2g}; largest exact rate {max(abs(expected)):.4f}")


def check_native_detector():
    cell, _ = exact_cell()
    omega = cell["omega"]
    eye = np.eye(16)
    # Triplet projector on crossed physical spins 1 and 3.
    swap = eye.reshape((2,)*8).swapaxes(0, 2).reshape((16,16))
    cross = (eye+swap)/2
    eta = (cross@omega-.25*omega)*4/np.sqrt(3)
    u = np.sqrt(2)*omega.reshape(8,2)
    v = np.sqrt(2)*eta.reshape(8,2)
    clock_columns = (u+v)/np.sqrt(2)
    clock = np.kron(clock_columns@clock_columns.conj().T, np.eye(2))
    assert np.linalg.norm((clock-.5*eye)@omega-eta/2) < 2e-14
    mu, upper, removed = .21, 1.3, 2.1
    _, quintet, spin_one, bad = cell["projectors"]
    onsite = mu*quintet + upper*spin_one + removed*bad
    probes = []
    for chi in cell["states"].T:
        w = np.sqrt(2)*chi.reshape(8,2)
        basis = np.column_stack((u, v, w))
        assert np.linalg.norm(basis.conj().T@basis-np.eye(6)) < 3e-14
        switch = np.eye(8)-(v-w)@(v-w).conj().T
        rotation = np.kron(switch, np.eye(2))
        port = rotation@cross@rotation.conj().T
        assert np.linalg.norm(port@port-port) < 3e-14
        driven = (port-.25*eye)@omega
        assert np.linalg.norm(driven-np.sqrt(3)/4*chi) < 3e-14
        assert np.linalg.norm(onsite@driven-mu*driven) < 2e-14
        probes.append(port)
    # Full two-cell microscopic Hamiltonian, including the inactive states.
    hopping = .15
    bond = np.kron(quintet,eye)+np.kron(eye,quintet)
    for a in cell["annih"]:
        bond -= np.kron(a.conj().T,a)+np.kron(a,a.conj().T)
    hamiltonian = np.kron(onsite,eye)+np.kron(eye,onsite)+hopping*bond
    drive = (probes[2]-.25*eye)@omega
    left, right = np.kron(drive,omega), np.kron(omega,drive)
    t = 1.7
    measured = left.conj()@expm_multiply(-1j*t*hamiltonian, right)
    propagation = expm(-1j*t*np.array([[mu+hopping,-hopping],[-hopping,mu+hopping]]))
    assert abs(measured-(3/16)*propagation[0,1]) < 2e-13
    print(f"native three-spin probes: five pure quintet impulses, variance 3/16; "
          f"two-cell real-time correlation error {abs(measured-(3/16)*propagation[0,1]):.2g}")


def check_native_time_integral():
    # A normalized periodic line readout selects longitudinal momentum zero.
    # Average the exact two-dimensional lattice spectral sum in small batches.
    n, hopping, duration = 2048, .7, 400.
    spectrum = 4*hopping*np.sin(np.pi*np.arange(n)/n)**2
    second, adjacent = 0., 0j
    for rows in np.array_split(spectrum, 64):
        phase = duration*(rows[:, None]+spectrum)
        weight = np.sinc(phase/(2*np.pi))**2
        second += weight.sum()
        adjacent += (weight*np.exp(1j*phase)).sum()
    density = (3/16)/(4*np.pi*hopping)
    norm = (3/16)*duration/n**2
    var_rate, comm_rate = norm*second, 2*norm*adjacent.imag
    assert abs(var_rate/np.pi/density-1) < .005
    assert abs(comm_rate/(4*np.log(2)*density)-1) < .005
    assert abs(norm*adjacent.real) < .005*var_rate
    print(f"gapless native line: integrated variance/time {var_rate:.7f} "
          f"(limit {np.pi*density:.7f}), adjacent commutator/i/time {comm_rate:.7f} "
          f"(limit {4*np.log(2)*density:.7f})")


if __name__ == "__main__":
    check_records()
    check_coincidence()
    check_brackets()
    check_force_lapse()
    check_force_bracket()
    check_kasner_trajectory()
    check_plane_wave_rates()
    check_native_detector()
    check_native_time_integral()
