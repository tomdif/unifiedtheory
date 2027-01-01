"""Select clock susceptibilities in a pinned flat vacuum by positive records."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh, expm
from scipy.optimize import least_squares
from scipy.spatial.transform import Rotation


def rotation_readings(generator, angle):
    # Every orientation label has exactly metric I. Only the frames differ.
    grid = generator.shape[:-1]
    e = Rotation.from_rotvec((angle*generator).reshape(-1, 3)).as_matrix().reshape(*grid, 3, 3)
    inv = e.swapaxes(-2, -1)
    signals = []
    for sign in (-1, 1):
        de = np.stack([sign*(np.roll(e, -sign, axis=i+1)-e) for i in range(3)], axis=-3)
        t = np.einsum("...ib,...jc,...iaj->...abc", inv, inv, de-de.swapaxes(-3, -1))
        axial = (t+np.moveaxis(t, -3, -1)+np.moveaxis(t, -1, -3))/3
        a = (axial**2).sum(axis=(-1, -2, -3))/2
        v = (np.einsum("...aac->...c", t)**2).sum(axis=-1)/3
        u = (t**2).sum(axis=(-1, -2, -3))/2-a-v
        signals.append([u, a, v])
    return np.array(signals)


def gains_from_frame_vacuum():
    rng = np.random.default_rng(2709)
    # Finite alphabet with a blank and the six signed elementary rotations.
    alphabet = np.vstack([np.zeros(3), np.eye(3), -np.eye(3)])
    draws = alphabet[rng.integers(0, 7, size=(48, 3, 3, 3))]
    errors = []
    for angle in (.12, .06, .03):
        signals = rotation_readings(draws, angle)
        negative = rotation_readings(draws, -angle)
        all_signs = np.concatenate([signals, negative], axis=0)
        def record(gains):
            u, a, v = np.moveaxis(all_signs, 1, 0)
            plus = u/(np.sqrt(1+u)*(1+np.sqrt(1+u)))
            axial = -2*gains[0]*a/(1+np.sqrt(1+4*gains[0]*a))
            vector = -2*gains[1]*v/(1+np.sqrt(1+4*gains[1]*v))
            # Average opposite stencil orientations before squaring. Each
            # A and -A preparation has its own record in the vacuum cost.
            energy = (plus+axial+vector).mean(axis=(-1, -2, -3))
            return energy.reshape(2, 2, -1).mean(axis=1).ravel()/angle**2
        fitted = least_squares(record, [.6, .6], bounds=(0., 2.), gtol=1e-13, ftol=1e-14)
        assert fitted.success
        errors.append(np.linalg.norm(fitted.x-[.25, 1.]))
        print(f"Frame amplitude {angle}: fitted axial/vector gains {fitted.x}, rms work {np.mean(record(fitted.x)**2)**.5:.5g}")
    assert errors[-1] < .006 and errors[-1] < .31*errors[1] < .31**2*errors[0]


def clamped_spatial(a, b, center, neighbor, h):
    # Sum the two active edges of the reflected detector at the mobile (a,b,b) cell.
    def edge(longitudinal, transverse, right_transverse, first, second):
        v = longitudinal*transverse**2
        y = (right_transverse/transverse-1)/longitudinal
        u, w = 2*v*y**2/3, 4*v*y**2/3
        mixed = -4*v*y*(second-first)/(3*longitudinal)
        return (first*u+mixed)/(2*(1+u)**1.5)-(first*w-mixed)/np.sqrt(1+4*w)
    long, transverse = np.exp(a/2), np.exp(b/2)
    return (2/h)*(edge(long, transverse, 1., center, neighbor)+edge(1., 1., transverse, neighbor, center))


def gain_from_clock_record():
    h = 2*np.pi/14
    tau = .35
    fitted = []
    for quantum in (.0032, .0008, .0002):
        n = int(np.ceil(5/np.sqrt(quantum)/2))*2
        spacing = 20*np.sqrt(quantum)/n
        axis = (np.arange(n)-n/2)*spacing
        a, b = np.meshgrid(axis, axis, indexing="ij")
        volume = h*np.exp(a/2+b)
        constant = clamped_spatial(a, b, 1., 1., h)
        pulse = clamped_spatial(a, b, 0., np.cos(h)-1, h)
        psi = np.exp(-(a**2+b**2)/(2*quantum)-1j*tau*pulse/quantum)
        psi /= np.linalg.norm(psi)
        grid_p = 2*np.pi*quantum*np.fft.fftfreq(n, spacing)
        def p_apply(state, dim):
            frequency = grid_p[:, None] if dim == 0 else grid_p[None, :]
            return np.fft.ifft(frequency*np.fft.fft(state, axis=dim), axis=dim)
        def kinetic(state):
            return p_apply(p_apply(state, 0)/volume, 0)+p_apply(p_apply(state, 1)/volume, 1)/2
        def current(state):
            return 1j*(kinetic(volume*state)-volume*kinetic(state))/quantum
        bare = kinetic(psi)+constant*psi
        correction = current(current(psi)/volume)
        coefficient = np.vdot(correction, correction).real
        gain_squared = np.vdot(correction, bare).real/coefficient
        fitted.append(gain_squared)
        residual = np.linalg.norm(bare-gain_squared*correction)**2
        print(f"Clock-record optimum at quantum {quantum}: gain squared {gain_squared:.8f}, minimum cost {residual:.3g}")
    assert abs(fitted[-1]-.5) < .006 and abs(fitted[-1]-.5) < abs(fitted[0]-.5)/8

    # Make the gain a mobile quantum register. Its local cost came from the two prior pulses.
    gain_axis = (np.arange(121)+.37)/121
    difference = np.diff(np.eye(len(gain_axis)), axis=0)/(gain_axis[1]-gain_axis[0])
    penalty = np.diag(coefficient*(gain_axis-fitted[-1])**2)
    spreads = []
    for inertia_inverse in (2e-6, 2e-8, 2e-10):
        _, ground = eigh(penalty+inertia_inverse*difference.T @ difference, subset_by_index=(0, 0))
        prob = ground[:, 0]**2
        spreads.append(np.sqrt(prob @ (gain_axis-fitted[-1])**2))
    assert spreads[-1] < .014 and spreads[-1] < .18*spreads[0]
    print(f"Ground-state gain widths about measured optimum {np.array(spreads)}")


def scalar_vacuum_clock():
    # One transverse Fourier mode of a scalar in three dimensions. Its
    # nonzero transverse momentum keeps the flat Gaussian nonsingular.
    target = 3/(2*np.sqrt(10))-1/(2*np.sqrt(2))
    gains = []
    for n in (24, 48, 96, 192):
        h = 2*np.pi/n
        x = h*np.arange(n)
        d = (np.roll(np.eye(n), -1, axis=0)-np.eye(n))/h
        first, second = np.ones(n), 2+np.cos(2*x)
        def matrices(lapse, volume):
            density = lapse/volume
            edge = (density+np.roll(density, -1))/2
            return np.diag(density), d.T @ (edge[:, None]*d)+np.diag(lapse*volume)
        def covariance(volume):
            a, b = matrices(first, volume)
            root = np.sqrt(np.diag(a))
            freq, basis = eigh(root[:, None]*b*root[None, :])
            return (root[:, None]*basis/freq**.5) @ (root[:, None]*basis).T/2
        def cross(value):
            return (np.cos(x) @ value @ np.cos(3*x))*2/n

        vacuum = covariance(first)
        an, bn = matrices(first, first)
        am, bm = matrices(second, first)
        transport = am @ bn-an @ bm
        observed = cross(transport @ vacuum+vacuum @ transport.T)
        # Volume change read by the calibrated rod commutator at this mesh.
        shifted_volume = -(d.T @ d) @ second
        eps = .00005
        read = cross((covariance(1+eps*shifted_volume)-covariance(1-eps*shifted_volume))/(2*eps))
        gains.append(read/observed)
        print(f"{n} cells: scalar clock covariance {observed:.8f}, fresh vacuum on displaced rods {read:.8f}, fitted speed squared {gains[-1]:.8f}")

        if n == 24:
            zero = np.zeros_like(an)
            sn = np.block([[zero, an], [-bn, zero]])
            sm = np.block([[zero, am], [-bm, zero]])
            covariance_full = np.block([[vacuum, zero], [zero, np.linalg.inv(vacuum)/4]])
            dt = 1e-4
            pulse_n, pulse_m = expm(dt*sn), expm(dt*sm)
            echo = pulse_n @ pulse_m @ np.linalg.solve(pulse_m @ pulse_n, np.eye(2*n))
            physical = (echo @ covariance_full @ echo.T-covariance_full)[:n, :n]/dt**2
            assert abs(cross(physical)-observed) < 2e-6
    assert abs(read-target) < .0002 and abs(observed-target) < .0005
    offsets = abs(np.array(gains)-1)
    assert np.all(offsets[1:] < .32*offsets[:-1]) and offsets[-1] < .003


def identify_scalar_density():
    def experiment(n):
        h = 2*np.pi/n
        x, y = np.meshgrid(np.arange(n)*h, np.arange(n)*h, indexing="ij")
        rows, signals = [], []
        def edge(a, i):
            return (a+np.roll(a, -1, axis=i))/2
        def grad(a, i):
            return (np.roll(a, -1, axis=i)-a)/h
        for shear, k, l, kz in [(True, (1,0), (2,1), 1),
                                 (False, (1,0), (2,0), 0), (False, (0,1), (1,1), 0)]:
            m = np.cos(y) if shear else np.cos(x)
            s = np.cos(x) if shear else np.ones_like(x)
            qxx = 2*np.cos(x)*np.cos(y) if shear else -2*np.cos(x)
            qyy = -qxx if shear else np.zeros_like(x)
            # At flat rods their measured Hessian uses the nearest-edge second difference.
            rod_factor = (2*np.sin(h/2)/h)**2
            qxx, qyy = rod_factor*qxx, rod_factor*qyy
            log_volume = (qxx+qyy)/2
            mode_k, mode_l = np.exp(1j*(k[0]*x+k[1]*y)), np.exp(1j*(l[0]*x+l[1]*y))
            freq = lambda p: np.sqrt(kz**2+sum((2*np.sin(i*h/2)/h)**2 for i in p))
            wk, wl = freq(k), freq(l)
            pair = mode_k.conj()*mode_l
            derivatives = [grad(mode_k, i).conj()*grad(mode_l, i) for i in range(2)]
            da = np.mean(log_volume*pair)
            db = kz**2*da+sum(np.mean(edge(log_volume, i)*derivatives[i]) for i in range(2))
            metric_part = -sum(np.mean(edge(qii, i)*derivatives[i]) for i, qii in enumerate((qxx,qyy)))
            def spring(weight, field):
                result = kz**2*weight*field
                for i in range(2):
                    flux = edge(weight, i)*grad(field, i)
                    result = result-(flux-np.roll(flux, 1, axis=i))/h
                return result
            def clock(field):
                return m*spring(s, field)-s*spring(m, field)
            observed = np.mean(mode_k.conj()*clock(mode_l))/(2*wl)+np.mean(clock(mode_k).conj()*mode_l)/(2*wk)
            denominator = 2*(wk+wl)
            rows.append([observed.real, -da.real/denominator, db.real/(denominator*wk*wl)])
            signals.append(-metric_part.real/(denominator*wk*wl))
        return np.linalg.solve(rows, signals)
    errors = []
    for n in (24, 48, 96, 192):
        measured = experiment(n)
        errors.append(np.max(abs(measured-[1., -1., 1.])))
        print(f"{n}^2 rod/covariance probes: speed squared and logarithmic density slopes {measured}")
    assert np.all(np.array(errors[1:]) < .3*np.array(errors[:-1])) and errors[-1] < .01


def homogeneous_scalar_backreaction():
    scalar_momentum = 2/np.sqrt(3)
    times = np.linspace(1., 2., 41)
    expected = np.stack([times**(1/3), 2*np.log(times)/np.sqrt(3)])
    errors = []
    for gap in (128., 512., 2048., 8192.):
        # Choose the low-current expanding solution of the exact, finite-gap zero reading.
        root_gap_minus_one = 6*scalar_momentum**2/(gap*(1+np.sqrt(1-12*scalar_momentum**2/gap)))
        current = -np.sqrt(gap*root_gap_minus_one*(2+root_gap_minus_one)/2)
        def flow(t, state):
            log_rod, momentum, scalar = state
            v = np.exp(3*log_rod)
            p = momentum/(2*v)
            root_gap = np.sqrt(1+2*p**2/gap)
            kinetic = p**2/3-p**2/(1+root_gap)
            slope = 2*p/3-p/root_gap
            density = scalar_momentum**2/(2*v**2)
            return [slope/2, -3*v*(kinetic-p*slope-density), scalar_momentum/v]
        solution = solve_ivp(flow, (1., 2.), [0., 2*current, 0.], t_eval=times,
                             rtol=4e-12, atol=2e-13, method="DOP853")
        assert solution.success
        rods = np.exp(solution.y[0])
        v = rods**3
        p = solution.y[1]/(2*v)
        constraint = v*(p**2/3-p**2/(1+np.sqrt(1+2*p**2/gap)))+scalar_momentum**2/(2*v)
        assert np.max(abs(constraint)) < 5e-10
        errors.append(np.max(abs(np.stack([rods, solution.y[2]])-expected), axis=1))
    errors = np.array(errors)
    assert np.max(errors[1:]/errors[:-1]) < .27 and errors[-1, 0] < .0002
    print(f"Backreacting scalar: errors in scale factor and scalar from the finite-gap clock {errors}")


if __name__ == "__main__":
    gains_from_frame_vacuum()
    gain_from_clock_record()
    scalar_vacuum_clock()
    identify_scalar_density()
    homogeneous_scalar_backreaction()
