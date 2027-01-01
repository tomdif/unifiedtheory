"""Fixed-orbital incidence Hamiltonian and a real-time moving-threshold force."""

from itertools import product

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag, expm


def fast_matrices(occupancy, incidence, grades, mass, bias):
    n = len(grades)
    weighted = occupancy[:, None] * incidence * occupancy[None, :]
    fermion = np.kron(weighted, np.diag([1., 1., 0.]))
    rotation = np.eye(3*n)
    for i, (grade, active) in enumerate(zip(grades, occupancy)):
        block = slice(3*i, 3*i+3)
        fermion[block, block] += mass * np.diag([grade, -grade, 1])
        charged = 3*i + int(grade == 1)
        neutral = 3*i + 2
        indices = np.ix_([charged, neutral], [charged, neutral])
        angle = np.pi*(1-active)/2
        rotation[indices] = [[np.cos(angle), -np.sin(angle)],
                             [np.sin(angle),  np.cos(angle)]]
    fermion = rotation @ fermion @ rotation.T
    fermion += bias * np.diag(np.tile([1., -1., 0.], n))
    return fermion, weighted


def ground_data(occupancy, incidence, grades, mass, bias):
    fermion, weighted = fast_matrices(occupancy, incidence, grades, mass, bias)
    n = len(grades)
    eigenvalues = np.linalg.eigvalsh(fermion)
    zero_point = np.sum(np.hypot(np.linalg.eigvalsh(weighted), mass))
    assert np.count_nonzero(eigenvalues < 0) == n
    assert np.min(abs(eigenvalues)) >= mass-abs(bias)-1e-12
    return eigenvalues[:n].sum() + zero_point


def verify_transport(incidence, grades, mass, bias):
    occupancy = np.linspace(.15, .8, len(grades))
    tangent = np.array([0., 1., 0., 0., 0.])

    def data(offset):
        h, d = fast_matrices(occupancy + offset*tangent, incidence, grades, mass, bias)
        energies, modes = np.linalg.eigh(h)
        sea = modes[:, energies < 0]
        values, basis = np.linalg.eigh(d)
        stretch = (basis * np.hypot(values, mass)**.5) @ basis.T
        return sea @ sea.T, stretch

    step = 2e-5
    p, stretch = data(0)
    p_plus, l_plus = data(step)
    p_minus, l_minus = data(-step)
    dp = (p_plus-p_minus)/(2*step)
    generator = dp@p-p@dp
    fermion_error = np.linalg.norm(generator@p-p@generator-dp)
    precision = stretch.T @ stretch
    b = np.linalg.solve(stretch, (l_plus-l_minus)/(2*step))
    d_precision = (l_plus.T @ l_plus-l_minus.T @ l_minus)/(2*step)
    boson_error = np.linalg.norm(b.T @ precision + precision @ b - d_precision)
    assert max(fermion_error, boson_error) < 1e-8
    return max(fermion_error, boson_error)


def verify_incidence():
    # Incidence on three vertices and two oriented edges of an interval.
    boundary = np.array([[-1., 0.], [1., -1.], [0., 1.]])
    incidence = np.block([[np.zeros((3, 3)), boundary],
                          [boundary.T, np.zeros((2, 2))]])
    grades = np.array([1, 1, 1, -1, -1])
    mass, bias = 2., .3
    errors = []
    for bits in product((0, 1), repeat=5):
        occupancy = np.array(bits)
        energy = ground_data(occupancy, incidence, grades, mass, bias)
        errors.append(abs(energy + bias*np.dot(grades, occupancy)))
    rng = np.random.default_rng(5901)
    for occupancy in rng.uniform(size=(30, 5)):
        zero = ground_data(occupancy, incidence, grades, mass, 0.)
        errors.append(abs(zero))
        ground_data(occupancy, incidence, grades, mass, bias)
    assert max(errors) < 1e-12
    return max(errors), verify_transport(incidence, grades, mass, bias)


def angular_profile(u):
    # The ramp starts in a neutral occupied state and ends with a charged sea.
    t = (u+1)/2
    fraction = t**3 * (10-15*t+6*t**2)
    derivative = 15*t**2*(1-t)**2
    return np.pi*(1-fraction)/2, -np.pi*derivative/2


def integrate_force(rate, grade, mass=2., bias=.3):
    # u=(x-y)/epsilon, rate=v/epsilon. Track the state and the measured work.
    def derivative(u, state):
        theta, theta_prime = angular_profile(u)
        c, s = np.cos(2*theta), np.sin(2*theta)
        h = mass*np.array([[-c, -s], [-s, c]]) - np.diag([grade*bias, 0.])
        dh = 2*mass*theta_prime*np.array([[s, -c], [-c, -s]])
        psi = state[:2]
        return np.r_[-1j*(h @ psi)/rate, np.vdot(psi, dh @ psi).real]

    result = solve_ivp(derivative, [-1., 1.], [0j, 1.+0j, 0j], method='DOP853',
                       rtol=2e-11, atol=2e-13)
    assert result.success
    end = result.y[:, -1]
    probability = abs(end[1])**2
    force = -end[2].real
    np.testing.assert_allclose(np.vdot(end[:2], end[:2]), 1, atol=2e-9)
    np.testing.assert_allclose(force, grade*bias-(2*mass+grade*bias)*probability,
                               atol=2e-9)
    return force, probability


def verify_autonomous_reduction():
    # A periodic finite-difference slow particle with a two-state detector.
    n, mass, bias = 24, 2., .3
    x = 2*np.pi*np.arange(n)/n
    theta = np.pi*(1+np.cos(x))/4
    identity = np.eye(2)
    fast = [mass*(identity + [[-np.cos(2*t), -np.sin(2*t)],
                              [-np.sin(2*t), np.cos(2*t)]]) - np.diag([bias, 0.])
            for t in theta]
    transforms, ground_energy = [], []
    for matrix in fast:
        energies, modes = np.linalg.eigh(matrix)
        chi = abs(modes[:, 0])
        transforms.append(np.column_stack((chi, [-chi[1], chi[0]])))
        ground_energy.append(energies[0])
    u = block_diag(*transforms)
    chart = u[:, ::2]
    shift = np.roll(np.eye(n), 1, axis=1)
    kin = (2*np.eye(n)-shift-shift.T)/(2*(2*np.pi/n)**2)
    bare = np.kron(kin, identity)
    actual = u @ bare @ u.T + block_diag(*fast)
    reduced = kin + np.diag(ground_energy)
    time = 1.2
    error = np.linalg.norm(expm(-1j*time*actual) @ chart - chart @ expm(-1j*time*reduced), 2)
    raw_unitary = expm(-1j*time*(bare + block_diag(*fast)))
    leakage = np.linalg.norm((np.eye(2*n)-chart @ chart.T) @ raw_unitary @ chart, 2)
    assert error < 1e-12 and leakage > .1
    return error, leakage


def verify_detector_bound():
    mass, bias = 2., .3
    positions = np.linspace(-.1, 1.1, 401)
    target = -bias * np.clip(positions, 0, 1)
    for count, width in ((9, .1), (41, .02), (101, .003)):
        thresholds = (np.arange(count)+.5)/count
        u = np.clip((positions[:, None] - thresholds[None, :])/width, -1, 1)
        theta, _ = angular_profile(u)
        energy = mass-bias/2-np.sqrt(mass**2+mass*bias*np.cos(2*theta)+bias**2/4)
        error = np.max(abs(energy.mean(axis=1)-target))
        assert error <= abs(bias)*(2*width+3/count)


if __name__ == '__main__':
    energy_error, transport_error = verify_incidence()
    print(f'incidence ground-energy identity max error {energy_error:.3g}, '
          f'transport derivative finite-difference error {transport_error:.3g}')
    reduction_error, uncompensated_leakage = verify_autonomous_reduction()
    verify_detector_bound()
    print(f'autonomous sector evolution operator error {reduction_error:.3g}, '
          f'uncompensated leakage norm {uncompensated_leakage:.6f}')
    for grade in (1, -1):
        for rate in (100., 1., .05):
            force, probability = integrate_force(rate, grade)
            print(f'grade {grade:+d}, sweep rate {rate:g}, excitation {probability:.8g}, '
                  f'force {force:.9f}')
            if rate == 100.:
                assert abs(force+4.) < .003
            if rate == .05:
                assert abs(force-grade*.3) < 1e-6
