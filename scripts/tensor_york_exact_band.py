"""Finite positive conformal register coupled to noncommuting quantum rods."""

from itertools import product

import numpy as np
from scipy.linalg import eigvalsh, expm, norm


NSITES = 3
GEOMETRY = 2**NSITES
IDENTITY = np.eye(GEOMETRY)
CONFIGS = list(product(range(2), repeat=NSITES))
LEVELS = np.array([.45, 1.30])
VOLUMES = LEVELS[np.array(CONFIGS)]
GAIN = 1.5
TIME = np.array([-1.25, -1.05, -.9])
Z = np.diag([1., -1.])
X = np.array([[0., 1.], [1., 0.]])


def at(site, matrix):
    result = np.ones((1, 1))
    for i in range(NSITES):
        result = np.kron(result, matrix if i == site else np.eye(2))
    return result


def comm(a, b):
    return a @ b - b @ a


def square_root(matrix, exponent):
    values, vectors = np.linalg.eigh(matrix)
    assert values.min() > 0
    return (vectors * values**exponent) @ vectors.T


def geometry_ports():
    q = [at(i, Z) for i in range(NSITES)]
    p = [at(i, X) for i in range(NSITES)]
    shear, stiffness = [], []
    for i in range(NSITES):
        # Two site shape momenta and one local exponential metric port.
        velocity = .65 * IDENTITY + p[i] + .5 * p[(i+1) % NSITES]
        shear.append((velocity @ velocity + expm(-1.2 * q[i])) / 2)
        stiffness.append(expm(.6 * q[(i+1) % NSITES]))
    assert min(norm(comm(q[i], p[i]), 2) for i in range(NSITES)) > 1
    assert min(norm(comm(shear[i], shear[(i+1) % NSITES]), 2) for i in range(NSITES)) > .2
    return shear, stiffness


def static_filters():
    shear, stiffness = geometry_ports()
    factors = []
    for volume in VOLUMES:
        preparation = IDENTITY.copy()
        phi = volume**(1/6)
        for i in range(NSITES):
            local_energy = (shear[i] / (6 * volume[i])
                            + (phi[i] - phi[(i+1) % NSITES])**2 * stiffness[i])
            assert eigvalsh(local_energy)[0] > 0
            gate = expm(-GAIN * local_energy)
            # Each actual nonunitary filter is the zero-ancilla block of a unitary.
            complement = square_root(IDENTITY - gate @ gate, .5)
            dilation = np.block([[gate, -complement], [complement, gate]])
            assert norm(dilation.T @ dilation - np.eye(2*GEOMETRY), 2) < 2e-12
            preparation = gate @ preparation
        factors.append(preparation)
    return np.array(factors)


def band(filters, time=TIME):
    # The scalar local clock factors commute with the ordered quantum gates.
    amplitudes = np.exp(-GAIN * (VOLUMES @ time**2) / 9)
    stack = (amplitudes[:, None, None] * filters).reshape(-1, GEOMETRY)
    x = stack @ square_root(stack.T @ stack, -.5)
    assert norm(x.T @ x - IDENTITY, 2) < 3e-12
    return stack.reshape(len(CONFIGS), GEOMETRY, GEOMETRY), x


def change_bit(config, i):
    other = list(config)
    other[i] = 1 - other[i]
    return tuple(other)


def rows(factors):
    zeros = np.zeros((GEOMETRY, len(CONFIGS)*GEOMETRY))
    constraints, matrices = [], {}
    for c, config in enumerate(CONFIGS):
        for i in range(NSITES):
            neighbor = CONFIGS.index(change_bit(config, i))
            ratio = np.linalg.solve(factors[c].T, factors[neighbor].T).T
            matrices[c, neighbor] = ratio
            if c < neighbor:
                row = zeros.copy()
                row[:, GEOMETRY*c:GEOMETRY*(c+1)] = -ratio
                row[:, GEOMETRY*neighbor:GEOMETRY*(neighbor+1)] = IDENTITY
                constraints.append(row)
    max_loop = 0.
    for i, j in ((0, 1), (1, 2), (2, 0)):
        for c, config in enumerate(CONFIGS):
            a = CONFIGS.index(change_bit(config, i))
            b = CONFIGS.index(change_bit(change_bit(config, i), j))
            d = CONFIGS.index(change_bit(config, j))
            loop = matrices[d, c] @ matrices[b, d] @ matrices[a, b] @ matrices[c, a]
            max_loop = max(max_loop, norm(loop - IDENTITY, 2))
    assert max_loop < 1e-10
    return np.vstack(constraints), max_loop


def volume(profile):
    return np.diag(np.repeat((4/3) * VOLUMES @ profile, GEOMETRY))


def berry(filters, x):
    # Projector differentiation is independent of the frame chosen in the band.
    derivatives = []
    step = 2e-5
    for axis in np.eye(NSITES)[:2]:
        _, xp = band(filters, TIME + step*axis)
        _, xm = band(filters, TIME - step*axis)
        derivatives.append((xp @ xp.T - xm @ xm.T) / (2*step))
    curvature = x.T @ comm(*derivatives) @ x
    h0, h1 = (x.T @ volume(axis) @ x for axis in np.eye(NSITES)[:2])
    curvature_exact = -GAIN**2 * TIME[0] * TIME[1] * comm(h0, h1) / 36
    size = norm(curvature_exact, 2)
    error = norm(curvature - curvature_exact, 2)
    assert size > 1e-8 and error < 2e-5*size
    print(f"local volume commutator {norm(comm(h0, h1), 2):.9g}, "
          f"band curvature {size:.9g}, projector derivative discrepancy {error:.2g}")
    d0,d1 = -GAIN*TIME[:2]/6
    v0,v1 = [volume(axis) for axis in np.eye(NSITES)[:2]]
    covariance = 2*x.T @ v0 @ v1 @ x-h0@h1-h1@h0
    predicted = (1+d0*d1)*comm(h0,h1)/1j+(d1-d0)*covariance
    def link(t, axis, h):
        _, old = band(filters,t)
        _, new = band(filters,t+h*axis)
        overlap = new.T @ old
        parallel = overlap @ square_root(overlap.T @ overlap,-.5)
        obs = volume(axis)
        return (expm(-.5j*h*(new.T @ obs @ new)) @ parallel
                @ expm(-.5j*h*(old.T @ obs @ old)))
    errors = []
    for h in (.06,.03,.015,.0075):
        t = TIME.copy()
        loop = np.eye(GEOMETRY)
        for axis, signed_step in zip(np.eye(NSITES)[[0,1,0,1]],(h,h,-h,-h)):
            loop = link(t,axis,signed_step) @ loop
            t = t+signed_step*axis
        measured = (loop-IDENTITY)/(1j*h*h)
        errors.append(norm(measured-predicted,2))
    print(f"Two local clock paths, total curvature {norm(predicted,2):.8f}, "
          f"last rectangle error {errors[-1]:.7f}")
    assert errors[-1] < errors[0]/6 and errors[-1] < .01*norm(predicted,2)


def leakage(penalty, gap, x):
    identity = np.eye(len(penalty))
    complement = identity - x @ x.T
    duration = .47
    clocks = []
    for profile in (np.array([1., .55, .8]), np.array([.3, -.75, .1])):
        observable = volume(profile)
        effective = x.T @ observable @ x
        clocks.append(effective)
        reference = expm(-1j*duration*effective)
        spectral_errors, propagator_errors = [], []
        # Subtract a common offset when bounding leakage.
        v = np.ptp(np.diag(observable))/2
        for strength in (10., 100., 1000.):
            values, vectors = np.linalg.eigh(strength*penalty + observable)
            projector_leak = norm(complement @ vectors[:, :GEOMETRY], 2)
            evolved = (vectors * np.exp(-1j*duration*values)) @ (vectors.T @ x)
            dynamic_leak = norm(complement @ evolved, 2)
            spectral_errors.append(np.max(abs(values[:GEOMETRY] - eigvalsh(effective))))
            propagator_errors.append(norm(x.T @ evolved - reference, 2))
            assert strength*gap > 2*v
            assert projector_leak <= v/(strength*gap - 2*v)
            assert dynamic_leak <= 2*v/(strength*gap - 2*v)
            print(f"clock {profile}, strength {strength:g}, spectral error "
                  f"{spectral_errors[-1]:.4g}, dynamic leakage {dynamic_leak:.4g}, "
                  f"compressed propagator error {propagator_errors[-1]:.4g}")
        assert spectral_errors[-1] < spectral_errors[0]/60
        assert propagator_errors[-1] < propagator_errors[0]/60
    assert norm(comm(*clocks), 2) > 1e-6


def main():
    filters = static_filters()
    factors, x = band(filters)
    constraint, max_loop = rows(factors)
    penalty = constraint.T @ constraint
    values = eigvalsh(penalty)
    assert np.sum(abs(values) < 1e-9) == GEOMETRY
    gap = values[GEOMETRY]
    # In variables Psi_c=F_c y_c each row is F_d(y_d-y_c). The cube
    # Poincare constant is 2, and any constant y is an exact kernel state.
    singular = np.linalg.svd(factors, compute_uv=False)
    gap_bound = 2 * (singular.min() / singular.max())**2
    assert gap >= gap_bound > 0
    assert gap > .5 and norm(constraint @ x, 2) < 5e-12
    print(f"{len(CONFIGS)} configurations, full dimension {len(x)}, kernel {GEOMETRY}, "
          f"gap {gap:.9f}, analytic lower bound {gap_bound:.7g}, "
          f"maximum square loop error {max_loop:.2g}")
    berry(filters, x)
    leakage(penalty, gap, x)


if __name__ == "__main__":
    main()
