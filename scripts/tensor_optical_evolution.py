"""Optical response of the six-channel and harmonic metric spin models."""

import math

import numpy as np
import torch
from scipy.integrate import cumulative_trapezoid, solve_ivp
from scipy.linalg import eigh
from scipy.sparse.linalg import expm_multiply

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from tensor_harmonic_evolution import density, derivative, momentum, rhs


def check_free_response():
    fast, wave, states = finite_parent(2, thin_carrier_constraint())
    hamiltonian = 4 * fast + wave
    parity = (-1.)**np.array([sum(state) for state in states])
    assert np.array_equal(parity[:, None]*hamiltonian*parity, hamiltonian)
    _, lowers = finite_operators(12, 6, 2, 4)
    strain = [(b + b.T) / math.sqrt(2) for b in lowers]
    shear = (strain[5] - strain[11]) / math.sqrt(2)
    transverse_trace = (strain[0]+strain[2]+strain[6]+strain[8])/2
    energies, vectors = eigh(hamiltonian)
    ground = vectors[:, 0]
    assert energies[1] > energies[0] + 1e-6
    shifted_energies = energies-energies[0]

    def response(source):
        state = expm_multiply(1j*source*shear, ground.astype(complex))
        amplitudes = vectors.T @ state
        state = vectors @ (np.exp(-0.4j*shifted_energies)*amplitudes)
        return np.array([np.vdot(state, field @ state).real
                         for field in (shear, transverse_trace)])

    plus, minus = response(.16), response(-.16)
    assert abs(plus[0]-minus[0]) > 1e-3
    assert np.max(abs(plus+minus-2*response(0))) < 5e-13
    print(f"784 states, propagated shear difference {plus[0]-minus[0]:.8f}, "
          f"even transverse trace {abs(plus[1]+minus[1]):.2g}", flush=True)

    def susceptibility(values, modes, observable):
        elements = modes[:, 1:].T @ (observable @ modes[:, 0])
        return 2*np.sum(elements**2/(values[1:]-values[0]))

    area_response = susceptibility(energies, vectors, transverse_trace)
    biased = []
    for source in (-.02, .02):
        levels, basis = eigh(hamiltonian-source*transverse_trace.toarray())
        biased.append(susceptibility(levels, basis, shear))
    assert area_response > 1e-3 and min(biased) > 1e-3
    np.testing.assert_allclose(*biased, atol=1e-12, rtol=0)
    print(f"soft area susceptibility {area_response:.9f}, hard shear "
          f"susceptibilities at opposite area loads {biased[0]:.9f}, {biased[1]:.9f}")


def bump(x, width):
    """Compact C^11 polarization and its first derivative."""
    phase = np.clip(x/width, -1, 1)*np.pi/2
    cosine = np.where(np.abs(x) < width, np.cos(phase), 0.)
    return cosine**12, -6*np.pi/width * cosine**11*np.sin(phase)


def periodic_derivative(a, spacing):
    return derivative(torch.from_numpy(a), spacing).numpy()


def to_state(metric, velocity, spacing):
    g = torch.from_numpy(metric)
    dg = torch.from_numpy(velocity).requires_grad_()
    pi = momentum(g, dg, derivative(g, spacing)).detach()
    return torch.stack((g, pi))


def evolve(state, spacing, duration, ray=None, origin=0.):
    steps = math.ceil(duration/(.28*spacing))
    dt = duration/steps
    track_ray = ray is not None
    if not track_ray:
        ray = np.zeros(2)

    def rate(field, tangent):
        change = rhs(field, spacing)
        trajectory = 0.
        if track_ray:
            trajectory, _ = ray_rate(field[0].numpy(), change[0].numpy(),
                                     spacing, origin, tangent)
        return change, trajectory

    for _ in range(steps):
        k1, l1 = rate(state, ray)
        k2, l2 = rate(state+dt*k1/2, ray+dt*l1/2)
        k3, l3 = rate(state+dt*k2/2, ray+dt*l2/2)
        k4, l4 = rate(state+dt*k3, ray+dt*l3)
        state = state+dt*(k1+2*k2+2*k3+k4)/6
        ray = ray+dt*(l1+2*l2+2*l3+l4)/6
    return state, ray


def ray_rate(metric, velocity, spacing, origin, ray):
    position, kt = ray
    node = (position-origin)/spacing
    center = math.floor(node)
    offsets = np.arange(-2, 4)
    weights = np.array([np.prod([(node-center-j)/(i-j) for j in offsets if j != i])
                        for i in offsets])
    ids = (center + offsets) % len(metric)
    g, gt, gz = [np.einsum('i,ijk->jk', weights, a[ids])
                 for a in (metric, velocity, periodic_derivative(metric, spacing))]
    speed = (-g[0, 3]-np.sqrt(g[0, 3]**2-g[0, 0]*g[3, 3]))/g[3, 3]
    tangent = np.array([1., 0., 0., speed])
    directional = gt+speed*gz
    gradient = np.array([tangent@gt@tangent, 0., 0., tangent@gz@tangent])
    connection = np.linalg.solve(g, directional@tangent-gradient/2)
    screen = g[1:3, 1:3]
    radius = np.linalg.det(screen)**.25
    slope = kt*radius*np.trace(np.linalg.solve(screen, directional[1:3, 1:3]))/4
    return np.array([speed, -kt*connection[0]]), slope


def pulse_data(z, amplitude, width, center=0., coordinate_rate=1/np.sqrt(2),
               taper_start=4.5, taper_width=2.8):
    """Constrained incoming slice in harmonic coordinates U=u, V=v/rho."""
    def ode(u, state):
        _, df = bump(u, width)
        return [state[1], -state[0]*(amplitude*df)**2/4]

    solution = solve_ivp(ode, (-width, width), [1., 0.], method="DOP853",
                         dense_output=True, rtol=1e-13, atol=1e-14, max_step=width/30)
    assert solution.success
    u, V = -coordinate_rate*z-center, coordinate_rate*z
    rho, slope = solution.sol(np.clip(u, -width, width))
    rho += np.maximum(u-width, 0)*solution.y[1, -1]
    f, df = (amplitude*p for p in bump(u, width))
    second = -rho*df**2/4
    flat = np.diag([-1., 1., 1., 1.])
    g = np.zeros((len(z), 4, 4))
    v = np.zeros_like(g)
    g[:, 0, 0], g[:, 3, 3] = -rho-slope*V, rho-slope*V
    g[:, 0, 3] = g[:, 3, 0] = slope*V
    v[:, 0, 0], v[:, 3, 3] = -coordinate_rate*(2*slope+second*V), -coordinate_rate*second*V
    v[:, 0, 3] = v[:, 3, 0] = coordinate_rate*(slope+second*V)
    for index, sign in ((1, 1), (2, -1)):
        g[:, index, index] = rho**2*np.exp(sign*f)
        v[:, index, index] = coordinate_rate*g[:, index, index]*(2*slope/rho+sign*df)
    # Close the remote initial slice periodically, outside the measured domain.
    s = np.clip((abs(z)-taper_start)/taper_width, 0, 1)
    taper = 1 - s**4*(35-84*s+70*s**2-20*s**3)
    return flat+taper[:, None, None]*(g-flat), taper[:, None, None]*v, solution.y[1, -1]


def check_pulse():
    errors = []
    for size in (96, 192, 384):
        h = 16/size
        z = -8+h*np.arange(size)
        g, v, target = pulse_data(z, amplitude=.18, width=1.1)
        state = to_state(g, v, h)
        ray = np.array([2.4, 1/np.sqrt(2)])
        state, ray = evolve(state, h, 2.4, ray, z[0])
        _, measured = ray_rate(state[0].numpy(), rhs(state, h)[0].numpy(), h, z[0], ray)
        errors.append(abs(measured-target))
        print(f"outgoing affine radius slope, {size} nodes: {measured:.10f}, "
              f"vacuum prediction {target:.10f}", flush=True)
    assert errors[-1] < 1e-5 and errors[-1] < errors[0]/50, errors


def longitudinal_curvature(state, spacing):
    rate = rhs(state, spacing)
    g, gt = state[0].numpy(), rate[0].numpy()
    gz = periodic_derivative(g, spacing)
    tau = 1e-5
    gtt = ((rhs(state+tau*rate, spacing)[0] -
            rhs(state-tau*rate, spacing)[0])/(2*tau)).numpy()
    lower_tt = gt[:, :, 0].copy()
    lower_zz = gz[:, :, 3].copy()
    lower_tz = (gt[:, :, 3]+gz[:, :, 0])/2
    for column, grad in ((0, gt), (3, gz)):
        lower_tt[:, column] -= grad[:, 0, 0]/2
        lower_zz[:, column] -= grad[:, 3, 3]/2
        lower_tz[:, column] -= grad[:, 0, 3]/2
    inv = np.linalg.inv(g)
    def contract(a, b):
        return np.einsum('ni,nij,nj->n', a, inv, b)
    return (periodic_derivative(gt[:, 0, 3], spacing)
            - (periodic_derivative(gz[:, 0, 0], spacing)+gtt[:, 3, 3])/2
            + contract(lower_tz, lower_tz)-contract(lower_tt, lower_zz))


def collision_reading(size, amplitude, width, duration):
    h = 8/size
    z = -4 + h*np.arange(size)
    single = dict(width=width, center=duration, coordinate_rate=1.,
                  taper_start=2.9, taper_width=1.)
    flat = np.diag([-1., 1., 1., 1.])
    incident, incident_speed, _ = pulse_data(z, amplitude, **single)
    reflection = np.array([1., 1., 1., -1.])
    reflect_tensor = reflection[:, None]*reflection[None, :]
    readings = []
    for sign in (1, -1):
        other, other_speed, _ = pulse_data(-z, sign*amplitude, **single)
        other *= reflect_tensor
        other_speed *= reflect_tensor
        assert np.all(np.linalg.norm(incident-flat, axis=(1, 2)) *
                      np.linalg.norm(other-flat, axis=(1, 2)) == 0)
        state = to_state(incident+other-flat, incident_speed+other_speed, h)
        state, _ = evolve(state, h, duration)
        readings.append((state[0][:, 3, 3].numpy(), longitudinal_curvature(state, h)))
    return z, np.subtract(*readings)/(2*amplitude**2)


def check_collision():
    width, duration, amplitude = 1.25, 1.5, .012
    errors = []
    for size in (64, 128, 256):
        z, (metric_mix, curvature_mix) = collision_reading(size, amplitude, width, duration)
        fin_f, fin_df = bump(-z, width)
        fin_g, fin_dg = bump(z, width)
        metric_error = np.max(np.abs(metric_mix + fin_f*fin_g/2))
        error = np.max(np.abs(curvature_mix-fin_df*fin_dg))
        errors.append(error)
        print(f"collision, {size} nodes: mixed longitudinal curvature min {curvature_mix.min():.8f}, "
              f"target {(fin_df*fin_dg).min():.8f}, max errors {error:.5g} and {metric_error:.5g} (metric)",
              flush=True)
    assert metric_error < .002 and errors[-1] < .008 and errors[-1] < errors[0]/20, errors
    _, (half_metric, half_curvature) = collision_reading(size, amplitude/2, width, duration)
    extrapolated = (4*half_curvature-curvature_mix)/3
    print(f"collision, amplitude extrapolation: min {extrapolated.min():.8f}, "
          f"max error {np.max(abs(extrapolated-fin_df*fin_dg)):.6g}", flush=True)
    np.testing.assert_allclose((4*half_metric-metric_mix)/3, -fin_f*fin_g/2, atol=.0001)
    np.testing.assert_allclose(extrapolated, fin_df*fin_dg, atol=.002)


def check_reduced_action():
    rng = np.random.default_rng(6272)
    omega, log_area, strain = rng.normal(0, .3, (3, 24))
    area = np.exp(log_area)
    diagonal = np.array([-np.exp(2*omega), area*np.exp(strain),
                         area*np.exp(-strain), np.exp(2*omega)]).T
    g = torch.diag_embed(torch.from_numpy(diagonal))
    jets = rng.normal(size=(2, 3, 24))
    derivatives = []
    for dw, dq, df in jets:
        scale = np.array([2*dw, dq+df, dq-df, 2*dw]).T
        derivatives.append(torch.diag_embed(torch.from_numpy(diagonal*scale)))
    reduced = np.zeros(len(area))
    for signature, (dw, dq, df) in zip((-1, 1), jets):
        reduced += signature*area*(2*dw*dq-df**2/2)
    np.testing.assert_allclose(density(g, *derivatives).numpy(), reduced, atol=3e-14)
    print("full harmonic kinetic density agrees with the polarized reduction on 24 metric jets")


def check_characteristic_solver():
    # Both log(A) and a(u)-b(v) solve the common polarization/clock equation.
    nodes = np.linspace(0, 1, 193)
    u, v = np.meshgrid(nodes, nodes, indexing="ij")
    a, b = 1-.09*u**2, 1-.12*v**2
    area = a+b-1
    potential = (.18*u)*(.24*v)/(4*area**2)
    root = np.sqrt(area)
    for solution in (np.log(area), a-b):
        y = root*solution
        term = y[:, :1]+y[:1, :]-y[0, 0]
        estimate = term.copy()
        for _ in range(6):
            integrand = -potential*term
            inner = cumulative_trapezoid(integrand, nodes, axis=1, initial=0)
            term = cumulative_trapezoid(inner, nodes, axis=0, initial=0)
            estimate += term
        np.testing.assert_allclose(estimate/root, solution, atol=2e-8, rtol=0)
    print("shared characteristic integral equation reproduces two independent exact clock fields")


if __name__ == "__main__":
    torch.set_num_threads(1)
    check_reduced_action()
    check_characteristic_solver()
    check_free_response()
    check_pulse()
    check_collision()
