"""Check the homogeneous York size comparator on a rolling scalar.

Use a unit coordinate three-torus, 16 pi G = 1, and the expanding branch
T = -3 H < 0. The two material gains can be varied independently. The
evolution takes derivatives of the relaxed volume at fixed York time.
The spacetime trajectory is used only for the comparison.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


POWER = 2 / 3
FIELD_SCALE = np.sqrt(POWER)


def potential(field):
    return 2 * POWER * (3 * POWER - 1) * np.exp(-field / FIELD_SCALE)


def material_energies(log_size, field, momentum):
    volume = np.exp(6 * log_size)
    return momentum**2 / (2 * volume), volume * potential(field)


def size_force(log_size, clock, field, momentum, gains):
    kinetic, potential_energy = material_energies(log_size, field, momentum)
    return ((2 / 3) * clock**2 * np.exp(6 * log_size)
            - gains[0] * kinetic - gains[1] * potential_energy)


def relaxed_volume(clock, field, momentum, gains):
    # All chosen states have positive momentum and 2 T^2 /3 > gain_U U.
    log_size = brentq(size_force, -2, 2, args=(clock, field, momentum, gains),
                      xtol=1e-14)
    return np.exp(6 * log_size)


def central_derivative(function, value, step=3e-5):
    return (function(value - 2 * step) - 8 * function(value - step)
            + 8 * function(value + step) - function(value + 2 * step)) / (12 * step)


def physical_rates(clock, field, momentum, gains):
    def generator(field, momentum):
        return (4 / 3) * relaxed_volume(clock, field, momentum, gains)

    volume = relaxed_volume(clock, field, momentum, gains)
    log_size = np.log(volume) / 6
    stiffness = central_derivative(
        lambda value: size_force(value, clock, field, momentum, gains), log_size)
    # The same calibrated volume and size susceptibility give the proper lapse.
    lapse = 8 * volume / stiffness
    velocity = central_derivative(lambda value: generator(field, value), momentum)
    recoil = -central_derivative(lambda value: generator(value, momentum), field)
    return np.array([velocity, recoil, lapse])


def exact_solution(proper_time):
    field = 2 * FIELD_SCALE * np.log(proper_time)
    volume = proper_time**(3 * POWER)
    momentum = 2 * FIELD_SCALE * volume / proper_time
    return field, momentum, volume


def standing_wave_test():
    # Six scalar fields X/sqrt(3) times cos(k x_i), sin(k x_i) have exactly
    # homogeneous energy, isotropic stress and zero spatial momentum density.
    # X and P form one canonical pair when the coordinate torus has unit volume.
    wave = 2 * np.pi  # one wavelength around each unit coordinate cycle
    mass = 0.47

    def energies(volume, field, momentum):
        return np.array([momentum**2 / (2 * volume),
                         wave**2 * volume**(1 / 3) * field**2 / 2,
                         mass**2 * volume * field**2 / 2])

    def force(volume, clock, field, momentum, gains):
        return (2 / 3) * clock**2 * volume - gains @ energies(volume, field, momentum)

    def solve_volume(clock, field, momentum, gains):
        return brentq(force, 0.001, 30, args=(clock, field, momentum, gains), xtol=1e-14)

    def york_rates(clock, state, gains):
        field, momentum, _ = state
        volume = solve_volume(clock, field, momentum, gains)
        susceptibility = central_derivative(
            lambda v: force(v, clock, field, momentum, gains), volume)
        lapse = 4 / (3 * susceptibility)
        velocity = (4 / 3) * central_derivative(
            lambda p: solve_volume(clock, field, p, gains), momentum)
        recoil = -(4 / 3) * central_derivative(
            lambda x: solve_volume(clock, x, momentum, gains), field)
        return np.array([velocity, recoil, lapse])

    def extrinsic_clock(field, momentum, volume):
        return -np.sqrt(1.5 * sum(energies(volume, field, momentum)) / volume)

    def proper_rates(_, state):
        field, momentum, volume = state
        return [momentum / volume,
                -(wave**2 * volume**(1 / 3) + mass**2 * volume) * field,
                -extrinsic_clock(*state) * volume]

    initial = [0.18, 0.95, 1.0]
    unit = np.ones(3)
    times = np.linspace(0, 0.14, 16)
    direct = solve_ivp(proper_rates, (times[0], times[-1]), initial,
                       method="DOP853", t_eval=times, rtol=1e-11, atol=1e-12)
    assert direct.success, direct.message
    clocks = np.array([extrinsic_clock(*s) for s in direct.y.T])
    york = solve_ivp(lambda clock, state: york_rates(clock, state, unit),
                     (clocks[0], clocks[-1]), [*initial[:2], 0.0],
                     method="DOP853", t_eval=clocks, rtol=2e-9, atol=2e-10)
    assert york.success, york.message
    volumes = [solve_volume(t, *s[:2], unit) for t, s in zip(clocks, york.y.T)]
    errors = [max(abs(times - york.y[2])), np.max(abs(direct.y[:2] - york.y[:2])),
              max(abs(direct.y[2] - volumes))]
    print("Standing-wave max errors [proper time, canonical pair, volume]", errors)
    assert max(errors) < 4e-8

    gains = np.array([1.17, 0.71, 1.08])
    x, p, volume = initial
    clock = -np.sqrt(1.5 * (gains @ energies(volume, x, p)) / volume)
    velocity, recoil, lapse = york_rates(clock, initial, gains)
    gradient_gain = (-recoil / lapse / x - gains[2] * mass**2 * volume) / (
        wave**2 * volume**(1 / 3))
    print(f"Standing-wave gradient gain {gradient_gain:.10f} for input {gains[1]}")
    assert abs(gradient_gain - gains[1]) < 1e-8
    assert abs(velocity / lapse / (p / volume) - gains[0]) < 1e-8


def main():
    reference = (1.0, 1.0)
    initial = [0.0, 2 * FIELD_SCALE, 1.0]
    final_time = 2.2
    samples = np.linspace(-3 * POWER, -3 * POWER / final_time, 23)
    result = solve_ivp(
        lambda clock, state: physical_rates(clock, *state[:2], reference),
        (samples[0], samples[-1]), initial, t_eval=samples,
        method="DOP853", rtol=2e-9, atol=2e-10)
    assert result.success, result.message
    field, momentum, proper_time = result.y
    time_exact = -3 * POWER / samples
    field_exact, momentum_exact, volume_exact = exact_solution(time_exact)
    volumes = np.array([relaxed_volume(clock, x, p, reference)
                        for clock, x, p in zip(samples, field, momentum)])
    errors = np.array([max(abs(proper_time - time_exact)), max(abs(field - field_exact)),
                       max(abs(momentum - momentum_exact)), max(abs(volumes - volume_exact))])
    print("Trajectory max errors [proper time, field, momentum, volume]", errors)
    assert max(errors) < 2e-7

    clock = -1.5
    x, p, _ = exact_solution(-3 * POWER / clock)
    for gains in (reference, (1.27, 0.73), (0.87, 1.16)):
        volume = relaxed_volume(clock, x, p, gains)
        velocity, recoil, lapse = physical_rates(clock, x, p, gains)
        # The clamped unit-proper-time scalar readouts follow from H_m itself.
        flat_velocity = p / volume
        flat_recoil = volume * potential(x) / FIELD_SCALE
        measured = np.array([velocity / (lapse * flat_velocity),
                             recoil / (lapse * flat_recoil)])
        # Measure K = -3H from the running volume (its self bracket vanishes).
        volume_slope = central_derivative(
            lambda t: relaxed_volume(t, x, p, gains), clock)
        reconstructed_clock = -volume_slope / (lapse * volume)
        print(f"Programmed gains {gains}, measured {measured}, "
              f"extrinsic clock error {abs(reconstructed_clock-clock):.2e}")
        assert np.max(abs(measured - gains)) < 2e-8
        assert abs(reconstructed_clock - clock) < 2e-8

    kinetic = momentum_exact**2 / (2 * volume_exact)
    potential_energy = volume_exact * potential(field_exact)
    pressure_port = 6 * (potential_energy - kinetic)
    print(f"Direct matter dilation max {np.max(abs(pressure_port)):.3e}, "
          f"size-source magnitude min {np.min(kinetic+potential_energy):.8f}")
    assert np.max(abs(pressure_port)) < 1e-12
    assert np.min(kinetic + potential_energy) > 2.6
    standing_wave_test()


if __name__ == "__main__":
    main()
