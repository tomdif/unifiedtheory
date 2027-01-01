"""Recover individual spin-one clock frequencies with separated smooth windows."""

import numpy as np


def flat_bump(x):
    result = np.zeros_like(x)
    inside = np.abs(x) < 1
    result[inside] = np.exp(-1 / (1 - x[inside]**2))
    return result


def flat_step(x):
    result = np.zeros_like(x)
    positive = x > 0
    result[positive] = np.exp(-1 / x[positive])
    return result


def windows(z, delta, target):
    # On 2 < |z|/delta < 3 smoothly switch from the cutoff plateau to zero.
    radius = np.abs(z) / delta
    left = flat_step(3 - radius)
    right = flat_step(radius - 2)
    cutoff = left / (left + right)
    source = flat_bump(z / delta)
    source /= np.mean(source)
    missing = (1 - np.cos(target * z)) * cutoff
    receiver = (1 - np.cos(target * z)) * (1 - cutoff)
    assert np.max(source * receiver) == 0
    return source, receiver, missing


def check(points=32768, max_mode=3000):
    z = np.arange(points) * (2 * np.pi / points)
    z[z > np.pi] -= 2 * np.pi
    k = np.arange(1, max_mode + 1, dtype=float)
    # The spin-one pair gives Z=0 or Z=4 with weights 3/4 and 1/4.
    omega = 1 / (.75 / k + .25 / np.hypot(k, 2))
    reference = np.hypot(k, 1)
    r = np.sqrt(1 + 4 / k**2)
    # Stable even for large k where direct subtraction loses the residual.
    a = -12 * (3*r*r + 8*r + 1) / ((r+1)**2 * (3*r+1)**2)

    def coefficients(values):
        return np.fft.rfft(values).real[:max_mode+1] / points

    for target in (1, 2, 3):
        exact = a[target-1] / target**2
        errors = []
        for delta in (.24, .12, .06):
            source, receiver, missing = windows(z, delta, target)
            g, f, cutoff = map(coefficients, (source, receiver, missing))
            weights = 2 * g[1:] * f[1:]
            third = -weights @ a
            estimator = third / (target**2 * g[target])
            # Verify the cutoff calculation with independent Fourier weights.
            cutoff_error = 2 * np.dot(a * g[1:], cutoff[1:])
            np.testing.assert_allclose(third, a[target-1]*g[target] + cutoff_error, atol=2e-13)
            bound = 2 * np.dot(np.abs(a), np.abs(g[1:] * cutoff[1:])) / (target**2 * g[target])
            error = abs(estimator - exact)
            assert error <= bound + 1e-12 and g[target] >= 1 - .5*(target*delta)**2
            errors.append(error)

            # Compute the current commutator at positive times from the actual
            # frequencies. The local reference commutator is zero across the gap.
            time_errors = []
            for time in (.5*delta, .25*delta):
                kernel = np.sin(time*omega)/omega - np.sin(time*reference)/reference
                scaled_response = 6 * np.dot(weights * k*k, kernel) / time**3
                time_errors.append(abs(scaled_response - third))
            assert time_errors[1] < .4 * time_errors[0]
        assert all(new < .4*old for old, new in zip(errors, errors[1:]))
        print(f"mode {target}, dispersion defect {exact:.8f}, "
              f"absolute reconstruction errors as widths halve: "
              + ", ".join(f"{error:.3g}" for error in errors))


if __name__ == "__main__":
    check()
