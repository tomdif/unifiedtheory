#!/usr/bin/env python3
"""Check the exterior multiplier and variation with their analytic series tail."""

from cmath import exp
from math import cos, cosh, fsum, hypot, pi, sinh


def check_samples(bandwidth, radius, count):
    scale = bandwidth * radius
    distances = [hypot(radius, n * pi / bandwidth) for n in range(count + 1)]
    weights = [sinh(scale) / scale]
    for n in range(1, count + 1):
        sign = -1 if n % 2 else 1
        weights.append(2 * sign * scale * sinh(scale) / (scale**2 + (n * pi)**2))
    tail_bound = 2 * scale * sinh(scale) / (pi**2 * count)
    tolerance = tail_bound + 2e-12 * cosh(scale)
    assert abs(fsum(abs(w) for w in weights) - cosh(scale)) <= tolerance
    assert abs(fsum(weights) - 1) <= tolerance

    frequencies = [-1, -0.999, -0.73, -0.073, 0, 0.17, 0.5, 0.92, 1]
    phases = [-1.24, 0.0, 0.71]
    for fraction in frequencies:
        momentum = bandwidth * fraction
        for phase in phases:
            # Evaluate the translated complex wave on both exterior points.
            samples = [
                w * (exp(1j * (phase - momentum * x)) + exp(1j * (phase + momentum * x))) / 2
                for w, x in zip(weights, distances)
            ]
            recovered = complex(fsum(z.real for z in samples), fsum(z.imag for z in samples))
            assert abs(recovered - exp(1j * phase)) <= tolerance

    # These frequencies and phases have no common reflection symmetry.
    mixture = [(0.41, 0.65 + 0.42j), (-0.87, -0.81j), (0.94, 0.75 - 0.17j)]
    value = sum(amplitude for _, amplitude in mixture)
    recovered = sum(
        amplitude * fsum(w * cos(freq * bandwidth * x) for w, x in zip(weights, distances))
        for freq, amplitude in mixture
    )
    assert abs(recovered - value) <= tolerance * sum(abs(a) for _, a in mixture)
    return len(frequencies) * len(phases) + 1


if __name__ == "__main__":
    cases = sum(check_samples(b, r, 8192) for b, r in [(0.3, 0.5), (1.7, 1), (2.2, 2)])
    print(f"PASS: {cases} phase and mixture tests plus signed mass and variation at three scales")
