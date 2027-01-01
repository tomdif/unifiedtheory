#!/usr/bin/env python3
"""A known smooth product with a deliberately coarse time circle.

Only the S^1 Laplacian is discretised. This is a calibration for the
continuum spectral inequality in SMOOTH_SECTORS.md, not a CDT run.
No third-party libraries or downloaded data are required.
"""
import json
from math import ceil, exp, fsum, log2, pi, sin, sqrt


def trace(t, n=None, length=1.0):
    """Scalar heat trace for unit round S^3 times a length-L circle.

    Exponent cutoff 65 for infinite spectra. Keep a full periodic grid
    spectrum for the discrete calculation, including its zero mode.
    """
    cap = ceil(sqrt(65.0 / t + 1.0))
    sphere = fsum(j*j * exp(-t * (j*j - 1)) for j in range(1, cap + 1))
    if n is None:
        top = ceil(length * sqrt(65 / t) / (2*pi))
        circle = 1 + 2*fsum(exp(-t*(2*pi*k/length)**2) for k in range(1, top+1))
    else:
        circle = fsum(exp(-4*t*(n/length)**2 * sin(pi*min(k, n-k)/n)**2)
                      for k in range(n))
    return sphere*circle


def fit(t, x, y, z):
    # Fit F(t) = t^2 Tr(exp(-t Δ)) at t, 2t, 4t to A+B t+C t^2.
    c = fsum([z, -3*y, 2*x]) / (6*t*t)
    b = (y-x)/t - 3*t*c
    return x-t*b-t*t*c, b, c


def score(abc):
    a, b, c = abc
    if a <= 0:
        raise ValueError("heat fit has nonpositive volume")
    return 9*(c - max(0, b)**2/(2*a))


def experiment(t, n=None, length=1.0):
    times = [t, 2*t, 4*t, 8*t]
    traces = [trace(s, n, length) for s in times]
    f = [s*s*k for s, k in zip(times, traces)]
    raw = fit(t, *f[:3])
    later = fit(2*t, *f[1:])
    # A nuisance H/t in F biases A, B, C by terms proportional to
    # t^-1, t^-2, t^-3. Cancel each using two overlapping time triples.
    corrected = [(scale*q-p)/(scale-1)
                 for p, q, scale in zip(raw, later, [2, 4, 8])]
    return dict(n=n, t=t, length=length, d_eff=-2*log2(traces[1]/traces[0]),
                traces=traces, raw_abc=raw, corrected_abc=corrected,
                raw_score=score(raw), corrected_score=score(corrected))


def main():
    # An exact quadratic gives Q = 0 for every circumference.
    for length in [0.5, 1.0, 3.0]:
        a = length/8
        assert abs(score([a, a, a/2])) < 1e-14
    # Negative constant scalar curvature, conformally flat, at the
    # formal threshold with chi=0. This is a coefficient test only.
    assert abs(score([0.5, -1/3, 1/9])-1) < 1e-14
    ns = [2**j for j in (8, 10, 12, 14, 16, 18)]
    c = 1/6
    target = 9/(1024*c**3)
    grid = [experiment(c*n**(-2/3), n) for n in ns]
    continuum = [experiment(row["t"]) for row in grid]
    slower = [experiment(c*n**(-0.5), n) for n in ns]
    last = grid[-1]
    assert abs(last["raw_score"]-target) < 0.002
    assert abs(last["d_eff"]-4) < 0.001
    assert abs(last["corrected_score"]) < 0.001
    assert abs(continuum[-1]["raw_score"]) < 0.001
    assert abs(slower[-1]["raw_score"]) < 0.01
    assert all(row["raw_score"] > 1 for row in grid)
    print(json.dumps(dict(
        control="Unit round S^3 x circle of circumference 1. Only circle discretised.",
        continuum_coefficients=[1/8, 1/8, 1/16], continuum_score=0,
        forbidden_at_or_below_for_periodic_Yamabe_example=1,
        joint_limit_raw=target, joint_limit_corrected=0,
        t_eq_n_to_minus_two_thirds_over_six=grid,
        exact_circle_at_same_times=continuum,
        t_eq_n_to_minus_half_over_six=slower),
        allow_nan=False, indent=2))


if __name__ == "__main__":
    main()
