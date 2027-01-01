#!/usr/bin/env python3
"""Untrusted floating point candidate generator; run the separate exact verifier.

Integrates the projected gradient by direct Fourier convolution, then defines
a rational piecewise-affine trajectory by rounding the stored coefficients.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp

ROOT = Path(__file__).resolve().parents[1]


def initial_coefficients(n):
    a = np.zeros((2, 2*n+1, 3), dtype=complex)
    a[0, n, 0] = .2
    a[1, n, 1] = .17
    for k in (-1, 1):
        a[0, n+k, 0] = .005
        a[0, n+k, 2] = -.003j*k
        a[1, n+k, 0] = .0025
    return a


def bracket(a, b):
    out = np.zeros((len(a)+len(b)-1, 3), dtype=complex)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += 2*np.cross(v, w)
    return out


def gradient(a, n):
    f = bracket(a[0], a[1])
    f[n:3*n+1] += (1j*np.arange(-n, n+1))[:, None]*a[1]
    g1 = -bracket(a[1], f)
    g2 = bracket(a[0], f)
    g2[n:5*n+1] += (1j*np.arange(-2*n, 2*n+1))[:, None]*f
    return np.stack([g1[2*n:4*n+1], g2[2*n:4*n+1]])


def encode(a, n, initial=False):
    out = {}
    denominator = 10**12
    for k in range(0, n+1):
        pair = []
        for i in range(2):
            vector = []
            for j in range(3):
                # Conjugate symmetrization defines a real exact rational polynomial.
                z = (a[i, n+k, j] + a[i, n-k, j].conjugate())/2
                convert = (lambda x: F(str(float(x)))) if initial else (lambda x: F(round(x*denominator), denominator))
                vector.append([str(convert(z.real)), str(convert(z.imag))])
            pair.append(vector)
        out[str(k)] = pair
        if k:
            out[str(-k)] = [[[re, str(-F(im))] for re, im in vector] for vector in pair]
    return out


def main():
    candidates = []
    for n in (1, 2):
        a = initial_coefficients(n)
        solution = solve_ivp(lambda t, y: gradient(y.reshape(a.shape), n).ravel(),
                             (0, .1), a.ravel(), method='DOP853',
                             rtol=2e-12, atol=2e-14, dense_output=True)
        if not solution.success:
            raise RuntimeError(solution.message)
        for steps in (8, 32):
            times = [F(j, 10*steps) for j in range(steps+1)]
            nodes = [encode(solution.sol(float(t)).reshape(a.shape), n) for t in times]
            nodes[0] = encode(a, n, initial=True)
            candidates.append({'cutoff': n, 'times': [str(t) for t in times], 'nodes': nodes})
    data = {'coordinates': 'angular_torus_x2_independent_su2',
            'initial': encode(initial_coefficients(1), 1, initial=True),
            'generator': 'Direct-convolution projected YM gradient; DOP853; untrusted rounded samples',
            'candidates': candidates}
    path = ROOT/'data/yang_mills_certificate_candidates.json'
    path.write_text(json.dumps(data, indent=2)+'\n')
    print(path)


if __name__ == '__main__':
    main()
