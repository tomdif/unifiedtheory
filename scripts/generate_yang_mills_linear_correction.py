#!/usr/bin/env python3
"""Untrusted floating generator for the fully two-dimensional correction audit."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import time
import numpy as np
from scipy.integrate import solve_ivp

ROOT = Path(__file__).resolve().parents[1]


def initial(n):
    a = np.zeros((2, 2*n+1, 2*n+1, 3), complex)
    a[0, n, n, 0] = .2
    a[1, n, n, 1] = .17
    for sign in (-1, 1):
        a[0, n+sign, n, 0] = .005
        a[0, n+sign, n, 2] = -.003j*sign
        a[1, n+sign, n, 0] = .0025
        a[0, n, n+sign, 1] = .004
        a[1, n, n+sign, 2] = -.0035j*sign
        a[1, n+sign, n+sign, 0] = .002
    return a


def field(a, m):
    n = (a.shape[1]-1)//2
    padded = np.zeros((2, m, m, 3), complex)
    for k in range(-n, n+1):
        for l in range(-n, n+1):
            padded[:, k % m, l % m, :] = a[:, k+n, l+n, :]
    return (np.fft.ifft2(padded, axes=(1, 2))*m*m).real


def project(v, n):
    m = v.shape[1]
    coefficients = np.fft.fft2(v, axes=(1, 2))/(m*m)
    indices = np.arange(-n, n+1) % m
    return coefficients[:, indices[:, None], indices[None, :], :]


def derivative(v, axis):
    # v has shape (m,m,3), axis 0 or 1.
    m = v.shape[0]
    frequencies = np.fft.fftfreq(m)*m
    multiplier = frequencies[:, None, None] if axis == 0 else frequencies[None, :, None]
    return np.fft.ifft2(1j*multiplier*np.fft.fft2(v, axes=(0, 1)), axes=(0, 1)).real


def bracket(a, b):
    return 2*np.cross(a, b)


def covariant(v, w, axis):
    return derivative(w, axis)+bracket(v[axis], w)


def geometry(v):
    curvature = derivative(v[1], 0)-derivative(v[0], 1)+bracket(v[0], v[1])
    return curvature, np.stack([-covariant(v, curvature, 1), covariant(v, curvature, 0)])


def linear(v, z, curvature):
    out = np.stack([sum((covariant(v, covariant(v, z[i], j), j) for j in range(2)))
                    for i in range(2)])
    out[0] -= 2*bracket(z[1], curvature)
    out[1] += 2*bracket(z[0], curvature)
    return out


def encode(a, exact_initial=False, denominator=10**14):
    n = (a.shape[1]-1)//2
    out = {}
    for k in range(-n, n+1):
        for l in range(-n, n+1):
            if (k, l) < (0, 0):
                continue
            pair = []
            for i in range(2):
                vector = []
                for j in range(3):
                    value = (a[i, n+k, n+l, j]+a[i, n-k, n-l, j].conjugate())/2
                    convert = ((lambda x: F(str(float(x)))) if exact_initial
                               else (lambda x: F(round(x*denominator), denominator)))
                    vector.append([str(convert(value.real)), str(convert(value.imag))])
                pair.append(vector)
            out[f'{k},{l}'] = pair
            if (k, l) != (0, 0):
                out[f'{-k},{-l}'] = [[[re, str(-F(im))] for re, im in v] for v in pair]
    return out


def decode(raw, n):
    a = np.zeros((2, 2*n+1, 2*n+1, 3), complex)
    for key, pair in raw.items():
        k, l = map(int, key.split(','))
        for i in range(2):
            for j in range(3):
                re, im = pair[i][j]
                a[i, n+k, n+l, j] = complex(float(F(re)), float(F(im)))
    return a


def base_solution(n):
    a = initial(n)
    m = 6*n+3
    solution = solve_ivp(lambda t, y: project(geometry(field(y.reshape(a.shape), m))[1], n).ravel(),
                         (0, .1), a.ravel(), method='DOP853', rtol=2e-12, atol=2e-14,
                         dense_output=True)
    if not solution.success:
        raise RuntimeError(solution.message)
    return a.shape, solution


def make_candidate(n, steps, nc, solution, shape):
    start = time.perf_counter()
    times = [F(j, 10*steps) for j in range(steps+1)]
    nodes = [encode(solution.sol(float(t)).reshape(shape), denominator=10**12) for t in times]
    nodes[0] = encode(initial(n), exact_initial=True)
    zshape = (2, 2*nc+1, 2*nc+1, 3)
    z = np.zeros(zshape, complex)
    znodes, slopes = [encode(z)], []
    m = 2*(nc+3*n)+1
    for index, (s, t) in enumerate(zip(times, times[1:])):
        duration = float(t-s)
        va, vb = field(decode(nodes[index], n), m), field(decode(nodes[index+1], n), m)
        velocity = (vb-va)/duration
        def rhs(theta, raw):
            v = va+(theta/duration)*(vb-va)
            curvature, gradient = geometry(v)
            residual = velocity-gradient
            return project(linear(v, field(raw.reshape(zshape), m), curvature)-residual, nc).ravel()
        za = z.copy()
        sol = solve_ivp(rhs, (0, duration), za.ravel(), method='DOP853',
                        rtol=2e-11, atol=2e-15)
        if not sol.success:
            raise RuntimeError(sol.message)
        encoded = encode(sol.y[:, -1].reshape(zshape))
        z = decode(encoded, nc)
        slopes.append([encode(rhs(0, za.ravel()).reshape(zshape)),
                       encode(rhs(duration, z.ravel()).reshape(zshape))])
        znodes.append(encoded)
    return {'base_cutoff': n, 'correction_cutoff': nc, 'times': [str(t) for t in times],
            'base_nodes': nodes, 'correction_nodes': znodes, 'correction_slopes': slopes,
            'generation_seconds_diagnostic': time.perf_counter()-start}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps', nargs='+', type=int, default=[8, 32])
    parser.add_argument('--cutoff', type=int, default=1)
    parser.add_argument('--correction-cutoff', type=int, default=3)
    parser.add_argument('--output', type=Path, default=ROOT/'data/yang_mills_linear_correction_candidates.json')
    args = parser.parse_args()
    shape, solution = base_solution(args.cutoff)
    candidates = []
    for steps in args.steps:
        candidates.append(make_candidate(args.cutoff, steps, args.correction_cutoff, solution, shape))
        print('Generated fully 2D candidate:',args.cutoff,steps,args.correction_cutoff,flush=True)
    data = {'coordinates': 'angular_torus_full_2d_su2',
            'initial': encode(initial(args.cutoff), exact_initial=True),
            'base_reconstruction': 'piecewise_affine', 'correction_reconstruction': 'piecewise_cubic_Hermite',
            'generator_status': 'Untrusted floating solver; exact residual verification required',
            'candidates': candidates}
    args.output.write_text(json.dumps(data, indent=2)+'\n')
    print(args.output)


if __name__ == '__main__':
    main()
