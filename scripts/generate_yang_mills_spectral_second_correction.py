#!/usr/bin/env python3
"""Untrusted high-order second correction, driven by an exactly formed residual."""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time
import numpy as np
from scipy.integrate import solve_ivp
import generate_yang_mills_linear_correction as g
import yang_mills_fourier_2d as a
from yang_mills_integer_convolution import install
from yang_mills_second_correction import reconstruct_first, FIRST

ROOT = Path(__file__).resolve().parents[1]


def physical_coefficients(pair, m):
    degree = max((t for vector in pair for poly in vector for _, _, t in poly), default=0)
    cutoff = max((max(abs(x), abs(y)) for vector in pair for poly in vector for x, y, _ in poly), default=0)
    coefficients = []
    for t in range(degree+1):
        node = np.zeros((2, 2*cutoff+1, 2*cutoff+1, 3), complex)
        for i, vector in enumerate(pair):
            for j, poly in enumerate(vector):
                for (x, y, power), (re, im) in poly.items():
                    if power == t:
                        node[i, x+cutoff, y+cutoff, j] = complex(float(re), float(im))
        coefficients.append(g.field(node, m))
    return coefficients


def polynomial_value(coefficients, theta):
    value = np.zeros_like(coefficients[0])
    for c in reversed(coefficients):
        value = value*theta+c
    return value


def main():
    install()
    base = json.loads(FIRST.read_text())['candidates'][0]
    times = list(map(F, base['times']))
    nw, degree = 7, 10
    m = 2*(2*base['correction_cutoff']+nw)+1
    shape = (2, 2*nw+1, 2*nw+1, 3)
    w = np.zeros(shape, complex)
    encode = lambda x: g.encode(x, denominator=10**22)
    nodes, samples = [encode(w)], []
    evaluations = 0
    start = time.perf_counter()
    for index in range(len(times)-1):
        u, psi, duration = reconstruct_first(base, index)
        curvature, gradient = a.geometry(u)
        ut = [[a.dt(p, duration) for p in vector] for vector in u]
        residual = a.pair_add(ut, a.pair_scale(gradient, -1),
                              a.pair_scale([a.covariant(u, psi, i) for i in range(2)], -1))
        uc = physical_coefficients(u, m)
        pc = physical_coefficients([psi, [{} for _ in range(3)]], m)
        rc = physical_coefficients(residual, m)
        def rhs(t, raw):
            theta = t/float(duration)
            uf = polynomial_value(uc, theta)
            pf = polynomial_value(pc, theta)[0]
            rf = polynomial_value(rc, theta)
            wf = g.field(raw.reshape(shape), m)
            answer = g.linear(uf, wf, g.geometry(uf)[0])-np.stack([g.bracket(pf, wf[i]) for i in range(2)])-rf
            return g.project(answer, nw).ravel()
        sol = solve_ivp(rhs, (0, float(duration)), w.ravel(), method='DOP853',
                        rtol=2e-13, atol=2e-22, dense_output=True)
        if not sol.success:
            raise RuntimeError(sol.message)
        values = [encode(sol.sol(float(duration)*j/degree).reshape(shape)) for j in range(degree+1)]
        values[0] = nodes[-1]
        nodes.append(values[-1])
        samples.append(values)
        w = g.decode(nodes[-1], nw)
        evaluations += sol.nfev
        print('Generated degree-10 second correction:', index+1, '/', len(times)-1, flush=True)
    output = {'first_candidate_sha256': hashlib.sha256(FIRST.read_bytes()).hexdigest(),
              'first_candidate_index': 0, 'cutoff': nw, 'nodes': nodes,
              'interpolation_nodes': [str(F(j, degree)) for j in range(degree+1)],
              'segment_samples': samples, 'rhs_evaluations_diagnostic': evaluations,
              'generation_seconds_diagnostic': time.perf_counter()-start,
              'status': 'Untrusted floating generator; full rational verification required'}
    (ROOT/'data/yang_mills_spectral_second_candidates.json').write_text(json.dumps(output, indent=2)+'\n')


if __name__ == '__main__':
    main()
