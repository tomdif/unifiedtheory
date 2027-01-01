#!/usr/bin/env python3
"""Finite checks of the actual-predictor algebra; no YM spectral claim."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import math
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def mul(a, b):
    a, b = np.broadcast_arrays(a, b)
    out = np.empty_like(a)
    out[..., 0] = a[..., 0] * b[..., 0] - np.sum(a[..., 1:] * b[..., 1:], axis=-1)
    out[..., 1:] = (a[..., :1] * b[..., 1:] + b[..., :1] * a[..., 1:]
                    + np.cross(a[..., 1:], b[..., 1:]))
    return out


def inv(q):
    out = q.copy()
    out[..., 1:] *= -1
    return out


def expq(v):
    n = np.linalg.norm(v, axis=-1)
    return np.concatenate([np.cos(n)[..., None], np.sinc(n / np.pi)[..., None] * v], axis=-1)


def one(shape=()):
    out = np.zeros((*shape, 4))
    out[..., 0] = 1
    return out


def weights(L, J):
    counts = Counter({0: 1})
    for _ in range(J):
        nxt = Counter()
        for x, n in counts.items():
            for z in range(-(L // 2), L // 2 + 1):
                nxt[x + z] += n
        counts = nxt
    assert sum(counts.values()) == L**J
    return {x: Fraction(n, L**J) for x, n in counts.items()}


def direct_cochain_case(L, J):
    w = weights(L, J)
    left, right = defaultdict(Fraction), defaultdict(Fraction)

    def add(d, pos, mu, c):
        d[(*pos, mu)] += c

    for (x, wx), (y, wy) in product(w.items(), repeat=2):
        c = wx * wy
        for r in range(L):
            add(left, (x+r, y), 0, c)
            add(left, (x+L, y+r), 1, c)
            add(left, (x+r, y+L), 0, -c)
            add(left, (x, y+r), 1, -c)
        for u, v in product(range(L), repeat=2):
            add(right, (x+u, y+v), 0, c)
            add(right, (x+u+1, y+v), 1, c)
            add(right, (x+u, y+v+1), 0, -c)
            add(right, (x+u, y+v), 1, -c)
    left = {k: v for k, v in left.items() if v}
    right = {k: v for k, v in right.items() if v}
    assert left == right
    return {"kind": "exact_weighted_stokes", "L": L, "J": J,
            "nonzero_edge_coefficients": len(left), "status": "PASS"}


def nonlinear_case(eps, seed):
    L, J = 3, 4
    w1 = weights(L, J)
    pts = np.array(list(product(sorted(w1), repeat=4)), dtype=float)
    w = np.array([float(math.prod(w1[int(t)] for t in x)) for x in pts])
    assert abs(np.sum(w) - 1) < 1e-14
    rng = np.random.default_rng(seed)
    a_matrix = rng.uniform(-0.7, 0.7, (4, 3, 4))
    a_phase = rng.uniform(-1, 1, (4, 3))
    f_matrix = rng.uniform(-0.8, 0.8, (3, 4))
    phase_matrix = rng.uniform(-0.5, 0.5, (3, 4))

    def link(pos, mu):
        a = np.sin(pos @ a_matrix[mu].T + a_phase[mu]) / math.sqrt(3)
        return expq(eps * a)

    def frame(root):
        phase = phase_matrix @ root
        f = (np.sin(pts @ f_matrix.T + phase) - np.sin(phase)) / (2 * math.sqrt(3))
        assert np.max(np.linalg.norm(f, axis=1)) <= 1
        return expq(eps * f)

    origin = np.zeros(4)
    mu, nu = np.eye(4)[0], np.eye(4)[1]
    roots = [origin, L*mu, L*nu, L*(mu+nu)]
    frames = [frame(x) for x in roots]
    phis = [np.sum(w[:, None] * h[:, 1:], axis=0) for h in frames]
    gauges = [np.r_[1., -phi] / math.sqrt(1 + np.dot(phi, phi)) for phi in phis]
    edges = [(0, 1, 0), (1, 3, 1), (2, 3, 0), (0, 2, 1)]
    Q, Qhat, W = [], [], []
    max_link_error = 0.
    noncommutator = 0.
    s = 5 * eps  # supplied frames obey H_test=1, links obey chord<=eps
    for start, end, axis in edges:
        path = one((len(pts),))
        linear = np.zeros((len(pts), 3))
        letters = []
        for r in range(L):
            letter = link(roots[start] + pts + r*np.eye(4)[axis], axis)
            assert np.max(np.linalg.norm(letter-one(), axis=1)) <= eps*(1+1e-10)
            path = mul(path, letter)
            linear += letter[:, 1:]
            letters.append(letter)
        noncommutator = max(noncommutator, float(np.max(np.linalg.norm(
            mul(letters[0], letters[1])-mul(letters[1], letters[0]), axis=1))))
        connectors = mul(mul(frames[start], path), inv(frames[end]))
        z = np.sum(w[:, None] * connectors, axis=0)
        q = z / np.linalg.norm(z)
        qhat = mul(mul(gauges[start], q), inv(gauges[end]))
        linear_average = np.sum(w[:, None]*linear, axis=0)
        error = np.linalg.norm(qhat-expq(linear_average))
        assert error <= 5*s*s
        max_link_error = max(max_link_error, float(error))
        Q.append(q); Qhat.append(qhat); W.append(linear_average)
    assert noncommutator > 1e-3 * eps**2

    def plaquette(arr):
        return mul(mul(mul(arr[0], arr[1]), inv(arr[2])), inv(arr[3]))

    raw, transformed = plaquette(Q), plaquette(Qhat)
    assert np.linalg.norm(transformed-mul(mul(gauges[0], raw), inv(gauges[0]))) < 1e-13
    curl = W[0]+W[1]-W[2]-W[3]
    # Independently sum every fine additive curl in the full L by L square.
    stokes = np.zeros(3)
    for u, v in product(range(L), repeat=2):
        x = pts + u*mu+v*nu
        pla = (link(x, 0)[:, 1:]+link(x+mu, 1)[:, 1:]
               -link(x+nu, 0)[:, 1:]-link(x, 1)[:, 1:])
        stokes += np.sum(w[:, None]*pla, axis=0)
    assert np.linalg.norm(stokes-curl) < 2e-14
    p_error = np.linalg.norm(transformed-expq(curl))
    price = 0.5*np.dot(raw-one(), raw-one())
    price_error = abs(price-0.5*np.dot(curl, curl))
    assert p_error <= 36*s*s
    assert price_error <= 192*s**3
    return {"kind": "noncommuting_best_predictor_word", "epsilon": eps,
            "seed": seed, "weighted_points": len(pts),
            "scope": "universal small-frame algebra, supplied frames are not optimized",
            "max_link_error": max_link_error, "plaquette_error": float(p_error),
            "quadratic_price_error": float(price_error),
            "noncommutator": noncommutator, "status": "PASS"}


def symbol_case(k, L=3, J=4):
    w = weights(L, J)
    what = math.prod(sum(float(v)*np.exp(1j*q*x) for x, v in w.items()) for q in k)
    D = [sum(np.exp(1j*r*q) for r in range(L)) for q in k]
    # Three independent colors: a genuinely vector-valued transverse input.
    A = np.array([[1+2j, 3-1j, -2j], [2-1j, 1+4j, 3],
                  [-1j, 2, 5+1j], [1, -3j, 2+2j]])
    W = np.array([what*D[mu]*A[mu] for mu in range(4)])
    max_error = 0.
    for mu in range(4):
        for nu in range(mu+1, 4):
            coarse = ((1-np.exp(1j*L*k[nu]))*W[mu]
                      +(np.exp(1j*L*k[mu])-1)*W[nu])
            fine = ((1-np.exp(1j*k[nu]))*A[mu]
                    +(np.exp(1j*k[mu])-1)*A[nu])
            error = np.linalg.norm(coarse-what*D[mu]*D[nu]*fine)
            max_error = max(max_error, float(error))
    assert max_error < 3e-13
    low = all(abs(q)<math.pi/L for q in k)
    if low:
        assert abs(what) > 0 and all(abs(x)>0 for x in D)
    return {"kind": "three_color_actual_roll_symbol", "k": k,
            "strict_low_cube": low, "error": max_error, "status": "PASS"}


def strict_band_grid_case():
    L, J, fine_side = 3, 4, 15
    coarse_side = fine_side // L
    indices = list(product(range(-2, 3), repeat=4))
    residues = {tuple(n % coarse_side for n in mode) for mode in indices}
    assert len(residues) == len(indices) == coarse_side**4
    w = weights(L, J)
    lower = L**2 * (2/math.pi)**(4*J+2)
    minimum = float('inf')
    for mode in indices:
        k = [2*math.pi*n/fine_side for n in mode]
        assert all(abs(q)<math.pi/L for q in k)
        what = math.prod(sum(float(v)*np.exp(1j*q*x) for x, v in w.items()) for q in k)
        D = [sum(np.exp(1j*r*q) for r in range(L)) for q in k]
        for mu in range(4):
            for nu in range(mu+1, 4):
                minimum = min(minimum, abs(what*D[mu]*D[nu]))
    assert minimum >= lower
    return {"kind": "strict_band_finite_torus_minimum", "fine_side": fine_side,
            "coarse_side": coarse_side, "nonaliased_modes": len(indices),
            "all_six_curl_orientations_minimum": minimum,
            "proved_analytic_lower_bound": lower, "status": "PASS"}


def main():
    cases = [direct_cochain_case(3, 4), direct_cochain_case(5, 4)]
    cases += [nonlinear_case(eps, seed) for eps, seed in [(1e-3, 101), (5e-4, 202), (1e-4, 303)]]
    cases += [symbol_case(k) for k in [[.1, .3, -.7, .2], [.9, -.8, .7, -.6],
                                     [2*math.pi/3, .2, 0, -.1]]]
    cases.append(strict_band_grid_case())
    out = {"status": "PASS", "high_level_checks": len(cases), "cases": cases,
           "mass_gap_proved": False, "actual_minimizing_frames_numerically_solved": False,
           "noncommuting_uniform_remainder_proof": "analytical note; finite checks corroborate word algebra"}
    path = ROOT/'tmp/ym-noncommuting-predictor-linearization-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({"status": out['status'], "checks": len(cases), "output": str(path)}, indent=2))


if __name__ == '__main__':
    main()
