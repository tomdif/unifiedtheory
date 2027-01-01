#!/usr/bin/env python3
"""Exact local contractible-loop check of the pointwise mixed-Bochner route."""
import itertools
import json
from collections import defaultdict

import numpy as np
import sympy as s

from probe_yang_mills_staple_gap import plaquette_jet


def mul(a, b):
    return tuple(s.expand(v) for v in (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]))


def inv(q):
    return q[0], -q[1], -q[2], -q[3]


def product(values):
    out = (s.S.One, s.S.Zero, s.S.Zero, s.S.Zero)
    for v in values:
        out = mul(out, v)
    return out


def exact_jet(values):
    factors = [values[0], values[1], inv(values[2]), inv(values[3])]
    r = s.simplify(product(factors)[0])
    derivatives = []
    for i, q in enumerate(values):
        entries = []
        for color in range(3):
            unit = tuple(s.S.One if j == color+1 else s.S.Zero for j in range(4))
            entries.append(mul(unit, q) if i < 2 else
                           tuple(-v for v in mul(inv(q), unit)))
        derivatives.append(entries)
    g, H = s.zeros(12, 1), s.zeros(12, 12)
    for i in range(4):
        for a in range(3):
            word = factors.copy()
            word[i] = derivatives[i][a]
            g[3*i+a] = s.simplify(product(word)[0])
            H[3*i+a, 3*i+a] = -r
        for j in range(i+1, 4):
            for a in range(3):
                for b in range(3):
                    word = factors.copy()
                    word[i], word[j] = derivatives[i][a], derivatives[j][b]
                    value = s.simplify(product(word)[0])
                    H[3*i+a, 3*j+b] = H[3*j+b, 3*i+a] = value
    return r, g, H


def main():
    root2 = s.sqrt(2)/2
    field = [(root2, root2, 0, 0), (root2, 0, root2, 0),
             (s.sqrt(3)/2, 0, 0, s.Rational(1, 2)), (1, 0, 0, 0)]
    zero = (0, 0, 0, 0)
    units = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    terms = defaultdict(list)
    kernel = defaultdict(lambda: s.zeros(3, 3))
    force = [s.zeros(3, 1) for _ in range(4)]
    max_error = 0.
    for a, b in itertools.combinations(range(4), 2):
        edges = [(zero, a), (units[a], b), (units[b], a), (zero, b)]
        values = [field[a], field[b], field[a], field[b]]
        r, g, H = exact_jet(values)
        nr, ng, nH = plaquette_jet(np.array(values, dtype=float))
        max_error = max(max_error, abs(float(r)-nr),
                        float(np.max(np.abs(np.array(g, dtype=float).ravel()-ng))),
                        float(np.max(np.abs(np.array(H, dtype=float)-nH))))
        sign = 1 if (a, b) == (0, 2) else -1 if (a, b) == (1, 2) else 0
        if sign:
            assert r == s.Rational(3, 4)
        for i, (x, axis) in enumerate(edges):
            gi = g[3*i:3*i+3, :]
            force[axis] -= gi
            if sign:
                terms[axis].append((x, sign*gi))
            for j, (y, other) in enumerate(edges):
                d = tuple(y[k]-x[k] for k in range(4))
                kernel[axis, other, d] -= H[3*i:3*i+3, 3*j:3*j+3]
    assert max_error < 3e-14
    diagonal = [s.Rational(9, 2), s.Rational(9, 2), 5, 6]
    for a in range(4):
        assert s.simplify(kernel[a, a, zero]-diagonal[a]*s.eye(3)) == s.zeros(3, 3)
    forces = [s.simplify((v.T*v)[0]) for v in force]
    assert forces == [s.Rational(9, 4), s.Rational(9, 4), 3, 0]

    R = s.symbols('R', positive=True, integer=True)
    def overlap(d):
        assert max(abs(v) for v in d) <= 2
        return s.prod(R-abs(v) for v in d)  # Valid for R>=2.
    gamma = []
    for a in range(4):
        total = 0
        for x, g in terms[a]:
            for y, h in terms[a]:
                d = tuple(x[j]-y[j] for j in range(4))
                total += s.simplify((g.T*h)[0])*overlap(d)
        gamma.append(s.expand(total))
    full_hessian = 0
    for (a, b, d), block in kernel.items():
        for x, g in terms[a]:
            for y, h in terms[b]:
                coefficient = s.simplify((g.T*block*h)[0])
                if coefficient:
                    shift = tuple(x[j]-y[j]+d[j] for j in range(4))
                    full_hessian += coefficient*overlap(shift)
    full_hessian = s.expand(full_hessian)
    G = s.expand(sum(gamma))
    assert G == R**4/2+3*R**3-3*R**2/8
    assert gamma[0] == gamma[1] == R**4/4+5*R**3/8
    assert gamma[2] == 7*R**3/4-3*R**2/8
    mixed = s.Rational(123, 2)*R**4
    bound = s.expand(full_hessian+(gamma[0]+gamma[1])/4+gamma[2]/3)
    assert all(v.is_Rational for v in s.Poly(full_hessian, R).all_coeffs())
    certificate = s.factor(((mixed+3*G+1000*bound)/G).subs(R, 16))
    assert certificate < -300
    print(json.dumps(dict(
        status='passed', ambient_side_requirement='N>=R+4, R>=2',
        exact_gradient_polynomial=str(G),
        exact_gradient_by_direction=[str(v) for v in gamma],
        exact_action_hessian_polynomial=str(full_hessian),
        exact_mixed_observable_hessian_polynomial=str(mixed),
        certified_field_plus_offdiagonal_upper_polynomial=str(bound),
        exact_supported_force_squares=[str(v) for v in forces],
        R16_beta1000_pointwise_upper_certificate=str(certificate),
        certificate_float=float(certificate), independent_jet_max_error=max_error,
        actual_Wilson_local_observable=True, uses_winding_loops=False,
        integrated_coercivity_refuted=False, physical_mass_gap_refuted=False,
        lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
