#!/usr/bin/env python3
"""Independent polynomial/Wick/Hermite audits of the connected coefficient."""
from collections import defaultdict
from functools import lru_cache
import itertools
import json
import math

import numpy as np
import sympy as sp
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import (ROOT, PERMS, jmul, detjet,
    real_fourth_moment, model, covjets, exterior_action)
from probe_yang_mills_pinned_correction import slab_coefficients


def polynomial_words():
    """Expand quaternion products algebraically, without determinant identities."""
    x = sp.symbols('x0:12')
    def mul(a, b):
        return [sp.expand(a[0]*b[0]-sum(a[i]*b[i] for i in range(1, 4))),
                sp.expand(a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2]),
                sp.expand(a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3]),
                sp.expand(a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1])]
    out = [[1, 0, 0, 0]]+[[0]*4 for _ in range(4)]
    for i in range(4):
        v = x[3*i:3*i+3]; s = sum(a*a for a in v)
        terms = [[1, 0, 0, 0], [0, *v], [-s/2, 0, 0, 0],
                 [0, *[-s*a/6 for a in v]], [s*s/24, 0, 0, 0]]
        new = []
        for k in range(5):
            products = [mul(out[j], terms[k-j]) for j in range(k+1)]
            new.append([sp.expand(sum(p[c] for p in products)) for c in range(4)])
        out = new
    a = sp.Matrix(4, 3, x)
    determinant = sp.Matrix.vstack(a[0, :]+a[1, :], a[1, :]+a[2, :], a[2, :]+a[3, :]).det()
    assert sp.expand(out[3][0]+determinant) == 0
    return sp.Poly(out[3][0], *x).terms(), sp.Poly(out[4][0], *x).terms()


def wick_checks(cubic, quartic):
    rng = np.random.default_rng(2026111611)
    rows = []
    for trial in range(6):
        r, m, q = 5, 2, .43
        data = dict(r=r, m=m, q=np.array([q]))
        maps = rng.normal(size=(8, 2*r))/3
        A = rng.normal(size=(m, m)); A = (A+A.T)/2
        B = rng.normal(size=(m, m)); B = (B+B.T)/2
        G = covjets(maps[None], maps[None], A, B, data)[:, 0]
        # Independent expansion of the tilted precision matrix on the
        # independent standard normals, including noncommuting A and B.
        X = np.eye(2*r)[:, :m]
        Y = q*X+math.sqrt(1-q*q)*np.eye(2*r)[:, r:r+m]
        P = X@A@X.T; Q = Y@B@Y.T
        reference = np.array([maps@maps.T, 2*maps@P@maps.T, 2*maps@Q@maps.T,
                              4*maps@(P@Q+Q@P)@maps.T])
        covariance_error = float(np.max(abs(G-reference)))
        assert covariance_error < 2e-14
        @lru_cache(None)
        def moment(indices):
            if not indices:
                return np.array([1., 0., 0., 0.])
            i, rest = indices[0], indices[1:]
            ans = np.zeros(4)
            for position, j in enumerate(rest):
                if i % 3 == j % 3:
                    ans += jmul(G[:, i//3, j//3], moment(rest[:position]+rest[position+1:]))
            return ans
        def expand_indices(powers, offset=0):
            return tuple(i+offset for i, power in enumerate(powers) for _ in range(power))
        brute_fourth = sum((float(c)*moment(expand_indices(p)) for p, c in quartic), np.zeros(4))
        expected_fourth = real_fourth_moment(G[:, None, :4, :4])[:, 0]
        fourth_error = float(np.max(abs(brute_fourth-expected_fourth)))
        assert fourth_error < 5e-13
        brute_sixth = np.zeros(4)
        for p, c in cubic:
            for p2, c2 in cubic:
                indices = tuple(sorted(expand_indices(p)+expand_indices(p2, 12)))
                brute_sixth += float(c*c2)*moment(indices)
        comb = np.array([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]])
        cross = np.array([comb@g[:4, 4:]@comb.T for g in G])
        expected_sixth = 6*detjet(cross)
        sixth_error = float(np.max(abs(brute_sixth-expected_sixth)))
        assert sixth_error < 2e-12
        rows.append(dict(trial=trial, tilted_covariance_error=covariance_error,
                         quaternion_fourth_Wick_error=fourth_error,
                         cubic_product_Wick_error=sixth_error,
                         cached_moments=moment.cache_info().currsize))
    return dict(cubic_monomials=len(cubic), quartic_monomials=len(quartic), cases=rows)


def conditional_checks(cubic):
    """K1 of a radial singlet via noncentral Wick moments of actual word polynomials."""
    rng = np.random.default_rng(2026111614); rows = []
    for trial in range(8):
        r, noises, q = 5, 7, .47
        A = rng.normal(size=(4, r))/3; N = rng.normal(size=(4, noises))/3
        x = rng.normal(size=(r, 3)); means = np.vstack((A@x, q*x[0]))
        noise_map = np.vstack((N, np.eye(noises)[0]*math.sqrt(1-q*q)))
        covariance = noise_map@noise_map.T
        @lru_cache(None)
        def moment(indices):
            if not indices:
                return 1.
            i, rest = indices[0], indices[1:]
            answer = means[i//3, i % 3]*moment(rest)
            for position, j in enumerate(rest):
                if i % 3 == j % 3:
                    answer += covariance[i//3, j//3]*moment(rest[:position]+rest[position+1:])
            return answer
        actual = 0.; vacuum = 0.
        for powers, c in cubic:
            indices = tuple(i for i, power in enumerate(powers) for _ in range(power))
            vacuum += float(c)*moment(indices)
            inserted = sum(moment(tuple(sorted(indices+(12+color, 12+color)))) for color in range(3))
            actual += float(c)*(inserted-3*moment(indices))/math.sqrt(6)
        M = means[:3]+means[1:4]; noise_rows = N[:3, 0]+N[1:, 0]
        f0 = -float(np.linalg.det(M)); Q = 0.
        for row in range(3):
            replaced = M.copy(); replaced[row] = x[0]
            Q -= noise_rows[row]*np.linalg.det(replaced)
        predicted = q*q*(np.sum(x[0]**2)-3)/math.sqrt(6)*f0
        predicted += 2*q*math.sqrt(1-q*q)/math.sqrt(6)*Q
        error = abs(actual-predicted); vacuum_error = abs(vacuum-f0)
        assert error < 3e-13 and vacuum_error < 3e-13
        rows.append(dict(trial=trial, conditional_cubic_source_error=error,
                         conditional_vacuum_source_error=vacuum_error))
    return rows


def pmul(a, b):
    out = defaultdict(float)
    for p, x in a.items():
        for q, y in b.items():
            out[tuple(i+j for i, j in zip(p, q))] += x*y
    return dict(out)


def add(a, b, scale=1.):
    out = defaultdict(float, a)
    for key, value in b.items():
        out[key] += scale*value
    return dict(out)


def determinant_polynomial(indices, r):
    out = {}
    for colors, sign in PERMS:
        powers = [0]*(3*r)
        for mode, color in zip(indices, colors):
            powers[3*mode+color] += 1
        out[tuple(powers)] = sign
    return out


def hermite_expansion(poly):
    out = defaultdict(float)
    for powers, c in poly.items():
        choices = []
        for n in powers:
            choices.append([(n-2*k, math.factorial(n)/(2**k*math.factorial(k)*math.factorial(n-2*k)))
                            for k in range(n//2+1)])
        for selected in itertools.product(*choices):
            out[tuple(i for i, a in selected)] += c*math.prod(a for i, a in selected)
    return dict(out)


def hermite_checks():
    r, m = 5, 2; q = np.array([.45, .45, .31, .24, .17]); rho = q[0]**2
    indices = np.array(list(itertools.combinations(range(r), 3)))
    lookup = {tuple(t):i for i, t in enumerate(indices)}
    rng = np.random.default_rng(2026111612); c = rng.normal(size=len(indices))/4
    dets = [determinant_polynomial(I, r) for I in indices]
    f = {}
    for a, poly in zip(c, dets):
        f = add(f, poly, a)
    eigen = np.prod(q[indices], axis=1)
    vacuum = 6*np.sum(c*c/(1-eigen)); rows = []
    for trial in range(8):
        S = rng.normal(size=(m, m)); S = (S+S.T)/2
        noise = rng.normal(size=len(indices))/5
        noise[np.all(indices >= m, axis=1)] = 0
        polynomial = {tuple([0]*(3*r)):-3*np.trace(S)/math.sqrt(6)}
        for i in range(m):
            for j in range(m):
                for color in range(3):
                    powers = [0]*(3*r); powers[3*i+color] += 1; powers[3*j+color] += 1
                    polynomial = add(polynomial, {tuple(powers):S[i, j]/math.sqrt(6)})
        fs = {p:rho*a for p, a in pmul(polynomial, f).items()}
        factor = 2*q[0]*math.sqrt(1-q[0]**2)/math.sqrt(6)
        for d, poly in zip(noise, dets):
            fs = add(fs, poly, factor*d)
        hermite = hermite_expansion(fs)
        actual_excited = 0.; degrees = set()
        for powers, a in hermite.items():
            if abs(a) < 1e-12:
                continue
            degree = sum(powers); degrees.add(degree)
            weight = math.prod(math.factorial(k) for k in powers)
            ev = math.prod(q[i//3]**power for i, power in enumerate(powers))
            actual_excited += a*a*weight/(rho-ev)
        assert degrees == {3, 5}
        actual = float(np.trace(S@S)*vacuum-actual_excited/rho)
        Lc = exterior_action(S, c, indices, lookup)
        b = 2*rho/math.sqrt(6)*Lc+factor*noise
        expected = float(-4*c@exterior_action(S@S, c/(1-eigen), indices, lookup)-
                         (6/rho)*np.sum(b*b/(rho-eigen)))
        error = abs(actual-expected)
        assert error < 2e-10 and expected <= 0
        rows.append(dict(trial=trial, full_Hermite_resolvent=actual,
                         connected_formula=expected, error=error,
                         Hermite_terms=len(hermite), includes_disconnected_triple=True))
    return rows


def slab_map_checks():
    rng = np.random.default_rng(2026111613); rows = []
    for n in (1, 2, 3):
        data = model(n); d = data['geometry']; r = data['r']; q = data['q']; sigma = data['sigma']
        for trial in range(4):
            normals = rng.normal(size=(data['words'].shape[-1], 3))/5
            u, v, z = data['u']@normals, data['v']@normals, data['z'][:-1]@normals
            original = slab_coefficients(u, v, z, d)
            word_values = data['words']@normals
            triple_values = word_values[:, :3]+word_values[:, 1:]
            cubic = float(data['weights']@np.linalg.det(triple_values))
            x = np.sqrt(sigma)[:, None]*normals[:r]
            y = np.sqrt(sigma)[:, None]*(q[:, None]*normals[:r]+
                                        np.sqrt(1-q*q)[:, None]*normals[r:2*r])
            ground_exponent = np.sum((x*x+y*y)/(4*sigma[:, None]))
            gaussian_error = abs(float(original[2]+ground_exponent-np.sum(normals*normals)/2))
            cubic_error = abs(cubic-original[3])
            assert gaussian_error < 3e-13 and cubic_error < 3e-13
            rows.append(dict(side=n, trial=trial, full_joint_density_error=gaussian_error,
                             full_Wilson_cubic_error=cubic_error))
    return rows


def main():
    with threadpool_limits(limits=1):
        cubic, quartic = polynomial_words()
        checks = dict(status='PASS', quaternion_Wick=wick_checks(cubic, quartic),
                      conditional_source_cases=conditional_checks(cubic),
                      independent_Hermite_cases=hermite_checks(), full_slab_map_cases=slab_map_checks())
    path = ROOT/'tmp/ym-connected-cubic-checks.json'
    path.write_text(json.dumps(checks, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path),
                         cases=6+len(checks['conditional_source_cases'])+
                         len(checks['independent_Hermite_cases'])+len(checks['full_slab_map_cases']))))


if __name__ == '__main__':
    main()
