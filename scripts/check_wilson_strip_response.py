"""Independent quadrature for the two radial identities. This is not a Wilson simulation."""
from fractions import Fraction as F
import json
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import iv


def w(x):
    return 2*iv(1, x)/x if x > 0 else 1.


def rule(k, n):
    # Uniform sphere S^3 projected on its first coordinate has semicircle density.
    ang = np.pi*np.arange(1, n+1)/(n+1)
    sphere = 2*np.sin(ang)**2/(n+1)
    x = np.cos(ang)
    rad, mass = np.polynomial.legendre.leggauss(n)
    xrad = (rad+1)/2
    rad, mass = k*xrad**2, k*mass*xrad
    def green(r):
        # v=log(u/r) avoids evaluating the singular integrand at zero.
        return r*w(r)**2*quad(lambda v: math.exp(-2*v)/w(r*math.exp(v))**2, 0, math.log(k/r),
                              epsabs=1e-13, epsrel=1e-13)[0]
    mass *= np.array([green(r) for r in rad])
    normal = k/2*iv(2, k)/iv(1, k)
    assert abs(mass.sum()-normal) < 3e-12, (k,n,mass.sum()-normal)

    def coefficients(r):
        y = np.exp(r*x)
        return np.column_stack((y, 1/y))/w(r)
    outer = coefficients(k)
    full = np.concatenate([coefficients(r) for r in rad])
    weights = np.outer(mass, sphere).ravel()
    return outer, sphere, full, weights


def compare(prior, rules):
    # The signals are +/- the first unit quaternion. Compute posterior moments
    # using the four probabilities, independently of the radial identities.
    edge, mu, weak, rho = rules
    sx = np.array([1., -1.])
    P = np.array(prior, dtype=float)
    P /= P.sum()
    J = edge @ P @ edge.T
    independent = np.outer(edge @ P.sum(axis=1), edge @ P.sum(axis=0))
    direct = mu @ (J*np.log(J/independent)) @ mu
    J1 = weak @ P @ edge.T
    num = (weak*sx) @ P @ edge.T
    a = ((weak*sx) @ P.sum(axis=1))/(weak @ P.sum(axis=1))
    one = rho @ (J1*(num/J1-a[:, None])**2) @ mu

    twice = 0.
    for offset in range(0, len(weak), 128):
        s = slice(offset, offset+128)
        W = weak[s]
        prob = W @ P @ weak.T
        mean1 = (W*sx) @ P @ weak.T / prob
        mean2 = W @ P @ (weak*sx).T / prob
        cov = (W*sx) @ P @ (weak*sx).T / prob - mean1*mean2
        twice += 2*rho[s] @ (prob*cov**2) @ rho
    return direct, one, twice


def masked_chain():
    # Check the double chain rule for parity, a rare branch, and a mixed table.
    def bit(mask, i):
        return (mask >> i) & 1
    cases = 0
    for mode in range(3):
        w = [int(bit(i, 0)^bit(i, 1) == bit(i, 3)^bit(i, 4)) if mode == 0
             else (10000 if i == 7 else 1) if mode == 1
             else (13*i+7)**3 % 53+1 for i in range(32)]
        p = [F(v, sum(w)) for v in w]
        def entropy(s):
            mass = {}
            for i, pi in enumerate(p):
                mass[i&s] = mass.get(i&s, 0)+pi
            return -math.fsum(float(v)*math.log(float(v)) for v in mass.values() if v)
        # Precompute using every subset.
        H = [entropy(s) for s in range(32)]
        def inc(i, j, u):
            return H[u|i]+H[u|j]-H[u]-H[u|i|j]
        from itertools import permutations
        for A in permutations([1, 2, 4]):
            for C in permutations([8, 16]):
                terms = [inc(i, j, sum(A[:a])+sum(C[:b]))
                         for a, i in enumerate(A) for b, j in enumerate(C)]
                assert min(terms) > -2e-14
                assert abs(sum(terms) - (H[7]+H[24]-H[31])) < 2e-14
                cases += 1
    return cases


def main():
    tables = [[[1, 0], [0, 1]], [[75, 4], [1, 20]], [[2, 3], [6, 9]],
              [[2, 45], [51, 2]], [[99, 0], [0, 1]]]
    rows = []
    for k in [.25, 1., 2., 4.]:
        vals = []
        for n in [24, 40]:
            rules = rule(k, n)
            vals.append(np.array([compare(prior, rules) for prior in tables]))
        errors = np.abs(vals[1][:, :1]-vals[1][:, 1:])
        assert np.max(errors) < 2e-11, errors
        assert np.max(np.abs(vals[0]-vals[1])) < 2e-8
        rows.append({"kappa": k, "diagonal_mi_e10": round(float(vals[1][0, 0])*1e10),
                     "tables": len(tables)})
    print(json.dumps({"orders": [24, 40], "spherical_controls": rows,
                      "absolute_tolerance": "2e-11 at order 40",
                      "prefix_order_controls": masked_chain(),
                      "scope": "Floating point controls on toy signals only."},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
