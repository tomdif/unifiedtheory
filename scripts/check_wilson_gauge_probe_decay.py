"""Finite tests for WILSON_GAUGE_PROBE_DECAY.md. No simulation of a mass gap."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import math
import os

import numpy as np
from check_wilson_noisy_bands import conjugate, qmul
from check_wilson_paired_probe_decay import add, dot, times, word


def unit(i):
    v = (1 + i % 5, (3*i+2) % 11 - 4, (2*i+3) % 13 - 6)
    s = dot(v, v)
    return tuple(F(x, 1+s) for x in (1-s, *(2*w for w in v)))


def adj(q, v):
    return word((q, v, conjugate(q)))


def cross(v, w):
    return (0, *qmul(v, w)[1:])


def jet_mul(left, right):
    a, b, c = left
    u, v, w = right
    return (qmul(a, u), add(qmul(b, u), qmul(a, v)),
            add(qmul(c, u), times(2, qmul(b, v)), qmul(a, w)))


def face_second_derivatives():
    # Compose value, first and second derivative directly, then compare
    # with transport of four generators to a common base.
    one, zero = (1, 0, 0, 0), (0, 0, 0, 0)
    count = nonzero = 0
    for n in range(192):
        u = [unit(4*n+i) for i in range(4)]
        v = [(0, 1+i, (n+3*i) % 7 - 3, (n*i+2) % 5 - 2) for i in range(4)]
        jet = (one, zero, zero)
        for i in range(4):
            term = (u[i], qmul(v[i], u[i]), times(-dot(v[i], v[i]), u[i]))
            jet = jet_mul(jet, tuple(map(conjugate, term)) if i >= 2 else term)
        p, dp, ddp = jet
        a = (v[0], adj(u[0], v[1]), times(-1, adj(qmul(p, u[3]), v[2])),
             times(-1, adj(p, v[3])))
        total = add(*a)
        signed = add(*(cross(a[i], a[j]) for j in range(4) for i in range(j)))
        dd = add(times(-dot(total, total), one), times(2, signed))
        assert qmul(dp, conjugate(p)) == total
        assert qmul(ddp, conjugate(p)) == dd
        assert dot(dp, dp) + dot(add(p, times(-1, one)), ddp) == -ddp[0]
        assert dot(add(p, times(-1, one)), ddp) == dot(add(one, times(-1, conjugate(p))), dd)
        nonzero += dot(p, signed) != 0
        count += 1
    assert nonzero > 180
    return {"rational_plaquettes": count, "nonzero_curvature_pairings": nonzero}


def covariant_shifts():
    # Exact scalar products on a periodic 2^4 torus, including all
    # adjoints. The two directions on a doubled edge carry different links.
    sites = list(product(range(2), repeat=4))
    idx = {s: i for i, s in enumerate(sites)}

    def move(s, mu):
        return tuple(x ^ int(i == mu) for i, x in enumerate(s))

    def inner(v, w):
        return sum(dot(x, y) for x, y in zip(v, w))

    def minus(v, w):
        return [add(x, times(-1, y)) for x, y in zip(v, w)]

    count = 0
    for n in range(5):
        u = [[unit(100*n+4*i+mu) for i in range(16)] for mu in range(4)]
        v = [[(0, i+mu, n+mu*i, (i*5+mu*7+n) % 13 - 6)
              for i in range(16)] for mu in range(4)]

        def diff(mu, vec, star=False):
            result = []
            for i, s in enumerate(sites):
                j = idx[move(s, mu)]
                link = conjugate(u[mu][j]) if star else u[mu][i]
                result.append(add(adj(link, vec[j]), times(-1, vec[i])))
            return result

        dd = [diff(mu, v[mu], True) for mu in range(4)]
        div = [add(*args) for args in zip(*dd)]
        grad_norm = curl_norm = comm = 0
        for mu, nu in product(range(4), repeat=2):
            x = diff(mu, v[nu])
            assert inner(x, v[mu]) == inner(v[nu], dd[mu])
            grad_norm += inner(x, x)
            if mu < nu:
                c = minus(x, diff(nu, v[mu]))
                curl_norm += inner(c, c)
            z = minus(diff(mu, dd[nu]), diff(nu, x, True))
            comm += inner(v[mu], z)
            count += 1
        assert comm != 0 and curl_norm + inner(div, div) - grad_norm == comm
    return {"nonflat_tori": 5, "ordered_direction_checks": count}


def expq(v):
    s = np.linalg.norm(v)
    return np.array([math.cos(s), *(np.sinc(s/math.pi)*v)])


def mul(a, b):
    return np.array(qmul(a, b))


def gauge_jacobian():
    # Quadratic neighborhood of the clipped potential. Compare a direct
    # central difference in the product of link tangent spaces with the
    # site-volume formula, including the left exponential differential.
    graph = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2)]
    axes = np.eye(4)[1:]
    h = 2e-6
    count = 0
    for n in range(1, 9):
        alpha = 1 + n / 3
        x = np.array([unit(10*n+i) for i in range(5)], dtype=float)
        z = np.array([mul(expq(np.array([1, i-1, n-i])*0.00008), y)
                      for i, y in enumerate(x)])

        def incidence(y):
            d = np.zeros((5, 4, 4, 3))
            for i, (a, b) in enumerate(graph):
                for j, e in enumerate(axes):
                    d[i, :, a, j] = mul(e, y[i])
                    d[i, :, b, j] = -mul(y[i], e)
            return d.reshape(20, 12)

        def site(y):
            return (incidence(y).T @ (y-z).ravel()).reshape(4, 3)

        def transform(y):
            g = [expq(alpha*v) for v in site(y)]
            return np.array([mul(mul(g[a], u), conjugate(g[b]))
                             for u, (a, b) in zip(y, graph)])

        def frame(y):
            a = np.zeros((5, 4, 5, 3))
            for i in range(5):
                for j, e in enumerate(axes):
                    a[i, :, i, j] = mul(e, y[i])
            return a.reshape(20, 15)

        def derivative(f):
            cols = []
            for i in range(5):
                for e in axes:
                    xp, xm = x.copy(), x.copy()
                    xp[i] = mul(expq(h*e[1:]), x[i])
                    xm[i] = mul(expq(-h*e[1:]), x[i])
                    cols.append((f(xp)-f(xm)).ravel()/(2*h))
            return np.stack(cols, axis=1)

        y = transform(x)
        d_trans = frame(y).T @ derivative(transform)
        bmat = np.zeros((12, 12))
        for i, p in enumerate(site(x)):
            g = expq(alpha*p)
            for j, e in enumerate(axes):
                de = (expq(alpha*p+h*e[1:])-expq(alpha*p-h*e[1:]))/(2*h)
                bmat[3*i:3*i+3, 3*i+j] = mul(conjugate(g), de)[1:]
        d = frame(x).T @ incidence(x)
        p = derivative(site)
        m = np.eye(12) + alpha*bmat @ p @ d
        assert np.linalg.eigvalsh((m+m.T)/2)[0] > 0.5
        sign, ld = np.linalg.slogdet(m)
        sign_link, ld_link = np.linalg.slogdet(d_trans)
        assert sign == sign_link == 1 and abs(ld-ld_link) < 1e-7
        assert np.max(np.abs((np.eye(15)-d @ np.linalg.solve(m, alpha*bmat @ p))
                             @ (np.eye(15)+alpha*d @ bmat @ p)-np.eye(15))) < 1e-10
        assert abs(word(x[:3])[0]-word(y[:3])[0]) < 1e-12
        count += 1
    return {"site_dimension": 12, "link_dimension": 15,
            "numerical_differential_checks": count, "log_det_tolerance": "1e-7"}

def powers():
    # Keep exponents rational, with log factors omitted only at strict margins.
    b, amin, amax, alpha = 2000, 999, 2000, 12
    sig, radius, delta, length, tau = -36, -502, -1000, 4, -F(2003, 2)
    eta = 145 - F(amin, 2)
    margins = {}
    for t in (amin, b-alpha, amax):
        q = -F(t, 2)
        m = min(b, t+alpha)
        local = {
            "eta_vs_sigma": sig-eta, "inverse_noise": eta-11*alpha-q,
            "chart": eta-radius, "face_mean": delta-2*radius,
            "smoothed_noise": radius-q+F(alpha, 2),
            "frame_difference": radius-20-2*q, "flat_quadratic": radius-2*alpha-2*eta,
            "curl_error": radius-alpha-delta, "signed_line": tau-delta+F(length, 2),
            "transport_change": tau-length-radius-delta, "midpoint_face": tau-2*radius,
            "auxiliary_line": delta-F(length, 2)-length-2*delta,
            "likelihood_score": -3*alpha-eta, "fourth_derivative": -4*alpha-2*radius,
            "jacobian": t-26*alpha, "wilson_variation": t-b-2*radius,
            "signed_hessian": t-b-tau, "commutator": t-m-delta,
            "absorption": F(t+m, 2)-b-length-delta, "scalar_part": t-b-2*delta,
        }
        for name, margin in local.items():
            assert margin > 0, (name, margin, t)
            margins[name] = min(margins.get(name, margin), margin)
    return {"strict_power_comparisons": 3*len(margins),
            "smallest_margin_in_h": str(min(margins.values())),
            "smallest_margin_terms": [k for k, v in margins.items() if v == min(margins.values())]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    checks = (face_second_derivatives, covariant_shifts, gauge_jacobian, powers)
    result = {f.__name__: f() for f in checks}
    print(json.dumps(result, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("PairedProbeDecay", "GaugeProbeDecay")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
