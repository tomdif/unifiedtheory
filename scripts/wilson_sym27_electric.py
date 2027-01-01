#!/usr/bin/env python3
"""Three weak-box center actions and finite Walsh checks.

The continuum action integrals are enclosed by real ball arithmetic
plus the analytic error estimates in WILSON_SYM27_ACTION_BOUNDS.md.
Finite-n sums and the correlation experiment are numerical checks.
These calculations do not bound an infinite-volume mass.
"""
import os
for var in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
import json
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre, erfc
from flint import arb, arb_series, ctx

ROOT = Path(__file__).resolve().parents[1]
L, DEG, ORDER = 5, 68, 126


def multiplicities(d, l):
    return Counter((sum(x*x for x in p), sum(p[:d]))
                   for p in product(range(-l, l+1), repeat=3))


def ewald_polynomial(d, j, table):
    """Coefficients in t where x=(2j+t) pi/32."""
    pi = arb.pi()
    h = pi/32
    x = arb_series([2*j*h, h])
    val = arb_series([0])
    # Origin is evaluated by the analytic continuation from positive x.
    for (q, s), mult in table.items():
        r0 = pi * arb(q).sqrt()
        z = d*x*x - 2*pi*s*x + pi**2*q
        r = z.sqrt() if q else arb(d).sqrt()*x
        f0 = (-pi*q).exp() - r0*(r0/pi.sqrt()).erfc()
        f = (-z/pi).exp() - r*(r/pi.sqrt()).erfc()
        val += 4*mult*(f0-f)
        if s:
            val += (2*mult*(1+pi*q)*(-pi*q).exp()/(pi**2*q**2)
                    * (1-(2*s*x).cos()))
    if j == 0:
        assert 0 in val[0]
    return [val[k] for k in range(int(j == 0), DEG+1)]


def root_integral(coeff, j):
    """Integrate the square root of a polynomial, with t factored at j=0."""
    rho = arb(3)/2
    c = coeff[0]
    variation = sum(abs(v)*rho**k for k, v in enumerate(coeff[1:], 1))
    assert variation < c, (j, c, variation)
    # On |t|<=rho the polynomial stays in Re z>0.
    bound = (c+variation).sqrt() * rho**(-ORDER-1)/(1-1/rho)
    p = arb_series(coeff).sqrt()
    if j == 0:  # 0..1, times sqrt(t)
        val = sum(2*p[k]/(2*k+3) for k in range(ORDER+1))
    elif j == 8:  # -1..0
        val = sum((-1)**k*p[k]/(k+1) for k in range(ORDER+1))
    else:  # -1..1
        val = sum(2*p[k]/(k+1) for k in range(0, ORDER+1, 2))
    return val + arb(0, 2*bound), variation/c


def enclose(d):
    ctx.prec = 200
    pi = arb.pi()
    table = multiplicities(d, L)
    tail = 520*(L+1)**2*(-pi*(arb(L)+arb(1)/2)**2).exp()
    q = pi/16
    trunc = 10**10 * q**(DEG+1)/(1-q)
    a = arb(0)
    ratios = []
    for j in range(9):
        ctx.cap = DEG+1
        coeff = ewald_polynomial(d, j, table)
        ctx.cap = ORDER+1
        v, ratio = root_integral(coeff, j)
        a += (pi/32)*v
        ratios.append(float(ratio))
    factor = 2*arb(2*d).sqrt()
    err = pi*arb(2*d).sqrt()*(tail+trunc).sqrt()
    result = a*factor + arb(0, err)
    assert result.is_finite() and result.rad() < arb("1e-16"), result
    return result, dict(d=d, groups=len(table),
                        S=result.str(20), V_shell_tail=tail.str(9),
                        V_Taylor_tail=trunc.str(9), S_model_error=err.str(9),
                        max_polynomial_variation_ratio=float(max(ratios)))



def direct_actions(n, order=96):
    # Sum the shifted lattice dispersion on the n^3 grid.
    z, w = roots_legendre(order)
    y = (z+1)/2
    p = np.pi*np.arange(n)/n
    def h(x, d):
        a = [np.sin(p + (x/n if i < d else 0))**2 for i in range(3)]
        q = a[0][:, None, None] + a[1][None, :, None] + a[2][None, None, :]
        return np.sum(2*np.arcsinh(np.sqrt(q)), dtype=np.longdouble)
    v0 = h(0, 0)
    vals = []
    for d in range(1, 4):
        v = np.array([2*n*(h(x, d)-v0) for x in np.pi/2*y**2], dtype=float)
        assert v.min() > 0.
        vals.append(float(np.pi*np.dot(w*y, np.sqrt(2*d*v))))
    return vals


def ewald_numeric(d, side=4, order=80):
    # Independent numerical quadrature without any Taylor expansions.
    z, w = roots_legendre(order)
    y = (z+1)/2
    x = np.pi/2*y**2
    pi = np.pi
    v = np.zeros_like(y)
    def f(r):
        return np.exp(-r*r/pi) - r*erfc(r/np.sqrt(pi))
    for (q, s), mult in multiplicities(d, side).items():
        r = np.sqrt(d*x*x-2*pi*s*x+pi*pi*q)
        v += 4*mult*(f(pi*np.sqrt(q))-f(r))
        if s:
            v += (2*mult*(1+pi*q)*np.exp(-pi*q)/(pi**2*q**2)
                  * (1-np.cos(2*s*x)))
    return float(pi*np.dot(w*y, np.sqrt(2*d*v)))


def bits(g):
    return bin(g).count("1")


def hadamard():
    return np.array([[(-1)**bits(p & g) for p in range(8)] for g in range(8)])


def convolution_test(S):
    """Synthetic example with slab errors larger than the small rates."""
    H = hadamard().tolist()
    def transform(f):
        return [sum(c*x for c, x in zip(row, f)) for row in H]
    N = 6
    ctx.prec = 240
    J = [arb(0)] + [(-N*arb(str(S[bits(g)-1]))).exp() for g in range(1, 8)]
    eps = [sum(J)-x for x in transform(J)]
    assert 0 in eps[0]
    assert 0 in 2*eps[1]-eps[3]-4*(J[3]+J[7])
    assert 0 in 3*eps[1]-3*eps[3]+eps[7]-8*J[7]
    assert 0 < eps[1] < eps[3] < eps[7]
    amp = [(-arb(bits(p)+1)/10**3).exp() for p in range(8)]
    def measurement(r):
        return [a*(-r*e).exp() for a, e in zip(amp, eps)]
    r1, r2 = 24, 500
    logs = [(b/a).log() for a, b in zip(measurement(r1), measurement(r2))]
    recovered = [u/(8*(r2-r1)) for u in transform(logs)]
    rows = []
    for g in range(1, 8):
        rel = recovered[g]/J[g]-1
        assert 0 in rel and abs(rel) < arb("1e-34")
        if g in (1, 3, 7):
            rows.append(dict(d=bits(g), rate=J[g].str(10),
                             relative_error_bound=abs(rel).upper().str(8)))
    return rows


def slack(S):
    return min(S[bits(g)-1]+S[bits(h)-1]-(S[bits(g^h)-1] if g != h else 0)
               for g in range(1, 8) for h in range(1, 8))


def run():
    bounds, S, rows = [], [], []
    for d in range(1, 4):
        s, report = enclose(d)
        bounds.append(s)
        S.append(float(s))
        report["S_double_check"] = ewald_numeric(d)
        assert abs(report["S_double_check"]-S[-1]) < 1.e-11
        rows.append(report)
    delta = slack(bounds)
    assert delta > arb("2.6")
    for i in (1, 2):
        assert bounds[i] > arb(i+1).sqrt()*bounds[0]
        assert bounds[i]/(i+1) < bounds[i-1]/i
    finite = []
    for n in (3, 4, 6, 8, 12, 16, 24, 32):
        s = direct_actions(n)
        assert slack(s) > 0 and s[0] < s[1] < s[2] and s[0] > s[1]/2 > s[2]/3
        finite.append(dict(n=n, S=s, triangle_slack=slack(s),
                           scaled_difference=[n*n*(x-y) for x, y in zip(s, S)]))
    return dict(cutoff=L, potential_degree=DEG, sqrt_degree=ORDER,
                limiting_action=rows, limiting_slack=delta.str(18),
                finite_controls=finite, synthetic_two_clock=convolution_test(S))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    output = json.dumps(run(), indent=2) + "\n"
    if args.save:
        (ROOT/"data"/"wilson_sym27_electric.json").write_text(output)
    print(output, end="")

