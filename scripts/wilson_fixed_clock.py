"""Exact time-stencil and finite transfer checks for WILSON_FIXED_CLOCK.md."""
import argparse
from fractions import Fraction as F
import itertools
import json
from math import comb, factorial, prod
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("These checks require Python assertions")

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_fixed_clock.json'


def stencil(n):
    assert n >= 1
    nodes = [0, 1] + [4*j*j for j in range(1, n)]
    weights = {a: prod(F(b, b-a) for b in nodes if b != a and b != 0)
               for a in nodes if a != 0}
    # Normalize the divided difference to give the zeroth node weight one.
    w = {0: F(1), **{a: -v for a, v in weights.items()}}
    return w


def verify_stencil(n):
    w = stencil(n)
    m = max(w)
    for j in range(1, n):
        a = 4*j*j
        assert w[a] == F(2*(-1)**j * factorial(n-1)**2,
                         (1-a)*factorial(n-1-j)*factorial(n-1+j))
    assert sum(map(abs, w.values())) <= 4
    assert all(sum(c * a**k for a, c in w.items()) == 0 for k in range(n))
    assert sum(c * a**n for a, c in w.items()) != 0
    # Exact quotient by (1-z)^n. Each division is a prefix sum.
    v = [w.get(i, F(0))/4 for i in range(m+1)]
    for _ in range(n):
        v = list(itertools.accumulate(v))
        assert v.pop() == 0
    qnorm = sum(map(abs, v))
    assert qnorm <= comb(m+n, n) <= (14*n)**n
    assert sum(c*F(1, 6)**a for a, c in w.items())/4 >= F(1, 8)
    return dict(order=n, radius=m, node_count=len(w),
                normalized_absolute_sum=str(sum(map(abs, w.values()))/4),
                quotient_absolute_sum=str(qnorm))


def midpoint(n, dimension):
    # Compare the two sums on an actual product of finite cyclic groups.
    w = stencil(n)
    length = 4*max(w)+5
    coefficients = {}
    for selection in itertools.product(w, repeat=dimension):
        coefficients[selection] = prod(w[a] for a in selection)
    den = prod(set(c.denominator for c in coefficients.values()))
    weights = {p: int(c*den) for p, c in coefficients.items()}
    group = list(itertools.product(range(length), repeat=dimension))

    def shift(p, h, k):
        return tuple((a+k*b) % length for a, b in zip(p, h))

    norm = 0
    for r in range(2):
        f = {p: ((i+1)**(r+2) + 31*i + 17*r) % 47 - 23 for i, p in enumerate(group)}
        left = sum(sum(c*f[shift(p, a, 2)] for a, c in weights.items())**2 for p in group)
        corr = {}
        for i, wi in weights.items():
            for j, wj in weights.items():
                s = shift(i, j, -1)
                corr[s] = corr.get(s, 0) + wi*wj
        right = sum(c*sum(f[shift(p, a, 1)]*f[shift(p, a, -1)] for p in group)
                    for a, c in corr.items())
        assert left == right and left > 0
        norm += left
    return dict(order=n, dimension=dimension, size=len(group), squared_sum=str(F(norm, den**2)))


def transfer(n, beta):
    # A nontrivial two-spin test. Time is discrete and the spectrum is signed
    # after taking energy differences on a finite ring.
    x = np.array(list(itertools.product((-1, 1), repeat=2)), dtype=float)
    potential = x[:, 0]*x[:, 1]
    k = np.exp(beta*(x@x.T + .5*(potential[:, None]+potential[None, :])))
    lam, basis = np.linalg.eigh(k)
    lam /= lam[-1]
    assert lam[0] > 0
    k /= np.linalg.eigvalsh(k)[-1]
    op = np.diag(x[:, 0] * .75 + x[:, 1] * .25)
    w = {a: float(c)/4 for a, c in stencil(n).items()}
    q, period = 3, 8*max(w)+16
    ticks = {q+2*(i+j) for i, j in itertools.product(w, repeat=2)}
    power = lambda t: np.linalg.matrix_power(k, t)
    z = np.trace(power(period))
    g = {t: np.trace(op@power(t)@op@power(period-t))/z for t in ticks}
    direct = sum(c*d*g[q+2*(a+b)] for a, c in w.items() for b, d in w.items())
    rho = (basis.T@op@basis)**2/z
    spectral = 0.
    band = 0.
    for i, j in itertools.product(range(4), repeat=2):
        y, z0 = lam[i], lam[j]
        # Split both powers about q so no growing exponential is formed.
        term = sum(c*y**(2*a)*z0**((period-q)/2-2*a) for a, c in w.items())
        spectral += rho[i, j] * y**q * term**2
        if (y/z0)**2 <= 1/6:
            band += rho[i, j] * y**q * z0**(period-q)
    assert abs(spectral-direct) < 1e-12 and direct > 0
    assert spectral+1e-15 >= band/64
    return dict(beta=beta, order=n, clock=q, period=period,
                filtered=round(direct, 12), band_lower=round(band/64, 12))


def binary_arcs(bits):
    # One shared list of arcs, including all dyadic center values at once.
    den = 2**bits
    lengths = [den >> k for k in range(1, bits+1)] + [1]
    assert sum(lengths) == den
    for a in range(den+1):
        choices = [1 if a & width else -1 for width in lengths[:-1]] + [-1]
        if a == den:
            choices = [1]*len(lengths)
        assert sum(q*r for q, r in zip(lengths, choices)) == 2*a-den
    return dict(bits=bits, centers=den+1, arcs=bits+1)


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--write', action='store_true')
    opts = arg.parse_args()
    output = dict(
        scope="Exact stencil, midpoint and arc arithmetic. Two-spin spectral consistency only.",
        stencils=[verify_stencil(n) for n in (*range(1, 13), 16, 20, 24, 32)],
        midpoints=[midpoint(n, k) for n, k in ((2, 1), (4, 1), (2, 2), (3, 2))],
        transfer=[transfer(n, beta) for n in range(1, 6) for beta in (.2, .57, 1.1)],
        arcs=[binary_arcs(k) for k in (2, 4, 8, 12, 16)])
    record = json.dumps(output, indent=2, sort_keys=True, allow_nan=False) + '\n'
    if opts.write:
        OUTPUT.write_text(record)
    print(record, end='')
