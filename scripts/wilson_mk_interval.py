#!/usr/bin/env python3
"""Cover the exact SU(2) fourth-power / fourth-convolution recursion.

Each scalar coefficient is enclosed by a polynomial with Arb coefficients
on [-1,1]. Unrepresented character modes have a separate Fourier norm
bound. No quadrature and no effective Wilson coupling are used.
"""
import argparse
import json
from math import factorial
from pathlib import Path

from flint import arb as A, arb_poly as P, arb_series as Series, ctx

K, N = 12, 16


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def norm(p):
    return sum(map(abs, p.coeffs()), A(0)).upper()


def ball(r):
    check(r.upper() >= 0, 'negative radius')
    return A(0, r.upper())


def trim(p):
    c = p.coeffs()
    return P(c[:K+1]) + ball(sum(map(abs, c[K+1:]), A(0)))


def initial(mid, width):
    # exp(4 b tau) divided by its Haar integral at the midpoint only.
    x, dx = 4*mid, 4*width
    D = x.bessel_i(1)
    size = x.exp()*x/(2*D)
    co = [(j+1)*x.bessel_i(j+1)/D for j in range(N+K+1)]
    data = [[v] for v in co]
    for h in range(1, K+1):
        # Multiply by dx chi_1 / (2 h). The last available mode drops
        # by one, leaving all needed coefficients exact through order K.
        co = [dx/(2*h)*((co[j-1] if j else 0)+co[j+1]) for j in range(len(co)-1)]
        for j, val in enumerate(co):
            data[j].append(val)
    remainder = size*dx.exp()*dx**(K+1)/factorial(K+1)
    # Before normalizing, all character coefficients increase with b.
    w = x+dx
    upper = w.exp()*x/(2*D)-sum((j+1)**2*w.bessel_i(j+1)*x/(D*w)
                                for j in range(N+1))
    check(upper > 0, 'first character tail')
    return [P(v)+ball(remainder/(j+1)) for j, v in enumerate(data[:N+1])], upper.upper()


def square(seq):
    # Tensor products of SU(2) characters. Retain every output term.
    out = [P([]) for _ in range(2*len(seq)-1)]
    for j, x in enumerate(seq):
        for i in range(j+1):
            prod = x*seq[i]
            if i < j:
                prod = prod*2
            for k in range(j-i, j+i+1, 2):
                out[k] = out[k]+prod
    return out


def convolve(seq, error, high_only=0):
    # error can affect every mode. high_only is supported above N.
    den = seq[0]+ball(error)
    lower = den(A(0, 1)).lower()
    check(lower > 0, 'Haar integral')
    # Formal division only proposes a polynomial. The full residual of
    # multiplying back, including terms above K, controls all errors.
    inv = P((1/Series(P([x.mid() for x in den.coeffs()]), prec=K+1)).coeffs())
    new = [P([1])]
    for i in range(1, N+1):
        num = seq[i]+ball(error/(i+1))
        y = P([v.mid() for v in (inv*num).coeffs()[:K+1]])
        y = y+ball(norm(y*den-num)/lower)
        y2 = trim(y*y)
        new.append(trim(y2*y2)*(A(1)/(i+1)**3))
    high = high_only+error+sum((i+1)*norm(seq[i]) for i in range(N+1, len(seq)))
    return new, ((high/lower)**4/(N+2)**6).upper()


def step(g, tail):
    size = sum((i+1)*norm(x) for i, x in enumerate(g))
    error = 4*tail*(size+tail)**3
    return convolve(square(square(g)), error.upper())


def run(bits):
    ctx.prec = bits
    rows = []
    for i in range(20):
        h = A(1)/16
        seq, high = initial(h*(2*i+1), h)
        g, tail = convolve(seq, A(0), high)
        row = dict(left_eighths=i, right_eighths=i+1)
        for j in range(1, 12):
            if j == 7:
                u = norm(g[1])/2
                check(u < A(16281)/100000, 'fundamental at seven')
                row['c1_step7_upper_1e5'] = int((u*100000).upper().ceil().unique_fmpz())
            if j == 11:
                dev = tail+sum((k+1)*norm(g[k]) for k in range(1, N+1))
                check(dev < A(2)/10**28, 'full character norm at eleven')
                row['norm_step11_upper_1e30'] = int((dev*10**30).upper().ceil().unique_fmpz())
            else:
                g, tail = step(g, tail)
        rows.append(row)
    delta = A(2)/10**28
    check(72*delta/(1-delta)**2 < A(-59).exp(), 'link influence')
    check(6*40**4*((1+delta)/(1-delta)).log() < A(62)/10**22, 'coarse ratio')
    x = A(6785)/2000
    y = (-x).exp()
    check(2*y.log1p()-(y*y).log1p() > A(65013)/10**6+A(62)/10**22,
          'ratio comparison')
    return dict(steps=11, max_character=N, degree=K, intervals=rows,
                coarse_gap=59, original_transfer_compared=False)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits', type=int, choices=(160, 256), default=160)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    record = json.dumps(run(args.bits), sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1] / 'data/wilson_mk_interval.json').write_text(record)
    print(record, end='')
