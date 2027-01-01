#!/usr/bin/env python3
"""Signed level-five Wilson window. Arb enclosures for the analytic bounds."""
import argparse
import json
from math import comb, factorial
from pathlib import Path

import wilson_mk_interval as mk
from wilson_mk_interval import A, P, check, ctx

V = 2560**3


def ceiling(x, units):
    return int((x*units).upper().ceil().unique_fmpz())


def radial(K):
    # Compare with exp(-K theta^2/2) sin^2(theta) on [0, pi].
    K = max(A(1), K.upper())
    pi = A.pi()
    d = (pi/(2*K)).sqrt() * (1-(-2/K).exp())/2
    m = (-1/(2*K)).exp() * (1+(-2/K).exp())/2
    tail = (-K*pi*pi/2).exp()/(K*pi)
    check(d > tail, 'radial denominator')
    return min(A(1), ((m*d+tail)/(d-tail)).upper())


def aligned(b):
    # Marginal of one fundamental link with six independent neighbors.
    def slopes(t):
        r = b*(26+10*t).sqrt()
        f = 5*b*b*r.bessel_i(2)/(r*r.bessel_i(1))
        d = f*f+(20*f-25*b*b)/(26+10*t)
        return f, d

    dm = slopes(A(-1))[1]
    t0 = A(1)/8
    gap = A(10)
    for j in range(10,80):
        l, h = A(j)/80, A(j+1)/80
        _, d = slopes(l)
        margin = (slopes(h)[0]-(h+A(5)/4)*d-h*dm-
                  3*(1-l*l)**2*d*d/(2*l))
        gap = min(gap,margin.lower())
    check(gap > 0, 'alignment differential comparison')

    # Positive polynomial in t on [t0,1]. Integrate against sqrt(1-t^2).
    u = P([26*b*b/4, 10*b*b/4])
    Z = sum((u**k*(A(1)/(factorial(k)*factorial(k+1))) for k in range(49)),P([]))
    tail = 2*(9*b*b)**49/(factorial(49)*factorial(50))
    check(9*b*b < 50*51/2,'alignment tail')
    s = (1-t0**2).sqrt()
    J = [(t0.acos()-s*t0)/2,s**3/3]
    for k in range(2,6*48+2):
        J.append(((k-1)*J[k-2]+s**3*t0**(k-1))/(k+2))
    den = sum(c*J[k] for k,c in enumerate((Z**6).coeffs()))
    num = sum(c*J[k+1] for k,c in enumerate(((Z+tail)**6).coeffs()))
    check(den > 0,'alignment mass')
    return (num/den).upper(),gap


def adjoint(K):
    # Haar integration around a two-plane in R^4.
    K = max(A(1), K.upper())
    steps = 512
    num, den = A(0), A(0)
    for j in range(steps):
        x = A.pi()*A(2*j+1,1)/(4*steps)
        w = (2*x).sin()*(-K*x*x/2).exp()
        den += w
        num += w*(2*x).cos()
    check(den > 0 and num > 0,'adjoint mass and cosine')
    return min(A(1),(num/den).upper())


def sharpen_sd(K, g, tail):
    v = radial(5*K)
    v2 = adjoint(5*K)
    a = [mk.norm(z) for z in g]
    a[1] *= v**3
    a[2] *= v2**3
    alpha = 2*a[1]
    delta = sum((k+1)*a[k] for k in range(2,len(a)))+tail
    if not alpha+delta < 1:
        return v2,None
    eps = (sum(z*z for z in a[2:])+tail**2).sqrt()
    # Integral of log^2(1+alpha*t) in Haar measure.
    base = A(0)
    for k in range(1,11):
        harm = sum(A(1)/j for j in range(1,2*k))
        base += harm/k*comb(2*k,k)/(k+1)*(alpha*alpha/4)**k
    base += 2*alpha**22/(1-alpha*alpha)
    return v2,(base.sqrt()+eps/(1-alpha-delta)).upper()


def projected(b):
    H = 6*b
    q = (H.bessel_i(2)/H.bessel_i(1)).upper()
    bound, margin = aligned(b)
    p = min(q, radial(5*b*q), bound)
    h = 10*b
    corner = min(q, radial(b+(5*b/2)*h.bessel_i(2)/h.bessel_i(1)))
    check(q*q <= corner, 'collinear corner')
    r, u = p**56*q**4*corner**2, q**62
    s2 = 9*q**120/(1-2*q**60)
    s = 4*p**56*q**4+s2
    check(2*q**60 < 1 and 30*s < 1 and 5*r < 1 and 5*u**2 < 1,
          'geometric tails')
    # All sums below are per 3V edges.
    squares = 4*r**4+9*u**8/(1-2*u**4)
    cycles = 5**5/ A(6) * (4*r**6/(1-5*r)+9*u**12/((1-2*u**6)*(1-5*u**2)))
    others = A(0)
    for l in range(7, 13):
        weight = (l*s2*s**(l-1) if l % 2 else s**l)*q**8
        for c in range(4, l, 2):
            seeds = A(1) if c == 4 else A(5)**(c-1)/c
            others += seeds*comb(10*l,l-c)*weight
    others += 30**12*s**13/(1-30*s)
    eta = (3*V*(squares+cycles+others)).expm1()
    return q, p, corner, eta, margin


def profile(left, right):
    seq, high = mk.initial((left+right)/2, (right-left)/2)
    g, tail = mk.convolve(seq, A(0), high)
    for _ in range(4):
        g, tail = mk.step(g, tail)
    # Chebyshev U_k as polynomials in the scalar quaternion coordinate.
    basis = [P([1]), P([0,2])]
    for _ in range(2, mk.N+1):
        basis.append(basis[1]*basis[-1]-basis[-2])
    eps = A(0, tail)
    n = mk.N+2
    n_x, n_t = 8, 256
    K = A(0)
    hi = A(0)
    lo = A(1)
    for j in range(n_x):
        x = A(A(2*j+1-n_x)/n_x, A(1)/n_x)
        f = sum((g[k](x)*basis[k] for k in range(len(g))), P([]))
        d = f.derivative()
        dd = d.derivative()
        for i in range(n_t):
            t = A(A(2*i+1-n_t)/n_t, A(1)/n_t)
            val = f(t)+eps
            check(val > 0, 'positive angular weight')
            hi = max(hi,val.upper())
            lo = min(lo,val.lower())
            h = (d(t)+eps*n**2)/val
            h2 = (dd(t)+eps*n**4)/val-h*h
            K = max(K,(t*h).upper(),(t*h-(1-t*t)*h2).upper())
    v = radial(5*K)
    a = [mk.norm(z) for z in g]
    a[1] *= v**3
    R = sum((k+1)*a[k] for k in range(1,len(a)))+tail
    sd = (hi/lo).log()/2
    if R < 1:
        l2 = (sum(z*z for z in a[1:])+tail**2).sqrt()
        sd = min(sd.upper(),(-l2*(1-R).log()/R).upper())
    v2, extra = sharpen_sd(K, g, tail)
    if extra is not None:
        sd = min(sd.upper(),extra)
    return K, v, v2, sd


def run(bits):
    ctx.prec = bits
    cuts = list(range(0,2001,125))+[2050,2100,2125,2140,2200,2240,2250,2260,2270,2300,2350,2400,2450,2475,2500]
    rows = []
    for a, b in zip(cuts,cuts[1:]):
        left, right = A(a)/1000,A(b)/1000
        q, p, corner, eta, margin = projected(right)
        K, v, v2, sd = profile(left,right)
        target = eta*A(3*V).sqrt()*sd
        check(eta < A(7014)/10**7 and eta+eta**2/2 < A(702)/10**6,
              'antisymmetric score')
        if b <= 1875:
            check(target < A(18)/1000000, 'short-interval logarithm')
        for limit, cap in [(2000,1),(2050,4),(2100,15),(2125,28),(2140,40),
                           (2200,164),(2240,399),(2250,494),(2260,613),(2270,760),
                           (2300,1435),(2500,70202)]:
            if b <= limit:
                check(target < A(cap)/1000, 'raw logarithm')
        rows.append(dict(b_low_1e3=a,b_high_1e3=b,
                         tilt_1e9=ceiling(q,10**9),star_1e9=ceiling(p,10**9),
                         corner_1e9=ceiling(corner,10**9),
                         squared_density_1e16=ceiling(eta,10**16),
                         curvature_1e6=ceiling(K,10**6),
                         vertex_1e6=ceiling(v,10**6),
                         adjoint_1e6=ceiling(v2,10**6),
                         alignment_margin_lower_1e6=-ceiling(-margin,10**6),
                         log_sd_1e6=ceiling(sd,10**6),
                         abs_mean_upper_1e6=ceiling(target,10**6)))
    budget = 1-(-A(65013)/10**6).exp()
    check(A(622)/10000 + A(702)/10**6 < budget, 'five changes')
    check(A(1028)/10000 * A(605)/1000 < A(622)/10000, 'clipped logarithm')
    for raw, limit in ((494,339),(613,220),(760,73)):
        check(A(raw+limit)/1000 < A(8337568)/10**7, 'reflection budget')
    return dict(cut_side=2560,level=5,star_links=28,middle_links=30,
                odd_bound_1e6=702,score_budget_1e4=622,clipped_log_budget_1e3=605,
                rows=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(160,256), default=160)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(run(args.bits),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1]/'data/wilson_window_gauge.json').write_text(record)
    print(record,end='')
