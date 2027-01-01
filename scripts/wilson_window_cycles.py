#!/usr/bin/env python3
"""Arb check for the finite Wilson windows and parity decomposition."""
import argparse
import json
from math import comb
from pathlib import Path

import wilson_mk_interval as mk
from wilson_mk_interval import A, ctx, check


ROOT = Path(__file__).resolve().parents[1]
CUT = 16


def ceiling(x, scale=10**9):
    return int((x*scale).upper().ceil().unique_fmpz())


def walks(n):
    # Adjacency moments at a fixed root, including parallel edges for n=2.
    c = [sum(comb(k, i) for i in range(k+1) if (2*i-k) % n == 0)
         for k in range(CUT+1)]
    moment = [sum(comb(k, i)*comb(k-i, j)*c[i]*c[j]*c[k-i-j]
                  for i in range(k+1) for j in range(k-i+1)) for k in range(CUT+1)]
    rows = [[1], [0, 1]]
    for k in range(2, CUT+1):
        p = [0]+rows[-1]
        for j, x in enumerate(rows[-2]):
            p[j] -= (6 if k == 2 else 5)*x
        rows.append(p)
    return [sum(a*b for a, b in zip(row, moment)) for row in rows]


def profile():
    # At degree four the extreme quaternion arguments are +/-1.
    bound = A(0)
    for j in range(20):
        h = A(1)/16
        seq, high = mk.initial(h*(2*j+1), h)
        g, tail = mk.convolve(seq,A(0),high)
        for _ in range(3):
            g, tail = mk.step(g, tail)
        pos = sum((k+1)*v for k,v in enumerate(g))
        neg = sum(((-1)**k*(k+1))*v for k,v in enumerate(g))
        for i in range(16):
            x = A(2*i+1-16,1)/16
            hi, lo = pos(x)+tail, neg(x)-tail
            check(lo > 0, 'positive lower profile')
            bound = max(bound, (hi/lo).log().upper())
    check(bound < A(47)/10,'log oscillation')
    return ceiling(bound)


def row(N, D, root, budget):
    n = N//D
    check(n*D == N and (n == 2 or n >= 5), 'spatial geometry')
    V = n**3
    g = min(n,4)
    count = walks(n)
    check(all(i >= 0 for i in count) and count[g] == (6 if n==2 else 24),
          'first returns')
    def Z(z, start=2, marked=False):
        check(0 < 5*z < 1,'cycle series')
        body = sum(count[l]*z**l/(2*(1 if marked else l)) for l in range(start,CUT+1))
        tail = 3*(5*z)**(CUT+1)/(5*(1 if marked else CUT+1)*(1-5*z))
        return V*(body+tail)

    p,q,a,b = (A(i)/10**6 for i in (873603,901789,842050,842241))
    K = 2*(D-2)
    r = p**(2*(D-4))*q**4*a*a
    u = (q*b)**K
    check(2*b**K<1 and 3*b**(2*K)<1, 'label tails')
    x = 4*p**(2*(D-4))*q**4 + 16*u*b**K/(1-2*b**K)
    y = 9*u/(1-3*b**(2*K))
    def mu(t):
        check(30*y*t.exp() < 1,'connected edge sets')
        return 6*y*(2*t).exp()/(1-30*y*t.exp())

    t = A(root)/10000
    base = mu(A(0))
    X = x*(t+mu(t)).exp()
    rooted = Z(X,marked=True)
    check(rooted < V*t, 'rooted sums')
    simple = 4*Z(r)+9*Z(u)/(1-2*b**(K*g))
    even = Z(y*(1+base))
    many = q**(2*g)*rooted*(t+mu(t)-base)/2
    z = q*q*x
    single = Z(z*(1+base),g+1)-Z(z,g+1)
    short = base*(30*y)**(2 if n>=5 else 0)
    single += V*count[g]*z**g*((1+short)**g-1)/(2*g)
    eta = (simple+even+single+many).expm1()
    score = eta+eta**2/2
    w = 8 if N <= 40 else N//5
    check(w >= 8 and (N <= 40 or w % 16 == 0), 'temporal geometry')
    param = A(34719)/10000 if N==32 else A(2714)/1000
    e = (-param).exp()
    threshold = 2*e/(1+e)**2
    if budget is not None:
        check(score + A(budget)/10000 < threshold,'bounded score')
    result = dict(side=N, spacing=D, width=w, root_1e4=root,
                  simple_1e9=ceiling(simple), even_1e9=ceiling(even),
                  single_1e9=ceiling(single), many_1e9=ceiling(many),
                  eta_1e9=ceiling(eta), score_1e9=ceiling(score),
                  sufficient_score_sum_1e4=budget)
    if N == 80:
        raw = eta*A(3*V).sqrt()*47/20
        check(raw < A(31)/1000 and
              raw+A(221)/1000 < 8*(1-1/(1+e).sqrt()),'raw log')
        result.update(raw_upper_1e9=ceiling(raw), sufficient_log_sum_1e3=221)
    return result


def run(bits):
    ctx.prec = bits
    profile_data = json.loads((ROOT/'data/wilson_window_gauge.json').read_text())['rows']
    last = 0
    for rec in profile_data:
        check(rec['b_low_1e3']==last and rec['star_1e9']<=873603000 and
              rec['corner_1e9']<=842050000 and rec['tilt_1e9']<=901789000,
              'imported local bounds')
        last=rec['b_high_1e3']
    check(last == 2500 and A(15).bessel_i(3)/A(15).bessel_i(2)<A(842241)/10**6,
          'higher representation')
    def h(v,t):
        return v*(-t).exp().log1p()-(-v*t).exp().log1p()
    seq = [34719,32263,29744,27140]
    for earlier,later in zip(seq,seq[1:]):
        check(h(A(5)/2,A(earlier)/10000)<h(A(2),A(later)/10000),'growth to 40')
    check(2714*5==2*6785,'aspect')
    plans = [(32,16,610,230),(40,20,42,1140),(80,16,21,1158),(160,16,20,1115),
             (240,16,20,1000),(320,16,20,770),(400,16,20,375),(480,16,20,None)]
    return dict(steps_32_to_40_1e4=seq, osc_log_f4_1e9=profile(),
                windows=[row(*plan) for plan in plans], signed_changes_bounded=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, choices=(160,256), default=160)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(run(args.bits),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_window_cycles.json').write_text(record)
    print(record,end='')
