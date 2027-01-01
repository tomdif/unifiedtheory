#!/usr/bin/env python3
"""Finite checks for WILSON_ANTIPODAL_INFORMATION.md.

The point and pair counts use no spectral routines. The log brackets are
rational, by argument reduction and a positive bounded atanh remainder.
"""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import isqrt
from pathlib import Path

RECORD = Path(__file__).resolve().parents[1] / 'data/wilson_antipodal_information.json'

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def popcount(n):
    return bin(n).count('1')


def pg(q):
    squares = {x*x % q for x in range(q)}
    d = next(x for x in range(2, q) if x not in squares)
    reps = []
    for j in range(6):
        for tail in product(range(q), repeat=5-j):
            v = (0,)*j + (1,) + tail
            a, b, c, e, f, g = v
            if (a*b+c*e+f*f-d*g*g) % q == 0:
                reps.append(v)
    n = len(reps)
    assert n == (q+1)*(q**3+1)
    conn = [0]*n
    for i, (a,b,c,e,f,g) in enumerate(reps):
        for j, (A,B,C,E,H,G) in enumerate(reps[:i]):
            if (a*B+b*A+c*E+e*C+2*(f*H-d*g*G)) % q == 0:
                conn[i] |= 1 << j
                conn[j] |= 1 << i
    k, lam, mu = q*(q*q+1), q-1, q*q+1
    assert {popcount(v) for v in conn} == {k}
    edges = 0
    for i, row in enumerate(conn):
        for j, prev in enumerate(conn[:i]):
            flag = (row >> j) & 1
            assert popcount(row & prev) == (lam if flag else mu)
            edges += flag
    assert 2*edges == n*k
    return dict(q=q, nonsquare=d, points=n, neighbors=k, adjacent=lam,
                nonadjacent=mu, pairs=n*(n-1)//2, edges=edges)


@lru_cache(None)
def reduced(x):
    assert 1 <= x <= 2
    v = (x-1)/(x+1)
    m = 52
    s = 2*sum(v**(2*i+1)/(2*i+1) for i in range(m))
    return s, s+2*v**(2*m+1)/((2*m+1)*(1-v*v))


def ln(x):
    assert x > 0
    if x < 1:
        lo, hi = ln(1/x)
        return -hi, -lo
    p = 0
    while x >= 2:
        p += 1
        x /= 2
    a, b = reduced(x)
    c, d = reduced(F(2))
    return a+p*c, b+p*d


def enclose(a, b, scale=10**14):
    assert 0 < a <= b
    L, H = int(a*scale), int(b*scale)+1
    assert L <= a*scale <= b*scale < H <= L+2
    return [L, H]


def family(q):
    assert q > 2 and all(q % i for i in range(2, isqrt(q)+1))
    N = (q+1)*(q**3+1)
    k = q*(q*q+1)
    D = q**4+q
    S = q**4+q*q
    assert N-k+q-1 == D and S == N-k-1+q*q
    z2 = F(N*S, D**2)
    r = F(q*q+q, D)
    multiplicity = (z2-1)/r**2
    assert multiplicity.denominator == 1 and 0 < multiplicity < N-1
    assert 1+r*multiplicity == F(N*q,D)
    z4 = 1+(z2-1)*r**2
    y, Y = ln(z2)
    w, W = ln(z4)
    a, b = ln(F(N,S))
    c, d = ln(F(q))
    i, I = a+F(2*q*q,S)*c, b+F(2*q*q,S)*d
    assert 0 < w <= W < y <= Y < i <= I
    Bmin, Bmax = 2*y-W, 2*Y-w
    assert 1 < Bmin/I <= Bmax/i < 2
    return dict(q=q, multiplicity=int(multiplicity), qY2_e14=enclose(q*y,q*Y),
                qI_e14=enclose(q*i,q*I), q5Y4_e14=enclose(q**5*w,q**5*W),
                B_over_I_e14=enclose(Bmin/I,Bmax/i))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    o = parser.parse_args()
    checks = [pg(q) for q in [3,5]]
    examples = [family(q) for q in [3,5,7,31,101,1009,10007,1000003]]
    assert examples[-1]['B_over_I_e14'][0] > 19999*10**10
    s = json.dumps(dict(graphs=checks, entropy=examples), sort_keys=True, indent=2)+'\n'
    if o.write:
        RECORD.write_text(s)
    assert s == RECORD.read_text()
    print('checked', sum(v['pairs'] for v in checks), 'point pairs by enumeration')
    print('checked', len(examples), 'rational entropy intervals')
    print(examples[-1])


if __name__ == '__main__':
    main()
