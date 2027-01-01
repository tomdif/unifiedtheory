#!/usr/bin/env python3
"""Exact controls for the lag and heat-propagation calculations.
These are tests of finite identities and inequalities. No Wilson
infrared covariance or thermal entropy is estimated here.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

PATH = Path(__file__).resolve().parents[1]/'data'/'wilson_cut_entropy_tests.json'
if not __debug__:
    raise RuntimeError("Assertions are required")


def powers(A, n):
    r = range(len(A))
    L = [[[int(i == j) for j in r] for i in r]]
    for _ in range(n):
        L.append([[sum(L[-1][i][k]*A[k][j] for k in r)
                   for j in r] for i in r])
    return L


def largest_cov(K, h, m, z):
    # Group the two orders of each cut pair, retain the displayed lag.
    r = range(len(K[1]))
    labels = {(x,y): i for i,(x,y) in
              enumerate((x,y) for x in r for y in r if x <= y)}
    ix = {(x,y): labels[min(x,y),max(x,y)] for x,y in product(r, repeat=2)}
    t = range(len(labels))
    weights = [[0 for _ in t] for _ in t]
    for x,y,a,b in product(r, repeat=4):
        weights[ix[x,y]][ix[a,b]] += (K[h][x][y]*K[m-h][y][a]*
                                      K[h][a][b]*K[m-h][b][x])
    p = [sum(row) for row in weights]
    assert sum(p)==z
    for (x,y),i in labels.items():
        assert p[i] == (1+(x!=y))*K[h][x][y]*K[2*m-h][x][y]
    W = [[z*weights[i][j]-p[i]*p[j] for j in t] for i in t]
    assert all(W[i][j]==W[j][i] for i,j in product(t,repeat=2))
    assert all(sum(row)==0 for row in W)
    # Exhaust signs up to global flip. The numerator has denominator z^2.
    best = 0
    for mask in range(1 << (len(t)-1)):
        S = [i for i in t if (mask>>i)&1]
        value = 4*sum(W[i][j] for i in S for j in S)
        assert value >= 0
        best = max(best,value)
    assert 0 <= best <= z*z
    return best,1 << (len(t)-1)


def test_transfer(A, m=8):
    # Use raw integer transfers. The Perron factors cancel exactly
    # in the centered comparisons before imposing the Lipschitz step.
    s, h, u = 2*m, m//2, m//4
    K = powers(A,s+4*u)
    r = range(len(A))
    tr = [sum(B[j][j] for j in r) for B in K]
    z = tr[s]
    q,cases = largest_cov(K,h,m,z)
    b,more = largest_cov(K,h-u,m,z)
    assert b <= q
    overlap = sum(min(K[h][x][y]*K[s-h][y][x],
                      K[h-u][x][y]*K[s-h+u][y][x])
                  for x,y in product(r,repeat=2))
    ratio = F(0)
    for l,k,a,cov in [(h,s-h,u,q),(h,s-h,2*u,q),(h-u,s-h+u,u,b)]:
        v = tr[s+2*a]*z - tr[s+a]**2
        L = sum(K[l][x][y]*abs(z*K[k+a][x][y] - tr[s+a]*K[k][x][y])
                for x,y in product(r,repeat=2))
        assert L**2 <= cov*v
        if cov*v:
            ratio = max(ratio,F(L**2,cov*v))
    if 4*overlap >= 3*z:
        # Enough to use the largest diagonal as a lower bound
        # for the Perron root. Use (4) whenever actual overlap suffices.
        root_lb = max(A[i][i] for i in r)
        assert tr[s+2*u]*z-tr[s+u]**2 <= 400*q*root_lb**(2*u)
    return F(overlap,z),ratio,cases+more


def transfers():
    rng = Random(27122026)
    rows = []
    for n in (2,3,4):
        stats = []
        for j in range(36):
            # Positive-entry symmetric diagonally dominant kernels.
            A = [[0]*n for _ in range(n)]
            for i in range(n):
                for k in range(i):
                    A[i][k] = A[k][i] = rng.randint(1,9)
            for i in range(n):
                A[i][i] = sum(A[i])+rng.randint(1,9) + (j%8)**3
            assert all(2*A[i][i]>sum(A[i]) for i in range(n))
            stats.append(test_transfer(A, 8*(1+j%2)))
        rows.append(dict(dimension=n, kernels=len(stats),
                         signs=sum(x[2] for x in stats),
                         min_common_mass_e9=int(min(x[0] for x in stats)*10**9),
                         max_likelihood_ratio_e9=int(max(x[1] for x in stats)*10**9),
                         common_ge_three_quarters=sum(4*x[0]>=3 for x in stats)))
    return rows

def gradients():
    # Weighted identity in a periodic Ising chain, arbitrary section h.
    # All projections and derivatives are computed directly with fractions.
    rng = Random(1681)
    totals = []
    for n in (4,6,8):
        r = range(n)
        states=range(1<<n)
        checked = 0
        for weight in (1,2,7):
            w = [weight**sum(((x>>i)^(x>>((i+1)%n)))&1==0 for i in r)
                 for x in states]
            H = [rng.randint(-13,15) for _ in states]
            deriv = [[F(w[x^(1<<i)]*(H[x]-H[x^(1<<i)]),w[x]+w[x^(1<<i)])
                      for i in r] for x in states]
            for i in r:
                assert sum(w[x]*deriv[x][i] for x in states)==0
            G = [[sum(w[x]*deriv[x][i]*deriv[x][j] for x in states)
                  for j in r] for i in r]
            for i,j in product(r,repeat=2):
                if min((i-j)%n,(j-i)%n)>1:
                    assert G[i][j]>=0
            for q in (F(11,10),F(3,2),F(3)):
                for mask in (1,3,(1<<(n//2))+1):
                    ds = [min(min((i-j)%n,(j-i)%n) for j in r if mask>>j&1)
                          for i in r]
                    u = [(q**l-q**(-l))/2 for l in ds]
                    W = sum(u[i]**2*G[i][i] for i in r)
                    E = sum(G[i][i] for i in r)
                    Wprime = -2*sum(u[i]**2*sum(G[i]) for i in r)
                    B = sum(u[i]*u[j]*G[i][j] for i,j in product(r,repeat=2))
                    C = sum((u[i]-u[j])**2*G[i][j] for i,j in product(r,repeat=2))
                    assert B>=0 and Wprime == -2*B-C
                    assert Wprime <= 2*(q-1)**2*(W+E)
                    checked += 1
        totals.append(dict(sites=n, derivative_checks=checked))
    return totals


def hidden(t, k):
    # Transfer on k signs per cut. Only their joint parity enters.
    # Tick eigenvalue ratio (t-1)/(t+1) and clock length t.
    a,b = t+1,t-1
    m = t//2
    even = a**m+b**m
    odd = a**m-b**m
    c = F(even**2-odd**2,even**2+odd**2)
    assert c == F(2*a**m*b**m,a**t+b**t)
    assert c>F(3,5)
    # Opposite cuts after integrating the rest of the circle.
    bits=range(1<<k)
    def block(x,y):
        return even**2 if (bin(x^y).count('1')%2==0) else odd**2
    Z = sum(block(x,y) for x,y in product(bits,repeat=2))
    energy=[]
    for j in range(k):
        # Mean squared change of a binary density w.r.t. uniform,
        # after the opposite cut is also provided.
        buckets={}
        for x,y in product(bits,repeat=2):
            z=x% (1<<j)
            b0=buckets.setdefault((z,y),[0,0])
            b0[(x>>j)&1]+=block(x,y)
        energy.append(sum(F((u-v)**2,Z*(u+v)) for u,v in buckets.values()))
    assert energy == [0]*(k-1)+[c*c]
    return dict(clock=t, bits=k, log_trace_argument_minus_one_e9=int(F(b**t,a**t)*10**9),
                parity_covariance_e9=int(c*10**9),
                prefix_squared_change_e9=[int(v*10**9) for v in energy])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    record=dict(scope='toy transfers and finite projection inequalities only',
                lag=transfers(), weighted=gradients(),
                parity=[hidden(t,k) for t,k in [(16,2),(32,5),(128,7)]])
    txt=json.dumps(record,indent=2,sort_keys=True)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text()==txt
    print(txt,end='')


if __name__=='__main__':
    main()
