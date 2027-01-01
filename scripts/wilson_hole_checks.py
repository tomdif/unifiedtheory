"""Exact finite tests for the thermal column, spatial shift, and boost arguments.

The examples use rational matrices in a translation eigenbasis. They are
not simulations of gauge theory and have no assumed continuum limit.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import argparse
import json


def transpose(a):
    return list(zip(*a))


def diagonal(x):
    return [[v if i == j else 0 for j in range(len(x))] for i, v in enumerate(x)]


def multiply(a, b):
    columns = transpose(b)
    return [[sum(x*y for x,y in zip(row, col)) for col in columns] for row in a]


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def powers(a, m):
    v = diagonal([1]*len(a))
    for _ in range(m):
        v = multiply(v, a)
        yield v


def traces(c):
    seed = Random(330)
    for case in range(12):
        s = 16 + 4*(case % 3)
        w = 1 + (case % 2)
        d = 5
        inds = list(range(d))
        lev = [0,1,1,2,3]
        ctr = [0,0,case%2,0,case%2]
        mom = [0,1,2,3,case%4]
        q = [F(1, 4**j) for j in lev]
        half = [F(1, 2**j) for j in lev]
        z = sum(x**s for x in q)
        p = [x**s/z for x in q]
        a = [[F(seed.randrange(-7,8), 5) if ctr[i]==ctr[j] else F(0)
              for j in inds] for i in inds]
        b = multiply(transpose(a), a)
        h = diagonal(half)
        t = multiply(multiply(h,b), h)
        l = [b[j][j]/q[j]**(2*w) for j in inds]
        mass = {(i,j):p[j]*a[i][j]**2/q[j]**(2*w)
                for i,j in product(inds, repeat=2)}
        assert sum(mass.values()) == sum(x*y for x,y in zip(p,l))
        for n,tn in enumerate(powers(t, s//(2*w+1)), start=1):
            r = s - (2*w+1)*n
            rhs = trace(multiply(diagonal([x**r for x in q]), tn))/z
            lhs = sum(p[j]*l[j]**n for j in inds)
            assert lhs <= rhs
            c["column_jensen"] += 1
            c["strict_column_jensen"] += int(lhs < rhs)
            c["unequal_closing_gap"] += int(r > 0)
            for mask in range(1<<d):
                use = [j for j in inds if (mask>>j)&1]
                prob = sum(p[j] for j in use)
                wt = sum(p[j]*l[j] for j in use)
                assert wt**n <= prob**(n-1)*rhs
                c["column_masks"] += 1
            for lo,hi,mode in product(range(1,4), range(1,4), range(4)):
                if lo > hi:
                    continue
                window = [(i,j) for i,j in mass if ctr[i]==ctr[j]
                          and lo<=lev[i]-lev[j]<=hi and (mom[i]-mom[j])%4==mode]
                prob = sum(p[j] for j in set(j for i,j in window))
                wt = sum(mass[ij] for ij in window)
                assert wt**n <= prob**(n-1)*rhs
                c["energy_momentum_windows"] += 1
                c["positive_window_mass"] += int(wt > 0)
        # The imaginary and real components of translation by x are tested
        # separately, using the characters of the cyclic group of order 4.
        chars = [(1,0),(0,1),(-1,0),(0,-1)]
        for n in (0,1,3,s-2*w):
            q1 = diagonal([x**(s-2*w-n) for x in q])
            q2 = diagonal([x**n for x in q])
            prefix = multiply(multiply(q1,transpose(a)),q2)
            for x,axis in product(range(4), range(2)):
                ax = [[a[i][j]*chars[(x*(mom[i]-mom[j])) % 4][axis]
                       for j in inds] for i in inds]
                direct = trace(multiply(prefix,ax))/z
                freq = sum(val*(q[i]/q[j])**n*
                           chars[(x*(mom[i]-mom[j]))%4][axis]
                           for (i,j), val in mass.items())
                assert direct == freq
                c["shifted_trace_components"] += 1
        c["slabs"] += 1

def elementary(c):
    for i,j,n in product(range(11), range(11), range(1,15)):
        x, y = F(i,4), F(j,4)
        assert (n+1)*x*y**n <= x**(n+1)+n*y**(n+1)
        c["tangent_cases"] += 1
        r = F(1+i,1+j)
        a, b = (r+1/r)/2, (r-1/r)/2
        e = F(n,2)
        u = F(i,n+2)
        z = e*(a+b)
        assert z==e*r and a*a-b*b==1
        p = e*(1-u*u)/(1+u*u)
        assert (a*e+b*p)**2-(b*e+a*p)**2 == e*e-p*p
        c["boost_pairs"] += 1
    for i,j,k,n in product(range(6), range(6), range(6), range(1,11)):
        bound = F(3,4)
        wt = [i,j,k]
        spectrum = [F(1), F(1,4), bound]
        corr = lambda m: sum(w*x**m for w,x in zip(wt, spectrum))
        assert 0 <= corr(n)-corr(n+1) <= sum(wt)*bound**n
        c["stationary_filters"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    c = Counter()
    traces(c)
    elementary(c)
    name = Path(__file__).resolve().parents[1]/"data/wilson_hole_checks.json"
    out = json.dumps(dict(c), indent=2, sort_keys=True)+"\n"
    if args.write:
        name.write_text(out)
    else:
        assert name.read_text() == out
    print(out.strip())


if __name__ == "__main__":
    main()
