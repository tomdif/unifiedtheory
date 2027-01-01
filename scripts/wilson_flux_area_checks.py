"""Checks for the Wilson flux estimate. No Wilson sampling or continuum inputs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations, product
from fractions import Fraction
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_flux_area_checks.json"


def twist_checks(cnt):
    # Exact coefficient comparison for a formal list of magnetic/electric traces.
    # The coordinate set for an edge does not depend on the choice of clock.
    axes = range(4)
    edges = list(combinations(axes, 2))
    bit = {frozenset(e): 1 << i for i,e in enumerate(edges)}

    def parity(f, e):
        return int(bool(f & bit[frozenset(e)]))

    def parity_dot(f, t, e):
        return sum(parity(f, (t,k)) * int(k in e) for k in axes if k != t) % 2

    def pf(f):
        return sum(parity(f,(0,k))*parity(f,set(axes)-{0,k}) for k in (1,2,3)) % 2

    for x,y in edges:
        bc = set(axes)-{x,y}
        for t in axes:
            other = sorted(set(axes)-{t})
            for mb,eb in product(range(8),repeat=2):
                m = {k for i,k in enumerate(other) if mb >> i & 1}
                e = {k for i,k in enumerate(other) if eb >> i & 1}
                static = sum(bit[frozenset(set(axes)-{t,k})] for k in m)
                trans = [sum(bit[frozenset((t,k))] for k in other if a >> k & 1)
                         for a in range(16) if not (a >> t & 1)]
                for row in range(3):
                    base = int(not m) if row==0 else int(not e) if row==1 else int(m==e)
                    if t in (x,y):
                        j = next(iter({x,y}-{t}))
                        select = j in (e if row==0 else m)
                        new = base * (-1)**select
                    else:
                        j = next(iter(bc-{t}))
                        new = int(m=={j}) if row==0 else int(e=={j}) if row==1 else int(e == m^{j})
                    for prime in (False,True):
                        c = 0
                        for a in trans:
                            f = static | a
                            assert pf(f) == len(m & {k for k in other if parity(f,(t,k))}) % 2
                            if row == 0:
                                w = 8 * int(f == (bit[frozenset((x,y))] if prime else 0))
                            else:
                                sign = (row==2)*pf(f) + prime*parity(f,bc)
                                w = (-1)**sign
                            c += w * (-1)**parity_dot(f,t,e)
                        assert c == 8*(new if prime else base)
                        cnt["twist_coefficients"] += 1


def constants(cnt):
    ctx.prec=192
    u = arb(1)
    def check(t):
        assert t
        cnt["arb_bounds"] += 1
    # m^k exp(-A m) decreases for m>=1 when k<=3 and A>=12.
    check(32*(-12*u).exp() < u/2)
    check((u/2).exp() - 1 < 3*u/4)
    check(48*u < (4*u).exp())
    check(32**3*(-12*u).exp() < 202*u/1000)
    check((202*u/1000).exp() - 1 < 23*u/100)
    check((23*u/100)**2 < 6*u/100)
    check((-16*u).exp() < u/10000)
    check((4+u/8)*(4+u/8+1)+1 < 23)
    check((8+u/8)*(8+u/8+1)+1 < 76)
    check((23*u).log() < 16*u/5)
    check((76*u).log() < 22*u/5)
    check(4*(23*u).log()+36*u/100 < 15)
    check((76*u).log()+12*u/100 < 5)
    check(64*(-12*u).exp() < u/2)
    check(128**2 < (10*u).exp())
    check(200*10006*u/100000 > 20)
    assert Fraction(2*20-13,4*200**2) == Fraction(27,160000)

def spectra(cnt):
    rng = np.random.default_rng(6719)
    # Near-degenerate tails permitted under the comparison on the half-clock.
    for _ in range(1200):
        eps,loss = 10**rng.uniform(-8,-2.5,size=2)
        loss = max(loss, 2 * eps**2)
        d = rng.integers(2,50)
        a = np.r_[1.,eps*rng.dirichlet(np.full(d,.3))]
        b = np.r_[1.-loss, (loss+eps)*rng.random()*rng.dirichlet(np.full(d,.3))]
        p = (1-(b@b)/(a@a))/2
        assert 0 <= p and p+eps <= 1/128
        assert b.sum() <= 1+eps+1e-13
        for v in (1, 1.0625, 2, 4, 6.25, 8):
            q = (1-(b**(2*v)).sum()/(a**(2*v)).sum())/2
            assert -1e-14 <= q <= (v+.125)*p+eps+1e-13
            cnt["spectator_spectra"] += 1
    # Without the half-clock comparison, equality at l gives no control.
    assert sum(x*x for x in (Fraction(1,2),)*4) == 1
    assert sum(x**4 for x in (Fraction(1,2),)*4) == Fraction(1,4)
    cnt["missing_half_clock"] += 1

    for _ in range(300):
        h = int(rng.integers(3,500))
        m = 2**int(rng.integers(0,14))
        n, l = 2*h*m, 4*h*m*m
        M = int(rng.integers(l,4*l))
        X,Y,B,C = [int(x) for x in rng.integers(M,2*M+1,size=4)]
        assert 1 <= Fraction(B,l) <= 8 and 1 <= Fraction(C,l) <= 8
        assert m*m*Fraction(X,n)*Fraction(Y,n)==Fraction(X*Y,4*h*h)
        cnt["integer_return_boxes"] += 1


def static_tests(cnt):
    rng = np.random.default_rng(959251)
    for _ in range(350):
        n = int(rng.integers(1,10))
        mark = rng.integers(2,size=n)
        mark[-1] = mark[:-1].sum() % 2
        lengths = rng.integers(1,9,size=n)
        L = int(sum(lengths))
        parity = np.cumsum(mark)%2
        s = int(np.dot(parity,lengths))
        r = min(s,L-s)
        d = 4
        ev = np.r_[1., rng.uniform(.08,.95,2*d-1)]
        X = np.eye(2*d)
        for a,k in zip(mark,lengths):
            R = np.zeros_like(X)
            for i in range(2):
                j = i^int(a)
                part = rng.normal(size=(d,d))
                R[d*i:d*(i+1),d*j:d*(j+1)] = part/np.linalg.norm(part,2)
            X = (X @ R)*(ev**k)
        z = sum(ev**L)
        p = sum(ev[d:]**L)/z
        bd = p**(s/L) * (1-p)**(1-s/L) + p**(1-s/L) * (1-p)**(s/L)
        assert abs(np.trace(X))/z <= bd*(1+1e-10) and bd <= (2+1e-13)*p**(r/L)
        cnt["two_flux_patterns"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    twist_checks(cnt)
    constants(cnt)
    spectra(cnt)
    static_tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"Twist transform, scalar bounds, model spectra and integer arithmetic only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

