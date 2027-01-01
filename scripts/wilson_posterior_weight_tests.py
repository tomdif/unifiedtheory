"""Exact finite checks of component exchange, event retention, redraw, and score insertion."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as R
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions required")
OUT = Path(__file__).resolve().parents[1]/"data/wilson_posterior_weight_tests.json"
N = 4
Z = list(product(range(3), repeat=N))
EDGES = ((0,1), (1,2), (2,3), (0,3))
COMP = set(range(N))


@lru_cache(None)
def raw(z):
    u = list(z)
    for i in (1,3):
        u[i] = (z[i]+z[i-1])%3
    return tuple(u)


@lru_cache(None)
def read(z):
    a,b,c,d = raw(z)
    return 7*a*b+13*b*c+5*a*c*d-3*d*b-8*b+3*c-3


def score(z):
    a,b,_,_ = raw(z)
    return 2*b-a*b+12*a


def one(z):
    return prod(1+((i+1)*(t+2))%5 for i,t in enumerate(z))


def weight(z, i, j):
    return 3+((7*i+3*j+5*z[i]+4*z[j]+2*z[i]*z[j])%4)


P = {z:one(z)*prod(weight(z,*e) for e in EDGES) for z in Z}
ZZ = sum(P.values())
assert len(set(map(raw,Z))) == len(Z)


@lru_cache(None)
def graph(opened):
    sets = [{i} for i in COMP]
    for i,j in opened:
        a = next(s for s in sets if i in s)
        b = next(s for s in sets if j in s)
        if a is not b:
            a.update(b)
            sets.remove(b)
    return tuple(frozenset(s) for s in sets)


def options(x,y):
    out = []
    for i,j in EDGES:
        w = weight(x,i,j)*weight(y,i,j)
        force = 2 in (x[i],x[j],y[i],y[j])
        out.append(((2, w),) if force else ((0, 8), (1, w-8)))
    return out


def swap(x,y,s):
    return tuple(b if i in s else a for i,(a,b) in enumerate(zip(x,y)))


def signatures(x,y,bits):
    return one(x)*one(y)*prod(dict(t)[b] for t,b in zip(options(x,y), bits))


def redraw_support(c):
    return c | frozenset(i+1 for i in c if i in (0,2))


@lru_cache(None)
def cond(x, c):
    indices = COMP - redraw_support(c)
    arr = [z for z in Z if all(raw(z)[i]==raw(x)[i] for i in indices)]
    mass = sum(P[z] for z in arr)
    return R(sum(P[z]*read(z) for z in arr),mass), R(sum(P[z]*read(z)**2 for z in arr),mass)


def moments():
    counts = Counter()
    mass, energy, cov, l2 = 0, 0, 0, 0
    first, other = defaultdict(int), defaultdict(int)
    cond_tests = set()
    for x,y in product(Z,repeat=2):
        subtotal = 0
        for items in product(*options(x,y)):
            bits = tuple(b for b,w in items)
            w = one(x)*one(y)*prod(w for b,w in items)
            assert w > 0
            subtotal += w
            cs = graph(tuple(e for e,b in zip(EDGES, bits) if b))
            counts["graph_pieces"] += 1
            counts["mixed_pieces"] += int(len(set(bits))==3)
            for mask in range(1<<len(cs)):
                u = frozenset().union(*(c for i,c in enumerate(cs) if mask>>i&1))
                xx,yy = swap(x,y,u),swap(y,x,u)
                assert signatures(xx,yy,bits) == w
                assert swap(xx,yy,u) == x and swap(yy,xx,u) == y
                counts["involutions"] += 1
            active = frozenset().union(*(c for c in cs if c & {0,1}))
            assert score(swap(x,y,active)) == score(y)
            cov += w*score(x)*(read(x)-read(swap(x,y,active)))
            l2 += w*(read(x)-read(y))**2
            for c in cs:
                z = swap(x,y,c)
                assert all(raw(z)[i]==raw(x)[i] for i in COMP-redraw_support(c))
                first[c,x] += w
                other[c,z] += w
                energy += w*(read(x)-read(z))**2
                counts["supports"] += 1
                if c != frozenset(COMP) and redraw_support(c) != c:
                    cond_tests.add(c)
        assert subtotal == P[x]*P[y]
        mass += subtotal
    assert first==other
    assert mass==ZZ*ZZ and energy>=l2>0
    assert cov==(ZZ*sum(P[z]*score(z)*read(z) for z in Z) -
                 sum(P[z]*score(z) for z in Z)*sum(P[z]*read(z) for z in Z)) != 0
    paid = R(0)
    for (c,x),w in first.items():
        m,s = cond(x,c)
        paid += w*(read(x)**2-2*read(x)*m+s)
    assert 4*paid >= energy
    counts["nontrivial_raw_enlargements"] = len(cond_tests)
    assert min(counts.values())>0
    return {"counts":dict(counts), "mass":mass, "raw_difference":l2,
            "component_bound":energy,"auxiliary_redraw_bound":str(4*paid),
            "score_cov_numerator":cov}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    s=json.dumps(moments(),sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()
