"""Exact finite checks of identities used in WILSON_PAIRED_PROBE_DECAY.md."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
import json
import os
from math import prod
from check_wilson_noisy_bands import conjugate, qmul


def add(*qs):
    return tuple(map(sum,zip(*qs)))


def times(k,q):
    return tuple(k*x for x in q)


def dot(q,r):
    return sum(x*y for x,y in zip(q,r))


def word(q):
    u = (1,0,0,0)
    for v in q:
        u = qmul(u,v)
    return u


def pair():
    # Noncommuting rational unit quaternions. Conjugate the last
    # two factors as in the positively oriented Wilson plaquette.
    checks = changed = 0
    for n in range(16):
        frame = []
        for i in range(4):
            v = (1+i,2*n+1,1+((n+3*i)%7))
            d = dot(v,v)
            u = tuple(F(x,1+d) for x in (1-d,*(2*w for w in v)))
            axis = tuple(int(j==1+(i+n)%3) for j in range(4))
            a = 13+2*i+n
            c,s = F(a*a-1,a*a+1),F(2*a,a*a+1)
            center = times(c,u)
            delta = times(s,qmul(u,axis))
            if i>=2:
                center,delta = conjugate(center),conjugate(delta)
            assert dot(center,delta)==0
            for t in (-1,1):
                x = add(center,times(t,delta))
                assert dot(x,x)==1
            frame.append((center,delta))
        even = {}
        for mask in product((0,1),repeat=4):
            if sum(mask)%2==0:
                even[mask] = word([frame[i][x] for i,x in enumerate(mask)])
        original = None
        for signs in product((-1,1),repeat=4):
            def hol(t):
                return word([add(c,times(s*t,v)) for s,(c,v) in zip(signs,frame)])
            avg = times(F(1,2),add(hol(1),hol(-1)))
            predicted = add(*[times(prod(s**z for s,z in zip(signs,mask)),q)
                              for mask,q in even.items()])
            assert avg==predicted
            if original is None:
                original = avg
            changed += int(original != avg)
            checks += 1
    assert changed>0
    return {"exchange_patterns":checks,"changed_face_averages":changed}


def curvature():
    # Verify the one-coordinate score from visit counts, and the
    # first nonconstant term of the symmetric conjugation factor.
    n = 0
    for count in range(1,21):
        for pos,k in product(range(count+1),range(-16,17)):
            z = F(4*pos,count)-2
            u = F(k,16)
            assert (count-pos)/(2-u)-pos/(2+u)==count*(u-z)/(4-u*u)
            assert F(count,9)<=pos/(2+u)**2+(count-pos)/(2-u)**2<=count
            n += 1
    assert F(1,9)-F(4,600)>F(1,10)
    weights = 0
    for i,j in product(range(1,25),repeat=2):
        a,b = F(24+i,24),F(24+j,24)
        assert (a/b+b/a)/2-1==(a-b)**2/(2*a*b)
        weights += 1
    return {"score_cases":n,"symmetric_weights":weights}


def exchange():
    # Integrate out three interior spins. This creates an effective
    # interaction between distant retained spins. The active/absent
    # expansion, the exchange and its TV comparison use exact weights.
    # Retained sites 0,3,4,6, interior sites 1,2,5.
    sites = (0,3,4,6)
    edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,5)]

    @lru_cache(None)
    def H(z):
        def path(h):
            x = [z[0],h[0],h[1],z[1],z[2],h[2],z[3]]
            return prod(4+(1+i%2)*x[a]*x[b] for i,(a,b) in enumerate(edges))
        return sum(path(h) for h in product((-1,1),repeat=3))

    def arguments(z,i,k):
        a = tuple(v if j<i and sites[i]-sites[j]<=k else 0 for j,v in enumerate(z))
        b = tuple(z[i] if j==i else v for j,v in enumerate(a))
        return a,b

    def B(z,i,k):
        a,b = arguments(z,i,k)
        return F(H(b),H(a))

    configs = list(product((-1,1),repeat=4))
    terms = {}
    for i in range(4):
        for j in range(i):
            k = sites[i]-sites[j]
            if k>1:
                vals = {z:B(z,i,k)/B(z,i,k-1) for z in configs}
                if max(vals.values())!=min(vals.values()):
                    terms[(i,k)] = vals,min(vals.values())
    assert terms
    labels = list(terms)
    touched = {label:{j for j in range(4) if abs(sites[j]-sites[label[0]])<=label[1]}
               for label in labels}

    def weight(z,bits):
        val = H((0,0,0,0))*prod(B(z,i,1) for i in range(4))
        for key,on in zip(labels,bits):
            vs,base = terms[key]
            val *= vs[z]-base if on else base
        return val

    total = connected = bias = 0
    pieces = 0
    for z in configs:
        assert H(z)==H(tuple(-v for v in z))
        subtotal = 0
        for bits in product((0,1),repeat=len(labels)):
            mass = weight(z,bits)
            assert mass>=0
            if not mass:
                continue
            pieces += 1
            subtotal += mass
            support = [{i,j} for i,j in combinations(range(4),2) if sites[j]-sites[i]<=1]
            support += [touched[k] for k,a in zip(labels,bits) if a]
            seen = {0}
            for _ in range(4):
                for clique in support:
                    if seen.intersection(clique):
                        seen.update(clique)
            if 3 in seen:
                connected += mass
            else:
                y = tuple(-v if i in seen else v for i,v in enumerate(z))
                assert weight(y,bits)==mass
                assert y[0]*y[3]==-z[0]*z[3]
        assert subtotal==H(z)
        bias += z[0]*z[3]*subtotal
        total += subtotal
    assert 0<abs(bias)<=connected<total
    return {"nonconstant_terms":len(labels),"positive_pieces":pieces,
            "absolute_end_correlation":str(abs(bias)/total),
            "connection_probability":str(connected/total)}


def walks():
    tests = 0
    for n in (3,4,5,6,7):
        pairs = list(combinations(range(n),2))
        # Enumerate shortest paths through overlapping deterministic
        # neighborhoods and arbitrary extra cliques, including shortcuts.
        cliques = [set(range(i,j+1)) for i,j in pairs if j-i>=3]
        for bits in product((0,1),repeat=len(cliques)):
            on = [c for c,b in zip(cliques,bits) if b]
            def linked(i,j):
                return abs(i-j)<=2 or any({i,j}<=c for c in on)
            possible = []
            for visits in product((0,1),repeat=n-2):
                path = [0]+[i+1 for i,b in enumerate(visits) if b]+[n-1]
                if all(linked(i,j) for i,j in zip(path,path[1:])):
                    possible.append(path)
            best = min(map(len,possible))
            for path in possible:
                if len(path)>best:
                    continue
                assert all(not linked(i,j) for k,i in enumerate(path) for j in path[k+2:])
                assert all(sum({i,j}<=c for i,j in zip(path,path[1:]))<=1 for c in on)
                centers = path[1:-1:2]
                assert len(centers)==(len(path)-1)//2
                assert all(abs(i-j)>2 for i,j in combinations(centers,2))
                tests += 1
    return {"shortest_paths":tests}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    args = parser.parse_args()
    result = {f.__name__:f() for f in (pair,curvature,exchange,walks)}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("TypicalOrbit","PairedProbeDecay")
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
