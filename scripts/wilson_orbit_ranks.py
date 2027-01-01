"""Checks for moment return, orbit ranks, and the thermal diagonal bound.

Only checks finite identities and models. No assumption about a Wilson
measure or the thermodynamic behavior of its density is tested numerically.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
from random import Random
from flint import arb, arb_mat, ctx
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_orbit_ranks.json"


def power(a,k):
    if k==1:
        return a
    b = power(a,k//2)
    return (b*b)*a if k%2 else b*b


def slab_test():
    # A symmetric, stochastic, positive definite heat step with no
    # translation degeneracy. A small leakage also tests slow sectors.
    trials = slow = 0
    worst_ppm = 0
    rng = Random(29155)
    for m in (3,5,8):
        for base in (10,10000):
            grid = range(m)
            a = [[0]*m for _ in grid]
            for i,j in combinations(grid,2):
                a[i][j] = a[j][i] = rng.randrange(1,7)
            for i in grid:
                a[i][i] = m*base-sum(a[i])
            W = arb_mat(a)/(m*base)
            Q = W*W
            for S,d,l in product((17,48,137),(1,4,7),(1,3)):
                r = S-d-2*l
                assert r>0
                ker = power(Q,d)
                heat = power(Q,S-d)
                z = power(Q,S).trace()
                law = [[ker[i,j]*heat[i,j]/z for j in grid] for i in grid]
                one = arb(1)
                def diag(k):
                    kheat = power(Q,k)
                    u = arb_mat([[(kheat[i,i]/kheat.trace()).sqrt()] for i in grid])
                    return power(Q,l)*u
                def tv(v):
                    return sum(abs(law[i][j]-ker[i,j]*v[i,0]*v[j,0]) for i in grid for j in grid)
                g = diag(S)
                q = diag(r)
                err = tv(g)
                upper = (heat.trace()-power(Q,S+2*l).trace())/z+one-power(Q,S+2*l+d).trace()/z
                assert err<upper
                assert tv(q)<2*(one-z/power(Q,r).trace())
                for i,j in product(grid,repeat=2):
                    # Strict by positive off-diagonal smoothing.
                    assert ker[i,j]*q[i,0]*q[j,0] > law[i][j]*z/power(Q,r).trace()
                if z>arb(3)/2:
                    slow += 1
                worst_ppm = max(worst_ppm,int((err*10**6).upper().ceil().unique_fmpz()))
                trials += 1
    return dict(models=trials,trace_above_three_halves=slow,max_error_upper_e6=worst_ppm)


def sign(x):
    return 1-2*(bin(x).count("1")%2)


def returns():
    # Spatial translations act on the first r bits by XOR. Hidden states
    # leave several independent levels per momentum. Thermal test basis
    # is the simultaneous Walsh basis. All quantities below are rational.
    rng = Random(316)
    trials = 0
    for r,hidden in [(1,2),(2,1),(3,1)]:
        n = r+hidden
        V = 1<<r
        X = 1<<n
        epochs = 13
        for _ in range(4):
            slopes = [F(rng.randint(2,13),16) for j in range(n)]
            lam = [F(1)]*X
            for i in range(X):
                for a,b in enumerate(slopes):
                    if i&(1<<a):
                        lam[i] *= b
            rho = [v**epochs for v in lam]
            z = sum(rho)
            mark = [rng.choice([-1,1]) for i in range(X)]
            def walsh(f):
                return [F(sum(f[i]*sign(i&k) for i in range(X)),X) for k in range(X)]
            f = walsh(mark)
            for delay in (1,3):
                c = [sum(rho[j]*(lam[i]/lam[j])**delay*f[i^j]**2
                         for i,j in product(range(X),repeat=2) if (i^j)%V==k)/z
                     for k in range(V)]
                paired = [walsh([mark[i]*mark[i^u] for i in range(X)]) for u in range(V)]
                intact = []
                for a in range(X):
                    intact.append(sum(w[a]**2 for w in paired)*V)
                same = sum(rho[j]*(lam[i]/lam[j])**delay*intact[i^j]
                           for j in range(X) for i in range(j%V,X,V))/z
                H = V**2 * sum((sum(w[k]*v[k] for k in range(h,X,V)))**2
                               for w in paired for v in paired for h in range(V))
                right = (sum(lam[k]**(2*delay) for k in range(0,X,V))
                         *sum(a**(epochs-2*delay) for a in lam)/z)
                assert same >= V**2*sum(a*a for a in c)
                assert V*sum(a*a for a in c)>=sum(c)**2
                assert same**2 <= right*H
                # All masks are tested for positive convolution return.
                for mask in range(1,1<<V):
                    d = [c[k] if mask&(1<<k) else 0 for k in range(V)]
                    pair = [sum(d[k]*d[k^j] for k in range(V)) for j in range(V)]
                    size = sum(x>0 for x in pair)
                    assert sum(x*x for x in pair)*size>=sum(d)**4
                    trials += 1
    return trials

POINT = [(p,q) for p in permutations(range(3)) for q in product([-1,1],repeat=3)]


def image(x,g):
    p,q = g
    return tuple(q[i]*x[p[i]] for i in range(3))


def affine(p, side):
    return tuple(v%side for v in p)


def alignments():
    total = 0
    extras = []
    for n in (2,3,4,5,6):
        # Match tuples as formal functions of the independent variables.
        good = []
        for perm in permutations(range(n)):
            for rot in POINT:
                total += 1
                if rot[0]!=(0,1,2):
                    continue
                ok = True
                for i in range(1,n):
                    for a in range(3):
                        s = rot[1][a]
                        z = Counter()
                        for term,v in ((i,1),(0,-1),(perm[i],-s),(perm[0],s)):
                            z[term]+=v
                        if any(z.values()):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    good.append((perm,rot[1]))
        assert (tuple(range(n)),(1,1,1)) in good
        if n==2:
            assert ((1,0),(-1,-1,-1)) in good
        assert len(good)==1+int(n==2)
        extras.append(len(good))
    # Direct check of the change of variables h' = h - x - y.
    tests = 0
    for p in (5,8,12,17):
        for x,y,h in product(range(p),repeat=3):
            z = (h-x-y)%p
            assert ((h-x)%p,(h-y)%p)==((y+z)%p,(x+z)%p)
            tests += 1
    return dict(systems=total,identically_matching=extras,swaps=tests)


def gram(side,n):
    # Product Markov model. Each local spin carries the same nonzero
    # energy. Distinct unordered sets are orthogonal Walsh vectors.
    pts = list(product(range(side),repeat=3))
    V = len(pts)
    def add(x,y):
        return tuple((a+b)%side for a,b in zip(x,y))
    # Enumerate orbits directly, including stabilizers of short sets.
    covered = set()
    tr = hs = nm = 0
    hist = Counter()
    for x in combinations(pts,n):
        if x in covered:
            continue
        orb = set()
        for g in POINT:
            y = [image(a,g) for a in x]
            for h in pts:
                orb.add(tuple(sorted(add(a,h) for a in y)))
        assert orb.isdisjoint(covered)
        covered.update(orb)
        k = len(orb)
        hist[k]+=1
        assert 48*V%k==0
        # In the ordered list the k unordered sets occur n! times each.
        m = factorial(n)*k
        tr += F(m,k)
        hs += F(m*m,k*k)
        nm += m
    assert nm==factorial(V)//factorial(V-n)
    assert tr**2==hs*sum(hist.values())
    assert sum(hist.values())>=F(nm,48*V*factorial(n))
    return dict(side=side,n=n,tuple_count=nm,rank=sum(hist.values()),
                gram_trace=int(tr),gram_HS_sq=int(hs),
                orbit_sizes=sorted((k,v) for k,v in hist.items()))


def origins():
    # Grid placement with leftover ticks, one selected mark and a
    # bounded number of other supports at arbitrary fine-grid points.
    rng = Random(326)
    count = 0
    for m,L in product((20,38,64),(100000,353952)):
        for _ in range(75):
            side = m*L+rng.randrange(0,2*m,4)
            centers = [0]+[rng.randrange(side) for i in range(10)]
            for a in range(1,5):
                found = False
                for offset in range(a*L//10-L//1000+2,a*L//10+L//1000-2):
                    low = -(m//2)*L-offset
                    x = [(p-low)%side for p in centers]
                    if all(y<m*L and 3<y%L<L-3 for y in x):
                        found = True
                        break
                assert found
                count += 1
    return count


def verify():
    ctx.prec = 224
    return dict(slab=slab_test(),return_masks=returns(),algebra=alignments(),
                gram=[gram(p,n) for p,n in ((4,2),(5,2),(8,2),(3,4))],
                grid_placements=origins())


if __name__=="__main__":
    ap = ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    record = json.dumps(verify(),indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    else:
        assert OUT.read_text()==record
    print(record,end="")

