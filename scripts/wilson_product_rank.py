"""Integer and rational checks of spatial isolation, product rank and trace weights.

The sign models check algebraic identities. They do not verify a claim about
the interacting Wilson trace. No local files are read except the saved record.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_product_rank.json"


def forest_check(labels):
    # Vertices are distinct indices, even at coincidences.
    m = len(labels)
    nearest = [min((abs(x-y), j) for j,y in enumerate(labels) if i != j)
               for i,x in enumerate(labels)]
    parent = [p for _,p in nearest]
    for i in range(m):
        x = i
        for _ in range(m):
            if parent[x] < 0:
                break
            x = parent[x]
            if x == i:
                parent[i] = -1
                break
    roots = [i for i,p in enumerate(parent) if p < 0]
    assert 1 <= len(roots) <= m//2
    for i in range(m):
        x = i
        for _ in range(m):
            if x in roots:
                break
            x = parent[x]
        assert x in roots
    # Rational majorant for (1+r)^(-4/3).
    den = []
    for d,_ in nearest:
        third = 1
        while (third+1)**3 <= 1+d:
            third += 1
        b = (1+d)*third
        assert b**3 <= (1+d)**4
        den.append(b)
    assert prod(den) >= prod(den[i] for i,p in enumerate(parent) if p >= 0)
    return prod(den)


def forests():
    tests = 0
    records = []
    for n,Q in [(1,14),(2,14),(3,9),(4,7),(5,6),(6,6)]:
        weights = Counter()
        counts = 0
        for seq in combinations_with_replacement(range(Q),2*n):
            mult = factorial(2*n)//prod(factorial(v) for v in Counter(seq).values())
            weights[forest_check(seq)] += mult
            counts += mult
            tests += 1
        assert counts == Q**(2*n)
        total = sum(F(v,j) for j,v in weights.items())
        # Sum of the rational envelope on this finite interval.
        A = 1+2*sum(F(1, (d+1)*max(j for j in range(1,Q+1) if j**3<=1+d))
                  for d in range(1,Q))
        bd = sum(comb(2*n,c)*(2*n*A)**(2*n-c)*Q**c for c in range(1,n+1))
        assert total <= bd <= (16*A*A*n*Q)**n
        records.append([n,Q,counts,str(total)])
    return dict(multisets=tests, ordered_tuples=sum(x[2] for x in records), rows=records)


def simultaneous():
    rng = Random(821001)
    corners = selected = motions = rem = 0
    for _ in range(320):
        n = rng.choice([2,4,6,8])
        m = 2*rng.randrange(65,1024)
        H = 1300
        P = m*H+rng.randrange(0,2*H)
        D = 4*rng.randrange(1,40)
        ell, j = divmod(P*D,m)
        assert H*D <= ell <= 2*H*D and j < m
        rem += j != 0
        q = [m//3+rng.randrange(m//4) for _ in range(2*n)]
        r = [min(abs(x-y) for h,y in enumerate(q) if h!=i) for i,x in enumerate(q)]
        I = [i for i,z in enumerate(r) if z >= 8]
        rad = [z//4 if z >= 8 else 0 for z in r]
        selected += len(I)
        for i in I:
            assert rad[i]*ell//2 > 4*D
            for h in range(2*n):
                if h!=i:
                    assert 2*(rad[i]+rad[h]) <= abs(q[i]-q[h])
                    motions += 1
        # All boundary corners through 10 moving marks, deterministic samples above.
        choices = product((-1,1),repeat=len(I)) if len(I)<=10 else (
                [rng.choice((-1,1)) for _ in I] for _ in range(80))
        for signs in choices:
            labels = q.copy()
            for i,sign in zip(I,signs):
                labels[i] += sign*rad[i]
            cnt = Counter(labels)
            assert all(cnt[labels[i]]==1 for i in I)
            assert min(labels) >= 0 and max(labels) < m
            corners += 1
    return dict(corners=corners, selected=selected, ordered_clearances=motions,
                trials=320, nonempty_remainders=rem)


def isolation():
    rng = Random(4783)
    trials = 0
    for length in [8,30,100,257]:
        for ell in [2,4,8,20]:
            P = 100*(ell+1)*length
            for _ in range(25):
                x = [rng.randrange(P) for _ in range(ell)]
                # Choose an integer in the admissible interval by merging forbidden arcs.
                bad = []
                for a in x:
                    for b in [a,(-a)%P]:
                        bad.extend((b+k*P-length,b+k*P+length) for k in (-1,0,1))
                u = P//4
                for a,b in sorted(bad):
                    if a <= u <= b:
                        u = b+1
                assert P//4 <= u <= 3*P//4
                assert all(length < (u+h)%P < P-length for a in x for h in (a,-a))
                trials += 1
    return trials


def walsh(values):
    a = list(values)
    m = 1
    while m < len(a):
        for i in range(0,len(a),2*m):
            for j in range(i,i+m):
                a[j],a[j+m] = a[j]+a[j+m],a[j]-a[j+m]
        m *= 2
    return a


def rotate(v,l):
    return (v>>1) | ((v&1)<<(l-1))

def model(l,n,p,q,t):
    # l independent stationary signs with one-step autocorrelation p/q.
    # The mark uses the normalized second difference of step two. G is g/4.
    T = 12
    u = 2*t
    V = 2**l
    dim = range(V)
    b = [bin(x).count("1") for x in dim]
    lam = [p**h*q**(l-h) for h in b]
    z = sum(a**T for a in lam)
    g = [[sum(a*(1-2*((v>>((x+k)%l))&1)) for k,a in ((0,1),(2,-2),(4,1)))
          for v in dim] for x in range(l)]
    mats = []
    for xs in combinations_with_replacement(range(l),n):
        m = factorial(n)//prod(factorial(v) for v in Counter(xs).values())
        mats.append((m,walsh([prod(g[x][v] for x in xs) for v in dim])))
    assert sum(m for m,_ in mats)==l**n
    def gram(f,h,s):
        return sum(lam[j]**(T-s)*lam[i]**s*f[i^j]*h[i^j] for i in dim for j in dim)

    def one(x):
        f = walsh(g[x])
        return gram(f,f,t)

    single = one(0)
    assert single>0 and all(one(x)==single for x in range(l))
    # The comparison is in the raw integer normalization.
    trace = sum(m*gram(f,f,t) for m,f in mats)
    assert trace*(z*V*V)**(n-1) >= l**n*single**n
    second = sum(m*h*gram(f,k,0)**2 for m,f in mats for h,k in mats)
    a = [sum(m*f[r]**2 for m,f in mats) for r in dim]
    assert second >= sum((lam[j]**T*a[i^j])**2 for i in dim for j in dim)

    def check_cut(r):
        selected = [j for j in dim if b[j]<=r]
        low = sum(lam[j]**(T-t)*lam[i]**t*a[i^j] for j in selected for i in dim)
        W = sum(lam[i]**u for i in dim)*sum(F(1,lam[j]**u) for j in selected)
        assert low**2 <= W*second
        assert W <= F(sum(k**u for k in lam)**2,min(lam[j] for j in selected)**(2*u))
        tail = sum(lam[j]**T for j in dim if j not in selected)
        den = V*V*4**(2*n)
        assert (trace-low)**2 <= tail*z*(den*l**n)**2

    for r in range(l+1):
        check_cut(r)

    splits = 0
    for x,(m,f) in enumerate(mats):
        for y,(h,k) in enumerate(mats):
            if x!=y and (11*x+7*y)%13!=0:
                continue
            B = [[sum(lam[i]**t*f[i^j]*k[i^r] for i in dim) for j in dim]
                 for r in dim]
            left = sum(lam[j]**(T-2*t)*B[j][j]**2 for j in dim)
            assert left <= z*V**4*4**(4*n)
            for a1 in (1,3,5):
                a2 = T-u-a1
                assert a2>0
                right = sum(lam[r]**a1*lam[j]**a2*B[r][j]**2 for r in dim for j in dim)
                assert left <= right <= z*V**4*4**(4*n)
                splits += 1

    # Cyclic translations, all coordinate permutations, simultaneous sign flip.
    orbits = set()
    mom = [0]*l
    for i in dim:
        if i in orbits:
            continue
        j = rotate(i,l)
        d = 1
        orbits.add(i)
        while i!=j:
            orbits.add(j)
            j = rotate(j,l)
            d += 1
        for r in range(l):
            if r*d%l == 0:
                mom[r] += lam[i]**u
    assert sum(mom)==sum(x**u for x in lam)
    inv = [p**h*q**(l-h) for h in range(0,l+1,2)]
    assert max(mom)==mom[0] <= 2*factorial(l-1)*sum(x**u for x in inv)
    for vals in (lam,inv):
        z1 = sum(x**u for x in vals)
        z2 = sum(x**(2*u) for x in vals)
        assert F(z1,lam[0]**u) <= F(z1*z1,z2) <= F(z1,lam[0]**u)**2
    return splits,l+1,l


def verify():
    models = [model(l,n,p,16,t) for l,n in ((3,2),(3,4),(4,2),(4,4),(5,2))
              for p,t in ((1,1),(11,2),(15,3))]
    return dict(isolation_time_choices=isolation(), grids=simultaneous(),
                forests=forests(), matrix_checks=dict(models=len(models),
                split_tests=sum(x for x,_,_ in models), energy_cuts=sum(y for _,y,_ in models),
                momenta=sum(z for _,_,z in models), ratios=2*len(models)))


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    record = json.dumps(verify(),indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    else:
        assert OUT.read_text()==record
    print(record,end="")

