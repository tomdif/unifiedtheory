"""Exact arithmetic tests for the odd convolution and midpoint recovery."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from random import Random
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_folded_convolution_checks.json"

def prod(xs):
    z = 1
    for x in xs:
        z *= x
    return z


def average(x):
    return sum(x)/Q(len(x))


def conv(x,y):
    n = len(x)
    return [sum(x[i]*y[(j-i)%n] for i in range(n))/Q(n) for j in range(n)]


def power(x,k):
    z = x
    for _ in range(k-1):
        z = conv(z,x)
    return z


def verify(a,b,c,k,l,cnt):
    # Split into one copy, k copies and l copies in a cyclic group.
    assert all(aa*cc >= bb**2 for aa,bb,cc in zip(a,b,c))
    x,y,z = [[power(v,j) for j in (k,l)] for v in (a,b,c)]
    r,s = [min(v) for v in y]
    assert r > 0 and s > 0
    for i in range(2):
        assert all(xx*zz >= yy**2 for xx,yy,zz in zip(x[i],y[i],z[i]))
    floor = r*s
    A,B,C = [conv(conv(u[0],u[1]),v) for u,v in zip((x,y,z),(a,b,c))]
    a0,b0,c0 = map(average,(a,b,c))
    n = len(b)
    if max(b) != b[0]:
        cnt["nondominant_origin"] += 1
    for w in range(n):
        # sqrt(A C) >= (B - floor*b0) + floor*sqrt(a0*c0).
        right = B[w]-floor*b0
        assert right >= 0
        rem = A[w]*C[w]-right**2-floor**2*a0*c0
        assert rem >= 0 and rem**2 >= 4*right**2*floor**2*a0*c0
        if rem**2 == 4*right**2*floor**2*a0*c0:
            cnt["equalities"] += 1
        cnt["radical_inequalities"] += 1
        if k != l:
            cnt["unequal_splits"] += 1
        # Arithmetic mean version with arbitrary positive weight.
        h = Q(3+w,2*n)
        D = h*A[w]+C[w]/h-2*B[w]
        assert D >= 0 and (D+2*floor*b0)**2 >= 4*floor**2*a0*c0
        cnt["weighted_defects"] += 1

    # Test the independent-of-z geometric mean step by taking nth powers.
    R = [p/q for p,q in zip(x[0],y[0])]
    S = [p/q for p,q in zip(x[1],y[1])]
    T = prod(R)*prod(S)
    for m in conv(R,S):
        assert m**n >= T
        cnt["geometric_mean_steps"] += 1


def check_recovery(cnt):
    rng = Random(8020028)
    for n,k,l in product([2,3,4,7,8,11], [1,2,3], [1,2,4]):
        for j in range(12):
            b = [Q(rng.randint(1,18),rng.randint(1,12)) for _ in range(n)]
            if j <= 1:
                b = [b[0]]*n
            u = [Q(rng.randint(1,9),rng.randint(1,8)) for _ in range(n)]
            a = [x*v for x,v in zip(b,u)] if j>1 else b
            c = [x*x/v + (Q(rng.randint(0,6),11) if j%2 else 0)
                 for x,v in zip(b,a)]
            if j <= 1:
                c = [(1+3*j)*x for x in b]
            verify(a,b,c,k,l,cnt)

def check_controls(cnt):
    for n in [2,4,6,8,12,16]:
        for k in range(1,7):
            b = [Q(i == n//2) for i in range(n)]
            a,c = b,[4*x for x in b]
            j = 2*k+1
            assert all(power(x,j)[0] == 0 for x in (a,b,c))
            assert min(power(b,k)) == 0
            assert average(a)*average(c) > average(b)**2
            cnt["failure_without_floor"] += 1
        for q in range(1,16):
            h = Q(q,16)
            b = [1-h*(-1)**i for i in range(n)]
            # Only a constant and one negative Fourier mode.
            for j in range(2,10):
                p = power(b,j)
                exact = [1-h**j*(-1)**i for i in range(n)]
                if j%2:
                    assert p == exact
                    cnt["odd_law"] += 1
                else:
                    assert p != exact and p[0] == 1+h**j
                    cnt["wrong_even_law"] += 1


def check_squares(cnt):
    rng = Random(8040227)
    for n in range(1,15):
        for _ in range(30):
            u, v, w = [],[],[]
            for j in range(n):
                nodes = [(Q(rng.randint(0,10),11),Q(rng.randint(1,15),13))
                         for _ in range(1+j%3)]
                for i, dest in enumerate((u,v,w)):
                    dest.append(sum(a*b**i for a,b in nodes))
            x = Q(rng.randint(1,9),5)
            diff = [x*y-z/x for y,z in zip(u,w)]
            energy = sum(vv**2 for vv in diff)
            defect = sum((x*y)**2+(z/x)**2-2*m*m for y,m,z in zip(u,v,w))
            assert 0 <= energy <= defect and sum(diff)**2 <= n*defect
            cnt["squared_transfer_sums"] += 1
            cnt["squared_transfer_labels"] += n


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check_recovery(cnt)
    check_controls(cnt)
    check_squares(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational diagnostics of convolution bounds, signs and Fourier coefficient sums"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

