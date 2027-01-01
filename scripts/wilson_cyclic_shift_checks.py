"""Cyclic and half-shift comparisons. Integer generators and Gaussian controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from flint import arb, ctx
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cyclic_shift_checks.json"


def lattices(q,t,cnt):
    P = q**4*t
    rows = []
    for d in range(4):
        a = (t*q**d,)+(P//q,)*d+(P,)*(3-d)
        beta = (Q(0),)*d+tuple(Q(1,q**k) for k in range(1,4-d))
        assert prod(a)==P**3*t
        shifts = [x*f for x,f in zip(a[1:],beta)]
        assert all(v.denominator==1 for v in shifts)
        z = np.diag(a).astype(object)
        z[1:,0] = [int(x) for x in shifts]
        if d:
            # Previous time generator is retained as the exchange closing.
            # After its non-clock components are dropped, this is exactly z.
            prev = rows[-1][2].copy()
            block = np.eye(4,dtype=int).astype(object)
            block[0,0] = q
            block[d,0] = -1
            block[0,d] = 1
            block[d,d] = 0
            assert block[0,0]*block[d,d]-block[0,d]*block[d,0]==1
            prev = prev@block
            assert prev[d,d]==P//q and prev[d,0]==0
            prev[:,d]=z[:,d]
            assert np.array_equal(prev,z)
            cnt["basis_exchanges"]+=1
        rows.append((a,beta,z))
    assert set(rows[-1][0])=={P//q}
    return rows


@lru_cache(maxsize=None)
def eig(x):
    return 2-2*(arb(2*x.numerator)/x.denominator).cos_pi()


def gaussian(a,b,masses):
    # Massive nearest-neighbor real scalar. Period (t, beta*X).
    # All non-shape constants drop out at equal four-volume.
    t,x,y,z=a
    h = Counter()
    for i,j,k in product(range(x),range(y),range(z)):
        p = (i*b[0]+j*b[1]+k*b[2])%1
        base = (Q(i,x),Q(j,y),Q(k,z))
        for r in range(t):
            vals = base+((r-p)/t,)
            h[tuple(sorted(min(v%1,(-v)%1) for v in vals))]+=1
    assert sum(h.values())==prod(a)
    bands = [(sum(eig(u) for u in key),num) for key,num in h.items()]
    return [-sum(num*(m+v).log() for v,num in bands)/2 for m in masses]


def compare(cnt):
    ctx.prec=192
    for q,t in product([2,3,4,7,16,32,2**10],[1,3,15]):
        lattices(q,t,cnt)
    a = lattices(2,1,cnt)
    masses=[arb(1)/100,arb(1),arb(9)]
    gs = [gaussian(x,y,masses) for x,y,_ in a]
    raw = gaussian(a[0][0],(Q(0),)*3,masses)
    for i in range(len(masses)):
        assert raw[i]>gs[0][i]
        for l in range(3):
            assert gs[l+1][i]>gs[l][i]
            cnt["gaussian_cyclic_drops"]+=1
        assert raw[i]-gs[0][i]>raw[i]-gs[3][i]
        cnt["gaussian_shape_deficits"]+=1

    for P in [1,2,3]:
        base = [(P,)*(4-r)+(2*P,)*r for r in range(4)]+[(2*P,)*4,(2*P,)*3+(4*P,)]
        A = [gaussian(x,(Q(0),)*3,masses) for x in base]
        for r in range(4):
            shape = (4*P,)+base[r][1:]
            b = gaussian(shape,(Q(0),)*3,masses)
            for i in range(len(masses)):
                assert 3*A[r+1][i]<2*A[r][i]+b[i]
                cnt["gaussian_chords"]+=1
            if r==3:
                assert all(x.overlaps(y) for x,y in zip(b,A[5]))
                continue
            w = gaussian((P,)+shape[:1]+shape[2:],(Q(1,2),Q(0),Q(0)),masses)
            for i in range(len(masses)):
                ell=b[i]-w[i]
                assert ell>0 and w[i]<A[r+2][i]
                assert 2*(A[r+1][i]-A[r][i]) < A[r+2][i]-A[r+1][i]+ell
                cnt["gaussian_half_shifts"]+=1


def bounds(cnt):
    rng = Random(311)
    for _ in range(10):
        A=[Q(rng.randrange(1,300)) for _ in range(12)]
        B=max(A)+1
        C=B
        for i in range(12,60):
            k,ell = rng.randrange(1,i//4+1),Q(rng.randrange(10*i),7)
            a=Q(1,2**(4*k))
            h=A[i-k]+ell
            c=3*a*h
            v=(A[-1]+15*c)*rng.randrange(71,101)/100
            C=(1+45*a)*C+45*a*ell
            assert 1+v<=B+45*a*(B+ell)
            B=max(B,1+v)
            assert B<=C
            A.append(v)
            cnt["exact_recurrences"]+=1
    for j in range(128,4097):
        k=((j**3-1).bit_length()+3)//4
        q=2**k
        assert j**3<=q**4<16*j**3
        assert 4*k+1<j and 3*k<j
        assert Q(j,q**4)<=Q(1,j**2)
        cnt["schedules"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    compare(cnt)
    bounds(cnt)
    s=json.dumps({"counts":cnt, "scope":"integer bases, 192-bit Gaussian intervals and rational bounds only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

