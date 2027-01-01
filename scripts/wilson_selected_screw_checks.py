"""Exact tests of translated moments and the doubled cochain. No spectral inputs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_selected_screw_checks.json"


def conv(u,v):
    return [sum(x*v[(i-j)%len(v)] for j,x in enumerate(u)) for i in range(len(v))]


def cp(u,n):
    r=[1]+[0]*(len(u)-1)
    for _ in range(n):
        r=conv(r,u)
    return r


def moments(c):
    """Unnormalized convolution counts. One factor N remains after clearing group denominators."""
    rng=np.random.default_rng(2799)
    for N in range(2,13):
        for _ in range(5):
            u,v,w,g=[rng.integers(0,8,N).tolist() for _ in range(4)]
            p=conv(conv(u,v),w)
            rev=[g[-j] for j in range(N)]
            q=conv(p,conv(g,rev))
            for a in range(N):
                assert N*max(u)*max(w)*sum(v)*q[a]>=(sum(g)*p[a])**2
                c['translated_pair_insertions']+=1
        for k in range(1,6):
            n=2*k+3
            # Two rates at every shift, with distinct even masses in the two bins.
            b=[2+min(i,N-i)%2 for i in range(N)]
            d=[1+(min(i,N-i)+1)%4 for i in range(N)]
            for i in range(2*k+1):
                m=[r*2**i+s*3**i for r,s in zip(b,d)]
                lhs=cp(m,n)
                rhs=[0]*N
                for j in range(n+1):
                    weights=conv(cp(b,j),cp(d,n-j))
                    for a in range(N):
                        rhs[a]+=comb(n,j)*weights[a]*(2**j*3**(n-j))**i
                assert lhs==rhs
                c['translated_product_moments']+=N
            assert 610*k+220*k*k+180*k*k<1199*k*k
            assert 40*k+46<=86*k
            assert 3*(2*k+3)+3<100**(10*k)
            c['bin_margins']+=1
    f=[0,0,1,0]
    assert cp(f,3)[0]==0 and cp(f,3)[2]==1
    assert all(cp(f,2*k+3)[2]==1 for k in range(1,50))
    c['shifted_singletons']+=49


def joins(c):
    """Sign bits are in F_2. Take a transverse torus with a seam at each wrap."""
    for nx,ny in [(4,4),(4,5),(6,4),(5,5)]:
        dims=(nx,ny)
        sites=list(product(range(nx),range(ny)))
        for a in sites:
            for h in product(range(2),repeat=2):
                def shift(z):
                    return tuple((z[i]+a[i])%dims[i] for i in range(2))
                def w(z):
                    return sum(h[i]*((z[i]+a[i])//dims[i]) for i in range(2))%2
                def eta(z,i):
                    return int(z[i]+1==dims[i])*h[i]
                for z in sites:
                    for i in range(2):
                        zz=list(z)
                        zz[i]=(zz[i]+1)%dims[i]
                        arrival=eta(shift(z),i)
                        assert eta(z,i)^w(z)^w(zz)==arrival
                        # (source sheet, target sheet) determines the crossed x plaquette.
                        for sheet in (0,1):
                            bit=(sheet*w(z))^((1-sheet)*arrival)^(sheet*w(zz))^(sheet*eta(z,i))
                            assert bit==arrival
                            c['arrival_plaquettes']+=1
                for t in (3,4):
                    def canonical(x,u,v):
                        j,x=divmod(x,t)
                        return (x+t*(j%2),(u+j*a[0])%nx,(v+j*a[1])%ny)
                    def lift(x,u,v):
                        return (x,u-(x//t)*a[0],v-(x//t)*a[1])
                    def deck(pt):
                        x,u,v=lift(*pt)
                        return canonical(x+t,u-a[0],v-a[1])
                    def inv(pt):
                        return canonical(*[-v for v in lift(*pt)])
                    for z in sites:
                        for x in range(2*t):
                            pt=(x,*z)
                            assert deck(pt)==((x+t)%(2*t),*z)
                            assert deck(deck(pt))==inv(inv(pt))==pt
                            assert deck(inv(pt))==inv(deck(pt))
                            c['paired_vertices']+=1

def lengths(c):
    for k in range(1,1001):
        L=F(1,2)+k
        B=(2*k+1)*L
        assert (L-L/2)/(B-L/2)==F(1,4*k+1)
        assert F(100,4*k+1)-F(1,k)>=F(19,k)
        assert k**3*L/4>=k*k*B/12
        for i in range(5):
            f=lambda x: 1/x**(i+1)
            assert f(L)+f(3*L)-2*f(2*L)>=f(3*L)
            c['long_tail_bounds']+=1
        c['rank_thresholds']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    moments(cnt)
    joins(cnt)
    lengths(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite convolution, cochain and pressure examples only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

