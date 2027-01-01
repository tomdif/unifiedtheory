"""Finite ring diagnostics for product domination and simultaneous shortening."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import prod, log, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_separated_ring_checks.json"


def transfer(d,rng):
    U=np.array([[rng.randrange(1,8) for _ in range(d)] for _ in range(d)],dtype=object)
    G=U@U.T
    p=max(G.sum(axis=1))+rng.randrange(1,11)
    G+=np.diag(p-G.sum(axis=1))
    assert (G==G.T).all() and (G.sum(axis=1)==p).all()
    return G,p


def ring(d,s,g,rng,cnt):
    # All kernel entries below carry the same suppressed denominator p**length.
    G,p=transfer(d,rng)
    j=len(s)
    L=sum(s)+sum(g)
    powg=[np.identity(d,dtype=object)]
    for _ in range(2*L):
        powg.append(G@powg[-1])
    for t in set(s+g):
        for a,b in product(range(d),repeat=2):
            K=powg[t]
            assert K[a,b]**2<=K[a,a]*K[b,b]
            cnt["squared_kernel_inequalities"]+=1

    Z=[int(np.trace(K)) for K in powg]
    assert min(Z[t]-p**t for t in range(len(Z)))>=0
    def weight(i,a,b):
        return sqrt(powg[g[i-1]][a,a]*powg[g[i]][b,b])*powg[s[i]][a,b]
    sums=[sum(weight(i,a,b) for a,b in product(range(d),repeat=2)) for i in range(j)]
    assert prod(sums)<=p**sum(s)*prod(Z[t] for t in g)*(1+1e-12)

    u0=u1=u2=dot=r0=r1=r2=0
    joint=np.zeros((d*d,d**(2*(j-1))))
    for e in product(range(d),repeat=2*j):
        a,b=e[::2],e[1::2]
        f=(7*sum(a)+3*sum(b)+prod(e))%11
        U=prod(powg[t][a[i],b[i]] for i,t in enumerate(s))
        V=prod(powg[t][b[i],a[(i+1)%j]] for i,t in enumerate(g))
        u0+=U*U
        u1+=U*U*f
        u2+=U*U*f*f
        dot+=f*U*V
        r0+=U*V
        r1+=V*V
        r2+=V*V*f*f
        if U:
            idx=sum(d**k*v for k,v in enumerate(e[2:]))
            joint[a[0]*d+b[0],idx]=U*V/Z[L]
            assert V**2<=prod(powg[t][b[i],b[i]]*powg[t][a[(i+1)%j],a[(i+1)%j]]
                               for i,t in enumerate(g))
            cnt["pointwise_product_checks"]+=1
    assert r0==Z[L] and u0==prod(Z[2*t] for t in s) and r1==prod(Z[2*t] for t in g)
    assert dot*dot<=u2*r1<=10*u1*r1
    assert dot*dot<=u0*r2
    cnt["exact_simultaneous_shortening"]+=1
    assert abs(joint.sum()-1)<1e-12
    m=np.outer(joint.sum(axis=1),joint.sum(axis=0))
    ix=joint>0
    I=np.sum(joint[ix]*np.log(joint[ix]/m[ix]))
    assert -1e-12<=I<=log(p**sum(s)*prod(Z[t] for t in g)/Z[L])+1e-12
    cnt["numerical_information"]+=1

def test(cnt):
    rng=Random(11239123)
    for j,d in ((2,3),(2,4),(3,3),(4,2)):
        for n in range(30):
            s=[rng.randrange(1,5) for _ in range(j)]
            if not n%3:
                s[0]=0
            g=[rng.randrange(1,6) for _ in range(j)]
            ring(d,s,g,rng,cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt)
    s=json.dumps({"counts":cnt, "scope":"integer endpoint comparisons and floating information for finite rings"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

