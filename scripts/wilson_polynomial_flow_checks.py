"""Exact two-coordinate contraction of a formal interaction through fourth order."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_polynomial_flow_checks.json"


# Sparse polynomials in (g,x,y,t) modulo g^5.
one={(0,0,0,0):1}
g={(1,0,0,0):1}
x={(0,1,0,0):1}
y={(0,0,1,0):1}
t={(0,0,0,1):1}


def add(*ps):
    z={}
    for p in ps:
        for k,a in p.items():
            z[k]=z.get(k,0)+a
    return {k:a for k,a in z.items() if a}


def scale(v,p):
    return {k:a*v for k,a in p.items() if a*v}


def mul(*ps):
    z=one
    for p in ps:
        q={}
        for (a,b,c,d),v in z.items():
            for (h,i,j,k),w in p.items():
                if a+h>4:
                    continue
                idx=(a+h,b+i,c+j,d+k)
                q[idx]=q.get(idx,0)+v*w
        z=add(q)
    return z


def diff(p,n):
    q={}
    for k,a in p.items():
        if k[n]:
            l=list(k)
            l[n]-=1
            q[tuple(l)]=a*k[n]
    return q


def lap(p,C):
    return scale(Q(1,2),add(*(mul(C[i][j],diff(diff(p,i+1),j+1))
                           for i in range(2) for j in range(2))))


def gaussian(p,C):
    z=p
    q=p
    j=0
    while q:
        j+=1
        q=scale(Q(1,j),lap(q,C))
        z=add(z,q)
    return z


def series(p,coeff):
    assert all(k[0]>0 for k in p)
    return add(*(scale(c,mul(*([p]*i))) for i,c in enumerate(coeff) if c))


def check(cnt):
    # C=t A+t^2 B for two noncommuting positive matrices A and B.
    u=mul(t,t)
    off=add(t,scale(-1,u))
    C=[[add(scale(2,t),u),off],[off,add(t,scale(3,u))]]
    dot=[[diff(p,3) for p in row] for row in C]
    I=add(mul(g,x,y,x),scale(-2,mul(g,y,y,y)),
          mul(g,g,x,x,y,y),mul(g,g,x,y),mul(g,g,g,x,x,x,y,y),
          mul(g,g,g,g,y,y,y,y))
    mark=add(mul(x,x),mul(g,y,y,x),mul(g,g,x,x,x,y),mul(g,g,g,g,x,x,x,x,y,y))
    weight=series(I,[Q((-1)**j,factorial(j)) for j in range(5)])
    denom=gaussian(weight,C)
    z=add(denom,scale(-1,one))
    action=series(z,[0]+[Q((-1)**i,i) for i in range(1,5)])
    f=mul(gaussian(mul(mark,weight),C),series(z,[(-1)**i for i in range(5)]))

    def flow(p,fac):
        source=scale(fac,add(*(mul(diff(p,i+1),dot[i][j],diff(action,j+1))
                         for i in range(2) for j in range(2))))
        assert source and not add(diff(p,3),scale(-1,lap(p,dot)),source)
        cnt["nonzero_source_terms"]+=len(source)
        cnt["evolution_identities"]+=1

    flow(action,Q(1,2))
    flow(f,1)
    for i in (1,2):
        flow(diff(action,i),1)
    for p,bare in [(action,I),(f,mark)]:
        assert {k:a for k,a in p.items() if k[-1]==0}==bare
        for (n,i,j,_),a in p.items():
            assert i+j<=n+2 and (i+j+n)%2==0
            cnt["homogeneous_degree_checks"]+=1
    assert mul(f,denom)==gaussian(mul(mark,weight),C)
    cnt["formal_quotient_coefficients"]=len(mul(f,denom))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact formal coefficients in a finite two-coordinate model only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

