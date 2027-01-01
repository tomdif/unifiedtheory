#!/usr/bin/env python3
"""Integer-only check of the finite trace implications. No Arb or project imports."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
DATA = Path(__file__).resolve().parents[1]/"data"
D = 10**26
K = 65536
HALF = Fraction(3,2)
TWO = Fraction(2)
ONE = Fraction(1)


def ceildiv(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b


def power(x,r):
    """Least integer y with (y/D) >= (x/D)^r, checked by integer powers."""
    assert x>=0 and r>0
    p,q=r.numerator,r.denominator
    a=x**p*D**max(0,q-p)
    b=D**max(0,p-q)
    n=ceildiv(a,b)
    if q==1 or n<2:
        y=n
    elif q==2:
        y=isqrt(n-1)+1
    else:
        # Newton's integer iteration from above, with a smaller starting
        # interval for higher roots.
        hi=1<<ceildiv(n.bit_length(),q)
        lo=hi//2
        for _ in range(q.bit_length()):
            m=(hi+lo)//2
            if m**q<n:
                lo=m
            else:
                hi=m
        y=hi
        while True:
            z=((q-1)*y+n//(y**(q-1)))//q
            if z>=y:
                break
            y=z
        y+=int(y**q<n)
    assert y**q*b>=a and (y==0 or (y-1)**q*b<a)
    return y


@lru_cache(None)
def signs(q):
    # Do not group the output sectors by Hamming weight. Use the character
    # table directly. Build the q input signs independently of the output.
    return tuple(tuple(sum((1-2*(bin(j&k).count("1")%2))*t[bin(j).count("1")-1]
                           for j in range(1,2**q))
                       for k in range(2**q)) for t in product((-1,1),repeat=q))


def moment(q,v,p,r):
    assert 0<=p<=v
    # Evaluate only the distinct summands but retain every multiplicity.
    term={}
    best=0
    for vertex in signs(q):
        total=0
        for i,k in enumerate(vertex):
            mult=2**bin(i).count("1")
            key=(k,mult)
            if key not in term:
                x=ceildiv(max(0,v+k*p),mult*2**q)
                term[key]=mult*power(x,r)
            total+=term[key]
        best=max(best,total)
    return best


def step(u,f,r,a):
    v=u
    w=power(u,TWO)
    xs=[power(u,r)]
    for q in range(1,f+1):
        prev=v
        v=power(D+prev,2*r/(r-1))-D
        x=min(v,power(v,r))
        # No stopping assumption. Every single replacement is valid.
        for _ in range(110):
            z=power(D+x,ONE/r)
            v=min(v,ceildiv((D+prev)**2*z,D**2)-D)
            p=min(v,ceildiv((D+w)*z,D)-D)
            y=moment(q,v,p,r)
            if y>=x:
                break
            x=y
        xs.append(x)
        w=moment(q,v,p,a if q==3 else TWO)
    clipped=[max(power(D+xs[j],2**(f-j))-D for j in range(h,f+1))
             for h in range(f)]
    return clipped+[w]


def certify(u,r,a):
    current=[0,0,0,u*10**18]
    for n in range(1,13):
        out=[0]*4
        for f,x in enumerate(current):
            if x:
                for q,t in enumerate(step(x,f,r if f==3 else TWO,a)):
                    out[q]=max(out[q],t)
        if 2*K*max(out)<D:
            return n,max(out)
        current=out
        r,a=HALF,TWO
    raise AssertionError("No small tail")


def conversions(rows):
    for row in rows:
        u=Fraction(row["seed_e8"],10**8)
        r=Fraction(row["aspect_max"])
        purity=(1+u*u)/(1+u)**2
        assert purity<Fraction(row["purity_e8"],10**8)
        for t,argument in [(Fraction(row["two_cube_e8"],10**8)*r**3/8,1/purity),
                           (Fraction(row["bulk_cube_e8"],10**8)*r**3,1+u)]:
            # log x = 2 atanh((x-1)/(x+1)), all terms are positive.
            y=(argument-1)/(argument+1)
            assert 0<y<1 and t<2*sum(y**(2*i+1)/(2*i+1) for i in range(7))
    assert 3*2>4 and K==256**2
    # exp(x) <= 1/(1-x) on [0,1). These certify the tail constants.
    for m,b in [(216,256),(1728,K)]:
        assert m*K<b*(K-m)


def main():
    src=json.loads((DATA/"wilson_fractional_shifts.json").read_text())
    conversions(src["conversions"])
    results=[]
    for row in src["rows"]:
        r,a=Fraction(row["aspect_min"]),Fraction(row["new_time_min"])
        assert HALF<=r<=2 and 2<=a<=Fraction(8,3)
        n,m=certify(row["seed_e8"],r,a)
        results.append(dict(seed_e8=row["seed_e8"],aspect=str(r),first_power=str(a),
                            steps=n,max_e26=m,rate_denominator=2**n))
    assert len(results)==22
    print(json.dumps(dict(scope="Independent integer check up to 2 K u < 1. "
                          "Certifies a rate of 1/(s0 * rate_denominator). "
                          "Larger rates and coefficient propagation are separate.",
                          scale=D,rows=results),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
