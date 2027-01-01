#!/usr/bin/env python3
"""Exact and Arb parts of WILSON_COVARIANT.md. No Monte Carlo inputs."""
from fractions import Fraction as F
from math import prod, factorial
from itertools import product
from pathlib import Path
import json
from argparse import ArgumentParser
from flint import arb,ctx

ROOT=Path(__file__).resolve().parents[1]
ctx.prec=192

def resistance(d,endpoints):
    # Path with three vertices and Neumann boundary. Eigenvalues 0, 1, 3.
    lam=[0,1,3]
    weights=[[F(1,3),F(1,2),F(1,6)]]*endpoints+[[F(1,3),F(0),F(2,3)]]*(d-endpoints)
    return sum(prod(w[j] for j,w in zip(ix,weights))/sum(lam[j] for j in ix)
               for ix in product(range(3), repeat=d) if any(ix))

def tile(d):
    R=[resistance(d,i) for i in range(d+1)]
    assert max(R)<F(1,2)
    n=3**d
    # All edges in 3d. In 4d the controlled chords are all temporal.
    E=54 if d==3 else 3*26+54
    q=E-n+1
    assert n==27 and q==28 if d==3 else n==81 and q==52
    return dict(d=d,n=n,E=E,q=q,diagonal=[str(x) for x in R])

def scalar_checks():
    u=arb(1)/200
    a=arb(7)/10
    assert (1-u).sqrt()-(27*u/2).sqrt()>a
    t=4*a**2/u
    coeff=arb(1).exp()*(4+1/t)/(4*a**2)
    assert coeff<6
    assert 27*6<200
    return dict(amplitude=str(a),coefficient=str(coeff))

def check(N,b,micro,upper):
    assert N%6==0 and 39*((N+39)//40)<=N
    s=N//2
    A=1+3*arb(str(b))
    u=arb(micro)/10**6
    assert micro<=5000
    n=N**3
    x=2*s*(u.sqrt()/2).asinh()
    z=(-x).exp()
    main=12*n*z/(1-z*z)
    rare=(n//27)*A*(6*A*u)**27/8
    total=main+rare
    assert total<arb(upper)<arb('0.065013165841')
    print(f'N={N} b={b} u={micro}e-6 bound {total.str(10)} < {upper}')
    return dict(N=N,s=s,b=b,micro=micro,bulk=str(main),rare=str(rare),sum=str(total),upper=upper)

def fpp(t):
    d=t['d']
    c=20000
    q=t['q']
    # The root vector is at least 1/sqrt(2 n).
    assert (1-arb(1)/c).sqrt()-(arb(t['n'])/(2*c)).sqrt()>(arb(1)/2).sqrt()
    p=F(q,factorial(q-1))*F(2*(4*d+1)*q*t['n'],c)**(q-1)
    assert p<F(1,10**18)
    return dict(d=d,threshold_times_A=f'1/{c}',bad_probability=str(p),
                decimal=str(arb(p.numerator)/p.denominator))

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    tiles=[tile(i) for i in [3,4]]
    rows=[(720,3,5000,'0.039642'),(840,5,4383,'0.009105'),
          (1200,8,2533,'0.002497'),(1524,2.3,4192,'3.063e-11'),
          (1524,3,3678,'6.776e-10'),(1524,8,2123,'3.972e-5'),
          (1524,16,1359,'0.040890'),(3072,16,790,'1.121e-7')]
    out=dict(precision=ctx.prec,tiles=tiles,scalar=scalar_checks(),
             bounds=[check(*r) for r in rows],paths=[fpp(t) for t in tiles])
    for v in out['paths']:
        print(f"d={v['d']} crossing estimate, per tile {v['decimal']}")
    if args.write:
        (ROOT/'data'/'wilson_covariant.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    main()
