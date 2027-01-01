#!/usr/bin/env python3
"""Exact finite checks on the center quotient, including a signed and zero kernel."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
from flint import fmpz_mat as Mat, fmpq_mat as Rat, arb, ctx
import argparse
import json

OUT=Path(__file__).resolve().parents[1]/'data/wilson_quotient_checks.json'
if not __debug__:
    raise RuntimeError('Assertions required')


def chars(g,h):
    return (-1)**bin(g&h).count("1")


def trace(x):
    return sum(x[i,i] for i in range(x.nrows()))


def square(rng,n,zero=False):
    if zero:
        return Mat([[int(x==y)*(1+x) for y in range(n)] for x in range(n)])
    vals=Mat([[rng.randrange(-2,3) for _ in range(n)] for _ in range(n)])
    return vals*vals.transpose()+Mat([[int(i==j) for j in range(n)] for i in range(n)])


def build(rng,n,kind):
    I=Mat([[int(i==j) for j in range(n)] for i in range(n)])
    a=Mat([[3+int(i==j)*(5+i) for j in range(n)] for i in range(n)])
    if kind==0:
        # Nearly deterministic center cocycle hidden behind a random section.
        label=[rng.randrange(8) for _ in range(n)]
        out=[a*99]
        for g in range(1,8):
            out.append(Mat([[98*chars(g,label[i]^label[j])*a[i,j]
                          for j in range(n)] for i in range(n)]))
    else:
        blocks=[square(rng,n,r==0) for r in range(7)]
        if n==3:
            # (M^2)_{01} and (M^4)_{01} have opposite signs.
            blocks[-1]=Mat([[8,-1,2],[-1,8,2],[2,2,20]])
        out=[a*200]+blocks
    full=Mat([[sum(chars(g,h^k)*out[g][i,j] for g in range(8))
        for j in range(n) for k in range(8)] for i in range(n) for h in range(8)])
    assert all(x>0 for x in full.entries())
    # The full matrix has an extra factor eight under Fourier transformation.
    assert trace(full**16)==8**16*sum(trace(x**16) for x in out)
    return out,I


def evaluate(B,I,record):
    n=B[0].nrows()
    pts=list(product(range(n),repeat=2))
    pw=[[x**t for t in range(17)] for x in B]
    z=sum(trace(v[16]) for v in pw)
    z0=trace(pw[0][16])
    assert z0<=z<=8*z0
    sums={}
    vars={}
    for ell in (2,4):
        den=Mat([[sum(a[ell][i,j]*a[16-ell][i,j] for a in pw)
                    for j in range(n)] for i in range(n)])
        assert all(w>0 for w in den.entries()) and sum(den.entries())==z
        sums[ell]=den
        idx=[(i,j) for i,j in pts if i<=j]
        D=0
        for signs in product((-1,1),repeat=len(idx)):
            s=dict(zip(idx,signs))
            m=A=0
            for alpha,a in enumerate(pw):
                F=Mat([[s[min(i,j),max(i,j)]*a[ell][i,j] for j in range(n)] for i in range(n)])
                t=trace(F*a[16-ell])
                v=trace((F*a[8-ell])**2)
                if alpha==0:
                    part=v*z0-t**2
                m+=t
                A+=v
            nuc=A*z-m**2
            assert nuc*z0>=part*z>=0
            D=max(D,nuc)
            record['pair_signs']+=1
        vars[ell]=Rat([[D]])[0,0]/(z*z)
    qI=Rat(I)
    for c in (Q(1,100000),Q(1,10),Q(3)):
        plus=[]
        minus=[]
        for ix,a in enumerate(pw):
            x=Rat(a[2])*c.numerator/c.denominator
            minus.append((qI+x).inv())
            plus.append(qI-minus[-1])
        def entry(g,l,V,i,j):
            a=pw[g]
            return a[l][i,j]*(Rat(a[16-l])*V)[i,j]/sums[l][i,j]
        for i,j in pts:
            for g in range(8):
                a=entry(g,4,plus[g],i,j)
                b=entry(g,2,minus[g],i,j)
                d=entry(0,4,plus[0],i,j)
                e=entry(0,2,minus[0],i,j)
                assert pw[g][4][i,j]*pw[0][2][i,j]*b*d==pw[g][2][i,j]*pw[0][4][i,j]*a*e
                record['zero_short']+=int(pw[g][2][i,j]==0)
                record['sign_change']+=int(pw[g][2][i,j]*pw[g][4][i,j]<0)
                record['ratio_crossproducts']+=1
        for g,a in enumerate(pw):
            for ell,V in ((4,plus[g]),(2,minus[g]),(4,qI),(2,qI)):
                mean=trace(Rat(a[16])*V)/z
                variance=trace(Rat(a[16])*V*V)/z-mean**2
                dev=sum(sums[ell][i,j]*abs(entry(g,ell,V,i,j)-mean) for i,j in pts)/z
                assert dev**2<=vars[ell]*variance
                record['likelihood_tests']+=1

def constants(bits):
    ctx.prec=bits
    D=arb(10)**(-32)
    assert 672*D*arb(60).exp() + (60-(3-arb(64)/27)*200).exp()<1
    assert arb(16).log()/5<arb(56)/100
    assert (1024*arb(65).sqrt()+1)*arb(168*8).sqrt()/(1-168*D)<400000
    assert arb(500000)>60*1024*arb(65).sqrt()+arb(8).log()
    assert 3200*(672*D+arb(2)**(-60)+8*D.sqrt())<arb(10)**(-10)
    for j in range(1,401):
        z=Q(1,2600*j)
        assert 60*z/(1+180*z)>56*z
        assert Q(19,100)<Q(8,10)/4
        assert Q(10800000,1)/(1-Q(57,100))<30000000


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rng=Random(278301)
    r=dict(pair_signs=0,likelihood_tests=0,zero_short=0,sign_change=0,ratio_crossproducts=0)
    for n in (2,3,4):
        for t in range(3):
            B,I=build(rng,n,t)
            evaluate(B,I,r)
    assert r['zero_short'] and r['sign_change']
    constants(192)
    constants(288)
    body=json.dumps(r,indent=2,sort_keys=True)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()

