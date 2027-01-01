#!/usr/bin/env python3
"""Finite checks for the event, spectral edge and short-window arguments."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from pathlib import Path
import json
from flint import arb, ctx

RECORD = Path(__file__).resolve().parents[1]/'data/wilson_quadratic_moment_check.json'
if not __debug__:
    raise RuntimeError('Require assertions.')


def dither():
    # Asymmetric private readings, a symmetric stationary positive Markov chain.
    # U and U' take all 8 midpoint values independently.
    readings = [-4,-3,1,4]
    score = [-3,-1,1,3]
    mu = Q(sum(readings),16)
    tot = 0
    for d in (4,5,6,7,8):
        p = Q(d,16)
        for j in range(3):
            prob = corr = 0
            for x,y in product(range(4),repeat=2):
                # Projection onto 1 and p times projection onto score.
                w = (1+Q(score[x]*score[y],5)*p**(j+2))/16
                assert w>=0
                for r,s in product(range(8),repeat=2):
                    prob += w*(r < 4+readings[x])*(s < 4+readings[y])/64
                    corr += w*readings[x]*readings[y]/1024
                    tot += 1
            assert 4*prob==1+2*mu+corr
    return tot


def atom_pair():
    x,y = Q(1,2),Q(9,10)
    def w(u):
        return (1-u**2)*(Q(1,2)-u**2)
    checks = []
    for k in (1,5,12,30,200):
        e = Q(1,10**k)
        A,B = (1-e)*w(x),e*w(y)
        m = [A*x**j+B*y**j for j in range(3)]
        assert m[0]>0 and m[0]*m[2]-m[1]**2==A*B*(x-y)**2<0
        assert x**2*m[0]-2*x*m[1]+m[2]==B*(y-x)**2<0
        checks.append(dict(exponent=k,isolated_divided_by_weight=str(w(y)*(y-x)**2)))
    return checks


def repeated():
    # Exact counts and merged quadratic evaluations at arbitrary frequencies.
    checks=0
    for h in list(range(1,257))+[1003,4097,10240]:
        multiplicity=[h//(2**(j-1))-h//(2**j) for j in range(1,h.bit_length()+1)]
        assert sum(multiplicity)==h
        for J in range(1,len(multiplicity)+1):
            assert 2**J * sum(multiplicity[J:])<=h
            m=multiplicity[J-1]
            if not m:
                continue
            assert Q(m*(m-1),m**2)+Q(1,m)==1
            checks+=1
    return checks


def coefficients(n):
    """c_j / D for T_n(2(1+1/n)x-1)^2 = [1+T_{2n}(...)]/2."""
    m=2*n
    z=4*(n+1)
    D=n**m
    c=[]
    u=D
    for j in range(m+1):
        a,r=divmod(u*m*comb(m+j,2*j),m+j)
        assert r==0
        c.append((-1)**j*a)
        if j<m:
            u,r=divmod(u*z,n)
            assert r==0
    c[0]+=D
    D*=2
    # Cross-check at x=0,1 and -1, and on a complete interpolation set for n<=16.
    for v in (range(m+1) if n<=16 else (-1,0,1)):
        inp=2*(n+1)*v-n
        a,b=1,inp
        for i in range(1,n):
            a,b=b,2*inp*b-n*n*a
        out=0
        for w in reversed(c):
            out=v*out+w
        assert out==2*b*b
    return c,D


def controls(n,c,D):
    # Spectral law E^k exp(-E)/k!, exact rational moments at s=j/n.
    values={}
    l=lcm(*range(n,4*n+1))
    for k in (1,7):
        p=k+1
        u=sum(w*((l//(n+j))**p-(l//(2*n+j))**p) for j,w in enumerate(c))
        q=Q(u*n**p,D*l**p)
        assert q>0
        values[k]=q
    return values


def bounds(x,den=10**6):
    k=int((den*x).floor().unique_fmpz())
    assert k<=den*x<k+1
    return k


def summarize(n,c,D,values,prec):
    ctx.prec=prec
    def scaled(x):
        return arb(x.numerator)/x.denominator
    # One atom at log(4) above 1, plus 10^-30 times the k=7 density.
    shift=2*(1+arb(1)/n)*(-arb(4).log()/n).exp()-1
    assert -1<=shift<=1
    f=arb(0) if n==1 else arb(3)/4*(n*shift.acos()).cos()**2
    assert 0<=f<=1
    mixed=f+scaled(values[7])/10**30
    row=dict(n=n, above_one=[int(1<values[k]) for k in (1,7)],
             mixed_above_one=int(mixed>1))
    assert mixed>1 or mixed<1
    def slope(v):
        return bounds((1+v).log()/arb(n).sqrt())
    row['log_one_plus_over_sqrt_n_e6']=[
        slope(scaled(values[k])) for k in (1,7)]+[slope(mixed)]
    row['coefficient_l1_log10_floor']=bounds((arb(sum(map(abs,c)))/D).log()/arb(10).log(),1)
    return row


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    data=dict(private_pairs=dither(),rows=repeated(),atoms=atom_pair(),windows=[])
    for n in (1,2,4,8,16,32,64,128,256,512,1024):
        c,D=coefficients(n)
        values=controls(n,c,D)
        row=summarize(n,c,D,values,160)
        assert row==summarize(n,c,D,values,256)
        data['windows'].append(row)
        print(row)
    assert data['windows'][-1]['mixed_above_one']==1
    val=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if args.write:
        RECORD.write_text(val)
    assert RECORD.read_text()==val
    print('private pairs',data['private_pairs'],'multiplicity checks',data['rows'])


if __name__=='__main__':
    main()
