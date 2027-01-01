#!/usr/bin/env python3
"""Finite exact laws and outward-rounded inequalities for thermal cut tests."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json

from flint import arb, ctx

OUT=Path(__file__).resolve().parents[1]/'data/wilson_quarter_entropy_checks.json'
if not __debug__:
    raise RuntimeError('Run without -O.')


def mm(a,b):
    bt=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]


def power(a,k):
    assert k>=1
    x=a
    for _ in range(k-1):
        x=mm(x,a)
    return x


def trace(a):
    return sum(r[i] for i,r in enumerate(a))


def num(x):
    if isinstance(x,F):
        return arb(x.numerator)/x.denominator
    return arb(x)


def den(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def model(n,rng,repetition):
    # Householder columns h, with unequal nonzero moduli in column 0.
    v=[4*n]+[rng.randrange(1,5) for _ in range(1,n)]
    s=sum(x*x for x in v)
    h=[[s*int(i==j)-2*x*y for j,y in enumerate(v)] for i,x in enumerate(v)]
    if n==2 and repetition%2:
        h=[[1,1],[1,-1]]
        s2=2
    else:
        s2=s*s
    if repetition==0:
        a=[500*n]+[int(i==0) for i in range(n-1)]
    else:
        a=[0]+[rng.randint(1,50) for i in range(n-1)]
        a[0]=max(a)+1
    if repetition==1:
        a=[5]+[4]*(n-1)
    if repetition==2:
        a=[31]+[3]*(n-1)
    if repetition==3:
        a=[90,30]+[0]*(n-2)
    for _ in range(32):
        q=mm([[x*y for x,y in zip(t,a)] for t in h],list(zip(*h)))
        if all(x>0 for row in q for x in row):
            break
        a[0]*=2
    else:
        raise AssertionError('Positive construction failed')
    lam=[x*s2 for x in a]
    assert mm(q,h)==[[x*y for x,y in zip(t,lam)] for t in h]
    assert mm(list(zip(*h)),h)==[[x*s2 for x in row] for row in den(n)]
    return q,lam


def log_expectation(weights,values):
    return sum((num(w)*num(v).log() for w,v in zip(weights,values) if w),arb(0))


def floor12(x):
    return int((x*10**12).floor().unique_fmpz())


def constants():
    r=arb(3)/2
    x=arb(36)/5
    G=r*(1+(-x/r).exp()).log()-(1+(-x).exp()).log()
    a=G-(1+arb(23)/1000).log()/2
    b=3*r+x*(-x/r).exp()+4*x*(-x/3).exp()
    assert a>0 and b<arb(7172)/1000
    assert 1139*9369**2<1000*10**8
    assert (arb(-99).exp()*64).expm1()<arb(-94).exp()
    assert 4900*arb(-94).exp()<arb(-85).exp()
    assert (1001**64-1000**64)*1000<70*1000**64
    assert 85*50>4000 and (x-arb('7.175'))*4000>99
    return dict(threshold_slack_e12=floor12(a),drift_at_7p2_e12=floor12(b),
                purity_slack_e12=floor12(-(arb('0.9369')).log()-arb('1.139').log()/2))


def test(q,lam,r,direct,stats):
    n=len(q)
    m=r//2
    K=[den(n)]
    for _ in range(r+2):
        K.append(mm(K[-1],q))
    z=trace(K[r])
    assert z==sum(t**r for t in lam)
    c=K[r-1]
    ids=list(product(range(n),repeat=2))
    p=[F(t**r,z) for t in lam if t]
    f=[F(K[r][i][i],z) for i in range(n)]
    joint=[[F(q[i][j]*c[i][j],z) for j in range(n)] for i in range(n)]
    assert [sum(row) for row in joint]==f
    adj=[joint[i][j] for i,j in ids]
    P=[F(K[m][i][j]**2,z) for i,j in ids]
    Y=-num(max(p)).log()
    S=-log_expectation(p,p)
    opp=log_expectation(P,[w/(f[i]*f[j]) for w,(i,j) in zip(P,ids)])
    near=log_expectation(adj,[w/(f[i]*f[j]) for w,(i,j) in zip(adj,ids)])
    D=m*log_expectation(adj,[F(q[i][j],c[i][j]) for i,j in ids])+(m-1)*num(z).log()
    assert Y<opp<S and (m-1)*S<D
    assert (r-2)*S+Y<D+m*near
    assert 0<near
    # Exact alternating-cycle formula for the a-th moment of dW/dU.
    moment={}
    for a in (2,3,4):
        t=[[x**a for x in row] for row in q]
        b=[[F(q[i][j],c[i][j]**(a-1)) for j in range(n)] for i in range(n)]
        val=trace(power(mm(t,b),m))*F(z)**(m*(a-1)-a)
        moment[a]=val
        beta=arb(a)/(1+m*(a-1))
        H=sum(num(x)**beta for x in p).log()/(1-beta)
        assert (m-1)*H<num(val).log()/(a-1)
        stats['renyi']+=1
    if r==4:
        assert F(trace(K[2])**4,z*z)<=moment[3]
    if r==6:
        assert F(trace(K[3])**4,z*z)<=moment[2]
    if direct:
        totals=[F() for _ in range(5)]
        for state in product(range(n),repeat=r):
            pairs=list(zip(state,state[1:]+state[:1]))
            w=F(prod(q[i][j] for i,j in pairs),z)
            u=prod(joint[i][j] for i,j in pairs[::2])
            assert w>0 and u>0
            ratio=w/u
            for j in range(5):
                totals[j]+=u
                u*=ratio
            stats['cells']+=1
        assert totals[:2]==[1,1] and totals[2:]==[moment[a] for a in (2,3,4)]
    if r==4:
        assert sum((joint[i][j]*F(q[i][j],c[i][j]) for i,j in ids),F())==F(trace(K[2]),z)
        for power10 in [1,2,3,4,6,8,12,16,20,24,32,40]:
            ell=10**power10
            u=sum((x for x in p if x*ell<1),F())
            loss=sum((joint[i][j] for i,j in ids
                      if z*z*q[i][j]**4>ell*c[i][j]**4),F())
            h=num(ell)**(-arb(1)/8)
            if u>0:
                assert num(1-loss)<num(1-u)**(arb(3)/4)+h*num(u).sqrt()
                assert num(3*u/4)<num(loss)+h
                stats['nonempty']+=1
            stats['tails']+=1
    stats['unequal']+=int(len(set(f))>1)
    stats['nullspace']+=int(0 in lam)
    stats['laws']+=1


def main():
    parser=ArgumentParser()
    parser.add_argument('--write',action='store_true')
    opt=parser.parse_args()
    out=[]
    for bits in (192,288):
        ctx.prec=bits
        rng=Random(241227)
        stats={k:0 for k in 'laws cells unequal nullspace renyi tails nonempty'.split()}
        for n in range(2,7):
            for j in range(9):
                q,lam=model(n,rng,j)
                for r in (4,6,8):
                    test(q,lam,r,n<=3 and j<4 and r<=6,stats)
        out.append(dict(constants=constants(),checks=stats))
    assert out[0]==out[1]
    body=json.dumps(out[0],indent=2,sort_keys=True)+'\n'
    if opt.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
