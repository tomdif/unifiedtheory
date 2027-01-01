#!/usr/bin/env python3
"""Exact finite-interval projection, mass and propagation calculations."""
from flint import fmpq as Q, fmpq_mat as Mat
from itertools import product
from pathlib import Path
from random import Random
from math import prod
import argparse
import json

if not __debug__:
    raise RuntimeError('assertions required')
OUT=Path(__file__).resolve().parents[1]/'data/wilson_bridge_weight_checks.json'


def weights(n,r):
    if r==1:
        return [Q(i*(n+1-i)) for i in range(n+2)]
    return [(i-(n+1)*(r**(2*i)-1)/(r**(2*n+2)-1))*(r*r+1)/(r*r-1)
            for i in range(n+2)]


def ch(x):
    return (x+1/x)/2


def sh(x):
    return (x-1/x)/2


def coeff(n,r,x,cnt):
    # r=exp(theta), x=exp(s)
    w=weights(n,r)
    assert w[0]==w[-1]==0 and min(w[1:-1])>0
    p=r*r/(1+r*r)
    assert all(w[i]-p*w[i-1]-(1-p)*w[i+1]==1 for i in range(1,n+1))
    assert all(2*w[i]>w[i-1]+w[i+1] for i in range(1,n+1))
    v=[z/x**i for i,z in enumerate(w)]
    A=[sum(a*b for a,b in zip(v,v[d:])) for d in range(n)]
    assert all(a>b for a,b in zip(A,A[1:]))
    B=sum(z/x**(2*i) for i,z in enumerate(w))
    assert (A[0]-B)/A[1]==ch(r/x)/ch(r)
    rate=1-ch(x)*(A[0]-B)/A[1]
    assert rate==sh(x)*sh(r/x)/ch(r)
    assert (rate>0)==(1<x<r)
    if r==x==1:
        assert n/B==Q(6,(n+1)*(n+2))
    cnt['coefficients']+=1
    cnt['lags']+=n
    return A,B,rate


def expanded(n,r,x,gen,cnt):
    # Arbitrary compactly supported gradients with nonnegative far pairings.
    A,B,rate=coeff(n,r,x,cnt)
    m=gen.randrange(5,25)
    v=[(Q(gen.randint(-7,7)),Q(gen.randint(0,8))) for _ in range(m)]
    # First channel only overlaps on distance one, second is global.
    def gram(i,j):
        if not (0<=i<m and 0<=j<m):
            return Q(0)
        return (2*(i==j)-(abs(i-j)==1))*v[i][0]*v[j][0]+v[i][1]*v[j][1]
    w=weights(n,r)
    lifted=Q(0)
    for a in range(-n,m-1):
        lhs=sum(w[i]*w[j]*gram(a+i,a+j)
                for i in range(1,n+1) for j in range(1,n+1))
        rhs=sum(w[i]*gram(a+i,a+i) for i in range(1,n+1))
        lifted+=(lhs-rhs)*x**(2*a)
    R=[sum(x**(2*i+d)*gram(i,i+d) for i in range(m-d)) for d in range(max(m,n))]
    E=R[0]
    assert lifted==(A[0]-B)*E+2*sum(a*b for a,b in zip(A[1:],R[1:]))
    diss=sum(x**(2*i)*gram(i,j) for i in range(m) for j in range(m))
    assert diss==E+2*sum(ch(x**d)*R[d] for d in range(1,m))
    assert diss>=rate*E+ch(x)*lifted/A[1]
    cnt['expanded']+=1


def psdrank(H):
    assert H==H.transpose()
    n=H.nrows()
    rank=0
    for i in range(n):
        h=H[i,i]
        assert h>=0
        if not h:
            assert not any(H[i,j] for j in range(i+1,n))
            continue
        rank+=1
        for j in range(i+1,n):
            for k in range(j,n):
                H[j,k]=H[j,k]-H[i,j]*H[i,k]/h
    return rank


def bridge(n,r,t,lo,hi,cnt):
    rows=list(product((-1,1),repeat=n))
    m=len(rows)
    w=weights(n,r)
    K=Mat(m,m)
    M=Mat(m,m)
    f=Mat(m,1)
    diag=[Q(0)]*(n+2)
    for j,y in enumerate(rows):
        z=(lo,)+y+(hi,)
        M[j,j]=prod(1+t*a*b for a,b in zip(z,z[1:]))
        f[j,0]=sum(x/r**i for i,x in enumerate(y,1))
        for i in range(1,n+1):
            # Compute the transition using only the two original transfer factors.
            def u(x):
                return (1+t*z[i-1]*x)*(1+t*z[i+1]*x)
            flip=u(-z[i])/(u(1)+u(-1))
            assert z[i]*(1-2*flip)==t/(1+t*t)*(z[i-1]+z[i+1])
            K[j,j]+=w[i]*flip
            K[j,j^(1<<(n-i))]-=w[i]*flip
            diag[i]+=M[j,j]*4*flip*(1-flip)
    assert M*K==K.transpose()*M
    H=M*(K*K-K)
    assert H==H.transpose()
    d=(f.transpose()*H*f)[0,0]
    lam=[w[i]/r**i for i in range(n+2)]
    assert d==sum(lam[i]*diag[i]*(lam[i]-t/(1+t*t)*(lam[i-1]+lam[i+1])
                                 -1/r**i) for i in range(1,n+1))
    if r*t==1:
        assert not d and psdrank(H)==m-2
        cnt['critical']+=1
    elif r*t<1:
        assert d>0 and psdrank(H)==m-1
        cnt['faster']+=1
    else:
        assert d<0
        cnt['violations']+=1


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    rng=Random(271823)
    cnt=dict.fromkeys(('coefficients','lags','expanded','critical','faster','violations'),0)
    for n in range(2,33):
        coeff(n,Q(1),Q(1),cnt)
        for r in (Q(2),Q(7,4),Q(8,7),Q(101,100),Q(10001,10000)):
            for x in (Q(1),(r+1)/2,r,r*r):
                coeff(n,r,x,cnt)
    for n in range(2,15):
        for _ in range(8):
            r=Q(rng.randint(21,50),20)
            expanded(n,r,(1+r)/2,rng,cnt)
    for n in range(2,6):
        for r in (Q(2),Q(7,6),Q(11,10)):
            for t in (1/(r*r),1/r,(1+1/r)/2):
                for lo,hi in product((-1,1), repeat=2):
                    bridge(n,r,t,lo,hi,cnt)
    tab={}
    for n in (2,3,4,6,8,16,32):
        x=Q(11,10)
        B=sum(z/x**(2*i) for i,z in enumerate(weights(n,x)))
        C=sum(1/x**(2*i) for i in range(1,n+1))
        tab[n]={'at_zero':str(Q(6,(n+1)*(n+2))),'at_log_1.1':str(C/B)}
    body=json.dumps({'counts':cnt,'thresholds':tab},sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(cnt)


if __name__=='__main__':
    main()
