#!/usr/bin/env python3
"""Two-round tests, coarea inequality and repeated operator constants."""
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
from random import Random
from itertools import product
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError('assertions required')
OUT=Path(__file__).resolve().parents[1]/'data/wilson_decision_checks.json'


def constants(d,k):
    c=arb.pi()/arb(2).sqrt()*(d*(1+4*d/3)).sqrt()
    aa=2*d/(1-c)
    b=aa/(1+aa)
    r=2*b*(1-(b.log()))
    z=[c,aa,r]
    for _ in range(4):
        b=d/(1-r+d)
        r=k*b*(1+(2/(k*b)).log())
        z.append(r)
    bounds={2:(318321,58679,431516,297838,254044,242594,239784),
            1:(455983,147054,783094,553195,344461,261608,239545)}
    for x,y in zip(z,bounds[k]):
        assert y-1<x*10**6<y
    assert r<Q(2401,10000)
    return [str(x) for x in z]


def primitive(t):
    if not t:
        return arb(0)
    if t==1:
        return arb.pi()/8
    x=arb(2*t-1)
    return (x*(1-x*x).sqrt()+x.asin()+arb.pi()/2)/8


def matrix(B):
    n,m=B.nrows(),B.ncols()
    p=[sum(B[i,j] for j in range(m)) for i in range(n)]
    q=[sum(B[i,j] for i in range(n)) for j in range(m)]
    S=sum(p)
    X=Mat([[B[i,j]/p[i] for j in range(m)] for i in range(n)])
    Y=Mat([[B[i,j]/q[j] for i in range(n)] for j in range(m)])
    return [v/S for v in p],X*Y


def at(p,T,u):
    n=len(p)
    prod=T*Mat([[x] for x in u])
    h=[prod[i,0] for i in range(n)]
    return sum(p[i]*u[i]*(u[i]-h[i]) for i in range(n)),h


def examine(B,cnt):
    p,T=matrix(B)
    n=len(p)
    for i,j in product(range(n),repeat=2):
        assert p[i]*T[i,j]==p[j]*T[j,i]
    def ip(v,w):
        return sum(t*x*y for t,x,y in zip(p,v,w))
    def loss(u):
        d,h=at(p,T,u)
        if d==0:
            return Q(0)
        return (ip(u,h)-ip(h,h))/d
    R=range(n)
    vals=list(product((0,1),repeat=n))
    d=max(map(loss,vals))
    assert 0<d<Q(1,50)
    s=max(loss(u) for u in product((-1,0,1),repeat=n))
    assert d<=s<Q(1,25)
    cnt['ternary']+=3**n
    c=arb.pi()/arb(2).sqrt()*(arb(d)*(1+arb(4)*d/3)).sqrt()
    alpha=2*arb(d)/(1-c)
    for u in vals[1:-1]:
        D,h=at(p,T,u)
        m2,v=at(p,T,h)
        m1=ip(u,h)-ip(h,h)
        assert 0<=m2<=m1<=D*d
        assert ip(u,u)-ip(h,h)==D+m1
        C=sorted(set(h))
        A=arb(0)
        W=arb(0)
        for l,r in zip(C,C[1:]):
            delta=at(p,T,[int(t>l) for t in h])[0]
            A+=arb(r-l)*arb(delta).sqrt()
            W+=(primitive(r)-primitive(l))*delta
        for i,j in product(R,repeat=2):
            a,z=h[i],h[j]
            if a!=z:
                J=(primitive(a)-primitive(z))/(a-z)
                assert J*J<((a*(1-a)+z*(1-z))/2+(a-z)**2/6)
                cnt['slopes']+=1
        if m1!=0:
            assert A*A<arb.pi()*W and A*A<c*D
        cnt['coarea']+=1
        if m1:
            P=ip(u,h)
            for _ in range(9):
                h=at(p,T,h)[1]
                assert 0<P-ip(u,h)<D*alpha
                cnt['loss_sums']+=1
    cnt['chains']+=1


def bridge(t,cnt):
    for u,w in product((-1,1),repeat=2):
        B=Mat([[(1+t*u*x)*(1+t*x*y)*(1+t*y*w)
               for y in (-1,1)] for x in (-1,1)])
        p,T=matrix(B)
        v=T[0,0]+T[1,1]-1
        assert v==(t/(1+t*t))**2
        assert 0<v<Q(1,4)
        d,h=at(p,T,(0,1))
        m1=p[1]*h[1]-sum(p[i]*h[i]**2 for i in (0,1))
        assert m1==v*d
        cnt['bridges']+=1


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    rng=Random(271814)
    res={}
    for prec in (144,256,384):
        ctx.prec=prec
        def R(t):
            return arb(t*t).acos()/arb(t).acos()
        x=R(Q(1,4))
        y=R(Q(2401,10000))
        assert Q(114425,100000)<x<Q(114426,100000)
        assert Q(1139,1000)<y<Q(114,100)
        res[prec]=dict(bit=constants(arb(1)/50,2),ternary=constants(arb(1)/25,1),
                       gaussian=[str(x),str(y)])
    cnt=dict.fromkeys(('chains','coarea','slopes','loss_sums','ternary','bridges'),0)
    for n in range(2,7):
        for _ in range(5):
            m=rng.randrange(2,7)
            B=Mat([[rng.randint(91,109) for j in range(m)] for i in range(n)])
            examine(B,cnt)
    for i in range(1,1001):
        bridge(Q(i,1001),cnt)
    res['counts']=cnt
    # Canonicalize mixed keys after serializing them as strings.
    body=json.dumps({str(k):v for k,v in res.items()},sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(cnt)


if __name__=='__main__':
    main()
