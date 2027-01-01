#!/usr/bin/env python3
"""Finite tests for anchoring, short periods and parity conductance."""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
from flint import arb,ctx
from wilson_cut_entropy_tests import powers
from wilson_longer_ring import circulant

OUT=Path(__file__).resolve().parents[1]/'data'/'wilson_single_shape_tests.json'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def anchor(A,s,rng):
    n=len(A)
    r=range(n)
    K=powers(A,s+4)
    def z(v):
        return sum(K[v][x][x] for x in r)
    def pair(v,k,g):
        return F(sum(g[x][y]*K[k][x][y]*K[v-k][x][y]
                     for x,y in product(r,repeat=2)),z(v))
    eps2=F(z(s-4)*z(s),z(s-2)**2)-1
    assert eps2>0
    # Integer coefficients of logs after multiplying by z(s).
    table=Counter()
    costs=0
    for i in range(s//8,s//2,2):
        T=s-i-2
        m=nxt=0
        for x,o,y in product(r,repeat=3):
            u,v=K[i][x][o],K[T][y][x]
            U,V=K[i+2][x][y],K[T+2][o][x]
            p=u*K[2][o][y]*v
            m+=p
            nxt+=U*K[2][o][y]*V
            table[u]+=p
            table[v]+=p
            table[U]-=p
            table[V]-=p
        assert m==z(s) and nxt==z(s+4)
        table[z(s+4)]+=m
        table[z(s)]-=m
        costs+=1
    assert costs==3*s//16
    end=Counter()
    for x,y in product(r,repeat=2):
        a,b=K[s//8][x][y],K[7*s//8][x][y]
        end[a]+=a*b
        end[b]-=a*b
    end[z(s+4)]+=costs*z(s)
    end[z(s)]-=costs*z(s)
    assert all(end[k]==table[k] for k in set(end)|set(table))
    trials=0
    anchors=range(5*s//32,3*s//16,2)
    assert 80*len(anchors)>=s
    for lag in range(7*s//32+2,s//4+1,2):
        f=[[rng.choice([-1,1]) for _ in r] for _ in r]
        mart=0
        for i in anchors:
            a,b=lag-i-2,s-lag
            def probe(t):
                return [[F(sum(K[t][y][j]*f[x][j]*K[b][j][x] for j in r),
                           K[t+b][y][x]) for y in r] for x in r]
            V,W=probe(a),probe(a+2)
            left=right=energy=correction=m2=0
            for x,o in product(r,repeat=2):
                drift=0
                for y in r:
                    p=K[i][x][o]*K[2][o][y]*K[s-i-2][y][x]
                    left+=p*V[x][y]
                    right+=p*V[x][o]
                    energy+=p*(V[x][y]-V[x][o])**2
                    correction+=p*(W[x][o]-V[x][o])**2
                    jump=V[x][y]-W[x][o]
                    drift+=p*jump
                    m2+=p*jump*jump
                assert drift==0
            assert left==z(s)*pair(s,lag,f)
            assert right==z(s)*pair(s,i,V)
            assert pair(s-2,i,V)==pair(s-2,lag-2,f)
            for k,g in [(i,V),(lag-2,f)]:
                assert (pair(s,k,g)-pair(s-2,k,g))**2<=eps2
            assert (pair(s,lag,f)-pair(s,lag-2,f)-(left-right)/z(s))**2<=4*eps2
            assert energy==m2+correction
            mart+=m2
            trials+=1
        assert mart<=z(s)
    return costs,trials


def bipartite(M):
    # All events on two three-point lists, then bounded functions.
    n=len(M)
    r=range(n)
    z=sum(map(sum,M))
    row=list(map(sum,M))
    col=[sum(M[i][j] for i in r) for j in r]
    h=F(1)
    for f,g in product(product((0,1),repeat=n),repeat=2):
        m=sum(row[i]*f[i]+col[i]*g[i] for i in r)
        if 0<m<2*z:
            dis=sum(M[i][j]*abs(f[i]-g[j]) for i,j in product(r,repeat=2))
            h=min(h,F(dis,min(m,2*z-m)))
    # Degree of disagreement can be computed exactly.
    eta=max(F(0),F(1,3)-h)
    vals=[-1,0,1]
    tests=0
    def var(f,freq):
        p=sum(freq[i]*f[i] for i in r)
        return sum(freq[i]*f[i]**2 for i in r)*z-p*p
    for f in product(vals,repeat=n):
        a=var(f,row)
        avg=sum(row[i]*f[i] for i in r)
        projections=[sum(M[i][j]*f[i] for i in r) for j in r]
        w=[F(projections[j],col[j]) for j in r]
        pvar=var(w,col)
        assert pvar*19<=17*a+192*eta*z*z
        for g in product(vals,repeat=n):
            b=var(g,col)
            cov=z*sum(projections[j]*g[j] for j in r)-avg*sum(col[i]*g[i] for i in r)
            assert abs(cov)*36<=17*(a+b)+192*eta*z*z
            tests+=1
    return h,tests

def numeric(prec):
    ctx.prec=prec
    def floor(y):
        m=y.floor()
        assert m.is_exact()
        return int(m.unique_fmpz())
    a=arb(4)/10**7
    assert a*2**17<arb(53)/1000
    assert 3+arb(252)/(128*19)+a+4*a*2**17<4
    assert arb(1)/50+arb.pi()/1000<1-(-arb(24)/1000).exp()
    assert arb(64)/1000<-(arb(9369)/10000).log()
    assert (arb(1)/3)**47+arb(4)/10**21<arb(1)/10**20
    assert (arb(17)/19)**511+arb(18)/10**22<arb(1)/10**20
    assert 1-(-arb(64)/1000).exp()<1-arb(9369)/10000
    return dict(old_coefficient_e9=4*2**17*100,
                purity_headroom_e9=floor((-(arb(9369)/10000).log()-arb(64)/1000)*10**9),
                parity_A_e29=floor(((arb(1)/3)**47+arb(4)/10**21)*10**29),
                parity_B_e29=floor(((arb(17)/19)**511+arb(18)/10**22)*10**29))


def finite():
    assert F(4*10**13,10**20)==F(4,10**7)
    assert F(3*4*(4-1),2)==18 and F(18*4,128)==F(9,16)
    assert F(9,16)*F(16,9)==1
    assert 1+F(15,2)*F(12,128)*2<3
    assert 2**17*F(1,2**24)==F(1,128)
    assert 4*2048*2**8==2**21
    assert F(16,3*10**23)+F(12,10**24)<=F(1,10**22)
    assert F(1,10**21)+F(12,10**24)<=F(2,10**21)
    # Exact first stopping index for a few hypothetical starting bounds.
    starts=[]
    for j0,A in [(20,100),(100,10**6),(2000,10**30)]:
        def stop(J):
            return (150*A)**16*(2*J)**9<=J**16*(j0-1)**9
        lo,hi=j0,j0+1
        while not stop(hi):
            hi*=2
        while hi-lo>1:
            m=(hi+lo)//2
            if stop(m):
                hi=m
            else:
                lo=m
        assert stop(hi) and not stop(hi-1)
        starts.append(dict(start=j0,A=A,J=hi))
    return starts


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    rng=Random(98245)
    rings=[anchor(circulant(row),s,rng)
           for s in (64,128,192,256)
           for row in ([s,1],[s,1,1],[s+1,1,2,1])]
    matrices=[[[rng.randint(1,9) for _ in range(3)] for _ in range(3)] for _ in range(48)]
    matrices.extend([[[a if i==j else 1 for j in range(3)] for i in range(3)] for a in [1,2,3,4,5,6,1000]])
    bits=[bipartite(M) for M in matrices]
    assert 0<sum(h>=F(1,3) for h,t in bits)<len(bits)
    num=numeric(160)
    assert num==numeric(256)
    data=dict(scope='finite laws and implication arithmetic, no assertion of Wilson mixing',
              anchored=dict(rings=len(rings),entropy_terms=sum(t for t,v in rings),
                            conditional_tests=sum(v for t,v in rings)),
              slabs=dict(laws=len(bits),functions=sum(t for h,t in bits),
                         all_event_pairs=64*len(bits),no_additive_error=sum(h>=F(1,3) for h,t in bits)),
              numeric=num,precisions=[160,256],hypothetical=finite())
    txt=json.dumps(data,indent=2,sort_keys=True)+'\n'
    if args.write:
        OUT.write_text(txt)
    assert OUT.read_text()==txt
    print(txt,end='')


if __name__=='__main__':
    main()
