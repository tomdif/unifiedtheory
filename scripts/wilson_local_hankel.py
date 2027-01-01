#!/usr/bin/env python3
"""Exact controls for the quarter-turn, interval projection and Jacobi comparisons."""
from argparse import ArgumentParser
from pathlib import Path
from math import comb, lcm, isqrt
from itertools import product
import json
from flint import fmpq as Q, fmpz_mat

REC=Path(__file__).resolve().parents[1]/'data/wilson_local_hankel.json'
if not __debug__:
    raise RuntimeError('Run without -O.')


def floor(q,s=10**9):
    return int(q.p*s//q.q)


def sqrtfloor(q):
    return isqrt(floor(q,10**18))


def rotate(A,c,s):
    t,x=A
    return (t*c-x*s,t*s+x*c)


def shift(A,B):
    return tuple(x+y for x,y in zip(A,B))


def corr(A,B):
    return 1/((A[0]+B[0])**2+(A[1]-B[1])**2)


def test_rotations():
    turns=paths=bonds=0
    for d,R,e,u in product(range(1,7),range(1,9),(-1,1),range(2,38)):
        c,s=Q(u*u-1,u*u+1),Q(2*u,u*u+1)
        if d*c<=R*s:
            continue
        # Pair with scalar massless word vectors. Reflection conjugates the turn.
        G=Q(3),-e*Q(R,2)
        A=Q(2),-e*Q(R,3)
        assert corr(G,rotate(A,0,e))==corr(rotate(G,0,e),A)
        v=rotate((d,-e*R),c,-e*s)
        assert v[0]>0
        F=shift(G,(d,e*R))
        assert rotate(v,c,e*s)==(d,-e*R)
        assert corr(F,rotate(A,c,e*s))==corr(rotate(G,c,e*s),shift(A,v))
        turns+=1
        for j in range(1,6):
            assert corr(F,shift(A,(j,-j)))==corr(shift(F,(j,j)),A)
            paths+=1
        r=Q(2*u,u*u+1)
        tang=Q(1,u)
        sigma=Q(u*u-1,u*u+1)
        assert 2*(1-r*tang)/(1-tang**2)==1+sigma
        assert r**2+sigma**2==1
        bonds+=1
    return dict(quarter_turn=turns,translated=paths,optimized=bonds)


def poly_square(p):
    out=[Q(0)]*(2*len(p)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(p):
            out[i+j]+=x*y
    return out


def hankel(s,n):
    if n==0:
        return Q(1)
    b=lcm(*(int(v.q) for v in s[:2*n-1]))
    rows=[[int(s[i+j].p)*(b//int(s[i+j].q)) for j in range(n)] for i in range(n)]
    return Q(fmpz_mat(rows).det(),b**n)


def coeffs(s,m=48):
    # Monic recurrence with exact rational coefficients.
    last=[]
    current=[Q(1)]
    D=Q(1)
    h=Q(1)
    rows=[]
    for n in range(m+1):
        a=poly_square(current)
        H=sum(u*v for u,v in zip(a,s))
        assert H>0
        b=sum(u*v for u,v in zip(a,s[1:]))/H
        assert 0<=b<=1
        d=H/h if n else Q(0)
        if n:
            assert 0<d<=Q(1,4)
        if n<=7:
            assert D==hankel(s,n)
            assert H*D==hankel(s,n+1)
            if n:
                assert d*D**2==hankel(s,n-1)*hankel(s,n+1)
        D*=H
        nxt=[Q(0),*current]
        for j,x in enumerate(current):
            nxt[j]-=b*x
        for j,x in enumerate(last):
            nxt[j]-=d*x
        rows.append((d,b))
        last,current,h=current,nxt,H
    return rows


def fold(s,n):
    return [4**k*sum((-1)**j*comb(k,j)*s[k+j] for j in range(k+1)) for k in range(n+1)]


def profiles():
    m=48
    ns=range(4*m+3)
    laws={}
    r=Q(1,4)
    tiny=Q(1,10**30)
    laws['uniform']=[Q(1,j+1) for j in ns]
    laws['uniform_quarter']=[r**j*Q(1,j+1) for j in ns]
    laws['massless']=[Q(1,(j+1)**2) for j in ns]
    laws['quarter_plus_vacuum']=[1+q for q in laws['uniform_quarter']]
    laws['small_gapless_tail']=[a+tiny*b for a,b in zip(laws['uniform_quarter'],laws['massless'])]
    d={}
    for key,s in laws.items():
        for k,v in (('direct',s),('folded',fold(s,2*m+1))):
            x=coeffs(v,m)
            if key in ('uniform','uniform_quarter') and k=='direct':
                R=r if key=='uniform_quarter' else Q(1)
                for n,(a,b) in enumerate(x):
                    assert a==R**2*n**2/Q(4*(4*n*n-1))
                    assert 2*b==R
            if key=='uniform' and k=='folded':
                for n,z in enumerate(v):
                    assert z*comb(2*n,n)*(2*n+1)==4**n
            if key=='small_gapless_tail' and k=='direct':
                assert x[8][0]<Q(1,100) and x[48][0]>Q(1,25)
            d[key+'_'+k]=[[n,sqrtfloor(x[n][0]),floor(x[n][1])]
                         for n in (1,2,4,8,12,16,20,24,32,40,48)]
            print(key,k,d[key+'_'+k][-1],flush=True)
    return d


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    record=dict(geometry=test_rotations(),coefficients_e9=profiles())
    body=json.dumps(record,sort_keys=True,indent=2)+'\n'
    print(record['geometry'])
    if args.write:
        REC.write_text(body)
    assert REC.read_text()==body


if __name__=='__main__':
    main()
