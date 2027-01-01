#!/usr/bin/env python3
"""Bound the graded trace using the stored walk series and new square marks."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import json
from flint import arb as A, ctx
from wilson_bessel_field_score import upper, lower, shortcap, r
import wilson_routed_squares as rs

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'data/wilson_grade_response.json'
B=F(102,100)
STOP=F(10204,10000)
Z=(STOP/B)**2
THETA=F(261,100)
RHO=F(1080704,967086)
if not __debug__:
    raise RuntimeError('Assertions required.')


def cv(q):
    q=F(q)
    return A(q.numerator)/q.denominator


def recover():
    src=json.loads((ROOT/'data/wilson_routed_squares.json').read_text())
    assert src['upper']==rs.excess() and src['upper'][4]==4
    logterms=src['units_e24']
    full=src['full_e24']
    assert len(logterms)==len(full)==150 and rs.UNIT==10**24
    def lift(p):
        return [p[bin(i).count('1')] for i in range(8)]
    # Rerun the series in four entries by counting possible XOR labels.
    triples=[]
    for odd in range(4):
        out=(1<<odd)-1
        entries=[]
        for h in range(8):
            entries.append((bin(h).count('1'),bin(h^out).count('1')))
        triples.append(entries)
    assert full[0]==[rs.UNIT,0,0,0] and logterms[0]==[0]*4
    for i in range(1,len(full)):
        for q,u in enumerate(triples):
            v=sum(j*logterms[j][a]*full[i-j][c] for j in range(1,i+1) for a,c in u)
            assert (full[i][q]-1)*rs.UNIT*i<v<=full[i][q]*rs.UNIT*i
    # Regenerate the initial walk coefficients independently of the stored entries.
    p=14
    h=rs.returns(p,rs.WS,rs.WT)
    g,w=rs.gas(h,p)
    assert list(map(lift,logterms[:8]))==g and list(map(lift,full[:8]))==w
    assert rs.WT==178532 and rs.WS==167761 and rs.T==967413 and rs.RHO==RHO
    m=648*F(1090420,10**6)*F(rs.WT,10**6)**4*(1+3*F(rs.T,10**6)**4)
    assert m<THETA
    tail=[]
    for i in range(163):
        vals=[THETA**p*factorial(i-p)/factorial(i) for p in range(i+1)]
        assert min(vals)==vals[max(i-2,0)]
        tail.append(min(vals))
    assert tail[0]==tail[1]==tail[2]==1
    assert all(i>=j>=0 for i,j in zip(tail,tail[1:]))
    # Unit tests of Newton summation and the marked upper rule.
    for j in range(163):
        for w in (4,48,98):
            g=lambda i: (7+4*i)*max(4*i-w,0)
            assert sum((g(i)-g(i-1)) for i in range(1,j+1))+g(0)==g(j)
        for k in range(j+1):
            assert comb(j,k)*tail[j]<=THETA**k/factorial(k)
    assert Z<F(1075,1000) and Z*949<948*F(1075,1000)
    return full,tail,m


def moments(bits,full,tail,c):
    ctx.prec=bits
    z=cv(Z)
    e=[A(0)]*4
    pp=[cv(q-(tail[j+1] if j<162 else 0)) for j,q in enumerate(tail)]
    # Summation by parts with decreasing upper bounds for the tails.
    # The positive linear hinge begins at n+4m>c.
    total0=[A(0)]*164
    total1=[A(0)]*164
    for m in range(162,-1,-1):
        v=pp[m]*z**(4*m)
        total0[m]=total0[m+1]+v
        total1[m]=total1[m+1]+v*(4*m)
    for i,label in enumerate(full):
        n=i*2
        h=max(0,(c-n)//4+1)
        upperH=z**n*((n-c)*total0[h]+total1[h])
        assert upperH>0
        for u in range(4):
            e[u]+=upperH*cv(F(label[u],10**24))
    error=81*948*z**948/cv(F(1075,1000))**300
    return [cv(RHO)*(q+error) for q in e]


def evaluate(bits,full,tail):
    ctx.prec=bits
    z=cv(Z)
    allcaps={k:moments(bits,full,tail,k) for k in (48,64,72)}
    x=A(1)-A(1)/z
    def excited(u):
        return 3*u[1]+3*u[2]+u[3]
    base=allcaps[48]
    Q=A('1.459')*z**48+x*(base[0]+excited(base))
    # Safe, rounded sector inputs before changing the electric coefficient.
    assert 1015+4350+5565+454<=11384
    assert 3*1015+3*4350+3*1360+560+5565+454<=26754
    up=allcaps[64]
    v=A('.011384')*z**64+x*max(up[1:])
    t=A('.026754')*z**64+x*excited(up)
    table=[]
    b=cv(B)
    d=cv(STOP-B)
    for floor in (730000,800000,850000,870000,950000):
        u=A(floor)/10**8
        avg=48+base[0]/u.sqrt()+v*((72-48)*t+excited(allcaps[72]))/u
        rate=avg/(648*b)
        table.append([floor,upper(avg),upper(rate),upper((4*648*rate*d).exp())])
    return dict(ratio=str(Z),
                hinges_e9={str(k):list(map(upper,g)) for k,g in allcaps.items()},
                bounds_e9=dict(total=upper(Q),odd_each=upper(v),odd_total=upper(t)),
                slopes=table)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    f,t,m=recover()
    data=evaluate(160,f,t)
    assert data==evaluate(256,f,t)
    data.update(mark_exact=str(m),stop=str(STOP))
    body=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if opt.write: OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()

