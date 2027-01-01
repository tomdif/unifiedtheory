#!/usr/bin/env python3
"""Exact scalar controls for the rotation and two-pair frequency tests."""
from argparse import ArgumentParser
import json
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
from itertools import product
from flint import arb, ctx

RECORD=Path(__file__).resolve().parents[1]/'data/wilson_rotation_threshold.json'
if not __debug__:
    raise RuntimeError("Assertions are required.")


def interval(x):
    return arb(x.numerator)/x.denominator


def floor_scaled(x,scale=10**6):
    y=scale*x
    i=int(y.floor().unique_fmpz())
    assert i<=y<i+1
    return i


def kernels(n):
    # x=exp(-E).  The density in x is uniform, 3(2x-1)^2, or -x log x.
    # The third case is the radial example with point vector exp(-E).
    d=lcm(*range(n+1,2*n+4))
    U=V=H=0
    for j in range(n+1):
        a=(-1)**j*comb(n,j)
        i=n+j+1
        U+=a*(d//i)
        V+=3*a*(d//i-4*(d//(i+1))+4*(d//(i+2)))
        H+=a*(d//(i+1))**2
    U,V,H=Q(U*4**n,d),Q(V*4**n,d),Q(H*4**n,d**2)
    assert U==Q(4**n,(2*n+1)*comb(2*n,n))
    assert V==Q(3,2*n+3)*U
    # The log moment is the derivative of an ordinary beta integral.
    assert H==U/2*sum(Q(1,i) for i in range(n+2,2*n+3))
    assert 0<U<=1 and 0<V<=1 and 0<H<=Q(1,4)
    return [U,V,H]


def kernel_record(n,values,bits):
    ctx.prec=bits
    return dict(n=n,sqrt_n_J_e6=[floor_scaled(arb(n).sqrt()*interval(v)) for v in values])


def radial():
    count=0
    for beta in (Q(101,100),Q(3,2),Q(2),Q(3),Q(11,2)):
        for amp in range(1,22):
            # Units L_b=amp. Integrate the beta-power on the upper tail.
            X=amp
            y=beta**2*amp
            lhs=(2*beta-2)*amp+amp+(beta-1)**2*amp
            assert lhs==y and X<=4*y
            count+=1
    # Direct derivative test for F_i=E p_i/(|p|^2+s^2) in three dimensions.
    coords=range(-3,4)
    for p in product(coords,repeat=3):
        r=sum(x*x for x in p)
        for s,E in product((1,2,5),(0,1,2,5)):
            d=r+s**2
            z=sum(Q(x*x,d)+E**2*(Q(1,d)-Q(2*x*x,d*d)) for x in p)
            assert z==Q(r,d)+E**2*(Q(1,d)+Q(2*s**2,d*d))
            assert z>=Q(E**2,d)>=Q(E**2*r,d*d)
            count+=1
    return count


def layer():
    # Check the joint-event square-layer bound on all small integer readings.
    n=0
    for f in product(range(6),repeat=4):
        for x,y in product(range(4),repeat=2):
            t=sum((2*u+1)*(u<f[x])*(u<f[y]) for u in range(5))
            assert t==min(f[x],f[y])**2<=f[x]*f[y]
            n+=1
    return n


STATES=list(product((-1,1),repeat=2))


def pair(p,b,t):
    # Period 2b.  Symmetric two-state transition with eigenvalues 1,p.
    assert 0<t<b
    def k(m,x,y):
        return (1+x*y*p**m)/2
    pi=[k(b,x,y)**2/(1+p**(2*b)) for x,y in STATES]
    q=[[k(t,x,a)*k(b-t,a,y)*k(t,y,c)*k(b-t,c,x)/k(b,x,y)**2
        for a,c in STATES] for x,y in STATES]
    assert sum(pi)==1 and all(sum(row)==1 and min(row)>0 for row in q)
    assert all(pi[i]*q[i][j]==pi[j]*q[j][i] for i,j in product(range(4),repeat=2))
    def apply(f):
        return [sum(a*x for a,x in zip(row,f)) for row in q]
    def inner(v,w):
        return sum(a*x*y for a,x,y in zip(pi,v,w))
    def diff(v,w):
        return [x-y for x,y in zip(v,w)]
    def pred(s):
        return [sum(z*k(s,x,z)*k(b-s,z,y) for z in (-1,1))/k(b,x,y) for x,y in STATES]
    def raw(s):
        return (p**s+p**(2*b-s))/(1+p**(2*b))
    a=pred(1)
    for j in range(b-1):
        assert inner(a,pred(1+j))==raw(2+j)
    e=diff(apply(a),pred(1+t))
    error=inner(e,e)
    assert error>0
    def R(f):
        h=apply(apply(f))
        return [4*x for x in diff(h,apply(apply(h)))]
    def L(f):
        return [x-2*y for x,y in zip(f,apply(apply(f)))]
    assert R(a)==diff(a,L(L(a)))
    records=[]
    for n in (2,4,8):
        if 2+4*t*n>=2*b:
            continue
        v=a
        for _ in range(n//2):
            v=R(v)
        J=inner(v,v)
        assert 0<=J<=inner(a,a)
        w=a
        y=0
        for j in range(4*n+1):
            if j>=2*n and j%2==0:
                h=j//2-n
                y+=4**n*(-1)**h*comb(n,h)*inner(a,w)
            w=apply(w)
        assert y==J
        z=4**n*sum((-1)**j*comb(n,j)*raw(2+2*t*(n+j)) for j in range(n+1))
        assert z>=0
        # Thermal multiplier includes the signed reverse transition.
        back=p**(-2*t)
        fwd=p**(2*t)
        def W(x):
            return (4*x*(1-x))**n
        assert z==(p**2*W(fwd)+p**(2*b-2)*W(back))/(1+p**(2*b))
        records.append((n,abs(z-J)))
    return error,records

def entropy(p,b,t,bits):
    # H_j and Y(j) in Perron units, all tested at finite periods.
    ctx.prec=bits
    s=2*b
    def H(j):
        out=arb(0)
        for sign in (-1,1):
            x=(1+sign*p**j)/2
            if x:
                prob=x*(1+sign*p**(s-j))/(1+p**s)
                out+=interval(prob)*interval(x).log()
        return out
    def Y(j):
        return interval(1+p**j).log()
    h=[None]+[H(j) for j in range(1,s+1)]
    for j in range(1,s):
        assert 0<h[j]-h[s]<Y(j)-Y(s)
        if j>=2:
            assert 2*h[j]<h[j+1]+h[j-1]
    r=b-1-t
    m=s//4
    z=h[r]-h[r+t]-h[r+1]+h[r+t+1]
    assert 0<z<Y(m)*t/(r-m)
    return floor_scaled(-z.log()/arb(10).log(),1)


def summary(p,b,t,val,bits):
    ctx.prec=bits
    def digits(z):
        assert z>0
        return floor_scaled(-interval(z).log()/arb(10).log(),1)
    return dict(p=str(p),half=b,t=t,neg_log10_residual_sq_floor=digits(val[0]),
                neg_log10_J_error_floor={str(n):digits(e) for n,e in val[1]},
                neg_log10_bridge_info_floor=entropy(p,b,t,bits))


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opts=cli.parse_args()
    data=dict(radial=radial(),layer=layer(),binomial=[],pairs=[])
    for n in (2,4,8,16,32,64,128,256,512,1024):
        values=kernels(n)
        row=kernel_record(n,values,160)
        assert row==kernel_record(n,values,256)
        data['binomial'].append(row)
    for p,t in product((Q(2,3),Q(7,9),Q(9,10)),(1,2)):
        last=1
        for b in (16,24,36,48):
            val=pair(p,b,t)
            assert val[0]<last
            last=val[0]
            row=summary(p,b,t,val,256)
            assert row==summary(p,b,t,val,384)
            data['pairs'].append(row)
    assert 38>37 and 2*54<3*37 and 3*12<37 and 8*31**4>7*32**4
    value=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if opts.write:
        RECORD.write_text(value)
    assert RECORD.read_text()==value
    print('radial, layers, pairs',data['radial'],data['layer'],len(data['pairs']))
    print(data['binomial'][-1],data['pairs'][-1])


if __name__=='__main__':
    main()
