#!/usr/bin/env python3
"""Two nested Wilson transfer bounds on side six. Exact incidences and Arb."""
from argparse import ArgumentParser
from pathlib import Path
from math import factorial
from itertools import product, combinations
from collections import Counter
import json
from flint import arb as A, ctx
from wilson_bessel_field_score import r, Z, lower, upper, cap_poly

BASE='1.020'
FINAL='1.02055'
TRIAL='1.28'
OUT=Path(__file__).resolve().parents[1]/'data/wilson_nested_pressure.json'
if not __debug__:
    raise RuntimeError('Assertions required.')


def c(j,x):
    return x.bessel_i(j+1)/x.bessel_i(1)


def fields(x,H):
    assert 1<x<A('1.53') and 0<H and H**2<40 and 2/x>1
    v=w=A(0)
    for j in range(1,38):
        t=A('.07458')*(j+1)**2*c(j,x)*(H.bessel_i(j+1)/H.bessel_i(2))**4
        v+=t
        w+=t*(j/x+r(j+1,x))
    assert (A(40)/39)**3*x/4<A(2)/3
    w+=3*39**3*(x/4)**38
    return v,w


def means(d,S,T):
    # T=None is a product of two independent slices.
    n=2*(d-1)
    t=T if T is not None else A(0)
    a,b=fields(S,(n-1)*S+t)
    if T is not None:
        e,f=fields(T,n*S)
        g,h=fields(T,(n+1)*T)
    p=q=A(1)
    for _ in range(24):
        x=(n-1)*S*p+t*q
        v=(c(1,S)+b*x)/(1+a*x)
        assert 0<v<1 and v<1/S+r(2,S)
        if T is not None:
            y,z=n*S*p,(n+1)*T*q
            q=(2*c(1,T)+f*y+h*z)/(2+e*y+g*z)
            assert 0<q<1 and q<1/T+r(2,T)
        else:
            q=A(0)
        p=v
    return p,q


def price(S,l,m):
    if m==1:
        return S*l,A(0)
    if m==2:
        return S*l*l,S*(l*l-1)
    s,R=(A('2.27'),A('2.78')) if m==3 else (A(1),A('2.68'))
    t=S.sqrt()*(l*l-1)*((m==4)*s.sqrt()+1/s.sqrt())
    z=1-t/R
    assert z>0
    return S*l**m/z,S/2*((s*l**(2*(m-2))+l**4/s)/z-s-1/s)+t*R/2-2*z.log()


def charge(d,S,T,l,bond):
    rates=[]
    last=S
    integral=A(0)
    time=A(0)
    qt=A(0)
    for m in range(1,5):
        u,v=price(S,l,m)
        assert u>last
        for j in range(1,5):
            x=last+j*(u-last)/4
            ms,_=means(d,x,(T if m<=2 else T*l*l) if bond else None)
            integral+=ms*(u-last)/4
        if m==2 and bond:
            for j in range(1,5):
                _,mt=means(d,u,T+j*T*(l**2-1)/4)
                time+=mt*T*(l**2-1)/4
            qt=time+T*(l**2-1)
        rates.append(integral+v)
        last=u
    x,y,z,h=rates
    return qt+4*(d-1)*x,(2*(y-2*x)).exp(),(2*(z-3*x)).exp(),(2*(h-4*x)).exp(),rates+[qt]


def rad(l,j):
    def slope(x):
        return r(j+1,x)+j/x-l*r(1,l*x)
    lo,hi=A(1),A(128)
    assert slope(lo)>0 and slope(hi)<0
    for _ in range(48):
        m=(lo+hi)/2
        if slope(m)>0:
            lo=m
        else:
            assert slope(m)<0
            hi=m
    return (l*hi.bessel_i(j+1)/(l*lo).bessel_i(1))**2


def repetitions(T,l,E,W):
    # Individual radial maxima up to degree six, shifted contour thereafter.
    K=A('1.000001')
    for j in range(2,7):
        x=factorial(j+1)*c(j,T)*E*rad(l,j)/(2*W)**j
        K=max(K,x**(A(1)/(j-1)))
    t=(l-(l*l-1).sqrt())**2
    y=l*(A(63)/(l*l-1)).sqrt()
    x=l*l*t*(y.bessel_i(0)/y.bessel_i(1))**2
    K=max(K,T*t/(4*W),(factorial(8)*c(7,T)*E*x*t**7/(2*W)**7)**(A(1)/6))
    K=A(upper(K)+1)/10**9
    assert K>T*t/(4*W) and K**6>factorial(8)*c(7,T)*E*x*t**7/(2*W)**7
    return K


def pairs(d):
    unit=[(i,j) for i in range(d) for j in (-1,1)]
    def corners(sites):
        return sum(i[0]!=j[0] for i,j in combinations(sites,2))
    out={k:max(map(corners,combinations(unit,k))) for k in range(2,2*d+1)}
    assert out==({2:1,3:2,4:4} if d==2 else {2:1,3:3,4:5,5:8,6:12})
    return out


def prices(d,f,g,h,K):
    a=max(A(1),(g/f**A('1.5')).sqrt(),(h/f**2).sqrt().sqrt())
    a=A(upper(a)+1)/10**9
    assert g<f**A('1.5')*a**2 and h<f**2*a**4
    F=f**(d-1)
    assert F>1
    s=A(1)
    def factor(m,n,k):
        return A(2)**m/factorial(m+1)*(K/F)**(m-A(n)/2)*a**k
    for n,k in pairs(d).items():
        for m in range(max(2,(n+1)//2),21):
            s=max(s,factor(m,n,k)**(A(1)/m))
    s=A(upper(s)+1)/10**9
    for n,k in pairs(d).items():
        for m in range(max(2,(n+1)//2),21):
            assert factor(m,n,k)<s**m
    assert 2*K<22*F*s and s>1
    return s,max(s,a)


def det(s,t,k):
    D=[1-(s-t)*x+s*s-2*s*t for x in k]
    h=A(1)-t*sum((x-2*s)/y for x,y in zip(k,D))
    assert min(D)>0 and h>0
    for q in D:
        h*=q
    return h


def gas(s,t,d):
    assert 0<s<=t and s+(2*d-2)*t<1
    out=A(0)
    for k,mult in Counter(tuple(sorted(k)) for k in product([2,1,-1,-2,-1,1],repeat=d)).items():
        out-=2*mult*det(s,t,k).log()
    assert out>0
    return out


def slab(d,S,T,step,bond):
    l=1+A(step)/1000
    A0,f,g,h,qs=charge(d,S,T,l,bond)
    E=A0.exp()
    W=E*c(1,T)*rad(l,1)
    K=repetitions(T,l,E,W)
    x,y=prices(d,f,g,h,K)
    scale=W*f**(d-1)
    s,t=scale*x,scale*y
    result=gas(s,t,d)
    return result,dict(d=d,bond=bond,dilation=step,charges_e9=list(map(upper,qs)),
        weights_e9=list(map(upper,[W,f,g,h,K,x,y,s,t,s+(2*d-2)*t,result])))


def go(bits,*,FINAL=FINAL):
    ctx.prec=bits
    S,T=A(TRIAL),A(FINAL)
    val=[]
    rows=[]
    for d,i,j in ((2,22,16),(3,12,9)):
        both=A(0)
        for step,bond in ((i,False),(j,True)):
            q,row=slab(d,S,S if d==2 else T,step,bond)
            both+=q
            rows.append(row)
        val.append(both/2)
    u=c(1,S)
    assert u>S/12 and u<1
    # c_j <= u(S/6)^(j-1) for j>=1, since r_i <= S/6 for i>=2.
    l2=(1+u**36/(1-(S/6)**36)).log()
    top=6*l2+6*val[0]+val[1]
    q=c(1,A(BASE))
    bot=6*(1+36*4*q**6).log()+(1+648*4*q**6).log()
    cost=top-bot
    assert cost>0
    slope=(Z(S).log()-Z(T).log()+cost/648)/(S-T)-q
    return dict(base=BASE,stop=FINAL,trial=TRIAL,slabs=rows,
        log2d_e24=upper(l2,10**24),hs_e9=list(map(upper,val)),
        top_e9=upper(top),bottom_lower_e9=lower(bot),difference_e9=upper(cost),
        magnetic_excluding_energy_e9=upper(slope))


def main():
    arg=ArgumentParser()
    arg.add_argument('--write',action='store_true')
    opt=arg.parse_args()
    x=go(160)
    assert x==go(256)
    x['bernstein']=cap_poly()
    data=json.dumps(x,indent=2,sort_keys=True)+'\n'
    if opt.write:
        OUT.write_text(data)
    assert OUT.read_text()==data
    print(data)


if __name__=='__main__':
    main()
