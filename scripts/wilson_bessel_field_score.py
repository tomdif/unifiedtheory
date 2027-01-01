#!/usr/bin/env python3
"""Finite Wilson pressure, trace and derivative estimates near 1.020."""
from math import comb, lcm
from fractions import Fraction
from argparse import ArgumentParser
from pathlib import Path
import json
from flint import arb as A, ctx
from wilson_thermal_slopes import r, Z
from wilson_adjoint_detours import gains, RATES

RECORD=Path(__file__).resolve().parents[1]/'data/wilson_bessel_field_score.json'
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def mul(a,b):
    g=[0]*(len(a)+len(b)-1)
    for j,u in enumerate(a):
        for k,v in enumerate(b):
            g[j+k]+=u*v
    return g


def add(a,b,m=1):
    c=[0]*max(len(a),len(b))
    for j,v in enumerate(a):
        c[j]+=v
    for j,v in enumerate(b):
        c[j]+=m*v
    return c


def cap_poly():
    # Upper continued fraction, r_12=0.
    N,D=[0],[1]
    for j in range(11,0,-1):
        N,D=D,add([2*(j+1)*u for u in D],[0]+N)
    f=add([7458*v for v in mul(mul(D,D),D)],[0]+mul(mul(N,N),N),-100000)
    while not f[-1]:
        f.pop()
    n=len(f)-1
    c=lcm(*(comb(n,j) for j in range(n+1)))
    pos=[]
    for m in range(40):
        # Power series on x=m+y, 0<=y<=1, then Bernstein coefficients.
        a=[sum(f[i]*comb(i,j)*m**(i-j) for i in range(j,n+1)) for j in range(n+1)]
        for k in range(n+1):
            t=sum(a[j]*comb(k,j)*(c//comb(n,j)) for j in range(k+1))
            assert t>0,(m,k)
            pos.append(t)
    return dict(degree=n,tests=len(pos),denominator=c,minimum_scaled=min(pos))


def upper(x,scale=10**9):
    return int((x*scale).upper().ceil().unique_fmpz())


def lower(x,scale=10**9):
    return int((x*scale).lower().floor().unique_fmpz())


def compress(bits):
    ctx.prec=bits
    g=gains(bits)
    assert g[1]<A('1.41424')
    for i in range(1,648):
        assert i*g[i+1]<2*(i+1)*g[i]
    table=sum(v[1] for v in RATES.values())
    left=Fraction(141424,100000)*Fraction(191773,10**6)+Fraction(table,10**6)
    left+=Fraction(36820+3045+5565+16630+3*4350+3*1360+560,10**6)
    assert left<Fraction(459,1000)
    return dict(g1_e9=upper(g[1]),table_e6=table,trace=str(left))


def fields(a,H,n=38):
    # Constants for the linear-fractional update for a face restored at a.
    assert 1<a<A('1.21') and 0<H and H**2<40
    assert 1/a+r(2,a)>1 and 2/a>1
    v=w=A(0)
    ia=a.bessel_i(1)
    ih=H.bessel_i(2)
    for j in range(1,n):
        m=(j+1)**2*a.bessel_i(j+1)/ia*A('0.07458')*(H.bessel_i(j+1)/ih)**4
        v+=m
        w+=m*(A(j)/a+r(j+1,a))
    # Drop the subtractive m term in the omitted numerator.
    assert ((A(n+2)/(n+1))**3)*a/4<A(2)/3
    w+=3*(n+1)**3*(a/4)**n
    assert w>v>0
    return v,w


def update(a,b,iterations=24):
    c,d=fields(a,3*a+2*b)
    e,f=fields(b,4*a+b)
    g,h=fields(b,5*b)
    ra,rb=r(1,a),r(1,b)
    x=y=A(1)
    for _ in range(iterations):
        da=3*a*x+2*b*y
        db=4*a*x+b*y
        dc=5*b*y
        x,y=(ra+d*da)/(1+c*da),(rb+(f*db+h*dc)/2)/(1+(e*db+g*dc)/2)
        assert ra<x<1 and rb<y<1
    return x,y


def shortcap(t,H,k,n=38):
    w=A(0)
    v=A(0)
    for j in range(n):
        term=(j+1)**2*t.bessel_i(j+1)/t.bessel_i(1)*(H.bessel_i(j+1)/H.bessel_i(1))**k
        v+=term
        w+=term*(j/t+r(j+1,t))
    w+=3*(n+1)**3*(t/4)**n
    assert ((A(n+2)/(n+1))**3)*t/4<A(2)/3
    assert w/v<1 and 1/t+r(2,t)>1 and 2/t>1
    return w/v


def tilt(lo,hi,h):
    # For j >= 32, r_{j+1}(b) <= b/(2j+4) < r_1(b).
    assert hi/68<r(1,lo)
    tail=(1/lo)/((1+h/hi).log()-h*r(1,hi+h)/32)
    best=tail
    for j in range(1,32):
        # Lower integral by j/s with separate monotone remainders,
        # using the exact integrated r term and monotonicity in the base.
        left=(lo+h).bessel_i(j+1)/lo.bessel_i(j+1)
        right=(hi+h).bessel_i(1)/hi.bessel_i(1)
        den=j*(1+h/hi).log()+left.log()-(j+1)*(1+h/lo).log()-right.log()+(1+h/hi).log()
        assert den>0
        ratio=(A(j)/lo+r(j+1,hi)-r(1,lo))/den
        if ratio>best:
            best=ratio
        else:
            assert ratio<best
    return best

def verify(bits,dl=200,dr=160,floor=900000):
    trace=compress(bits)
    ctx.prec=bits
    top=A('1.020')
    lo,hi=top-A(dl)/10**6,top+A(dr)/10**6
    iso,iso2=update(hi,hi)
    assert abs(iso-iso2)<A('1e-24')
    sp2=shortcap(hi,5*hi,4)
    tm2=shortcap(hi,5*hi,2)
    rlo=r(1,lo)
    # Absolute trace variation on each side controls the two-step excess.
    E={}
    for side,delta,rate in (('right',hi-top,sp2+tm2-2*rlo),('left',top-lo,2*iso)):
        tr=A('1.459')*(2*648*delta*rate).exp()-1
        E[side]=(tr*10**8/floor).log()/(2*648)
    hm=A('.15')
    he=A('.16')
    hn=A('.17')
    A1=A(0)
    B1=A(0)
    for j in range(1,81):
        a=hi+A(j)/500
        if j<=75:
            A1+=update(a,hi)[0]
        B1+=update(hi,a)[1]
    AM=A1/75
    AE=B1/80
    free=(Z(lo+he)/Z(lo)).log()/he
    save=(Z(lo)/Z(lo-hn)).log()/hn
    kap=tilt(lo,hi,he)
    mag=AM+E['right']/hm
    el=kap*(he*(AE-free)+E['right'])
    slopeL=2*iso-rlo-save+E['left']/hn
    slopeR=mag+el-rlo
    vals=dict(iso=iso,sp2=sp2,tm2=tm2,eleft=E['left'],eright=E['right'],
              alpha=kap,mag_avg=AM,elec_avg=AE,mag=mag,el=el,left=slopeL,right=slopeR)
    return dict(window=[dl,dr,floor],trace=trace,upper_e9={k:upper(x) for k,x in vals.items()},
                lower_e9=dict(vacuum=lower(rlo),free=lower(free),save=lower(save)))


def ranges(bits):
    bands=[verify(bits,*p) for p in ((200,160,900000),(300,260,850000),(400,360,800000),(525,465,730000),(725,650,650000))]
    tests=[]
    for seed in [1020000,1016100,970600,923402,900000,888500,880000,878700,879000,870000,865000,860000,850000,840000,830000,810000,800000,780000,750000,730000,700000,650000]:
        dl=dr=0
        for d in bands:
            x,y,f=d['window']
            if f>seed:
                continue
            l,r0=[A(d['upper_e9'][j])/10**9 for j in ('left','right')]
            v=(A(1050000)/seed).log()/2592
            xl=min(x*10,lower(v/l,10**7))
            yr=min(y*10,lower(v/r0,10**7))
            assert 0<xl*l/10**7<v and 0<yr*r0/10**7<v
            dl=max(dl,xl)
            dr=max(dr,yr)
        assert min(dl,dr)>0
        tests.append([seed,10200000-dl,10200000+dr])
    return dict(windows=bands,coupling_e7=tests)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    d=dict(cap=cap_poly(),comparison=ranges(160))
    print(d['comparison']['coupling_e7'])
    assert d['comparison']==ranges(256)
    body=json.dumps(d,indent=2,sort_keys=True)+'\n'
    if opt.write:
        RECORD.write_text(body)
    assert RECORD.read_text()==body


if __name__=='__main__':
    main()
