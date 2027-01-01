#!/usr/bin/env python3
"""Exact simplex Bernstein certificate for the mixed toron sign.

The arithmetic certificate concerns a finite geometric inequality, not
the physical mass gap. Failed coefficient signs must remain failures.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

import sympy as s
from sympy.polys.rings import ring

ROOT=Path(__file__).resolve().parents[1]


def sign_pair(a,b):
    if a>=0 and b>=0: return int(a+b>0)
    if a<=0 and b<=0: return -int(a+b<0)
    if a>=0: return (a*a>2*b*b)-(a*a<2*b*b)
    return (2*b*b>a*a)-(2*b*b<a*a)


def field_pair(domain,value):
    expression=domain.to_sympy(value).expand()
    b=expression.coeff(s.sqrt(2));a=s.expand(expression-b*s.sqrt(2))
    assert a.is_Integer and b.is_Integer,(a,b)
    return int(a),int(b)


def scalar_target(domain,root,r,t,h):
    u=r*r+2*root*r;v=t*t+2*root*t;A=r+t+h+2*root
    a2=A*A;base=a2*(a2-8)
    fs=[];us=[];vs=[];aas=[]
    for sig,tau in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        fs.append(base-2*a2*(sig*u+tau*v)+(sig*u-tau*v)**2)
        us.append(-2*a2*sig+2*(u-sig*tau*v))
        vs.append(-2*a2*tau+2*(v-sig*tau*u))
        aas.append(4*A*(a2-4-sig*u-tau*v))
    F=domain.one;Fu=Fv=Fa=domain.zero
    for f in fs:F*=f
    for i in range(4):
        product=domain.one
        for j in range(4):
            if i!=j:product*=fs[j]
        Fu+=us[i]*product;Fv+=vs[i]*product;Fa+=aas[i]*product
    T=-u*(1+u/8)*Fu-v*(1+v/8)*Fv
    Q=16*((4-u*u)*Fu*Fu+(4-v*v)*Fv*Fv)
    return 20*(2*F+T)*Q-39*T*Fa*Fa


def main():
    domain=s.QQ.algebraic_field(s.sqrt(2))
    R,r,t,h=ring('r,t,h',domain)
    root=domain.from_sympy(s.sqrt(2))
    u=r*r+2*root*r; v=t*t+2*root*t; A=r+t+h+2*root
    a2=A*A; base=a2*(a2-8)
    factors=[]; du=[]; dv=[]; da=[]
    for sig,tau in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        factors.append(base-2*a2*(sig*u+tau*v)+(sig*u-tau*v)**2)
        du.append(-2*a2*sig+2*(u-sig*tau*v))
        dv.append(-2*a2*tau+2*(v-sig*tau*u))
        da.append(4*A*(a2-4-sig*u-tau*v))
    F=R.one; Fu=R.zero; Fv=R.zero; Fa=R.zero
    for f in factors:F*=f
    for i in range(4):
        product=R.one
        for j in range(4):
            if i!=j:product*=factors[j]
        Fu+=du[i]*product; Fv+=dv[i]*product; Fa+=da[i]*product
    print(f'Built determinant: {len(F)} terms',flush=True)
    T=-u*(1+u/8)*Fu-v*(1+v/8)*Fv
    Q=16*((4-u*u)*Fu*Fu+(4-v*v)*Fv*Fv)
    P=20*(2*F+T)*Q-39*T*Fa*Fa
    degree=max(sum(m) for m in P)
    print(f'Built target: {len(P)} terms, degree {degree}',flush=True)
    radius=domain.from_sympy(s.Rational(79,25)-2*s.sqrt(2))
    powers=[domain.one]
    for _ in range(degree):powers.append(powers[-1]*radius)
    factorial=[math.factorial(k) for k in range(degree+1)]
    common=8*25**degree
    data={}
    for index,coefficient in P.items():
        value=coefficient*powers[sum(index)]*common
        a,b=field_pair(domain,value)
        factor=factorial[degree-sum(index)]
        for k in index:factor*=factorial[k]
        data[index]=(int(a)*factor,int(b)*factor)
    print('Scaled exact coefficients',flush=True)
    for axis in range(3):
        result={}
        other=[i for i in range(3) if i!=axis]
        for j in range(degree+1):
            for k in range(degree+1-j):
                for n in range(degree+1-j-k):
                    index=[0,0,0];index[other[0]]=j;index[other[1]]=k;index[axis]=n
                    a=b=0
                    for m in range(n+1):
                        source=index.copy();source[axis]=m
                        av,bv=data.get(tuple(source),(0,0));c=math.comb(n,m)
                        a+=c*av;b+=c*bv
                    if a or b:result[tuple(index)]=(a,b)
        data=result
        print(f'Exact Bernstein transform axis {axis+1}/3',flush=True)
    negative=[];positive=zero=0;records=[]
    for i in range(degree+1):
        for j in range(degree+1-i):
            for k in range(degree+1-i-j):
                index=(i,j,k);a,b=data.get(index,(0,0));sgn=sign_pair(a,b)
                if sgn<0:negative.append(index)
                elif sgn>0:positive+=1
                else:zero+=1
                records.append(dict(index=list(index),rational=str(a),sqrt2_coefficient=str(b),sign=sgn))
    reconstruction=[]
    for nums in [(1,1,1,1),(1,2,3,2),(0,1,1,2),(0,0,1,1),(0,1,0,1),(1,1,0,1)]:
        denominator=sum(nums);av=bv=0
        for index,(a,b) in data.items():
            exponents=tuple(index)+(degree-sum(index),)
            # Form the complete multinomial denominator before division.
            divisor=math.prod(factorial[k] for k in exponents)
            weight=factorial[degree]//divisor
            for number,k in zip(nums,exponents):weight*=number**k
            av+=a*weight;bv+=b*weight
        values=[radius*domain.convert(s.Rational(number,denominator)) for number in nums[:3]]
        expected=scalar_target(domain,root,*values)*common*factorial[degree]*denominator**degree
        assert (av,bv)==field_pair(domain,expected),nums
        reconstruction.append(dict(barycentric_numerators=list(nums),exact_identity=True))
    delta=Fraction(127,500)
    g2=16*delta-4*delta**2
    schur=Fraction(39,20)*(3*g2-8)/(g2+8)
    actual=Fraction(163797,313600)
    assert schur==Fraction(2776969,4919140)
    assert schur>Fraction(9,16)
    assert actual/schur<Fraction(31,32)**2
    output=dict(status='PASS' if not negative else 'FAILED_CERTIFICATE',degree=degree,
                target_power_terms=len(P),simplex_radius='79/25-2sqrt(2)',
                common_scale=str(common*factorial[degree]),positive=positive,zero=zero,
                negative=len(negative),negative_indices=[list(i) for i in negative],
                bernstein_records=records,physical_mass_gap_proved=False,
                exact_reconstruction_checks=reconstruction,
                certified_schur_gradient_squared_threshold=str(schur),
                certified_actual_gradient_squared_upper=str(actual),
                retained_diagonal_fraction='1/32',mixed_toron_sign_certified=not negative,
                global_eigenstate_coercivity_proved=False,lean_verified=False)
    path=ROOT/'tmp/ym-schur-polynomial-diagnostic.json'
    path.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({k:output[k] for k in ('status','degree','target_power_terms','positive','zero','negative')},indent=2),flush=True)
    assert not negative,'Bernstein certificate has negative coefficients'


if __name__=='__main__':main()
