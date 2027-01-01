#!/usr/bin/env python3
"""Check the complete pinned physical-transfer nonlinear correction.

The one-site coefficient is exact symbolic algebra; Wick contractions,
full Wilson slab identities and comparison spectra independently test it.
No finite-beta Wilson eigenvalue or continuum mass is computed.
"""
from functools import lru_cache
from fractions import Fraction as Q
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_pinned_transfer import geometry, slab_action, ONE

ROOT=Path(__file__).resolve().parents[1]


def symbolic_coefficient():
    A,B,C,sh,qh,s,q=sp.symbols('A B C sh qh s q',real=True)
    a=A/3+2*sh/3; b=B/3+2*sh/3
    cu=(A-sh)/3; cv=(B-sh)/3; ct=C/3+2*sh*qh/3
    def pair(a,b,c):
        return -sp.Rational(15,24)*(a*a+b*b)-(9*a*b+6*c*c)/4+sp.Rational(15,6)*(a+b)*c
    def single(a):
        return -sp.Rational(15,24)*a*a
    F=sp.expand(-(3*pair(a,a,cu)+6*single(a)+3*pair(b,b,cv)+6*single(b))/2
                -3*pair(a,b,ct)-sp.Rational(3,2)*(a+b))
    variables=[A,B,C]
    ds=[2*s*s,2*s*s*q*q,2*s*s*q]
    dt=[ds[1],ds[0],ds[2]]
    dst=[8*s**3*q*q,8*s**3*q*q,4*s**3*q*(1+q*q)]
    mixed=sum(sp.diff(F,variables[i])*dst[i] for i in range(3))
    mixed+=sum(sp.diff(F,variables[i],variables[j])*ds[i]*dt[j]
               for i in range(3) for j in range(3))
    mixed=mixed.subs({A:s,B:s,C:s*q})
    value=sp.simplify((-mixed/(6*s*s*q*q)).subs({s:1/(2*sp.sqrt(3)),
        q:2-sp.sqrt(3),sh:1/(3*sp.sqrt(5)),qh:(7-3*sp.sqrt(5))/2}))
    expected=sp.sqrt(3)/3-sp.Rational(5,12)-8*sp.sqrt(15)/135
    assert sp.simplify(value-expected)==0
    lo3,hi3=Q(1732050,10**6),Q(1732051,10**6)
    lo15,hi15=Q(3872983,10**6),Q(3872984,10**6)
    assert lo3*lo3<3<hi3*hi3 and lo15*lo15<15<hi15*hi15
    lower=lo3/3-Q(5,12)-8*hi15/135
    upper=hi3/3-Q(5,12)-8*lo15/135
    assert Q(-68827,10**6)<lower<upper<Q(-68826,10**6)
    # Directly verify the covariance-tilt derivatives, not only the
    # substituted polynomial used for the coefficient.
    t,u=sp.symbols('t u',real=True)
    covariance=sp.Matrix([[s,s*q],[s*q,s]])
    tilted=(covariance.inv()-sp.diag(2*t,2*u)).inv()
    entries=[tilted[0,0],tilted[1,1],tilted[0,1]]
    for i,entry in enumerate(entries):
        assert sp.simplify(sp.diff(entry,t).subs({t:0,u:0})-ds[i])==0
        assert sp.simplify(sp.diff(entry,u).subs({t:0,u:0})-dt[i])==0
        assert sp.simplify(sp.diff(entry,t,u).subs({t:0,u:0})-dst[i])==0
    return dict(exact_coefficient=str(value),numeric_coefficient=float(value),
        rational_lower=str(lower),rational_upper=str(upper),
        certified_decimal_interval=[-.068827,-.068826],
        Haar_contribution=str(2*sp.sqrt(3)/9),
        action_contribution=str(sp.simplify(value-2*sp.sqrt(3)/9)),
        tilted_covariance_derivative_identities=9,
        tilted_kernel_expectation_polynomial=str(F))


def independent_wick_check(expected):
    # All 18 boundary variables, grouped in three independent colors.
    # Build the original geometric quartic polynomial; do not use F(A,B,C).
    x=sp.symbols('x0:18')
    U=[[x[6*c+e] for c in range(3)] for e in range(3)]
    V=[[x[6*c+3+e] for c in range(3)] for e in range(3)]
    def norm2(v): return sum(t*t for t in v)
    def fourth(u,v):
        a,b=norm2(u),norm2(v); c=sum(s*t for s,t in zip(u,v))
        return -(a*a+b*b)/24-a*b/4+(a+b)*c/6
    def spatial(v):
        return (sum(fourth(v[i],v[j]) for i,j in itertools.combinations(range(3),2))-
                sum(norm2(t)**2 for t in v)/12)
    A4=sp.expand((spatial(U)+spatial(V))/2+sum(fourth(U[i],V[i]) for i in range(3)))
    measure=sum(norm2(v) for v in U+V)/6
    k2=sp.Poly(sp.expand(-A4-measure),*x)
    sigma=1/(2*math.sqrt(3)); q=2-math.sqrt(3)
    sh=1/(3*math.sqrt(5)); qh=(7-3*math.sqrt(5))/2
    soft=np.ones((3,3))/3; hard=np.eye(3)-soft
    diag=sigma*soft+sh*hard; cross=sigma*q*soft+sh*qh*hard
    covariance=np.block([[diag,cross],[cross,diag]])
    @lru_cache(None)
    def moment6(powers):
        degree=sum(powers)
        if degree==0: return 1.
        if degree%2: return 0.
        i=next(i for i,p in enumerate(powers) if p)
        base=list(powers); base[i]-=1
        terms=[]
        for j,coefficient in enumerate(base):
            if coefficient:
                reduced=base.copy(); reduced[j]-=1
                terms.append(coefficient*covariance[i,j]*moment6(tuple(reduced)))
        return math.fsum(terms)
    def moment(powers):
        return math.prod(moment6(tuple(powers[6*c:6*c+6])) for c in range(3))
    Px=sum(sum(U[e][c] for e in range(3))**2 for c in range(3))/3-3*sigma
    Py=sum(sum(V[e][c] for e in range(3))**2 for c in range(3))/3-3*sigma
    terms=[(powers,float(coefficient)) for powers,coefficient in k2.terms()]
    tx=[(powers,float(coefficient)) for powers,coefficient in sp.Poly(Px,*x).terms()]
    ty=[(powers,float(coefficient)) for powers,coefficient in sp.Poly(Py,*x).terms()]
    vacuum=math.fsum(c*moment(p) for p,c in terms)
    insert=[]
    for powers,c in terms:
        for px,cx in tx:
            for py,cy in ty:
                summed=tuple(a+b+d for a,b,d in zip(powers,px,py))
                insert.append(c*cx*cy*moment(summed))
    N=6*sigma*sigma; excited=math.fsum(insert)/(q*q*N)
    observed=vacuum-excited
    assert abs(observed-expected)<3e-11
    correlation=math.fsum(cx*cy*moment(tuple(a+b for a,b in zip(px,py)))
                         for px,cx in tx for py,cy in ty)
    assert abs(correlation-q*q*N)<3e-14
    return dict(original_quartic_monomials=len(terms),inserted_moment_terms=len(insert),
        cached_one_color_Wick_moments=moment6.cache_info().currsize,
        vacuum_relative_eigenvalue_correction=vacuum,
        excited_relative_eigenvalue_correction=excited,
        independent_mass_coefficient=observed,
        exact_symbolic_coefficient_error=abs(observed-expected),
        source_correlation_identity_error=abs(correlation-q*q*N))


def exp_series(v,order=5):
    out=np.zeros((order+1,len(v),4)); out[0,:,0]=1
    squares=np.sum(v*v,axis=1)
    for k in range(1,order+1):
        if k%2==0:
            out[k,:,0]=(-1)**(k//2)*squares**(k//2)/math.factorial(k)
        else:
            out[k,:,1:]=((-1)**(k//2)*squares**(k//2)/math.factorial(k))[:,None]*v
    return out


def multiply_series(a,b):
    out=np.zeros_like(a)
    for k in range(len(a)):
        for j in range(k+1): out[k]+=qmul(a[j],b[k-j])
    return out


def word_series(directions):
    out=exp_series(directions[0])
    for direction in directions[1:]: out=multiply_series(out,exp_series(direction))
    return out


def slab_coefficients(u,v,z,d):
    count=d['count']; zf=np.vstack((z,np.zeros(3)))
    zx=zf[d['source'][:count]]; zy=zf[d['target'][:count]]
    pu=word_series([u[d['faces'][:,0]],u[d['faces'][:,1]],
                    -u[d['faces'][:,2]],-u[d['faces'][:,3]]])
    pv=word_series([v[d['faces'][:,0]],v[d['faces'][:,1]],
                    -v[d['faces'][:,2]],-v[d['faces'][:,3]]])
    pt=word_series([zx,v[:count],-zy,-u[:count]])
    return -.5*np.sum(pu[:,:,0]+pv[:,:,0],axis=1)-np.sum(pt[:,:,0],axis=1)


def slab_checks():
    rng=np.random.default_rng(2026111607)
    rows=[]
    for n in (1,2,3):
        d=geometry(n); count=d['count']
        for trial in range(4):
            u=np.zeros((len(d['keys']),3)); v=u.copy()
            u[:count]=rng.normal(size=(count,3)); v[:count]=rng.normal(size=(count,3))
            u[d['tree']]=0; v[d['tree']]=0
            z=rng.normal(size=(len(d['inside']),3))
            norm=math.sqrt(float(np.sum(u*u)+np.sum(v*v)+np.sum(z*z)))
            u/=norm; v/=norm; z/=norm
            coefficients=slab_coefficients(u,v,z,d)
            opposite=slab_coefficients(-u,-v,-z,d)
            for k in range(1,6):
                assert abs(opposite[k]-(-1)**k*coefficients[k])<3e-14
            A2,A3,A4=coefficients[2:5]
            if n==1: assert abs(A3)+abs(coefficients[5])<3e-14
            J2=(np.sum(u*u)+np.sum(v*v))/6+np.sum(z*z)/3
            integrand_second=A3*A3/2-A4-J2
            for amplitude in (.2,.1,.05):
                action=slab_action(qexp(amplitude*u),qexp(amplitude*v),qexp(amplitude*z),d)
                jac=float(np.prod(np.sinc(amplitude*np.linalg.norm(u,axis=1)/math.pi))*
                    np.prod(np.sinc(amplitude*np.linalg.norm(v,axis=1)/math.pi))*
                    np.prod(np.sinc(amplitude*np.linalg.norm(z,axis=1)/math.pi)**2))
                ratio=jac*math.exp(-action/amplitude**2+A2)
                approx=1-amplitude*A3+amplitude**2*integrand_second
                error=abs(ratio-approx)
                power=4 if n==1 else 3
                assert error<amplitude**power+3e-11
                rows.append(dict(side=n,trial=trial,amplitude=amplitude,
                    quadratic_action=float(A2),cubic_action=float(A3),quartic_action=float(A4),
                    Haar_second_coefficient=float(-J2),integrand_expansion_error=error,
                    scaled_error=error/amplitude**power))
    assert any(abs(row['cubic_action'])>1e-6 for row in rows if row['side']>1)
    return rows


def one_site_geometry_checks():
    rng=np.random.default_rng(2026111608)
    d=geometry(1); rows=[]
    assert d['count']==3 and len(d['faces'])==9 and len(d['inside'])==0
    def spatial(U):
        return (sum(1-qmul(U[i],qinv(U[j]))[0] for i,j in itertools.combinations(range(3),2))+
                2*sum(1-U[i,0] for i in range(3)))
    for scale in (.01,.2,1.,3.):
        for trial in range(4):
            U=np.tile(ONE,(len(d['keys']),1)); V=U.copy()
            U[:3]=qexp(scale*rng.normal(size=(3,3)))
            V[:3]=qexp(scale*rng.normal(size=(3,3)))
            direct=(spatial(U)+spatial(V))/2+sum(1-qmul(V[i],qinv(U[i]))[0] for i in range(3))
            inventory=slab_action(U,V,np.empty((0,4)),d)
            error=abs(float(direct-inventory)); assert error<3e-14
            rows.append(dict(scale=scale,trial=trial,full_plaquette_inventory_error=error))
    return rows


def parity_matrix_checks():
    rng=np.random.default_rng(2026111609); rows=[]
    parity=np.array([1,1,1,-1,-1,-1,-1])
    for r in (.5,.8,.95):
        for trial in range(4):
            diagonal=np.array([1,r,r,.1*r,.3*r,.5*r,.7*r])
            X=rng.normal(size=(7,7)); K1=.05*(X+X.T)*(parity[:,None]!=parity[None,:])
            X=rng.normal(size=(7,7)); K2=.05*(X+X.T)*(parity[:,None]==parity[None,:])
            a0=K2[0,0]+np.sum(K1[0,3:]**2/(1-diagonal[3:]))
            effective=K2[1:3,1:3]+(K1[1:3,3:]/(r-diagonal[3:]))@K1[3:,1:3]
            coefficient=float(a0-np.linalg.eigvalsh(effective)[-1]/r)
            for g in (.02,.01,.005):
                K=np.diag(diagonal)+g*K1+g*g*K2
                eigen=np.linalg.eigvalsh(K); assert eigen[0]>0
                exact=-math.log(eigen[-2]/eigen[-1])
                predicted=-math.log(r)+g*g*coefficient
                error=abs(exact-predicted)
                assert error<2*g**3
                rows.append(dict(cluster_eigenvalue=r,trial=trial,g=g,
                    correct_vacuum_subtracted_coefficient=coefficient,
                    actual_comparison_energy=exact,perturbation_error=error,
                    error_over_g_cubed=error/g**3))
    return rows


def main():
    with threadpool_limits(limits=1):
        exact=symbolic_coefficient()
        data=dict(status='PASS',exact=exact,
            independent_Wick=independent_wick_check(exact['numeric_coefficient']),
            Wilson_slab_expansion_cases=slab_checks(),
            one_site_inventory_cases=one_site_geometry_checks(),
            parity_resolvent_comparison_cases=parity_matrix_checks(),
            limitations=['All analytical transfer expansions are at fixed pinned box size.',
                'No uniform growing-box correction or continuum lower gap proved.',
                'No finite-beta Wilson transfer spectrum computed.',
                'No new Lean formalization.'])
    path=ROOT/'tmp/ym-pinned-correction-diagnostic.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',output=str(path),coefficient=exact['numeric_coefficient'],
        Wick_error=data['independent_Wick']['exact_symbolic_coefficient_error'],
        counts={k:len(v) for k,v in data.items() if k.endswith('_cases')})))


if __name__=='__main__':
    main()
