#!/usr/bin/env python3
"""Check exact Wilson odd pairing and a three-link conditional benchmark.

The general reflection/Taylor bounds and the conditional all-beta bound are
written analytic arguments, not Lean. Finite paired tables test the identity;
the reduced quadrature integrates the specified Wilson conditional law, not
the full interacting lattice measure or an RG prediction distribution.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive, logsumexp

from probe_yang_mills_blocking_energy import log_z
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
FACES=list(itertools.combinations(range(4),2))
STAR_EDGES=[(i,j) for i in range(8) for j in range(i+1,8) if i//2!=j//2]


def lattice_action_jet(links, derivative=None):
    action=first=0.
    for i,j in FACES:
        factors=[links[...,i,:],np.roll(links[...,j,:],-1,axis=i),
                 qinv(np.roll(links[...,i,:],-1,axis=j)),qinv(links[...,j,:])]
        product=qmul(qmul(qmul(*factors[:2]),factors[2]),factors[3])
        action+=float(np.sum(1-product[...,0]))
        if derivative is not None:
            df=[derivative[...,i,:],np.roll(derivative[...,j,:],-1,axis=i),
                qinv(np.roll(derivative[...,i,:],-1,axis=j)),qinv(derivative[...,j,:])]
            for slot in range(4):
                terms=factors.copy(); terms[slot]=df[slot]
                dp=qmul(qmul(qmul(*terms[:2]),terms[2]),terms[3])
                first-=float(np.sum(dp[...,0]))
    return action,first


def conditional_action(q):
    product=qmul(qmul(q[...,0,:],q[...,1,:]),q[...,2,:])
    return 5*np.sum(1-q[...,0],axis=-1)+1-product[...,0]


def determinant(q):
    return np.linalg.det(q[...,1:])


def geometry_and_odd_checks():
    rng=np.random.default_rng(2026111381)
    rows=[]
    for case in range(32):
        q=rng.normal(size=(3,4)); q/=np.linalg.norm(q,axis=-1)[:,None]
        u=np.zeros((4,)*4+(4,4)); u[...,0]=1
        # Three consecutive oriented factors of the (0,1) plaquette at zero.
        u[0,0,0,0,0]=q[0]
        u[1,0,0,0,1]=q[1]
        u[0,1,0,0,0]=qinv(q[2])
        full,_=lattice_action_jet(u)
        reduced=float(conditional_action(q)); odd=float(determinant(q))
        reflected=float(conditional_action(qinv(q)))
        error=abs(full-reduced)
        assert error<3e-12
        assert abs(reduced-reflected-2*odd)<2e-14
        price=float(np.sum(1-q[:,0]))
        energy=float(np.sum(q[:,1:]**2))
        assert 5*price-2e-14<=reduced<=8*price+2e-14
        assert odd**2<=(energy/3)**3+2e-14
        rows.append(dict(case=case,full_lattice_action=full,reduced_action=reduced,
                         action_error=error,odd_action_difference=2*odd))
    return rows


def taylor_checks():
    rng=np.random.default_rng(2026111382)
    rows=[]
    for flat,scale in itertools.product([True,False],[.001,.03,.3,1.,3.]):
        for case in range(3):
            shape=(3,)*4+(4,4)
            base=rng.normal(size=shape); base/=np.linalg.norm(base,axis=-1)[...,None]
            if flat:
                base[:]=0; base[...,0]=1
            a=np.zeros((3,)*4+(4,3))
            chosen=rng.choice(3**4*4,size=3+5*case,replace=False)
            raw=rng.normal(size=(len(chosen),3))
            raw*=scale/np.linalg.norm(raw,axis=-1)[:,None]
            a.reshape(-1,3)[chosen]=raw
            imaginary=np.concatenate([np.zeros(a.shape[:-1]+(1,)),a],axis=-1)
            _,first=lattice_action_jet(base,qmul(imaginary,base))
            plus,_=lattice_action_jet(qmul(qexp(a),base))
            minus,_=lattice_action_jet(qmul(qexp(-a),base))
            residual=abs(plus-minus-2*first)
            bound=32*float(np.sum(np.linalg.norm(a,axis=-1)**3))
            assert residual<=bound+2e-12
            if flat:
                assert abs(first)<1e-13
            rows.append(dict(stationary_identity_reference=flat,angle=scale,active_edges=len(chosen),
                             first_derivative=first,odd_minus_linear=residual,third_order_bound=bound))
    return rows


def paired_table_checks():
    rng=np.random.default_rng(2026111383)
    rows=[]
    for beta,s in itertools.product([.1,1.,16.,256.],[0.,.25,.5]):
        q=qexp(rng.normal(size=(37,3,3))/math.sqrt(1+beta))
        q=np.concatenate([q,qinv(q)])
        prior=np.tile(rng.uniform(.1,1,size=37),2)
        action=conditional_action(q)
        reflected=conditional_action(qinv(q))
        g=determinant(q); energy=np.sum(q[...,1:]**2,axis=(-1,-2))
        logs=np.log(prior)-beta*action
        weighted=np.exp(logs-logsumexp(logs)+s*beta*energy)
        direct=float(weighted@g)
        paired=float(weighted@(g*np.tanh(beta*(reflected-action)/2)))
        upper=float(beta*(weighted@(g*g)))
        assert abs(direct-paired)<2e-11*max(1.,abs(direct))
        assert abs(direct)<=upper+2e-11*max(1.,upper)
        rows.append(dict(beta=beta,even_source=s,odd_expectation=direct,pairing_rhs=paired,
                         sixth_moment_upper_bound=upper,finite_pair_table_not_haar_integral=True))
    return rows


def gauge_orbit_checks():
    """An interior star keeps an exact Haar gauge direction at every beta."""
    rng=np.random.default_rng(2026111384)
    rows=[]
    for case in range(24):
        u=np.zeros((4,)*4+(4,4)); u[...,0]=1
        for axis in range(4):
            for incoming in [False,True]:
                site=[0]*4
                if incoming:
                    site[axis]=3
                q=rng.normal(size=4); q/=np.linalg.norm(q)
                u[tuple(site)+(axis,)]=q
        k=rng.normal(size=4); k/=np.linalg.norm(k)
        moved=u.copy()
        for axis in range(4):
            incoming=[0]*4; incoming[axis]=3
            moved[0,0,0,0,axis]=qmul(k,u[0,0,0,0,axis])
            moved[tuple(incoming)+(axis,)]=qmul(u[tuple(incoming)+(axis,)],qinv(k))
        before,_=lattice_action_jet(u); after,_=lattice_action_jet(moved)
        assert abs(before-after)<3e-12
        rows.append(dict(case=case,conditional_star_action=before,gauge_action_error=abs(before-after)))
    return rows


def star_action(q,boundary):
    return sum(1-qmul(qmul(q[i],b),qinv(q[j]))[0]
               for (i,j),b in zip(STAR_EDGES,boundary))


def star_field(q,boundary,i):
    h=np.zeros(4)
    for (a,b),transport in zip(STAR_EDGES,boundary):
        if i==a:
            h+=qmul(q[b],qinv(transport))
        elif i==b:
            h+=qmul(q[a],transport)
    return h


def star_boundary_checks():
    """Global minimum certified by the positive quadratic matrix in each case."""
    rng=np.random.default_rng(2026111385)
    rows=[]
    assert len(STAR_EDGES)==24
    assert Fraction(1542,2**14)<Fraction(1,8)
    for epsilon in [0.,2**-18,2**-15,2**-14]:
        for case in range(4):
            a=rng.normal(size=(24,3)); a*=epsilon/np.maximum(1.,np.linalg.norm(a,axis=-1))[:,None]
            boundary=qexp(a)
            assert np.max(np.linalg.norm(boundary-np.array([1.,0,0,0]),axis=-1))<=epsilon+1e-15
            q=np.zeros((8,4)); q[:,0]=1
            for _ in range(2000):
                old=q.copy()
                for i in range(1,8):
                    h=star_field(q,boundary,i); q[i]=h/np.linalg.norm(h)
                if np.max(np.abs(q-old))<1e-15:
                    break
            matrix=np.zeros((28,28))
            for (i,j),b in zip(STAR_EDGES,boundary):
                if i==0:
                    continue
                operator=np.stack([qmul(e,qinv(b)) for e in np.eye(4)],axis=1)
                si,sj=slice(4*(i-1),4*i),slice(4*(j-1),4*j)
                matrix[si,sj]=-.5*operator; matrix[sj,si]=-.5*operator.T
            stationarity=0.
            for i in range(1,8):
                h=star_field(q,boundary,i); lam=.5*np.dot(q[i],h)
                stationarity=max(stationarity,float(np.linalg.norm(h-2*lam*q[i])))
                si=slice(4*(i-1),4*i)
                matrix[si,si]=lam*np.eye(4)
            spectrum=np.linalg.eigvalsh(matrix)
            assert stationarity<1e-12 and spectrum[0]>=.25 and spectrum[-1]<=7
            minimum=star_action(q,boundary)
            error=0.
            for _ in range(8):
                test=rng.normal(size=(8,4)); test/=np.linalg.norm(test,axis=-1)[:,None]
                test[0]=[1.,0,0,0]
                d=(test[1:]-q[1:]).ravel()
                error=max(error,abs(star_action(test,boundary)-minimum-d@matrix@d))
            assert error<1e-11
            rows.append(dict(boundary_chord_ceiling=epsilon,case=case,minimum_action=minimum,
                             stationary_residual=stationarity,smallest_global_quadratic_eigenvalue=float(spectrum[0]),
                             largest_global_quadratic_eigenvalue=float(spectrum[-1]),global_identity_error=error))
    return rows


def star_lattice_checks():
    rng=np.random.default_rng(2026111386)
    rows=[]
    period=4
    neighbors=[]
    for axis in range(4):
        for sign in [1,-1]:
            v=np.zeros(4,dtype=int); v[axis]=sign; neighbors.append(v)

    def read(u,x,step):
        axis=int(np.flatnonzero(step)[0]); sign=int(step[axis])
        if sign==1:
            return u[tuple(x%period)+(axis,)]
        return qinv(u[tuple((x+step)%period)+(axis,)])

    def install(u,q):
        v=u.copy()
        for i,step in enumerate(neighbors):
            axis=i//2
            if i%2==0:
                v[0,0,0,0,axis]=q[i]
            else:
                v[tuple(step%period)+(axis,)]=qinv(q[i])
        return v

    identity=np.zeros((8,4)); identity[:,0]=1
    for case in range(8):
        a=rng.normal(size=(period,)*4+(4,3))
        a*=2**-16/np.maximum(1.,np.linalg.norm(a,axis=-1))[...,None]
        u=qexp(a)
        boundary=np.array([qmul(read(u,neighbors[i],neighbors[j]),
                               read(u,neighbors[i]+neighbors[j],-neighbors[i]))
                           for i,j in STAR_EDGES])
        assert np.max(np.linalg.norm(boundary-np.array([1.,0,0,0]),axis=-1))<=2**-14
        q=rng.normal(size=(8,4)); q/=np.linalg.norm(q,axis=-1)[:,None]
        full,_=lattice_action_jet(install(u,q))
        base,_=lattice_action_jet(install(u,identity))
        reduced=star_action(q,boundary)-star_action(identity,boundary)
        error=abs(full-base-reduced)
        assert error<2e-11
        # Exact Haar gauge quotient q_i=q_0 r_i.
        r=qmul(qinv(q[0]),q)
        quotient_error=abs(star_action(q,boundary)-star_action(r,boundary))
        assert quotient_error<2e-13
        rows.append(dict(case=case,lattice_action_difference=full-base,graph_action_difference=reduced,
                         action_error=error,gauge_quotient_error=quotient_error))
    return rows


def three_link_integral(beta,order):
    """Integrate out q3 exactly; remaining variables are theta1, theta2, n1.n2.

    Where the angular interval is truncated, the reported error bound uses
    S>=5 sum price, Z>=z(8 beta)^3 and |G|<=1. It bounds truncation only;
    comparison of quadrature orders is a numerical diagnostic, not a certified
    error bound for the quadrature itself.
    """
    nodes,weights=np.polynomial.legendre.leggauss(order)
    cap=min(math.pi,10/math.sqrt(beta))
    theta=(nodes+1)*cap/2
    angular_weights=weights*cap/2*np.sin(theta)**2
    c1,c2=np.cos(theta)[:,None,None],np.cos(theta)[None,:,None]
    r1,r2=np.sin(theta)[:,None,None],np.sin(theta)[None,:,None]
    dot=nodes[None,None,:]
    real=c1*c2-r1*r2*dot
    rho=np.sqrt(26+10*real)
    x=beta*rho
    log_h_ratio=beta*(rho-6)+np.log(2*ive(1,x)/x)-log_z(6*beta)
    logs=(-5*beta*((1-c1)+(1-c2))+log_h_ratio
          +np.log(angular_weights)[:,None,None]+np.log(angular_weights)[None,:,None]
          +np.log(weights)[None,None,:])
    probabilities=np.exp(logs-logsumexp(logs))
    conditional_g=-ive(2,x)/ive(1,x)/rho*r1*r1*r2*r2*(1-dot*dot)
    mean=float(np.sum(probabilities*conditional_g))
    truncation=0.
    if cap<math.pi:
        log_tail=math.log(2)-5*beta*(1-math.cos(cap))-3*log_z(8*beta)
        truncation=2*math.exp(log_tail)
    return mean,truncation


def conditional_integral_checks():
    rows=[]
    ceiling=(8/3)**4.5/math.e**3
    for beta in [.02,.1,1.,4.,16.,64.,256.,1024.,4096.]:
        low,_=three_link_integral(beta,40)
        high,truncation=three_link_integral(beta,64)
        error=abs(low-high)
        assert beta*beta*error<3e-8
        assert high<0 and abs(high)<=ceiling/beta**2
        assert beta*beta*truncation<1e-20
        rows.append(dict(beta=beta,odd_expectation=high,scaled_beta_squared_mean=beta*beta*high,
                         quadrature_order_comparison_error=error,angular_truncation_error_bound=truncation,
                         analytic_absolute_ceiling=ceiling/beta**2))
    assert abs(rows[-1]['scaled_beta_squared_mean']+.03)<1e-4
    return rows


def exact_constants():
    assert Fraction(4**2*6,3)==32
    assert Fraction(2**2*6,3)==8
    assert Fraction(1542,2**14)<Fraction(1,8)
    # Exact positive Schur pivots certify H0 >= 3/8 I independently
    # of the floating-point spectra in the perturbed boundary cases.
    matrix=[[Fraction(3) if i==j else
             -Fraction(1,2) if (i+1)//2!=(j+1)//2 else Fraction(0)
             for j in range(7)] for i in range(7)]
    for i in range(7):
        matrix[i][i]-=Fraction(3,8)
    pivots=[]
    for k in range(7):
        pivot=matrix[k][k]; assert pivot>0; pivots.append(str(pivot))
        for i in range(k+1,7):
            for j in range(k+1,7):
                matrix[i][j]-=matrix[i][k]*matrix[k][j]/pivot
    determinant_kinetic=5**2*8
    limit=-Fraction(math.factorial(3),determinant_kinetic)
    assert limit==-Fraction(3,100)
    return dict(stationary_odd_action_constant=32,kinetic_determinant=determinant_kinetic,
                star_odd_action_constant=8,star_boundary_chord_ceiling='1/16384',
                rooted_graph_lower_bound_schur_pivots=pivots,
                star_centered_log_source='1/(2*pi^2)',star_centered_log_moment_ceiling=56**10.5,
                beta_squared_odd_mean_limit=str(limit),
                even_source_moment_ceiling_at_one=(8/3)**4.5,
                weighted_odd_ceiling_at_source_half=8*(8/3)**4.5/math.e**3)


def main():
    result=dict(status='wilson_odd_pairing_checks_passed',
                conditional_lattice_geometry=geometry_and_odd_checks(),stationary_taylor=taylor_checks(),
                paired_finite_tables=paired_table_checks(),conditional_integrals=conditional_integral_checks(),
                interior_star_gauge_orbits=gauge_orbit_checks(),
                gauge_fixed_star_boundary=star_boundary_checks(),gauge_fixed_star_lattice=star_lattice_checks(),
                constants=exact_constants(),exact_conditional_wilson_pairing_analytic=True,
                stationary_center_odd_action_bound_analytic=True,
                specified_three_link_conditional_signed_bound_analytic=True,
                near_flat_exterior_gauge_fixed_star_centered_moment_analytic=True,
                actual_full_wilson_predictor_mixed_moment_bounded=False,
                actual_predictor_energy_moment_bounded=False,full_predictor_patch_centered_moment_supplied=False,
                ungauge_fixed_uniform_centered_link_moment_refuted=True,
                full_wilson_or_evolved_law_sampled=False,universal_statements_lean_verified=False,
                uniform_scale_iteration_proved=False,mass_gap_proved=False)
    local=['scripts/probe_yang_mills_wilson_odd_pairing.py',
           'scripts/probe_yang_mills_blocking_energy.py',
           'scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_predictor_cubic.py',
           'data/yang_mills_predictor_cubic_certificate.json']
    upstream=['YM/Wilson/Law.lean','YM/RG/Block.lean','YM/Gauge/MatrixGroup.lean']
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    result['source_sha256']={p:sha(ROOT/p) for p in local}
    result['upstream_source_sha256']={p:sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_wilson_odd_pairing_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:len(result[k]) for k in ['conditional_lattice_geometry','stationary_taylor',
                                              'paired_finite_tables','conditional_integrals',
                                              'interior_star_gauge_orbits','gauge_fixed_star_boundary',
                                              'gauge_fixed_star_lattice']}))
    print(json.dumps(dict(status=result['status'],last_scaled_odd_mean=result['conditional_integrals'][-1]['scaled_beta_squared_mean'],
                          limiting_scaled_odd_mean='-3/100',mass_gap_proved=False)))


if __name__=='__main__':
    main()
