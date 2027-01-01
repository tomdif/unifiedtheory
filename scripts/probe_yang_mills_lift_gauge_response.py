#!/usr/bin/env python3
"""Check gauge and physical first responses of the original predictor lift.

These are exact-symbol and numerical local-derivative diagnostics. They
do not construct a nonlinear gauge slice, bound an evolved density or
Jacobian, or prove a mass gap.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_coupled_flux_lift import predict_two
from probe_yang_mills_exact_predictor_lift import frame_mean, predictor_symbol
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul, segment, uniform_filter
from probe_yang_mills_predictor_branch import roll_marginal

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def bracket(a,b):
    return 2*np.cross(a,b)


def symbols_with_derivatives(q,length,depth):
    """Differentiate finite original route/roll means, including zero axes."""
    q=np.asarray(q,dtype=float)
    radius=(depth+3)*length
    coords=np.arange(-radius,radius+1,dtype=float)
    locations,mass=roll_marginal(length,depth)
    bm1=-2*np.mean(np.sin(coords[:,None]*q/2)**2,axis=0)
    wm1=-2*(mass@np.sin(locations[:,None]*q/2)**2)
    box,roll=1+bm1,1+wm1
    w_minus_one=0.
    for value in wm1:
        w_minus_one=w_minus_one+value+w_minus_one*value
    db=-np.mean(coords[:,None]*np.sin(coords[:,None]*q),axis=0)
    dw=-(mass@((locations[:,None])*np.sin(locations[:,None]*q)))
    mean=np.zeros(4,dtype=complex)
    dm=np.zeros((4,4),dtype=complex)
    for axis in range(4):
        other=[i for i in range(4) if i!=axis]
        c0,cw=0.,0.
        dc0,dcw=np.zeros(4),np.zeros(4)
        for count in range(4):
            for before in itertools.combinations(other,count):
                after=[i for i in other if i not in before]
                factor=1/(4*math.comb(3,count))
                c0+=factor*np.prod(box[list(before)])
                cw+=factor*np.prod(box[list(before)])*np.prod(roll[after])
                for nu in before:
                    rest=[i for i in before if i!=nu]
                    dc0[nu]+=factor*db[nu]*np.prod(box[rest])
                    dcw[nu]+=factor*db[nu]*np.prod(box[rest])*np.prod(roll[after])
                for nu in after:
                    rest=[i for i in after if i!=nu]
                    dcw[nu]+=factor*dw[nu]*np.prod(box[list(before)])*np.prod(roll[rest])
        if abs(q[axis])<1e-13:
            box_var=float(np.mean(coords**2))
            roll_var=float(mass@(locations.astype(float)**2))
            dm[axis,axis]=.5j*(box_var*c0-(box_var-roll_var)*cw)
        else:
            den=np.expm1(1j*q[axis]); dd=1j*np.exp(1j*q[axis])
            r0,rw=bm1[axis]/den,(bm1[axis]-wm1[axis])/den
            dr0=(db[axis]*den-bm1[axis]*dd)/den**2
            drw=((db[axis]-dw[axis])*den-(bm1[axis]-wm1[axis])*dd)/den**2
            mean[axis]=r0*c0-rw*cw
            dm[:,axis]=r0*dc0-rw*dcw
            dm[axis,axis]+=dr0*c0-drw*cw
    centers=np.arange(length)-(length-1)/2
    u=np.mean(np.cos(centers[:,None]*q),axis=0)
    du=-np.mean(centers[:,None]*np.sin(centers[:,None]*q),axis=0)
    w=float(np.prod(u**depth))
    wprime=np.array([depth*u[nu]**(depth-1)*du[nu]*np.prod(np.delete(u**depth,nu)) for nu in range(4)])
    seg=segment(q,length)
    dseg=1j*np.sum(np.arange(length)[:,None]*np.exp(1j*np.arange(length)[:,None]*q),axis=0)
    diagonal=w*seg
    ddia=wprime[:,None]*seg[None,:]+np.diag(w*dseg)
    dc=np.expm1(1j*length*q)
    b=np.diag(diagonal)-np.outer(dc,mean)
    dbmat=np.array([np.diag(ddia[nu])-np.outer(1j*length*np.exp(1j*length*q[nu])*np.eye(4)[nu],mean)
                     -np.outer(dc,dm[nu]) for nu in range(4)])
    return dict(b=b,m=mean,w=w,w_minus_one=w_minus_one,
                diagonal=diagonal,dm=dm,ddia=ddia,db=dbmat)


def left_response(symbol,a,u,length):
    """D A_1[u] a from the affine-gauge Ward identity."""
    b=symbol['b']
    return (-1j*sum(symbol['db'][nu]@bracket(a[nu],u) for nu in range(4))
            +b@bracket(a,u)-length*bracket(a,b@u))


def derivative_symbol_checks():
    rows=[]
    for length,depth in [(3,4),(3,8),(5,4)]:
        for q in [np.zeros(4),np.array([0.,.21,0.,-.13]),np.array([.19,-.37,.43,-.29])]:
            s=symbols_with_derivatives(q,length,depth)
            direct,m,w,diagonal=predictor_symbol(q,length,depth)
            error=float(np.max(abs(s['b']-direct)))
            derror=0.
            h=1e-5
            for nu in range(4):
                e=np.eye(4)[nu]*h
                fd=(-predictor_symbol(q+2*e,length,depth)[0]+8*predictor_symbol(q+e,length,depth)[0]
                    -8*predictor_symbol(q-e,length,depth)[0]+predictor_symbol(q-2*e,length,depth)[0])/(12*h)
                derror=max(derror,float(np.max(abs(fd-s['db'][nu]))))
            assert error<3e-13 and derror<2e-7
            rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),
                             symbol_error=error,fourth_order_derivative_check_error=derror))
    return rows


def gauge_ward_checks():
    rng=np.random.default_rng(2026111427)
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8,16]):
        worst=0.
        for _ in range(8):
            q=rng.uniform(-math.pi,math.pi,4)
            a=rng.normal(size=(4,3))
            phi=rng.normal(size=3)+1j*rng.normal(size=3)
            s=symbols_with_derivatives(q,length,depth)
            u=np.expm1(1j*q)[:,None]*phi
            c=bracket(a,phi)
            expected=length*c-s['b']@c
            worst=max(worst,float(np.max(abs(left_response(s,a,u,length)-expected))))
        assert worst<3e-10
        rows.append(dict(block_length=length,rolls=depth,modes=8,maximum_gauge_ward_error=worst))
    return rows


def fixed_target_lower_checks():
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8,12,16]):
        angles=(math.pi+2*math.pi*np.arange(length))/length
        u=abs(uniform_filter(angles,length))
        gj=float(np.sum(u**(2*depth)))
        gj1=float(np.sum(u**(2*(depth+1))))
        rayleigh=gj1*gj**3/length**2
        q0=np.full(4,math.pi/length)
        symbol=predictor_symbol(q0,length,depth)[0]
        diagonal=length*u[0]**(4*depth+1)*np.exp(1j*math.pi*(length-1)/(2*length))
        a=np.zeros((4,3));a[0,0]=1.
        phi=np.array([0.,1.,0.])
        c=bracket(a,phi)
        residual=symbol@c-length*c
        v=np.array([1.,-1.,0.,0.])/math.sqrt(2)
        projection=abs(v@residual[:,2])
        expected=math.sqrt(2)*abs(diagonal-length)
        assert abs(projection-expected)<3e-13
        lower=expected/(length**2*np.linalg.norm(np.expm1(1j*q0))*math.sqrt(rayleigh))
        rows.append(dict(block_length=length,rolls=depth,constant_fine_generator_norm=1.,
                         forced_derivative_l2_norm_lower_bound=lower,
                         transverse_residual_projection_error=float(abs(projection-expected)),
                         arbitrary_smooth_exact_lift_with_prescribed_base_velocity=True,
                         jacobian_lower_bound=False))
    return rows


def physical_slice_checks():
    rng=np.random.default_rng(2026111428)
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8,16,32]):
        worst_projection,worst_equation,scaled_lift=0.,0.,0.
        for case in range(8):
            k=rng.uniform(-math.pi,math.pi,4)
            alias=rng.integers(0,length,4)
            if case==0:
                k=np.array([.25,-.31,.19,.27]);alias=np.zeros(4,dtype=int)
            elif case==1:
                k=np.array([.001,-.002,0.,0.]);alias=np.zeros(4,dtype=int)
            elif case==2:
                k=np.zeros(4);alias=np.array([1,0,0,0])
            elif case==3:
                k=np.full(4,math.pi);alias=np.zeros(4,dtype=int)
            elif case==4:
                k=np.zeros(4);alias=np.zeros(4,dtype=int)
            q=(k+2*math.pi*alias)/length
            q=(q+math.pi)%(2*math.pi)-math.pi
            q0=k/length
            s,z=symbols_with_derivatives(q,length,depth),symbols_with_derivatives(q0,length,depth)
            df=np.expm1(1j*q);df0=np.expm1(1j*q0)
            projection=(np.eye(4) if np.all(q==0) else
                        np.eye(4)-np.outer(df,s['m'])/s['w_minus_one'])
            raw=rng.normal(size=(4,3))+1j*rng.normal(size=(4,3))
            u=projection@raw
            a=.2*rng.normal(size=(4,3))
            residual=-left_response(s,a,u,length)
            transverse=(1j*sum(s['ddia'][nu,:,None]*bracket(a[nu],u) for nu in range(4))
                        +(length-1)*s['diagonal'][:,None]*bracket(a,u))
            h=transverse/z['diagonal'][:,None]
            c=s['m']@bracket(a,u)-1j*sum(s['dm'][nu]@bracket(a[nu],u) for nu in range(4))
            lift=h+df0[:,None]*(z['m']@h+c)
            equation=float(np.max(abs(z['b']@lift-residual)))/(1+float(np.linalg.norm(residual)))
            p_error=float(np.max(abs(s['m']@projection)))
            assert np.max(abs(projection@projection-projection))<3e-11
            assert np.max(abs(projection@df))<3e-11
            assert np.linalg.norm(projection,ord=2)<=6000*length*(depth+3)
            scaled=float(np.linalg.norm(lift))/(length*(depth+3)**2*np.max(np.linalg.norm(a,axis=1))*np.linalg.norm(u))
            assert equation<5e-10 and p_error<3e-11 and scaled<2000
            worst_projection=max(worst_projection,p_error)
            worst_equation=max(worst_equation,equation)
            scaled_lift=max(scaled_lift,scaled)
        rows.append(dict(block_length=length,rolls=depth,alias_cases=8,
                         maximum_frame_mean_projection_error=worst_projection,
                         maximum_relative_lift_equation_error=worst_equation,
                         maximum_lift_norm_divided_by_L_Jplus3_squared_input_generator_norm=scaled_lift,
                         original_fine_aliases_retained=True,nonlinear_gauge_slice_constructed=False))
    return rows


def nonlinear_gauge_checks():
    rows=[]
    length,depth=3,4
    radius=(depth+3)*length
    x,y=np.indices((2*radius+length+1,)*2)-radius
    a=np.zeros((2,3));a[0,0]=.2
    phi=np.array([0.,1.,0.])
    for q in [np.array([.17,-.23,0.,0.]),np.array([0.,.31,0.,0.])]:
        phase=q[0]*x+q[1]*y
        source=np.cos(phase)[...,None]*phi
        targets=np.stack([np.cos(phase+q[axis])[...,None]*phi for axis in range(2)],axis=-2)
        c=np.zeros((4,3));c[:2]=bracket(a,phi)
        expected=(length*c-predictor_symbol(q,length,depth)[0]@c).real[:2]
        errors=[]
        for step in [.004,.002,.001]:
            tangents=[]
            for t in [step,-step]:
                u=qmul(qexp(-t*source)[...,None,:],qexp(t*targets))
                coarse=qexp(t*(np.cos(length*q[:2])-1)[:,None]*phi)
                plus,_=predict_two(qmul(qexp(step*a),u),length,depth)
                minus,_=predict_two(qmul(qexp(-step*a),u),length,depth)
                tangents.append(qmul((plus-minus)/(2*step),qinv(coarse))[:,1:])
            mixed=(tangents[0]-tangents[1])/(2*step)
            errors.append(float(np.max(abs(mixed-expected))))
        assert errors[-1]<1e-5 and all(b<.4*a for a,b in zip(errors,errors[1:]))
        rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),steps=[.004,.002,.001],
                         mixed_derivative_errors=errors,selected_global_minimum_certified=False))
    return rows


def nonlinear_physical_checks():
    rng=np.random.default_rng(2026111429)
    rows=[]
    length,depth=3,4
    radius=(depth+3)*length
    x,y=np.indices((2*radius+length+1,)*2)-radius
    a=np.zeros((4,3));a[:2]=.15*rng.normal(size=(2,3))
    for q in [np.array([.12,-.17,0.,0.]),np.array([.12+2*math.pi/3,-.17,0.,0.])]:
        s=symbols_with_derivatives(q,length,depth)
        df=np.expm1(1j*q)
        u=np.zeros((4,3),dtype=complex)
        u[:2]=rng.normal(size=(2,3))+1j*rng.normal(size=(2,3))
        u-=df[:,None]*(s['m']@u)/s['w_minus_one']
        u/=np.linalg.norm(u)
        field=(np.exp(1j*(q[0]*x+q[1]*y))[...,None,None]*u[:2]).real
        expected=left_response(s,a,u,length).real[:2]
        errors=[]
        for step in [.004,.002,.001]:
            tangents=[]
            for t in [step,-step]:
                config=qexp(t*field)
                coarse,_=predict_two(config,length,depth)
                plus,_=predict_two(qmul(qexp(step*a[:2]),config),length,depth)
                minus,_=predict_two(qmul(qexp(-step*a[:2]),config),length,depth)
                tangents.append(qmul((plus-minus)/(2*step),qinv(coarse))[:,1:])
            errors.append(float(np.max(abs((tangents[0]-tangents[1])/(2*step)-expected))))
        assert errors[-1]<3e-5 and all(b<.45*a for a,b in zip(errors,errors[1:]))
        rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),steps=[.004,.002,.001],
                         mixed_derivative_errors=errors,frame_mean_norm=float(np.linalg.norm(s['m']@u)),
                         selected_global_minimum_certified=False))
    return rows


def main():
    groups=dict(symbol_derivatives=derivative_symbol_checks(),gauge_ward=gauge_ward_checks(),
                fixed_target_lower=fixed_target_lower_checks(),physical_slice=physical_slice_checks(),
                nonlinear_gauge=nonlinear_gauge_checks(),nonlinear_physical=nonlinear_physical_checks())
    local=['scripts/probe_yang_mills_lift_gauge_response.py',
           'scripts/probe_yang_mills_exact_predictor_lift.py','scripts/probe_yang_mills_coupled_flux_lift.py',
           'scripts/probe_yang_mills_quadratic_symbol.py','scripts/probe_yang_mills_prediction_quadratic.py',
           'scripts/probe_yang_mills_prediction_remainder.py','scripts/probe_yang_mills_predictor_branch.py',
           'scripts/probe_yang_mills_linearized_blocking.py']
    upstream=['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Branch/Transport.lean','YM/Branch/Predict.lean']
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    record=dict(status='lift_gauge_response_diagnostics_passed',**groups,
                source_sha256={p:sha(ROOT/p) for p in local},
                upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                pure_gauge_forced_derivative_bound_analytic=True,
                polynomial_physical_first_response_analytic=True,
                canonical_lift_haar_divergence_at_identity_zero_analytic=True,
                nonlinear_gauge_slice_constructed=False,uniform_jacobian_cost_controlled=False,
                actual_evolved_law_controlled=False,selected_history_constructed=False,
                new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_lift_gauge_response_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__=='__main__':
    main()
