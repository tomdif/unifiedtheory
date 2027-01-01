#!/usr/bin/env python3
"""Check the original predictor's right inverse and a small-link flux gauge.

The period-uniform fixed-shape submersion and exact local flow arguments
are analytic, not Lean-verified. The code does not integrate that nonlinear
flow or control its Jacobian or probability under an evolved input law.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
import mpmath as mp

from probe_yang_mills_coupled_flux_lift import predict_two
from probe_yang_mills_flux_instability import action, background
from probe_yang_mills_flux_prediction import circle
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul, segment, uniform_filter
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_symbol import phi_symbol

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE=np.array([1.,0.,0.,0.])


def frame_mean(q,length,depth):
    """Original 24-route first frame, averaged over original product rolls."""
    radius=(depth+3)*length
    box_points=np.arange(-radius,radius+1)
    locations,mass=roll_marginal(length,depth)
    bm1=-2*np.mean(np.sin(box_points[:,None]*q/2)**2,axis=0)
    wm1=-2*(mass@np.sin(locations[:,None]*q/2)**2)
    box,roll=1+bm1,1+wm1
    result=np.zeros(4,dtype=complex)
    for axis in range(4):
        if abs(q[axis])<1e-14:
            continue
        other=[i for i in range(4) if i!=axis]
        at_center,averaged=0.,0.
        for count in range(4):
            for before in itertools.combinations(other,count):
                after=[i for i in other if i not in before]
                coefficient=np.prod(box[list(before)])/(4*math.comb(3,count))
                at_center+=coefficient
                averaged+=coefficient*np.prod(roll[after])
        result[axis]=(bm1[axis]*at_center-(bm1[axis]-wm1[axis])*averaged)/np.expm1(1j*q[axis])
    return result


def predictor_symbol(q,length,depth):
    q=np.asarray(q,dtype=float)
    w=float(np.prod(uniform_filter(q,length)**depth))
    m=frame_mean(q,length,depth)
    diagonal=w*segment(q,length)
    coarse_gradient=np.expm1(1j*length*q)
    return np.diag(diagonal)-np.outer(coarse_gradient,m),m,w,diagonal


def symbol_checks():
    rng=np.random.default_rng(2026111424)
    modes=[np.zeros(4),np.full(4,math.pi),np.array([0.,math.pi,0.,-math.pi]),
           np.array([1e-8,-.7,.3,0.])]+list(rng.uniform(-math.pi,math.pi,(12,4)))
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8]):
        error_gauge,error_inverse,error_det=0.,0.,0.
        worst_condition=0.
        for k in modes:
            q=k/length
            matrix,m,w,diagonal=predictor_symbol(q,length,depth)
            fine_gradient=np.expm1(1j*q)
            coarse_gradient=np.expm1(1j*k)
            inverse=(np.eye(4)+np.outer(fine_gradient,m))@np.diag(1/diagonal)
            assert np.all(np.isfinite(inverse)) and np.all(np.isfinite(matrix))
            error_gauge=max(error_gauge,float(abs(m@fine_gradient-(w-1))))
            error_inverse=max(error_inverse,float(np.linalg.norm(matrix@inverse-np.eye(4),ord=2)))
            exact_det=np.prod(diagonal)/w
            # High precision avoids a platform complex-LU warning on some
            # sparse matrices. The entries remain floating-point inputs.
            with mp.workdps(50):
                determinant=complex(mp.det(mp.matrix(matrix.tolist())))
            assert np.isfinite(determinant)
            error_det=max(error_det,float(abs(determinant/exact_det-1)))
            worst_condition=max(worst_condition,float(np.linalg.cond(matrix)))
            assert np.max(abs(matrix@fine_gradient-coarse_gradient))<3e-13
            assert w>=(2/math.pi)**(4*depth)*(1-1e-13)
            bound=(1+12*math.pi*(depth+3))*(math.pi/2)**(4*depth+1)/length
            assert np.linalg.norm(inverse,ord=2)<=bound
        assert error_gauge<3e-13 and error_inverse<3e-8 and error_det<3e-8
        rows.append(dict(block_length=length,rolls=depth,modes=len(modes),
                         maximum_gauge_identity_error=error_gauge,maximum_inverse_error=error_inverse,
                         maximum_relative_determinant_error=error_det,maximum_sampled_condition=worst_condition))
    return rows


def roll_mean_checks():
    rows=[]
    for length,depth in [(3,4),(3,8)]:
        locations,mass=roll_marginal(length,depth)
        index=np.array(list(itertools.product(range(len(locations)),repeat=4)))
        points=locations[index]
        weights=np.prod(mass[index],axis=1)
        radius=(depth+3)*length
        for q in [np.array([.11,-.17,.23,-.29]),np.array([0.,.25,0.,-.19]),np.zeros(4)]:
            direct=phi_symbol(q,np.zeros((1,4),dtype=int),radius)[0]-weights@phi_symbol(q,points,radius)
            error=float(np.max(abs(direct-frame_mean(q,length,depth))))
            assert error<2e-12
            rows.append(dict(block_length=length,rolls=depth,roll_points=len(points),
                             mode=q.tolist(),maximum_original_roll_mean_error=error))
    return rows


def dense_gram_checks():
    """Small periodized algebra probes, not original buffered geometries."""
    rows=[]
    coarse,length=2,3
    fine=coarse*length
    for depth in [4,8]:
        momenta=2*math.pi*np.fft.fftfreq(fine)
        symbol=np.empty((fine,)*4+(4,4),dtype=complex)
        for at in itertools.product(range(fine),repeat=4):
            symbol[at]=predictor_symbol(momenta[np.array(at)],length,depth)[0]
        kernel=np.fft.ifftn(symbol,axes=(0,1,2,3))
        assert np.max(abs(kernel.imag))<3e-13
        kernel=kernel.real
        sites=list(itertools.product(range(coarse),repeat=4))
        matrix=np.array([np.roll(kernel[...,axis,:],tuple(length*x for x in site),axis=(0,1,2,3)).ravel()
                         for site in sites for axis in range(4)])
        gram=matrix@matrix.T
        expected=[]
        coarse_angles=2*math.pi*np.fft.fftfreq(coarse)
        for at in sites:
            k=coarse_angles[np.array(at)]
            value=np.zeros((4,4),dtype=complex)
            for alias in itertools.product(range(length),repeat=4):
                b=predictor_symbol((k+2*math.pi*np.array(alias))/length,length,depth)[0]
                value+=b@b.conj().T/length**4
            expected.extend(np.linalg.eigvalsh(value))
        eigen=np.linalg.eigvalsh(gram)
        spectral_error=float(np.max(abs(np.sort(expected)-eigen)))
        normal_inverse=matrix.T@np.linalg.inv(gram)
        normal_error=float(np.max(abs(matrix@normal_inverse-np.eye(len(matrix)))))
        # Avoid squaring the condition number in the actual inverse check.
        left,singular,right=np.linalg.svd(matrix,full_matrices=False)
        right_inverse=(right.T/singular)@left.T
        inverse_error=float(np.max(abs(matrix@right_inverse-np.eye(len(matrix)))))
        assert spectral_error<3e-12 and eigen.min()>0 and inverse_error<3e-7
        rows.append(dict(coarse_period=coarse,fine_period=fine,block_length=length,rolls=depth,
                         rows=len(matrix),columns=matrix.shape[1],minimum_gram_eigenvalue=float(eigen.min()),
                         alias_gram_spectrum_error=spectral_error,right_inverse_error=inverse_error,
                         normal_equation_inverse_error=normal_error,
                         original_patch_buffer_satisfied=False,periodized_linear_algebra_only=True))
    return rows


def transverse_inverse_cost_checks():
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8,12,16]):
        q=(math.pi+2*math.pi*np.arange(length))/length
        u=abs(uniform_filter(q,length))
        gj=float(np.sum(u**(2*depth)))
        gj1=float(np.sum(u**(2*(depth+1))))
        exact=gj1*gj**3/length**2
        v=np.array([1.,-1.,0.,0.])/math.sqrt(2)
        direct=0.
        for alias in itertools.product(range(length),repeat=4):
            angles=q[np.array(alias)]
            w=float(np.prod(uniform_filter(angles,length)**depth))
            diagonal=w*segment(angles,length)
            # v is perpendicular to d_c=(-2,-2,-2,-2), so the entire
            # actual frame term vanishes algebraically before squaring.
            direct+=float(np.sum(abs(v*diagonal)**2))/length**4
        relative=abs(direct/exact-1)
        maximum_filter=1/(length*math.sin(math.pi/(2*length)))
        lower=1/math.sqrt(exact)
        crude=1/(length*maximum_filter**(4*depth+1))
        assert relative<3e-13 and lower>=crude*(1-1e-13)
        rows.append(dict(block_length=length,rolls=depth,
                         transverse_gram_rayleigh_quotient=exact,
                         any_right_inverse_l2_norm_lower_bound=lower,
                         elementary_exponential_lower_bound=crude,
                         alias_sum_relative_error=relative,
                         even_coarse_period_required=True,arbitrary_target_bound_not_slow_escape_bound=True))
    return rows


def small_gauge(n):
    x,y=np.indices((n,n))
    r,s=x/n,y/n
    result=np.zeros((n,n,4))
    result[...,1]=np.sin(math.pi*r)
    result[...,0]=np.where(r<=.5,np.cos(math.pi*r),-np.cos(math.pi*r)*np.cos(2*math.pi*s))
    result[...,3]=np.where(r<=.5,0.,-np.cos(math.pi*r)*np.sin(2*math.pi*s))
    return result


def gauge_checks():
    rows=[]
    for n in [24,48,96,192]:
        u,_=background(n)
        gauge=small_gauge(n)
        changed=np.stack([qmul(qmul(gauge,u[...,axis,:]),qinv(np.roll(gauge,-1,axis=axis)))
                          for axis in range(2)],axis=-2)
        errors=np.linalg.norm(changed-ONE,axis=-1)
        action_error=abs(action(changed)-action(u))
        assert np.max(abs(np.sum(gauge*gauge,axis=-1)-1))<1e-14
        assert errors[...,0].max()<=math.pi/n+2e-14
        assert errors[...,1].max()<=4*math.pi/n+2e-14
        assert action_error<1e-10
        restriction=max(float(np.max(abs(small_gauge(length*n)[::length,::length]-gauge))) for length in [3,5])
        assert restriction<2e-14
        rows.append(dict(fine_period=n,maximum_horizontal_chord=float(errors[...,0].max()),
                         maximum_vertical_chord=float(errors[...,1].max()),
                         action_gauge_invariance_error=action_error,coarse_root_restriction_error=restriction,
                         all_periodic_seams_included=True))
    return rows


def nonlinear_derivative_checks():
    rng=np.random.default_rng(2026111425)
    length,depth=3,4
    radius=(depth+3)*length
    x,y=np.indices((2*radius+length+1,)*2)-radius
    rows=[]
    for q in [np.array([.17,-.23,0.,0.]),np.array([0.,.31,0.,0.]),np.zeros(4)]:
        amplitude=np.zeros((4,3),dtype=complex)
        amplitude[:2]=.15*(rng.normal(size=(2,3))+1j*rng.normal(size=(2,3)))
        field=(np.exp(1j*(q[0]*x+q[1]*y))[...,None,None]*amplitude[:2]).real
        expected=(predictor_symbol(q,length,depth)[0]@amplitude).real[:2]
        errors=[]
        residual=0.
        for step in [.004,.002,.001]:
            plus,report=predict_two(qexp(step*field),length,depth)
            minus,other=predict_two(qexp(-step*field),length,depth)
            derivative=(plus[:,1:]-minus[:,1:])/(2*step)
            errors.append(float(np.max(abs(derivative-expected))))
            residual=max(residual,report['maximum_stationarity_residual'],other['maximum_stationarity_residual'])
        assert errors[-1]<2e-5
        assert all(b<.35*a for a,b in zip(errors,errors[1:]))
        rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),
                         central_difference_steps=[.004,.002,.001],derivative_errors=errors,
                         maximum_stationarity_residual=residual,selected_global_minimum_certified=False))
    return rows


def main():
    groups=dict(symbol=symbol_checks(),original_roll_mean=roll_mean_checks(),
                dense_gram=dense_gram_checks(),small_link_gauge=gauge_checks(),
                nonlinear_derivative=nonlinear_derivative_checks(),
                transverse_inverse_cost=transverse_inverse_cost_checks())
    local=['scripts/probe_yang_mills_exact_predictor_lift.py',
           'scripts/probe_yang_mills_coupled_flux_lift.py','scripts/probe_yang_mills_quadratic_symbol.py',
           'scripts/probe_yang_mills_prediction_quadratic.py','scripts/probe_yang_mills_prediction_remainder.py',
           'scripts/probe_yang_mills_predictor_branch.py','scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_flux_instability.py','scripts/probe_yang_mills_flux_prediction.py']
    upstream=['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Branch/Transport.lean','YM/Branch/Predict.lean']
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    record=dict(status='exact_predictor_lift_diagnostics_passed',**groups,
                source_sha256={p:sha(ROOT/p) for p in local},
                upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                fixed_shape_period_uniform_right_inverse_analytic=True,
                local_exact_predictor_flow_analytic=True,exact_flow_numerically_integrated=False,
                exact_flow_haar_preservation_proved=False,uniform_jacobian_cost_controlled=False,
                small_link_flux_gauge_analytic=True,background_action_gain_survives_analytic=True,
                shape_uniform_arbitrary_direction_right_inverse_ruled_out=True,
                actual_source_concentration_proved=False,calendar_uniform_constants_proved=False,
                selected_history_constructed=False,new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_exact_predictor_lift_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__=='__main__':
    main()
