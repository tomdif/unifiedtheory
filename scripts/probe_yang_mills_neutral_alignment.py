#!/usr/bin/env python3
"""Check neutral conditional moments and low-state alignment inputs.

The low-state bounds and all-moment induction are analytical. These
conditional quadratures and pointwise checks do not construct a Wilson
low eigenfunction or prove a physical spectral gap.
"""
import json
import math

import numpy as np
import sympy as s
from scipy.special import ive

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_low_state_transport import quadrature
from probe_yang_mills_nonflat_hessian import jet, mul, inv


ONE = np.array([1., 0., 0., 0.])


def moments(k):
    if k == 0:
        return .25, 0., 1/24, 0., 0.
    denominator = ive(1, k)
    b = ive(2, k)/(k*denominator)
    c = ive(3, k)/denominator
    d = c/k**2
    e = ive(4, k)/(k*denominator)
    f = ive(5, k)/denominator
    return tuple(map(float, [b, c, d, e, f]))


def symbolic_checks():
    x, k, c = s.symbols('x k c', real=True)
    v = (1+x+c)**(-s.Rational(1, 2))
    av = (-(1-x*x)*s.diff(v, x, 2)+(3*x-k*(1-x*x))*s.diff(v, x))/v
    expected = k*(1-x)*(1+x)/(2*(1+x+c))-s.Rational(3, 4)
    expected += (s.Rational(3, 4)*c*c+s.Rational(3, 2)*c)/(1+x+c)**2
    assert s.simplify(av-expected) == 0
    p = s.symbols('p', positive=True)
    induction_margin = s.simplify(33*(p+1)-(33+s.Rational(648,33)*p))
    assert induction_margin == s.Rational(147,11)*p
    t = s.symbols('t', real=True)
    vector_norm = s.expand((1+t)**2+1-2*(1+t)*(1-t))
    assert s.expand(vector_norm-t*(2+3*t)) == 0
    assert 72+18*8 == 216 and 12*216/4 == 648
    return dict(smooth_Lyapunov_identity_verified=True,
                all_moment_induction_margin=str(induction_margin),
                weighted_defect_derivative_constant=216,
                moment_recurrence_derivative_constant=648,
                exponential_series_sum_at_parameter_one_over_66=2)


def conditional_quadrature_checks():
    rng = np.random.default_rng(2026111512)
    rows, form_rows, square_rows = [], [], []
    for k in [0., .05, .5, 2., 8., 32., 128.]:
        peak = qexp(rng.normal(size=3))
        points, weights, *_ = quadrature(k, peak)
        b, c, d, e, f = moments(k)
        assert abs(6*d+e-b) < 5e-14 and abs(8*e+f-c) < 5e-14
        x = points@peak
        for trial in range(4):
            target = qexp(rng.normal(size=3))
            z, alignment = points@target, float(target@peak)
            mean2 = float(weights@(z*z))
            mean4 = float(weights@(z**4))
            expected2 = b+c*alignment**2
            expected4 = 3*d+6*e*alignment**2+f*alignment**4
            variance = float(weights@((1-z*z)**2)-(weights@(1-z*z))**2)
            expected_variance = expected4-expected2**2
            error = max(abs(mean2-expected2), abs(mean4-expected4), abs(variance-expected_variance))
            assert error < 5e-13
            rows.append(dict(kappa=k, trial=trial, moment_error=error,
                             conditional_amplitude_mean=1-mean2,
                             thermal_plus_alignment=3*b+c*(1-alignment**2),
                             conditional_amplitude_variance=variance))
            linear = rng.normal(size=4)
            matrix = rng.normal(size=(4,4))
            matrix = (matrix+matrix.T)/2
            value = rng.normal()+points@linear+np.einsum('ni,ij,nj->n', points, matrix, points)
            ambient = linear+2*points@matrix
            gradient = ambient-(np.sum(ambient*points,axis=1)[:,None]*points)
            norm2 = float(weights@(value*value))
            energy = float(weights@np.sum(gradient*gradient,axis=1))
            lhs = float(k*(weights@((1-x)*value*value)))
            rhs = 2*energy+1.5*norm2
            assert lhs <= rhs+5e-12
            form_rows.append(dict(kappa=k, trial=trial, alignment_weight=lhs/norm2,
                                  upper=rhs/norm2, scalar_Rayleigh=energy/norm2))
            if trial == 0:
                for regularizer in [.01, .1, 1.]:
                    denominator = 1+x+regularizer
                    av = k/2*(1-x)*(1+x)/denominator-.75
                    av += (.75*regularizer**2+1.5*regularizer)/denominator**2
                    grad_log_v = -.5*(peak-x[:,None]*points)/denominator[:,None]
                    residual = gradient-value[:,None]*grad_log_v
                    lhs_identity = energy-float(weights@(av*value*value))
                    rhs_identity = float(weights@np.sum(residual*residual,axis=1))
                    err = abs(lhs_identity-rhs_identity)/(1+energy+rhs_identity)
                    assert err < 2e-12
                    square_rows.append(dict(kappa=k, regularizer=regularizer,
                                            square_identity_relative_error=err))
    sharp_rows=[]
    for k in [8.,32.,128.,1024.,10000.]:
        observed=k*(1-float(ive(2,k)/ive(1,k)))
        assert observed<=1.5+1e-10
        sharp_rows.append(dict(kappa=k, constant_function_alignment=observed, uniform_upper=1.5))
    return dict(moment_cases=rows, form_inequality_cases=form_rows,
                smooth_square_identity_cases=square_rows, sharp_constant_limit=sharp_rows)


def staple_parts(field, touching, e):
    parts = np.zeros((len(touching),4))
    local = field[touching].copy()
    selected = touching == e
    for component in range(4):
        local[selected] = np.eye(4)[component]
        parts[:,component] = face_value(local)[:,0]
    return parts


def staple_derivative(field, touching, e, changed, color):
    derivative = np.zeros(4)
    local = field[touching].copy()
    tangent = np.zeros(local.shape[:-1]+(3,))
    tangent[touching == changed,color] = 1.
    tangent[touching == e] = 0.
    for component in range(4):
        local[touching == e] = np.eye(4)[component]
        jets = [jet(local[:,slot],tangent[:,slot]) for slot in range(4)]
        value = mul(mul(mul(jets[0],jets[1]),inv(jets[2])),inv(jets[3]))
        derivative[component]=float(np.sum(value[1][:,0]))
    return derivative


def defect(field, touching, e):
    total = staple_parts(field,touching,e).sum(axis=0)
    w = float(np.linalg.norm(total))
    score = float(field[e]@total)
    return w*(w-score)


def Wilson_response_and_derivative_checks():
    rng=np.random.default_rng(2026111513)
    sites,edges,faces,_=geometry(4)
    target=edges[(0,0,0,0),0]
    touching=faces[np.any(faces==target,axis=1)]
    neighbors=np.unique(touching)
    assert len(touching)==6 and len(neighbors)==19
    rows=[]
    for width in [.05,.2,.6,1.2]:
        field=qexp(width*rng.normal(size=(len(edges),3)))
        parts=staple_parts(field,touching,target)
        assert np.max(abs(np.sum(parts*parts,axis=1)-1))<3e-15
        total=parts.sum(axis=0)
        w=float(np.linalg.norm(total)); h=total/w
        score=float(field[target]@total); D=w*(w-score)
        gram=parts@parts.T
        assert abs(w*w-(6+2*np.sum(np.triu(gram,1))))<2e-13
        assert np.max(abs(parts@total-gram.sum(axis=1)))<3e-14
        qpoints,weights,*_=quadrature(2*w,h)
        response_actual=weights@(1-(qpoints@parts.T)**2)
        b,c,*_=moments(2*w)
        response_expected=3*b+c*(1-(parts@h)**2)
        response_error=float(np.max(abs(response_actual-response_expected)))
        assert response_error<3e-13
        grad=np.zeros((len(neighbors),3)); numeric=np.zeros_like(grad)
        max_staple_map=0.
        direction=(2*w-score)*h-w*field[target]
        step=1e-5
        for row,f in enumerate(neighbors):
            maps=[]
            for color in range(3):
                if f==target:
                    dq=qmul(np.eye(4)[color+1],field[target])
                    grad[row,color]=-w*float(dq@total)
                else:
                    dw=staple_derivative(field,touching,target,int(f),color)
                    maps.append(dw)
                    grad[row,color]=float(direction@dw)
                generator=np.eye(3)[color]*step
                plus,minus=field.copy(),field.copy()
                plus[f]=qmul(qexp(generator),field[f])
                minus[f]=qmul(qexp(-generator),field[f])
                numeric[row,color]=(defect(plus,touching,target)-defect(minus,touching,target))/(2*step)
            if maps:
                max_staple_map=max(max_staple_map,float(np.linalg.norm(np.array(maps).T,ord=2)))
        assert max_staple_map<=1+3e-14
        gradient_error=float(np.max(abs(grad-numeric)))
        assert gradient_error<3e-8
        gradient_norm2=float(np.sum(grad*grad))
        assert gradient_norm2<=216*D+1e-11
        rows.append(dict(field_width=width, staple_norm=w, defect=D,
                         conditional_response_error=response_error,
                         maximum_staple_derivative_norm=max_staple_map,
                         gradient_finite_difference_error=gradient_error,
                         gradient_norm2=gradient_norm2, upper=216*D))
    return rows


def center_nonclosure_checks():
    rows=[]
    for n in [4,6]:
        _,edges,faces,_=geometry(n)
        identity=np.tile(ONE,(len(edges),1))
        center=np.zeros_like(identity)
        for (x,mu),e in edges.items():
            center[e,0]=(-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu!=mu))
        assert np.max(abs(1-face_value(identity[faces])[:,0]**2))==0
        assert np.max(abs(1-face_value(center[faces])[:,0]**2))==0
        target=edges[(0,0,0,0),0]
        touching=faces[np.any(faces==target,axis=1)]
        assert np.array_equal(staple_parts(center,touching,target).sum(axis=0),np.zeros(4))
        assert defect(identity,touching,target)==defect(center,touching,target)==0
        for beta in [.1,1.,10.,100.]:
            aligned=3*moments(6*beta)[0]
            assert aligned<.75
            rows.append(dict(side=n,beta=beta,all_amplitudes_identical_zero=True,
                             identity_conditional_amplitude=aligned,
                             balanced_center_conditional_amplitude=.75,
                             both_alignment_defects_zero=True))
    return rows


def main():
    print(json.dumps(dict(status='passed',symbolic=symbolic_checks(),
                         conditional=conditional_quadrature_checks(),
                         actual_Wilson_response=Wilson_response_and_derivative_checks(),
                         actual_amplitude_nonclosure=center_nonclosure_checks(),
                         state_weighted_alignment_form_bound_proved=True,
                         exact_low_state_defect_exponential_moment_proved=True,
                         amplitude_only_update_closure_refuted=True,
                         actual_low_Wilson_eigenfunction_computed=False,
                         neutral_connected_decay_proved=False,
                         physical_mass_gap_proved=False,
                         lean_verified=False),indent=2))


if __name__=='__main__':
    main()
