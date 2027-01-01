#!/usr/bin/env python3
"""Check invariant nonclosed Ward identities and the S3 coexact sector.

The analytical argument is in InvariantOneFormLocalization.txt. Finite
Rayleigh-Ritz values are consistency checks, never gap certificates.
"""
import itertools
import json
from pathlib import Path

import numpy as np
import sympy as s
from scipy.linalg import eigh, solve_triangular
from scipy.special import eval_genlaguerre, eval_jacobi, roots_jacobi

from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_gauge_hessian_coercivity import (
    cross_matrix, face, make_observable, shifted)
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def symbolic_checks():
    x, k = s.symbols('x k', real=True)
    def toroidal(v):
        return s.simplify((-(1-x*x)*s.diff(v,x,2)
                           +(x-k*(1-x*x))*s.diff(v,x)+2*v/(1-x*x))/v)
    psi = (1-x*x)*s.exp(-s.Rational(2,5)*k*x)
    first = 4+s.Rational(6,25)*k*k*(1-x*x)
    assert s.simplify(toroidal(psi)-first) == 0
    singular = (1-x)/s.sqrt(1+x)
    second = s.Rational(1,4)+k*(3+x)/2
    assert s.simplify(toroidal(singular)-second) == 0
    u=s.Function('u')(x)
    radial_derivative=-(1-x*x)*s.diff(u,x,2)+(5*x-k*(1-x*x))*s.diff(u,x)+(3+2*k*x)*u
    c=(1-x*x)*u
    tc=-(1-x*x)*s.diff(c,x,2)+(x-k*(1-x*x))*s.diff(c,x)+2*c/(1-x*x)
    assert s.simplify(tc-(1-x*x)*(radial_derivative+u)) == 0
    t=s.symbols('t',real=True)
    cc=s.Function('c')(t)
    rho=s.exp(k*s.cos(t))
    ll=s.symbols('L',positive=True)
    radial=-ll*rho*cc/s.sin(t)**2
    angular=-rho*s.diff(cc,t)
    dual_codifferential=-s.diff(radial,t)-(2/s.tan(t)+k*s.sin(t))*radial+ll*angular/s.sin(t)**2
    assert s.simplify(dual_codifferential) == 0
    d = 2*k*k/15-k**3/125-k**4/2500
    # In the refined small-field range, d<=2k^2/15<=3/10<1.
    assert (2*k*k/15).subs(k,s.Rational(3,2)) == s.Rational(3,10)
    assert 3+s.Rational(3,10) < 4
    assert s.Rational(2,1)**2*2/14 == s.Rational(4,7)
    return dict(toroidal_uniform_comparison=str(first),
                toroidal_linear_comparison=str(second),
                coexact_gap_lower='max(4,k+1/4)',
                exact_coexact_gap_relation='radial_scalar_gap(k)+1',
                full_one_form_gap_equals_scalar_gap=True,
                weighted_curl_duality_coclosedness=True,
                stronger_coexact_gap_lower='max(4,k+1/4,2*k-9/4)',
                general_one_form_gap_lower='max(3,k-3/4)',
                mixed_Ward_coefficient='4/7',
                refined_conditional_bound_extends_to_all_one_forms=True)


def toroidal_checks():
    rng = np.random.default_rng(2026111519)
    nodes, base_weights = roots_jacobi(256,.5,.5)
    z = 1-nodes*nodes
    rows, squares = [], []
    for k in [0.,.05,.5,2.,8.,32.,128.]:
        weights = base_weights*np.exp(k*(nodes-1))
        weights /= weights.sum()
        polynomials, derivatives = [], []
        for degree in range(7):
            if k <= 2:
                p = eval_jacobi(degree,1.5,1.5,nodes)
                dp = np.zeros_like(nodes) if degree == 0 else .5*(degree+4)*eval_jacobi(degree-1,2.5,2.5,nodes)
            else:
                y = k*(1-nodes)
                p = eval_genlaguerre(degree,1.5,y)
                dp = np.zeros_like(nodes) if degree == 0 else k*eval_genlaguerre(degree-1,2.5,y)
            polynomials.append(p); derivatives.append(dp)
        p = np.array(polynomials).T
        dp = np.array(derivatives).T
        dc = -2*nodes[:,None]*p+z[:,None]*dp
        mass_columns = np.sqrt(weights*z)[:,None]*p
        _, r = np.linalg.qr(mass_columns,mode='reduced')
        inverse_r = solve_triangular(r,np.eye(len(r)))
        stiffness = dc.T@(weights[:,None]*dc)+2*p.T@(weights[:,None]*p)
        orthogonal_stiffness = inverse_r.T@stiffness@inverse_r
        ritz = eigh((orthogonal_stiffness+orthogonal_stiffness.T)/2,eigvals_only=True)
        lower = max(4.,k+.25,2*k-2.25)
        assert ritz[0] >= lower-2e-8
        if k == 0:
            assert abs(ritz[0]-4) < 2e-12
        rows.append(dict(kappa=k, finite_Ritz_minimum=float(ritz[0]),
                         proved_lower=lower, Ritz_is_lower_bound=False))
        for trial in range(4):
            coeff = rng.normal(size=7)
            value_p = p@coeff; derivative_c=dc@coeff
            norm2 = float(weights@(z*value_p*value_p))
            energy = float(weights@(derivative_c*derivative_c+2*value_p*value_p))
            for comparison in ['regular','singular']:
                if comparison == 'regular':
                    potential=4+.24*k*k*z
                    residual=z*(dp@coeff+.4*k*value_p)
                else:
                    potential=.25+k*(3+nodes)/2
                    residual=1.5*(1-nodes)*value_p+z*(dp@coeff)
                left=energy-float(weights@(potential*z*value_p*value_p))
                right=float(weights@(residual*residual))
                error=abs(left-right)/(1+energy+abs(right))
                assert error < 1e-11
                assert energy >= lower*norm2-1e-9*(1+energy)
                squares.append(dict(kappa=k,trial=trial,comparison=comparison,
                                    square_identity_error=error))
    return dict(finite_Ritz_diagnostics=rows,square_identities=squares)


def nonclosed_ward_checks():
    origin=(0,0,0,0)
    words=[face(origin,0,1),face(shifted(origin,0),0,1),face(origin,0,2)]
    edges=sorted({edge for word in words for edge,_ in word})
    edge_index={e:i for i,e in enumerate(edges)}
    sites=sorted({v for x,axis in edges for v in (x,shifted(x,axis))})
    site_index={x:i for i,x in enumerate(sites)}
    rng=np.random.default_rng(2026111520)
    rows=[]

    def form(field):
        f,gf,hf=make_observable(field,edge_index,words)
        g,gg,hg=make_observable(field,edge_index,[words[2],words[0],words[1]])
        chi=np.exp(.2*g)
        omega=chi*gf
        jacobian=chi*hf+.2*chi*np.outer(gf,gg)
        expected_curl=.04*chi*chi*(float(gf@gf)*float(gg@gg)-float(gf@gg)**2)
        cutoff_energy=.04*chi*chi*float(gf@gf)*float(gg@gg)
        return omega,jacobian,expected_curl,cutoff_energy

    for scale,trial in itertools.product([.03,.3,1.,3.],range(6)):
        field=qexp(scale*rng.normal(size=(len(edges),3)))
        omega,jacobian,expected_curl,cutoff_energy=form(field)
        incidence=np.zeros((3*len(edges),3*len(sites)))
        required=np.zeros_like(incidence)
        for (x,axis),i in edge_index.items():
            row=slice(3*i,3*i+3); y=shifted(x,axis)
            source=slice(3*site_index[x],3*site_index[x]+3)
            target=slice(3*site_index[y],3*site_index[y]+3)
            rotation=adjoint(field[i]); cross=cross_matrix(omega[row])
            incidence[row,source]=np.eye(3)
            incidence[row,target]=-rotation
            required[row,source]=-cross
            required[row,target]=-cross@rotation
        ward_error=float(np.max(abs(jacobian@incidence-required)))
        assert ward_error < 4e-12
        assert np.max(abs(incidence.T@omega)) < 4e-12
        mixed=jacobian.copy(); combined_error=0.; diagonal_skew=0.
        for (x,axis),i in edge_index.items():
            row=slice(3*i,3*i+3); y=shifted(x,axis)
            diagonal=jacobian[row,row]
            diagonal_skew += float(np.sum(((diagonal-diagonal.T)/2)**2))
            source=jacobian[row]@incidence[:,3*site_index[x]:3*site_index[x]+3]-diagonal
            target=(jacobian[row]@incidence[:,3*site_index[y]:3*site_index[y]+3])@adjoint(field[i]).T+diagonal
            error=float(np.max(abs(source+target+2*cross_matrix(omega[row]))))
            combined_error=max(combined_error,error)
            assert error < 5e-12
            mixed[row,row]=0
            row_energy=sum(float(np.sum(jacobian[row,3*j:3*j+3]**2)) for j in range(len(edges)) if j != i)
            assert row_energy >= (4/7)*float(omega[row]@omega[row])-4e-12
        norm2=float(omega@omega)
        curl_square=.5*float(np.sum((jacobian-jacobian.T)**2))
        assert abs(curl_square-expected_curl) < 2e-12
        assert curl_square <= cutoff_energy+2e-12
        assert curl_square > 1e-12
        assert diagonal_skew > 1e-13
        gauges=qexp(rng.normal(size=(len(sites),3)))
        transformed=np.array([qmul(qmul(gauges[site_index[x]],field[i]),qinv(gauges[site_index[shifted(x,axis)]]))
                              for (x,axis),i in edge_index.items()])
        transformed_omega,*_=form(transformed)
        predicted=np.concatenate([adjoint(gauges[site_index[x]])@omega[3*i:3*i+3]
                                  for (x,axis),i in edge_index.items()])
        gauge_error=float(np.max(abs(transformed_omega-predicted)))
        assert gauge_error < 4e-12
        rows.append(dict(scale=scale,trial=trial,ward_error=ward_error,
                         combined_source_target_error=combined_error,gauge_error=gauge_error,
                         exterior_derivative_square=curl_square,diagonal_skew_square=diagonal_skew,
                         localization_curl_bounded_by_cutoff_energy=True,
                         mixed_derivative_ratio=float(np.sum(mixed*mixed))/norm2))
    return rows


def main():
    result=dict(status='passed',symbolic=symbolic_checks(),toroidal=toroidal_checks(),
                invariant_nonclosed_forms=nonclosed_ward_checks(),
                low_state_localization_exactness_needed_for_Ward_bound=False,
                global_positive_weak_coupling_coercivity_proved=False,
                physical_mass_gap_proved=False,lean_verified=False)
    path=Path(__file__).resolve().parents[1]/'tmp/ym-invariant-one-forms-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],diagnostic=str(path),
                         square_checks=len(result['toroidal']['square_identities']),
                         nonclosed_form_checks=len(result['invariant_nonclosed_forms']),
                         max_Ward_error=max(v['ward_error'] for v in result['invariant_nonclosed_forms']),
                         max_square_error=max(v['square_identity_error'] for v in result['toroidal']['square_identities']),
                         Ritz_diagnostics=result['toroidal']['finite_Ritz_diagnostics']),indent=2))


if __name__=='__main__':
    main()
