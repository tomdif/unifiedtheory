#!/usr/bin/env python3
"""Check actual Wilson independent-block boundary response estimates.

No global gap or low Wilson eigenfunction is computed. The uniform
estimates and their scope are proved in ProductBlockScoreResponse.txt.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_low_state_transport import quadrature
from probe_yang_mills_neutral_alignment import staple_parts, staple_derivative


def conditional_data(beta, staple):
    w=float(np.linalg.norm(staple)); k=beta*w
    h=staple/w if w else np.array([1.,0.,0.,0.])
    if k == 0:
        m=0.; v=.25; radial=.25
    else:
        m=float(ive(2,k)/ive(1,k)); v=m/k
        radial=1-3*v-m*m
    covariance=v*np.eye(4)+(radial-v)*np.outer(h,h)
    lower=min(max(3.,k+.5),max(3.,2*k-3.25))
    return dict(k=k,h=h,mean=m*h,covariance=covariance,v=v,gap_lower=lower)


def one_link_checks():
    rng=np.random.default_rng(2026111521)
    rows=[]
    for k in [0.,.05,.5,2.,3.125,3.75,8.,32.,128.]:
        peak=qexp(rng.normal(size=3))
        data=conditional_data(1.,k*peak)
        points,weights,*_=quadrature(k,peak)
        mean=weights@points
        centered=points-mean
        covariance=centered.T@(weights[:,None]*centered)
        error=float(np.max(abs(covariance-data['covariance'])))
        assert error < 5e-13
        assert np.linalg.eigvalsh(data['covariance']).max() <= data['v']+2e-14
        assert data['v'] <= .25+1e-13
        assert data['gap_lower'] >= (24/25)*k-1e-14
        if k:
            assert data['v'] <= 1/k+1e-13
            assert data['v']/data['gap_lower'] <= (25/24)/k**2+1e-13
        for trial in range(4):
            linear=rng.normal(size=4)
            matrix=rng.normal(size=(4,4)); matrix=(matrix+matrix.T)/2
            f=.2+points@linear+np.einsum('ni,ij,nj->n',points,matrix,points)
            ambient=linear+2*points@matrix
            gradient=ambient-np.sum(ambient*points,axis=1)[:,None]*points
            energy=float(weights@np.sum(gradient*gradient,axis=1))
            cov_fq=np.sum(weights[:,None]*(f-float(weights@f))[:,None]*centered,axis=0)
            bound=data['v']/data['gap_lower']*energy
            assert float(cov_fq@cov_fq) <= bound+1e-11
            rows.append(dict(kappa=k,trial=trial,covariance_error=error,
                             response_covariance_square=float(cov_fq@cov_fq),upper=bound))
    # Exact constants used by the state-weighted comparison.
    assert Fraction(18)*Fraction(25,24) == Fraction(75,4)
    assert Fraction(75,4)*Fraction(2,9) == Fraction(25,6)
    assert Fraction(75,4)*Fraction(37,18) == Fraction(925,24)
    assert Fraction(75,4)*6*Fraction(118,3) == 4425
    assert Fraction(75,4)*6*Fraction(5,2) == Fraction(1125,4)
    return rows


def block_incidence(faces,block):
    selected=set(map(int,block))
    outside={}; degrees={e:0 for e in selected}
    for face in faces:
        inside=[int(e) for e in face if int(e) in selected]
        assert len(inside) <= 1
        if inside:
            e=inside[0]
            for f in face:
                f=int(f)
                if f != e:
                    outside[f]=outside.get(f,0)+1
                    degrees[e]+=1
    assert all(v == 18 for v in degrees.values())
    return outside,max(outside.values(),default=0)


def incidence_checks():
    rows=[]
    for n in [4,6]:
        _,edges,faces,_=geometry(n)
        for length in [1,2,n-1]:
            block=[edges[(t,0,0,0),0] for t in range(length)]
            outside,q=block_incidence(faces,block)
            assert q == (1 if length == 1 else 2)
            rows.append(dict(side=n,kind='straight_line',length=length,
                             boundary_links=len(outside),maximum_boundary_incidence=q))
        all_layers=[]
        for direction in range(4):
            for parity in [0,1]:
                block=[index for (x,mu),index in edges.items()
                       if mu==direction and sum(x[j] for j in range(4) if j!=mu)%2==parity]
                all_layers.extend(block)
                outside,q=block_incidence(faces,block)
                assert q == 6
                rows.append(dict(side=n,kind='direction_parity_layer',direction=direction,
                                 parity=parity,links=len(block),maximum_boundary_incidence=q))
        assert sorted(all_layers)==list(range(len(edges)))
    return rows


def actual_Wilson_response_checks():
    rng=np.random.default_rng(2026111522)
    _,edges,faces,_=geometry(4)
    block=[edges[(0,0,0,0),0],edges[(1,0,0,0),0]]
    touching={e:faces[np.any(faces==e,axis=1)] for e in block}
    outside,q=block_incidence(faces,block)
    assert q == 2
    rows=[]
    for width,beta in [(.2,.2),(.7,2.),(1.2,20.)]:
        field=qexp(width*rng.normal(size=(len(edges),3)))

        def average_observable():
            values=[]
            for e in block:
                parts=staple_parts(field,touching[e],e)
                data=conditional_data(beta,parts.sum(axis=0))
                values.append(float(parts[0]@data['mean']))
            return values[0]*values[1]

        data=[]; coefficients=[]; means=[]; seconds=[]
        for e in block:
            parts=staple_parts(field,touching[e],e)
            d=conditional_data(beta,parts.sum(axis=0)); a=parts[0]
            data.append(d); coefficients.append(a)
            mean=float(a@d['mean']); means.append(mean)
            seconds.append(float(a@d['covariance']@a)+mean*mean)
        covariances=[means[1]*(data[0]['covariance']@coefficients[0]),
                     means[0]*(data[1]['covariance']@coefficients[1])]
        energies=[seconds[1]*(1-seconds[0]),seconds[0]*(1-seconds[1])]
        response2=0.; max_error=0.; max_isometry_error=0.
        for changed in outside:
            matrices=[]
            for e in block:
                matrix=np.array([-staple_derivative(field,touching[e],e,changed,color)
                                 for color in range(3)])
                if np.any(touching[e]==changed):
                    error=float(np.max(abs(matrix@matrix.T-np.eye(3))))
                    max_isometry_error=max(max_isometry_error,error)
                    assert error < 2e-13
                else:
                    assert np.max(abs(matrix)) < 1e-14
                matrices.append(matrix)
            response=-beta*sum(m@u for m,u in zip(matrices,covariances))
            response2 += float(response@response)
            old=field[changed].copy()
            for color in range(3):
                derivatives=[]
                for e in block:
                    derivatives.append(staple_derivative(field,touching[e][:1],e,changed,color))
                direct=float(derivatives[0]@data[0]['mean'])*means[1]
                direct += means[0]*float(derivatives[1]@data[1]['mean'])
                delta=np.zeros(3); delta[color]=1e-6
                field[changed]=qmul(qexp(delta),old); plus=average_observable()
                field[changed]=qmul(qexp(-delta),old); minus=average_observable()
                field[changed]=old
                observed=(plus-minus)/2e-6-direct
                error=abs(observed-response[color])
                max_error=max(max_error,error)
                assert error < 5e-8
        upper=18*q*beta*beta*sum(d['v']/d['gap_lower']*energy for d,energy in zip(data,energies))
        assert response2 <= upper+1e-10
        rows.append(dict(beta=beta,width=width,response_square=response2,
                         proved_conditional_upper=upper,boundary_links=len(outside),
                         finite_difference_response_error=max_error,
                         score_matrix_isometry_error=max_isometry_error))
    return rows


def trace_loss_checks():
    rows=[]
    for length in [1,2,4,16,64,256]:
        # Exact Haar product fiber: F=L^-1/2 sum_e q_e[0], score g_e=q_e[0].
        energy=Fraction(3,4)
        response=Fraction(1,16)
        trace_poisson=Fraction(length,12)
        locality_bound=Fraction(1,12)*energy
        assert locality_bound == response
        assert trace_poisson*energy == length*response
        rows.append(dict(links=length,response_square=str(response),
                         local_bound=str(locality_bound),trace_bound=str(trace_poisson*energy)))
    return rows


def main():
    result=dict(status='passed',one_link=one_link_checks(),incidence=incidence_checks(),
                actual_Wilson_response=actual_Wilson_response_checks(),
                trace_loss=trace_loss_checks(),
                low_state_gradient_weighted_bound='analytical_in_companion_note',
                collective_block_factorization_assumed=False,
                full_sweep_contraction_proved=False,physical_mass_gap_proved=False,lean_verified=False)
    path=Path(__file__).resolve().parents[1]/'tmp/ym-product-block-response-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='passed',diagnostic=str(path),
                         one_link_checks=len(result['one_link']),incidence_checks=len(result['incidence']),
                         actual_Wilson_response=result['actual_Wilson_response']),indent=2))


if __name__=='__main__':
    main()
