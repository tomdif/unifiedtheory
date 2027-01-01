#!/usr/bin/env python3
"""Audit a centered fine deformation compatible with the original predictor.

The analytic fixed-shape asymptotic argument is in the integration README.
Numerical patch frames below are stationary; these computations do not
certify the selected global minimum, a numerical original cutoff, an
evolved-law cost bound, or the Yang--Mills mass gap.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_flux_instability import action, background, move, wide_direction
from probe_yang_mills_flux_prediction import circle
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_prediction_quadratic import exp_jet, jet_mul, normalized_jet_mean
from probe_yang_mills_prediction_remainder import prefixes, stationary_frame
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_noise_transport import log_h

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE=np.array([1.,0.,0.,0.])


def vector(z):
    z=np.asarray(z)
    return np.stack([z.real,z.imag,np.zeros(z.shape)],axis=-1)


def charged(n,x,y,offset=0):
    yy=(y+n//2)%n-n//2
    shifted=(y-offset+n//2)%n-n//2
    f=np.cos(math.pi*yy/n)
    fs=np.cos(math.pi*shifted/n)
    f=np.where(yy==-n//2,0.,f)
    fs=np.where(shifted==-n//2,0.,fs)
    theta=2*math.pi/n**2
    return np.stack([1j*f*np.exp(-2j*theta*(x-offset)*yy),
                     fs*np.exp(-2j*theta*x*yy)],axis=-1)


def affine_jet_checks():
    rng=np.random.default_rng(2026111417)
    rows=[]
    for length,depth in itertools.product([3,5,7],[4,8]):
        locations,mass=roll_marginal(length,depth)
        y=np.array(list(itertools.product(locations,repeat=2)))
        weight=np.outer(mass,mass).ravel()
        worst=0.
        for _ in range(4):
            a=.2*rng.normal(size=(2,3))
            c=.1*rng.normal(size=(2,3))
            slope=.1*rng.normal(size=(2,2,3))
            root=rng.integers(-3,4,size=2)
            xi=y@a
            unknown=.2*rng.normal(size=(len(y),3))
            c_source=c+np.einsum('r,rmc->mc',root,slope)
            source=exp_jet(xi,unknown+y@c_source)
            for mu in range(2):
                c_target=c_source+length*slope[mu]
                target=exp_jet(xi,unknown+y@c_target)
                segment=exp_jet(np.zeros((len(y),3)))
                for j in range(length):
                    position=y+root+j*np.eye(2,dtype=int)[mu]
                    c_link=c[mu]+np.einsum('sr,rc->sc',position,slope[:,mu])
                    segment=jet_mul(segment,exp_jet(np.broadcast_to(a[mu],c_link.shape),c_link))
                connectors=jet_mul(jet_mul(source,segment),qinv(target))
                predicted=normalized_jet_mean(weight,connectors)
                expected=exp_jet(length*a[mu],length*c_source[mu]+length*(length-1)/2*slope[mu,mu])
                worst=max(worst,float(np.max(abs(predicted-expected))))
        assert worst<3e-12
        rows.append(dict(block_length=length,rolls=depth,random_affine_fields=4,
                         maximum_second_jet_error=worst,unknown_common_second_frame_cancels=True))
    return rows


def centered_jet_checks():
    rows=[]
    for length,p,tau in itertools.product([3,5,7],[(.1,.2),(.7,-.35),(.95,.49)],[.25,1.,-1.]):
        x,y=p
        offset=(length-1)/2
        amplitude=tau/4
        f,fp=math.cos(math.pi*y),-math.pi*math.sin(math.pi*y)
        phase=np.exp(-4j*math.pi*x*y)
        z=f*phase
        a0,a1=1j*z,z
        base1=np.array([0.,0.,2*math.pi*x/length])
        c0=vector(-4*math.pi*amplitude*f*y*offset*phase/length**2)
        d00=vector(4*math.pi*amplitude*f*y*phase/length**2)
        c1=vector(-amplitude*offset*fp*phase/length**2)+np.cross(vector(amplitude*a1/length),base1)
        d11=vector(amplitude*(fp-4j*math.pi*x*f)*phase/length**2)
        actual=np.array([length*c0+length*offset*d00,length*c1+length*offset*d11])
        target=np.array([np.zeros(3),np.cross(vector(amplitude*a1),length*base1)])
        error=float(np.max(abs(actual-target)))
        assert error<2e-14
        unshifted=np.array([vector(4*math.pi*amplitude*offset*y*z/length),
                            vector(amplitude*offset*fp*phase/length)])
        rows.append(dict(block_length=length,macroscopic_position=list(p),tau=tau,
                         maximum_centered_second_jet_error=error,
                         unshifted_second_jet_defect_norm=float(np.linalg.norm(unshifted))))
    return rows


def action_checks():
    rows=[]
    for n,length in itertools.product([48,96,192,384],[3,5]):
        p,_=background(n)
        a=wide_direction(n)
        x,y=np.indices((n,n))
        b=charged(n,x,y,(length-1)//2)
        old=action(p)-action(move(p,a,1/(4*n)))
        plus,minus=action(move(p,b,1/(4*n))),action(move(p,b,-1/(4*n)))
        new=action(p)-.5*(plus+minus)
        assert abs(plus-minus)<1e-11 and new>11/192
        rows.append(dict(fine_period=n,block_length=length,original_gain=old,centered_gain=new,
                         gain_difference=new-old,sign_evenness_error=abs(plus-minus)))
    return rows


def patch_field(period,origin,length,depth,centered,tau=1.):
    radius=(depth+3)*length
    x,y=np.indices((2*radius+length+1,)*2)+np.array(origin)[:,None,None]-radius
    theta=2*math.pi/period**2
    p=np.broadcast_to(ONE,x.shape+(2,4)).copy()
    p[...,1,:]=circle(theta*x)
    tangent=charged(period,x,y,(length-1)//2 if centered else 0)
    return qmul(qexp(tau*vector(tangent)/(4*period)),p)


def predict_two(links,length,depth):
    radius=(depth+3)*length
    diameter=2*radius+1
    origins=[(0,0),(length,0),(0,length)]
    frames=[]
    reports=[]
    for x,y in origins:
        frame,report=stationary_frame(links[x:x+diameter,y:y+diameter])
        frames.append(frame)
        reports.append(report)
    horizontal,vertical=prefixes(links)
    locations,mass=roll_marginal(length,depth)
    at=np.array(list(itertools.product(locations,repeat=2)))+radius
    weight=np.outer(mass,mass).ravel()
    predictions=[]
    costs=[]
    for mu in range(2):
        end=at+length*np.eye(2,dtype=int)[mu]
        prefix=horizontal if mu==0 else vertical
        segment=qmul(qinv(prefix[at[:,0],at[:,1]]),prefix[end[:,0],end[:,1]])
        connector=qmul(qmul(frames[0][at[:,0],at[:,1]],segment),qinv(frames[mu+1][at[:,0],at[:,1]]))
        mean=weight@connector
        norm=np.linalg.norm(mean)
        predictions.append(mean/norm)
        costs.append(1-norm)
    return np.array(predictions),dict(maximum_stationarity_residual=max(r['stationarity_residual'] for r in reports),
                                      maximum_best_cost=max(costs),selected_global_minimizer_certified=False)


def target_prediction(coarse,origin,tau=1.):
    x,y=origin
    p=np.array([ONE,circle(2*math.pi*x/coarse**2)])
    a=charged(coarse,np.array(x),np.array(y))
    return qmul(qexp(tau*vector(a)/(4*coarse)),p)


def matching_checks():
    rows=[]
    length,depth=3,4
    for coarse in [128,256,512,1024]:
        sites=[('bulk',(coarse//4,coarse//8)),('bulk',(7*coarse//10,3*coarse//10)),
               ('ordinary_seam',(coarse-1,coarse//4)),('ordinary_seam',(coarse//3,coarse-1)),
               ('profile_cut',(coarse//3,coarse//2-1)),('profile_cut',(coarse//3,coarse//2))]
        for kind,origin in sites:
            for centered in [False,True]:
                links=patch_field(length*coarse,length*np.array(origin),length,depth,centered)
                predicted,report=predict_two(links,length,depth)
                target=target_prediction(coarse,origin)
                errors=np.linalg.norm(predicted-target,axis=-1)
                rows.append(dict(coarse_period=coarse,block_length=length,rolls=depth,
                                 site=list(origin),site_kind=kind,centered=centered,
                                 link_chord_errors=errors.tolist(),maximum_error=float(errors.max()),
                                 scaled_by_coarse_squared=float(coarse**2*errors.max()),
                                 scaled_by_coarse_cubed=float(coarse**3*errors.max()),**report))
        # The same numerical frame routine must recover the known exact
        # undeformed flux prediction, including a wrapping-root patch.
        origin=(coarse-1,coarse//2)
        predicted,report=predict_two(patch_field(length*coarse,length*np.array(origin),length,depth,True,tau=0.),length,depth)
        error=float(np.max(np.linalg.norm(predicted-target_prediction(coarse,origin,tau=0.),axis=-1)))
        assert error<3e-12
        rows.append(dict(coarse_period=coarse,block_length=length,rolls=depth,site=list(origin),
                         site_kind='undeformed_control',centered=True,maximum_error=error,**report))
    for centered,kind,expected_ratio in [(True,'bulk',8.),(False,'bulk',4.),(True,'profile_cut',4.)]:
        values=[max(r['maximum_error'] for r in rows
                    if r['coarse_period']==m and r['centered']==centered and r['site_kind']==kind)
                for m in [128,256,512,1024]]
        assert all(.75*expected_ratio<a/b<1.25*expected_ratio for a,b in zip(values,values[1:]))
    return rows


def tag_transport_checks():
    """Exact finite-source comparison with original continuous SU2 noise.

    The fine source here is a five-state permutation model, not the actual
    fine lattice. Zero tag masses are retained in a genuine coupling.
    """
    rng=np.random.default_rng(2026111418)
    weights=np.array([[.25,.25,.25,.25],[.5,.5,0.,0.],[0.,.2,.3,.5],
                      [.1,0.,.9,0.],[0.,0.,0.,1.]])
    source=np.array([.1,.15,.2,.25,.3])
    permutation=np.array([1,2,3,4,0])
    centers=qexp(rng.normal(size=(5,4,3)))
    observation=qexp(rng.normal(size=(32,3)))
    coupling=[]
    for i,j in enumerate(permutation):
        left,right=weights[i].copy(),weights[j].copy()
        joint=np.zeros((4,4))
        for t in range(4):
            for u in range(4):
                value=min(left[t],right[u])
                joint[t,u]=value
                left[t]-=value
                right[u]-=value
        assert np.max(abs(joint.sum(axis=1)-weights[i]))<2e-15
        assert np.max(abs(joint.sum(axis=0)-weights[j]))<2e-15
        coupling.append(joint)
    coupling=np.array(coupling)
    rows=[]
    for alpha,angle in itertools.product([.5,4.,16.],[.2,.7]):
        rotation=qexp(np.array([angle,-angle/3,angle/5]))
        changed=qmul(rotation,observation)
        likelihood=np.exp(alpha*np.einsum('vi,sti->vst',observation,centers)-log_h(alpha))
        changed_likelihood=np.exp(alpha*np.einsum('vi,sti->vst',changed,centers)-log_h(alpha))
        f=np.einsum('s,st,vst->v',source,weights,likelihood)
        target=np.einsum('s,st,vst->v',source,weights,changed_likelihood)/f
        posterior=source[None,:,None]*weights[None]*likelihood/f[:,None,None]
        reconstructed=np.zeros(len(observation))
        jensen=np.zeros(len(observation))
        for i,j in enumerate(permutation):
            for t in range(4):
                if weights[i,t]==0:
                    assert np.all(coupling[i,t]==0)
                    continue
                for u in range(4):
                    mass=coupling[i,t,u]/weights[i,t]
                    if mass==0:
                        continue
                    difference=qmul(qinv(rotation),centers[j,u])-centers[i,t]
                    exponent=math.log(source[j]/source[i])+alpha*(observation@difference)
                    reconstructed+=posterior[:,i,t]*mass*np.exp(exponent)
                    jensen+=posterior[:,i,t]*mass*exponent
        error=float(np.max(abs(np.log(reconstructed)-np.log(target))))
        assert error<3e-14 and np.all(np.log(target)>=jensen-3e-14)
        # A tag copied across a changing branch generally has the wrong law.
        wrong=sum(source[j]*np.einsum('t,vt->v',weights[i],changed_likelihood[:,j])
                  for i,j in enumerate(permutation))/f
        wrong_error=float(np.max(abs(np.log(wrong)-np.log(target))))
        assert wrong_error>1e-4
        rows.append(dict(alpha=alpha,rotation_angle=angle,observations=len(observation),
                         maximum_log_ratio_identity_error=error,
                         minimum_jensen_slack=float(np.min(np.log(target)-jensen)),
                         wrong_unchanged_tag_log_ratio_error=wrong_error,
                         original_su2_noise=True,actual_fine_source_law=False,
                         zero_tag_masses_retained=True))
    return rows


def posterior_noise_checks():
    """Haar quadrature for the posterior penalty and its exact joint moment.

    This finite source is a comparison law, not a sampled lattice posterior.
    The one-link conditional noise is the original continuous SU2 kernel.
    """
    rng=np.random.default_rng(2026111421)
    weights=np.array([[.25,.25,.25,.25],[.5,.5,0.,0.],[0.,.2,.3,.5],
                      [.1,0.,.9,0.],[0.,0.,0.,1.]])
    source=np.array([.1,.15,.2,.25,.3])
    permutation=np.array([1,2,3,4,0])
    centers=qexp(rng.normal(size=(5,4,3)))
    rotation=qexp(np.array([.6,-.2,.12]))
    # The product coupling keeps both original tag marginals, including zeros.
    coupling=weights[:,:,None]*weights[permutation,None,:]
    changed_centers=qmul(qinv(rotation),centers[permutation])
    difference=changed_centers[:,None,:,:]-centers[:,:,None,:]
    squared=np.sum(difference*difference,axis=-1)
    averaged_difference=np.einsum('su,stuj->stj',weights[permutation],difference)
    joint_mass=source[:,None,None]*coupling
    nodes,radial_weight=np.polynomial.legendre.leggauss(24)
    radial=(nodes+1)/2
    angle=2*math.pi*np.arange(64)/64
    u,phi,psi=np.meshgrid(radial,angle,angle,indexing='ij')
    observation=np.stack([np.sqrt(u)*np.cos(phi),np.sqrt(u)*np.sin(phi),
                          np.sqrt(1-u)*np.cos(psi),np.sqrt(1-u)*np.sin(psi)],axis=-1).reshape(-1,4)
    haar_weight=np.broadcast_to(radial_weight[:,None,None]/(2*64**2),u.shape).ravel()
    dots=np.einsum('vi,sti->vst',observation,centers)
    difference_dots=np.einsum('vi,sti->vst',observation,averaged_difference)
    rows=[]
    for alpha in [.5,2.,4.]:
        likelihood=np.exp(alpha*dots-log_h(alpha))
        joint=source[None,:,None]*weights[None]*likelihood
        density=joint.sum(axis=(1,2))
        posterior=joint/density[:,None,None]
        penalty=-alpha*np.sum(posterior*difference_dots,axis=(1,2))
        normal_error=abs(float(haar_weight@density)-1)
        exact_mean=alpha*float(ive(2,alpha)/ive(1,alpha))*float(np.sum(joint_mass*squared))/2
        mean_error=abs(float(haar_weight@(density*penalty))-exact_mean)
        assert normal_error<3e-12 and mean_error<3e-12
        for lam in [.25,1.,2.]:
            exact=0.
            quadrature=0.
            for s,t,v in itertools.product(range(5),range(4),range(4)):
                mass=joint_mass[s,t,v]
                if mass==0:
                    continue
                norm=math.sqrt(1+lam*(lam+1)*squared[s,t,v])
                exact+=mass*math.exp(log_h(alpha*norm)-log_h(alpha))
                tilted_center=centers[s,t]-lam*difference[s,t,v]
                quadrature+=mass*float(haar_weight@np.exp(alpha*(observation@tilted_center)-log_h(alpha)))
            posterior_moment=float(haar_weight@(density*np.exp(lam*penalty)))
            squared_bound=float(np.sum(joint_mass*np.exp(alpha*lam*(lam+1)*squared/2)))
            relative_error=abs(quadrature-exact)/max(1.,exact)
            assert relative_error<5e-11
            assert posterior_moment<=exact*(1+5e-11)
            assert exact<=squared_bound*(1+5e-11)
            rows.append(dict(alpha=alpha,lambda_value=lam,haar_quadrature_nodes=len(observation),
                             density_normalization_error=normal_error,penalty_mean_identity_error=mean_error,
                             joint_moment_relative_error=relative_error,
                             posterior_log_moment=math.log(posterior_moment),
                             exact_joint_log_moment=math.log(exact),
                             squared_mismatch_log_bound=math.log(squared_bound),
                             original_su2_noise=True,actual_fine_source_law=False,
                             zero_tag_masses_retained=True))
    return rows


def main():
    groups=dict(affine_predictor_jet=affine_jet_checks(),centered_escape_jet=centered_jet_checks(),
                fine_action_gain=action_checks(),numerical_patch_matching=matching_checks(),
                finite_tag_transport=tag_transport_checks(),posterior_noise_moment=posterior_noise_checks())
    local=['scripts/probe_yang_mills_coupled_flux_lift.py','scripts/probe_yang_mills_flux_instability.py',
           'scripts/probe_yang_mills_flux_prediction.py','scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_prediction_quadratic.py','scripts/probe_yang_mills_prediction_remainder.py',
           'scripts/probe_yang_mills_predictor_branch.py','scripts/probe_yang_mills_noise_transport.py',
           'scripts/probe_yang_mills_bayes_escape.py']
    record=dict(status='coupled_flux_lift_checks_passed',**groups,
                source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local},
                upstream_source_sha256={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest()
                                       for p in ['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Branch/Transport.lean','YM/Branch/Predict.lean']},
                fixed_shape_original_predictor_matching_analytic=True,
                fixed_shape_global_squared_mismatch_rate='O(1/coarse_period)',
                posterior_noise_penalty_moment_bound_analytic=True,
                actual_source_mismatch_exponential_moment_controlled=False,
                original_tags_collapse_only_on_eventual_open_minimizing_and_best_region=True,
                numerical_global_minimizers_certified=False,numerical_original_cutoffs_certified=False,
                full_selected_calendar_uniform_constants_proved=False,
                actual_prediction_preimage_controlled=False,actual_evolved_cost_controlled=False,
                selected_history_constructed=False,new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_coupled_flux_lift_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__=='__main__':
    main()
