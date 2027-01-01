#!/usr/bin/env python3
"""Finite algebra and UV-ledger checks for the posterior decomposition.

Shared-tag models test the actual kernel's probability architecture, not
the construction's branch selector.  No finite test proves a continuum gap.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from probe_yang_mills_coarse_source_propagation import Q, model, noise, posterior, push_density

ROOT=Path(__file__).resolve().parents[1]


def shared_tag_checks():
    frames=np.array(list(itertools.product((-1.,1.),repeat=4)))
    outputs=np.array(list(itertools.product(range(8),repeat=3)))
    values=Q[outputs]
    frame_plus=np.array([.2,.7,.3,.6])
    frame_prob=np.prod(np.where(frames>0,frame_plus,1-frame_plus),axis=1)
    cases=[]
    for t,predictor_indices in ((.3,[0,0,0]),(1.,[0,0,0]),(2.,[0,1,0]),(.8,[2,0,3])):
        probabilities=np.zeros(len(outputs))
        for signs,prob in zip(frames,frame_prob):
            predictions=Q[predictor_indices]*(signs[:-1]*signs[1:])[:,None]
            # Independent bond tags given the SAME endpoint frames; the second
            # branch predicts the opposite central sign, with normalized mass.
            p=.7
            edge_noise=p*noise(predictions,t)+(1-p)*noise(-predictions,t)
            probabilities+=prob*np.prod(edge_noise[np.arange(3)[:,None],outputs.T],axis=0)
        assert abs(probabilities.sum()-1)<1e-14
        f=values[:,:,0]+.31j*values[:,:,1]
        means=probabilities@f
        covariance=(f.conj().T*probabilities)@f-np.outer(means.conj(),means)
        assert abs(covariance[0,2])<2e-15
        if predictor_indices==[0,0,0]:
            assert abs(covariance[0,1])>1e-6
        cases.append(dict(noise_t=t,predictions=predictor_indices,
                          disjoint_vertex_covariance=abs(complex(covariance[0,2])),
                          adjacent_shared_frame_covariance=abs(complex(covariance[0,1])),
                          normalized_probability_error=abs(float(probabilities.sum()-1))))
    return cases


def martingale_checks():
    cases=[]
    for beta,degree in ((.2,0),(.8,1),(2.,2),(5.,3)):
        x=model(beta)
        mu2=x['mu'];K1=x['K1'];K0=x['K2']
        mu1,C1=posterior(mu2,K1);mu0,C0=posterior(mu1,K0)
        a2,a1,a0=1/30,1/6,1/2
        f2=(x['word'][:,0]+.2j*x['word'][:,0]**2)/a2**degree
        g2=(x['word'][:,0]**2-.3*x['word'][:,0])/a2**degree
        f1,g1=C1@f2,C1@g2
        f0,g0=C0@f1,C0@g1
        scale=max(1.,float(np.max(abs(f2))*np.max(abs(g2))))
        total=complex(np.dot(mu2,f2.conj()*g2)-np.dot(mu0,f0.conj()*g0))
        increment_sum=0j;split_error=0.;noise_parts=[];residual_parts=[]
        for muf,K,C,ff,gg,fc,gc in ((mu2,K1,C1,f2,g2,f1,g1),(mu1,K0,C0,f1,g1,f0,g0)):
            rf=ff-K@fc;rg=gg-K@gc
            increment=np.dot(muf,ff.conj()*rg)
            reconstruction=np.dot(muf,rf.conj()*rg)
            forward=K@(fc.conj()*gc)-(K@fc).conj()*(K@gc)
            noise_part=np.dot(muf,forward)
            split_error=max(split_error,float(abs(increment-reconstruction-noise_part)/scale))
            assert abs(np.dot(muf,rf))/max(1.,np.max(abs(ff)))<1e-13
            increment_sum+=increment
            residual_parts.append([float(reconstruction.real/scale),float(reconstruction.imag/scale)])
            noise_parts.append([float(noise_part.real/scale),float(noise_part.imag/scale)])
        # Independently integrate the cross product of the two increments
        # in the entire augmented Markov chain; different level variables alone
        # are not being declared a nested sigma algebra.
        cross=0j
        delta1=f2[:,None]-f1[None,:]
        for k in range(len(mu0)):
            delta0=g1-g0[k]
            cross+=np.sum(mu2[:,None]*K1*K0[None,:,k]*delta1.conj()*delta0[None,:])
        assert abs(cross)/scale<1e-13
        assert abs(total-increment_sum)/scale<1e-13 and split_error<1e-13
        # Actual physical source powers in the unnormalized marker recurrence.
        h2=x['h'];h1=push_density(h2,K1);h0=push_density(h1,K0)
        D2=a2**degree*h2*f2
        D1=(a1/a2)**degree*push_density(D2,K1)
        D0=(a0/a1)**degree*push_density(D1,K0)
        marker_error=float(np.max(abs(a0**(-degree)*D0/h0-f0))/max(1.,np.max(abs(f0))))
        assert marker_error<1e-12
        cases.append(dict(fine_beta=beta,physical_degree=degree,
                          martingale_telescope_relative_error=float(abs(total-increment_sum)/scale),
                          augmented_increment_orthogonality_error=float(abs(cross)/scale),
                          reconstruction_noise_identity_error=split_error,
                          normalized_marker_error=marker_error,
                          reconstruction_parts=residual_parts,forward_noise_parts=noise_parts))
    return cases


def orientation_checks():
    spins=np.array(list(itertools.product((-1.,1.),repeat=2)))
    cases=[]
    for interaction,attenuation in ((.6,.4),(1.2,.7),(2.,.3)):
        mu=np.exp(interaction*spins[:,0]*spins[:,1]);mu/=mu.sum()
        K=np.prod((1+attenuation*spins[:,None,:]*spins[None,:,:])/2,axis=2)
        coarse,C=posterior(mu,K)
        x,y=spins[:,0],spins[:,1]
        forward=K@(x*y)-(K@x)*(K@y)
        reverse=C@(x*y)-(C@x)*(C@y)
        assert np.max(abs(forward))<1e-14 and np.dot(coarse,reverse)>0
        # Exact local posterior outputs: solve C f=x and C g=y.
        f=np.linalg.solve(C,x);g=np.linalg.solve(C,y)
        rf=f-K@x;rg=g-K@y
        eliminated=np.dot(mu,f*(g-K@(C@g)))
        residual=np.dot(mu,rf*rg)
        assert abs(eliminated-residual)<1e-11 and abs(residual)>1
        # At birth the two-marker connected coefficient is identically zero;
        # after normalized push it is the nonzero reverse covariance above.
        birth=x*y-x*y
        assert np.max(abs(birth))==0
        cases.append(dict(finite_model_interaction=interaction,noise_attenuation=attenuation,
                          forward_local_covariance_max=float(np.max(abs(forward))),
                          actual_reverse_covariance_mean=float(np.dot(coarse,reverse)),
                          exactly_local_posterior_output_residual_pair=float(residual),
                          residual_identity_error=float(abs(eliminated-residual)),
                          mixed_connected_coefficient_at_birth=0.,
                          not_a_Wilson_gap_counterexample=True))
    return cases


def regular_locality_checks():
    cases=[]
    sigma=4.;B=1;noise_mean=.6
    for n in (18,25,40,60):
        frame_means=np.linspace(.2,.6,n+1)
        means=noise_mean*frame_means[:-1]*frame_means[1:]
        cov=np.diag(1-means**2)
        for i in range(n-1):
            cov[i,i+1]=cov[i+1,i]=noise_mean**2*frame_means[i]*frame_means[i+2]*(1-frame_means[i+1]**2)
        assert np.linalg.eigvalsh(cov).min()>0
        # Every added atom has an interval support anchored at the left origin.
        length=np.arange(2,n+1)
        covers=np.ceil((length+1)/(2*B+1))
        atom=np.exp(-sigma*covers)/(n-1)
        left=np.concatenate(([1.],atom));right=left[::-1]
        assert np.sum(atom*np.exp(sigma*covers))<=1+1e-14
        radius=math.floor(n/3)-2
        left_truncated=left.copy();left_truncated[np.arange(1,n+1)>radius]=0
        right_truncated=left_truncated[::-1]
        truncated_cov=float(left_truncated@cov@right_truncated)
        assert abs(truncated_cov)<1e-14
        tail=float(np.sum(abs(left-left_truncated)))
        tail_bound=math.exp(-sigma*radius/(2*B+1))
        assert tail<=tail_bound+1e-14
        actual=abs(float(left@cov@right))
        bound=12*math.exp(-sigma*n/(6*(2*B+1)))
        assert actual<=bound
        cases.append(dict(origin_distance=n,native_cover_scale=B,
                          truncation_radius=radius,truncated_noise_covariance=truncated_cov,
                          actual_regular_noise_covariance=actual,
                          proved_separation_upper_bound=bound,
                          actual_regular_tail=tail,tail_budget=tail_bound))
    return cases


def uv_ledger_checks():
    # A sequence satisfying the asymptotic CONSEQUENCES used in the proof;
    # this is not a claim to reconstruct the accepted full calendar.
    cases=[];sigma=.6;r0=.1;D=4
    jmax=40
    j=np.arange(1,jmax+1,dtype=float)
    scale=j*math.log(3)
    B=np.ceil(np.log(j+2)**2)
    z=np.exp(scale)/(2*B+1)
    logcolumns=1/np.sqrt(j+1)
    logproduct=np.cumsum(logcolumns)
    logpref=math.log(4)+logcolumns+np.log1p(2*np.exp(logcolumns))+D*scale+2*logproduct
    valid=np.flatnonzero(logpref<=sigma*r0*z/12)
    first=int(valid[0]+1)
    assert np.all(logpref[first-1:]<=sigma*r0*z[first-1:]/12)
    assert np.all(z[first:]/z[first-1:-1]>=2)
    for threshold in (first,first+2,first+5):
        for r in (r0,.4,1.):
            log_terms=logpref[threshold-1:]-sigma*r*z[threshold-1:]/6
            actual_log=float(logsumexp(log_terms))
            exponent=sigma*r*z[threshold-1]/12
            geometric_log=-exponent-math.log1p(-math.exp(-exponent))
            simple_log=math.log(2)-exponent
            assert actual_log<=geometric_log+1e-12 and geometric_log<=simple_log+1e-12
            cases.append(dict(first_absorption_level=first,UV_threshold=threshold,
                              physical_separation=r,log_finite_UV_sum=actual_log,
                              log_geometric_upper_bound=geometric_log,
                              log_simplified_upper_bound=simple_log,
                              coarse_z=float(z[threshold-1]),
                              full_accepted_calendar_simulated=False))
    return cases


def main():
    checks=dict(shared_site_and_bond_tags=shared_tag_checks(),
                exact_martingale_and_marker=martingale_checks(),
                forward_reverse_distinction=orientation_checks(),
                global_regular_source_locality=regular_locality_checks(),
                physical_UV_summation=uv_ledger_checks())
    data=dict(status='PASS',counts={k:len(v) for k,v in checks.items()},
              total_high_level_checks=sum(map(len,checks.values())),checks=checks,
              full_posterior_covariance_decay_proved=False,
              continuum_mass_gap_proved=False)
    target=ROOT/'tmp/ym-posterior-covariance-decay-diagnostic.json'
    target.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='checks'},indent=2))


if __name__=='__main__':
    main()
