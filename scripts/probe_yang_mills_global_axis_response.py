#!/usr/bin/env python3
"""Original-noise global adjoint-axis response, not a mass-gap certificate.

The exact first-variation trace formula and all-period bounds are proved
analytically in external/yang_mills/README.md. Eigenvector samples are finite
conditional original-noise experiments, not selected-law or Wilson samples.
"""
from __future__ import annotations
import hashlib
import json
import math
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import eigsh
from scipy.special import ive
from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_flux_instability import background
from probe_yang_mills_flux_orbit import lift, gauge, random_units
from probe_yang_mills_linearized_blocking import qmul
from probe_yang_mills_noise_transport import log_h

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
C0=(1+math.sqrt(math.pi)/4)**4
K1=1+C0


def coefficients(alpha):
    a=float(ive(2,alpha)/ive(1,alpha))
    c=float(ive(3,alpha)/ive(1,alpha))
    assert abs(c-(1-4*a/alpha))<2e-14
    return a,c,4*(a/alpha-5*c/alpha**2),4*c/alpha**2,16*(2*c-a*a)/alpha**2


def original_noise(rng,shape,alpha):
    # t=1-Re(eta) has density t^.5*(2-t)^.5*exp(-alpha*t).
    # Gamma(3/2,1/alpha) rejection with sqrt(1-t/2), zero if t>2.
    count=math.prod(shape);t=np.empty(count);remaining=np.arange(count)
    while len(remaining):
        candidate=rng.gamma(1.5,1/alpha,len(remaining))
        accept=(candidate<=2)&(rng.random(len(remaining))<np.sqrt(np.maximum(0,1-candidate/2)))
        t[remaining[accept]]=candidate[accept];remaining=remaining[~accept]
    direction=rng.normal(size=(count,3));direction/=np.linalg.norm(direction,axis=1)[:,None]
    return np.c_[1-t,np.sqrt(t*(2-t))[:,None]*direction].reshape(shape+(4,))


def laplacian(links):
    n=len(links);dimension=links.shape[-2];volume=n**dimension
    index=np.arange(volume).reshape((n,)*dimension)
    rotation=adjoint(links).reshape(volume,dimension,3,3)
    rows=[];cols=[];values=[]
    for mu in range(dimension):
        neighbor=np.roll(index,-1,axis=mu).ravel()
        rr=np.broadcast_to(3*np.arange(volume)[:,None,None]+np.arange(3)[None,:,None],(volume,3,3)).ravel()
        cc=np.broadcast_to(3*neighbor[:,None,None]+np.arange(3)[None,None,:],(volume,3,3)).ravel()
        vv=-rotation[:,mu].ravel()
        rows.extend([rr,cc]);cols.extend([cc,rr]);values.extend([vv,vv])
    return 2*dimension*eye(3*volume,format='csr')+coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(3*volume,)*2).tocsr()


def magnetic_spectrum(n):
    _,angles=background(n)
    indices=np.arange(n*n).reshape(n,n);rows=[];cols=[];values=[]
    for mu in range(2):
        rr=indices.ravel();cc=np.roll(indices,-1,axis=mu).ravel()
        z=-np.exp(2j*angles[...,mu].ravel())
        rows.extend([rr,cc]);cols.extend([cc,rr]);values.extend([z,z.conj()])
    matrix=4*np.eye(n*n,dtype=complex)+coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(n*n,)*2).toarray()
    return np.linalg.eigvalsh(matrix)


def sector_spectra(n):
    free=4*np.sin(math.pi*np.arange(n)/n)**2
    free2=(free[:,None]+free[None,:]).ravel()
    neutral=(free2[:,None]+free2[None,:]).ravel()
    charged=(magnetic_spectrum(n)[:,None]+free2[None,:]).ravel()
    assert charged.min()>=2/n**2-3e-13
    return neutral[neutral>1e-12],charged


def k2(n):
    return .5+2*C0*math.log(n)+.75*C0


def spectral_checks():
    rows=[];cache={}
    for n in [4,6,8,12,16,24,32]:
        neutral,charged=sector_spectra(n);cache[n]=(neutral,charged)
        for label,spectrum in [('neutral_nonzero',neutral),('charged_complex',charged)]:
            trace1=float(np.sum(1/spectrum)/n**4)
            trace2=float(np.sum(1/spectrum**2)/n**4)
            plus=float(np.sum((16-spectrum)/spectrum**2)/n**4)
            assert trace1<=K1 and trace2<=k2(n)
            cutoff=int(n/(math.sqrt(40)*math.pi))
            harmonic=sum(1/j for j in range(1,cutoff+1))
            lower=15/(1600*math.pi**4)*harmonic if label=='charged_complex' else 0.
            assert plus>=lower-1e-13
            heat_error=0.
            free=4*np.sin(math.pi*np.arange(n)/n)**2
            for time in [.1,1.,n,n*n,2*n*n]:
                observed=float(np.exp(-time*spectrum).sum()/n**4)
                free_heat=float(np.exp(-time*free).mean()**4)
                heat_error=max(heat_error,observed-free_heat)
                assert observed<=free_heat+1e-13
            rows.append(dict(period=n,sector=label,dimension=len(spectrum),gap=float(spectrum.min()),
                             inverse_trace_per_volume=trace1,inverse_square_trace_per_volume=trace2,
                             sum_incidence_trace_per_volume=plus,analytic_charged_trace_lower=lower,
                             maximum_diamagnetic_heat_excess=heat_error))
    return rows,cache


def moment_rule(alpha):
    x,w=np.polynomial.legendre.leggauss(160);angle=math.pi*(x+1)/2
    axes=np.r_[np.eye(3),-np.eye(3)]
    cube=np.array([[i,j,k] for i in [-1,1] for j in [-1,1] for k in [-1,1]])/math.sqrt(3)
    directions=np.r_[axes,cube];weights=np.r_[np.full(6,(2/5)/6),np.full(8,(3/5)/8)]
    points=np.concatenate([np.broadcast_to(np.cos(angle)[:,None,None],(160,14,1)),
                           np.sin(angle)[:,None,None]*directions[None,:,:]],axis=2).reshape(-1,4)
    mass=(w*np.sin(angle)**2*np.exp(alpha*np.cos(angle)-log_h(alpha)))[:,None]*weights[None,:]
    return points,mass.ravel()


def moment_checks():
    rows=[]
    for alpha in [.5,1.,8.,16.,64.]:
        points,mass=moment_rule(alpha);rotation=adjoint(points)
        a,c,vt,vs,vz=coefficients(alpha)
        t=np.cross(2*points[:,0,None]*points[:,1:],np.array([0.,0.,1.]))
        s=2*(points[:,1:]*points[:,3,None]-np.sum(points[:,1:]**2,axis=1)[:,None]*np.array([0.,0.,1.]))+(1-c)*np.array([0.,0.,1.])
        cov=lambda left,right:np.einsum('n,ni,nj->ij',mass,left,right)
        error=max(float(np.max(abs(cov(t,t)-np.diag([vt,vt,0])))),
                  float(np.max(abs(cov(s,s)-np.diag([vs,vs,vz])))),float(np.max(abs(cov(t,s)))),
                  float(np.max(abs(np.einsum('n,nij->ij',mass,rotation)-c*np.eye(3)))))
        assert error<2e-12
        rows.append(dict(alpha=alpha,adjoint_mean=c,antisymmetric_variance=vt,
                         symmetric_transverse_variance=vs,symmetric_neutral_variance=vz,moment_error=error))
    return rows


def response_formula(alpha,n,neutral,charged):
    _,c,vt,vs,vz=coefficients(alpha)
    transverse=2/(c*c*n**4)*(vt*np.sum(1/charged)+vs*np.sum((16-charged)/charged**2))
    longitudinal=vz/(c*c*n**4)*np.sum((16-neutral)/neutral**2)
    upper=(2*vt*K1+32*vs*k2(n))/(c*c)
    cutoff=int(n/(math.sqrt(40)*math.pi))
    lower=3/(40*math.pi**4*c*alpha**2)*sum(1/j for j in range(1,cutoff+1))
    assert lower<=transverse<=upper
    return dict(transverse_first_response_squared=float(transverse),longitudinal_first_response_squared=float(longitudinal),
                analytic_transverse_lower=lower,analytic_transverse_upper=upper)


def operator_checks(cache):
    n=4;volume=n**4;p=lift(background(n)[0],4);lp=laplacian(p).toarray()
    eigen,vectors=np.linalg.eigh(lp);assert abs(eigen[0])<1e-13 and eigen[1]>=2/n**2
    green=(vectors[:,1:]/eigen[1:])@vectors[:,1:].T
    phi=np.tile([0.,0.,1.],volume)/math.sqrt(volume)
    neutral,charged=cache[n]
    expected=np.sort(np.r_[0.,neutral,charged,charged])
    assert np.max(abs(eigen-expected))<3e-13
    transverse=np.tile([True,True,False],volume)
    rng=np.random.default_rng(2026111402);rows=[]
    for alpha in [8.,16.,64.]:
        _,c,vt,vs,vz=coefficients(alpha)
        points,mass=moment_rule(alpha);rot=adjoint(points)
        outgoing=-(rot[:,:,2]-c*np.array([0.,0.,1.]))
        incoming=-(rot[:,2,:]-c*np.array([0.,0.,1.]))
        base=np.c_[outgoing,incoming];one_cov=np.einsum('n,ni,nj->ij',mass,base,base)
        covariance=np.zeros_like(lp);index=np.arange(volume).reshape((n,)*4);rp=adjoint(p).reshape(volume,4,3,3)
        for mu in range(4):
            neighbors=np.roll(index,-1,axis=mu).ravel()
            for x,y in enumerate(neighbors):
                transform=np.eye(6);transform[3:,3:]=rp[x,mu].T
                block=transform@one_cov@transform.T/volume
                ids=np.r_[np.arange(3*x,3*x+3),np.arange(3*y,3*y+3)]
                covariance[np.ix_(ids,ids)]+=block
        pperp=np.diag(transverse.astype(float));ppar=np.eye(3*volume)-pperp
        theory=(vt*pperp@lp+(vs*pperp+vz*ppar)@(16*np.eye(3*volume)-lp))/volume
        covariance_error=float(np.max(abs(covariance-theory)))
        response_cov=green@covariance@green/(c*c)
        direct=float(np.diag(response_cov)[transverse].sum())
        formula=response_formula(alpha,n,neutral,charged)
        assert covariance_error<2e-13 and abs(direct-formula['transverse_first_response_squared'])<2e-12
        v=qmul(original_noise(rng,p.shape[:-1],alpha),p);lv=laplacian(v).toarray()
        average=c*lp+8*(1-c)*np.eye(3*volume);w=lv-average
        derivative=-(green@w@phi)/c;epsilon=1e-4
        nearby=[]
        for r in [-epsilon,epsilon]:
            value,vector=eigsh(average+r*w,k=1,which='SA',tol=1e-12,v0=phi)
            z=vector[:,0];nearby.append(z*np.sign(z@phi))
        derivative_error=float(np.linalg.norm((nearby[1]-nearby[0])/(2*epsilon)-derivative))
        assert derivative_error<2e-7
        # Exact nonlinear Schur complement, distinct from the derivative.
        actual_values,actual_vectors=eigsh(lv,k=2,which='SA',tol=1e-12,v0=phi)
        actual=actual_vectors[:,0];actual*=np.sign(actual@phi)
        complement=vectors[:,1:];source=complement.T@w@phi
        compressed=complement.T@(lv-8*(1-c)*np.eye(3*volume))@complement
        delta=float(actual_values[0]-8*(1-c))
        response=np.linalg.solve(compressed-delta*np.eye(len(source)),source)
        response_squared=float(response@response)
        overlap=float(actual@phi)
        overlap_error=abs(overlap**2-1/(1+response_squared))
        scalar_error=abs(delta-(phi@w@phi-source@response))
        local=actual.reshape(volume,3)
        axis_loss=float(np.mean(1-local[:,2]**2/np.sum(local**2,axis=1)))
        axis_loss_bound=2*(1-1/math.sqrt(1+response_squared))
        assert overlap_error<1e-10 and scalar_error<1e-10
        assert axis_loss<=axis_loss_bound+1e-12 and axis_loss_bound<=response_squared+1e-12
        h=random_units(rng,(n,)*4);hrot=adjoint(h).reshape(volume,3,3)
        test=rng.normal(size=(volume,3));changed=np.einsum('nij,nj->ni',hrot,test)
        gauge_error=float(np.max(abs(laplacian(gauge(v,h))@changed.ravel()-np.einsum('nij,nj->ni',hrot,(lv@test.ravel()).reshape(volume,3)).ravel())))
        assert gauge_error<5e-13
        rows.append(dict(alpha=alpha,covariance_identity_error=covariance_error,trace_formula_error=abs(direct-formula['transverse_first_response_squared']),
                         eigenvector_derivative_error=derivative_error,local_gauge_covariance_error=gauge_error,
                         schur_overlap_identity_error=overlap_error,schur_scalar_identity_error=scalar_error,
                         nonlinear_schur_response_squared=response_squared,actual_spatial_axis_loss=axis_loss,
                         analytic_schur_axis_loss_ceiling=axis_loss_bound,actual_ground_shift=delta,**formula))
    return rows


def noisy_axis_samples():
    rng=np.random.default_rng(2026111403);rows=[]
    for n in [4,6,8,10]:
        p=lift(background(n)[0],4)
        for alpha in [16.,64.,16*math.log(n)]:
            for sample in range(3):
                v=qmul(original_noise(rng,p.shape[:-1],alpha),p);lv=laplacian(v)
                values,vectors=eigsh(lv,k=3,which='SA',tol=1e-8,v0=rng.normal(size=lv.shape[0]))
                vec=vectors[:,0].reshape(-1,3);root=vec[0];_,c,*_=coefficients(alpha)
                residual=float(np.linalg.norm(lv@vectors[:,0]-values[0]*vectors[:,0]))
                assert residual<1e-7
                rows.append(dict(period=n,alpha=alpha,sample=sample,eigenvalues=values.tolist(),
                                 root_squared_alignment=float(root[2]**2/(root@root)),
                                 spatial_mean_squared_axis_alignment=float(np.mean(vec[:,2]**2/np.sum(vec**2,axis=1))),
                                 global_color_fraction=float(np.sum(vec[:,2]**2)),
                                 constant_neutral_projection=float(np.sum(vec[:,2])**2/n**4),
                                 mean_operator_ground_value=8*(1-c),ground_value_shift=float(values[0]-8*(1-c)),
                                 eigenvector_residual=residual,finite_conditional_noise_sample_only=True))
    return rows


def main():
    spectra,cache=spectral_checks();budgets=[]
    for n,(neutral,charged) in cache.items():
        for alpha in [8.,16.,64.,16*math.log(n)]:
            budgets.append(dict(period=n,alpha=alpha,**response_formula(alpha,n,neutral,charged)))
    record=dict(status='global_axis_first_response_checks_passed',spectral_traces=spectra,
                original_noise_moments=moment_checks(),exact_response_budgets=budgets,
                operator_identities=operator_checks(cache),nonlinear_axis_samples=noisy_axis_samples(),
                original_noise_mean_operator_identity_analytic=True,
                all_even_period_first_variation_trace_formula_analytic=True,
                transverse_first_variation_order='O(1/alpha+(1+log(N))/alpha^2) for alpha>=8',
                fixed_alpha_transverse_first_variation_diverges_with_period_analytic=True,
                exact_nonlinear_schur_alignment_reduction_analytic=True,
                nonlinear_schur_response_uniformly_bounded=False,
                full_nonlinear_axis_recovery_proved=False,
                divergence_of_actual_axis_error_claimed=False,
                fixed_period_or_diagonal_limit_is_not_uniform_period_limit=True,
                selected_history_constructed=False,actual_evolved_posterior_curvature_bounded=False,
                output_adaptive_transport_cost_bounded=False,full_wilson_measure_sampled=False,
                new_statements_lean_verified=False,mass_gap_proved=False)
    local=['scripts/probe_yang_mills_global_axis_response.py','scripts/probe_yang_mills_covariant_noise.py',
           'scripts/probe_yang_mills_flux_instability.py','data/yang_mills_flux_instability_diagnostic.json',
           'scripts/probe_yang_mills_flux_orbit.py','scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_noise_transport.py','data/yang_mills_local_axis_information_diagnostic.json']
    record['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local}
    record['upstream_source_sha256']={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest()
                                    for p in ['YM/Lattice/Scale.lean','YM/RG/History.lean']}
    record['primary_background_sources']=['https://arxiv.org/abs/hep-lat/9608041','https://arxiv.org/abs/hep-lat/9206006']
    (ROOT/'data/yang_mills_global_axis_response_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    groups=['spectral_traces','original_noise_moments','exact_response_budgets','operator_identities','nonlinear_axis_samples']
    print(json.dumps(dict(status=record['status'],cases={k:len(record[k]) for k in groups},mass_gap_proved=False)))


if __name__=='__main__':main()
