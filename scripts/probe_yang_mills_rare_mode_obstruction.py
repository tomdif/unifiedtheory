#!/usr/bin/env python3
"""Check rare-box and local-frustration bounds for an auxiliary Laplacian.

Analytic proofs in the integration README concern original conditional RG
noise and all latent mixtures. These are NOT bounds on the physical energy
Hamiltonian. Planted boxes are deterministic tests, not observed rare events.
"""
from __future__ import annotations
import hashlib
import itertools
import json
import math
from decimal import Decimal, localcontext
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.sparse import block_diag
from scipy.sparse.linalg import eigsh
from scipy.special import roots_jacobi
from probe_yang_mills_covariant_noise import adjoint, face_value
from probe_yang_mills_flux_instability import background
from probe_yang_mills_flux_orbit import gauge, lift, random_units
from probe_yang_mills_global_axis_response import laplacian, original_noise
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_noise_transport import log_h
from probe_yang_mills_rooted_escape import face_links

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
BOX_CONSTANT=8*math.pi**2+32


def frustration(links):
    holonomies=np.stack([face_value(face_links(links,0,1)),face_value(face_links(links,2,3))],axis=-2)
    imaginary=holonomies[...,1:]
    squared=np.sum(imaginary**2,axis=-1)
    matrix=4*(np.sum(squared,axis=-1)[...,None,None]*np.eye(3)
              -np.einsum('...ji,...jk->...ik',imaginary,imaginary))
    return holonomies,matrix,np.linalg.eigvalsh(matrix)[...,0]


def gradient_energy(links,field):
    rotation=adjoint(links)
    return sum(float(np.sum((field-np.einsum('...ij,...j->...i',rotation[...,mu,:,:],
                         np.roll(field,-1,axis=mu)))**2)) for mu in range(4))


def haar_scalar_checks():
    rows=[]
    for radius in [1e-4,.001,.01,.1,.5,1.]:
        angle=2*math.asin(radius/2)
        cap=quad(lambda t:2/math.pi*math.sin(t)**2,0,angle,epsabs=1e-25)[0]
        assert cap>=radius**3/12
        rows.append(dict(kind='chord_cap',radius=radius,mass=cap,lower=radius**3/12))
    x,w=np.polynomial.legendre.leggauss(64);angle=math.pi*(x+1)/2
    inverse_imaginary_squared=float(np.sum(w*np.sin(angle)**2/np.sin(angle)**2))
    assert abs(inverse_imaginary_squared-2)<1e-14
    rows.append(dict(kind='inverse_imaginary_squared',integral=inverse_imaginary_squared,exact=2.))
    for a0 in [.1,1.,4.,16.,64.,256.]:
        density=math.exp(a0-log_h(a0));ceiling=20*(1+a0)**1.5
        assert density<=ceiling
        rows.append(dict(kind='noise_density_ceiling',alpha_max=a0,exact_single_noise_supremum=density,
                         polynomial_ceiling=ceiling))
    return rows


def haar_frustration_probability(delta,order):
    # a=|Im H|^2 has Beta(3/2,1/2) law. Integrate the angle analytically.
    nodes,weights=roots_jacobi(order,-.5,.5)
    a=(nodes+1)/2;mass=weights/weights.sum();a,b=a[:,None],a[None,:]
    all_angles=np.minimum(a,b)<=delta/4
    q=delta*(4*(a+b)-delta)/(16*a*b)
    angular=np.where(all_angles,1.,1-np.sqrt(np.maximum(0,1-q)))
    return float(mass@angular@mass)


def holonomy_checks():
    rng=np.random.default_rng(2026111404);rows=[]
    for count in [16,64,256]:
        pair=random_units(rng,(count,2));imag=pair[...,1:]
        a,b=np.sum(imag**2,axis=-1).T;dot=np.sum(imag[:,0]*imag[:,1],axis=-1)
        matrix=4*((a+b)[:,None,None]*np.eye(3)-np.einsum('nki,nkj->nij',imag,imag))
        rotation=adjoint(pair);difference=np.eye(3)-rotation
        direct=np.einsum('nkji,nkjl->nil',difference,difference)
        minimum=np.linalg.eigvalsh(matrix)[:,0]
        determinant=np.maximum(0,a*b-dot**2)
        lower=4*determinant/(a+b)
        identity_error=float(np.max(abs(matrix-direct)))
        assert identity_error<2e-14 and np.all(minimum>=lower-2e-14)
        rows.append(dict(kind='matrix_identity',pairs=count,maximum_identity_error=identity_error,
                         minimum_coercivity=float(minimum.min()),minimum_lower_margin=float(np.min(minimum-lower))))
    for delta in [1e-4,.001,.01,.03,.1,.3,1.,2.]:
        small=haar_frustration_probability(delta,128);large=haar_frustration_probability(delta,256)
        exact=delta/2-delta**2/16
        assert 0<=large<=min(1.,delta/2)+7e-5 and abs(large-exact)<7e-5
        rows.append(dict(kind='haar_pair_tail',delta=delta,quadrature_probability=large,
                         exact_haar_probability=exact,analytic_upper=min(1.,delta/2),
                         quadrature_error_against_exact=abs(large-exact),quadrature_extension_error=abs(large-small),
                         interval_quadrature_certificate=False))
    return rows


def coercivity_checks():
    rng=np.random.default_rng(2026111405);rows=[]
    for n in [4,6,8]:
        p=lift(background(n)[0],4)
        for mode in ['haar','original_flux_noise','flat']:
            if mode=='haar':links=random_units(rng,p.shape[:-1])
            elif mode=='flat':links=np.zeros_like(p);links[...,0]=1
            else:links=qmul(original_noise(rng,p.shape[:-1],16.),p)
            hol,matrix,kappa=frustration(links);lv=laplacian(links)
            h=random_units(rng,(n,)*4);_,_,changed_kappa=frustration(gauge(links,h))
            gauge_error=float(np.max(abs(kappa-changed_kappa)))
            assert gauge_error<4e-14
            worst=0.
            for _ in range(3):
                f=rng.normal(size=(n,)*4+(3,));f/=np.linalg.norm(f)
                energy=gradient_energy(links,f)
                matrix_energy=float(f.ravel()@(lv@f.ravel()))
                frustration_energy=float(np.sum(np.einsum('...i,...ij,...j->...',f,matrix,f)))
                weighted=float(np.sum(kappa*np.sum(f*f,axis=-1)))
                worst=max(worst,abs(energy-matrix_energy))
                assert abs(energy-matrix_energy)<1e-12
                assert weighted<=frustration_energy+1e-12 and frustration_energy<=8*energy+1e-12
            minimum_psd=None
            if n==4:
                total=block_diag(list(matrix.reshape(-1,3,3)),format='csr')
                minimum_psd=float(eigsh(8*lv-total,k=1,which='SA',tol=1e-10,
                                        v0=rng.normal(size=lv.shape[0]),return_eigenvectors=False)[0])
                assert minimum_psd>=-1e-10
                full_spectrum=np.linalg.eigvalsh(lv.toarray())
                for threshold in [.001,.01,.1,1.]:
                    rank=int(np.count_nonzero(full_spectrum<=threshold))
                    bad=int(np.count_nonzero(kappa<=16*threshold))
                    assert rank<=6*bad
            rows.append(dict(period=n,mode=mode,maximum_gradient_identity_error=worst,
                             kappa_gauge_invariance_error=gauge_error,
                             minimum_eigenvalue_of_eight_laplacian_minus_frustration=minimum_psd))
    return rows


def planted_trial_checks():
    rng=np.random.default_rng(2026111406);rows=[]
    for length in [2,3,4]:
        n=2*(length+1);shape=(n,)*4;epsilon=1/(length+1)
        links=random_units(rng,shape+(4,));trials=[];edge_sets=[]
        for start in [(0,0,0,0),(length+1,)*4]:
            indices=np.array(list(itertools.product(range(length),repeat=4)))+np.array(start)
            support=tuple(indices.T);amplitude=np.prod(np.sin(math.pi*(indices-np.array(start)+1)/(length+1)),axis=1)
            color=rng.normal(size=3);color/=np.linalg.norm(color)
            trial=np.zeros(shape+(3,));trial[support]=amplitude[:,None]*color;trial/=np.linalg.norm(trial)
            trials.append(trial.ravel());edges=set()
            for mu in range(4):
                source=indices[indices[:,mu]<start[mu]+length-1]
                tangent=rng.normal(size=(len(source),3));tangent/=np.linalg.norm(tangent,axis=1)[:,None]
                tangent*=epsilon*rng.random(len(source))[:,None]
                links[tuple(source.T)+(np.full(len(source),mu),)]=qexp(tangent)
                edges.update(tuple(x)+(mu,) for x in source)
            assert len(edges)==4*(length-1)*length**3
            edge_sets.append(edges)
        assert not(edge_sets[0]&edge_sets[1])
        lv=laplacian(links);trial=np.stack(trials,axis=1)
        gram=trial.T@trial;energy=trial.T@(lv@trial)
        upper=BOX_CONSTANT/(length+1)**2
        assert np.max(abs(gram-np.eye(2)))<1e-13 and abs(energy[0,1])<1e-13
        assert np.linalg.eigvalsh(energy).max()<=upper+1e-12
        eigen=eigsh(lv,k=2,which='SA',tol=1e-9,v0=rng.normal(size=lv.shape[0]),return_eigenvectors=False)
        assert eigen.max()<=upper+1e-8
        rows.append(dict(box_side=length,period=n,internal_links_per_box=len(edge_sets[0]),
                         guarded_trial_cross_energy=float(energy[0,1]),trial_energies=np.diag(energy).tolist(),
                         two_lowest_eigenvalues=sorted(eigen.tolist()),analytic_eigenvalue_ceiling=upper,
                         planted_deterministic_example=True,rare_event_occurrence_sampled=False))
    return rows


def noisy_participation_checks():
    rng=np.random.default_rng(2026111407);rows=[]
    for n in [4,6,8]:
        for alpha in [4.,16.]:
            for center in ['flat','flux']:
                p=lift(background(n)[0],4)
                if center=='flat':p[:]=[1.,0.,0.,0.]
                links=qmul(original_noise(rng,p.shape[:-1],alpha),p);lv=laplacian(links)
                _,_,kappa=frustration(links)
                values,vectors=eigsh(lv,k=3,which='SA',tol=1e-9,v0=rng.normal(size=lv.shape[0]))
                case=[]
                for f in [*vectors.T,vectors@np.array([1.,2.,3.])/math.sqrt(14)]:
                    f=f.reshape(-1,3);size=np.linalg.norm(f,axis=1)
                    z=float(size.sum()**2/n**4);participation=float(1/(n**4*np.sum(size**4)))
                    coherent=float(np.sum(f[:,2])**2/n**4)
                    assert coherent<=z+1e-12 and participation<=z+1e-12
                    for delta in [.01,.1,1.]:
                        bad=float(np.mean(kappa<=delta));mass_good=float(np.sum(size[kappa.ravel()>delta]**2))
                        assert mass_good<=8*values[2]/delta+1e-10
                        assert z<=2*bad+16*values[2]/delta+1e-10
                    case.append(dict(l1_participation_fraction=z,inverse_participation_fraction=participation,
                                     constant_axis_overlap_squared=coherent))
                residual=float(np.linalg.norm(lv@vectors-vectors*values[None,:]))
                assert residual<1e-7
                rows.append(dict(period=n,alpha=alpha,predictor=center,eigenvalues=values.tolist(),
                                 modes_and_one_linear_combination=case,eigenvector_residual=residual,
                                 finite_original_noise_sample_only=True,asymptotic_localization_observed=False))
    return rows


def constructive_onset_checks():
    rows=[]
    for a0,target,rank in itertools.product([1.,4.,16.,64.],[.5,.1,.01],[1,2,8]):
        density=20*(1+a0)**1.5
        length=math.ceil(16*density*math.sqrt(BOX_CONSTANT)/target)
        deterministic=8*density*math.sqrt(BOX_CONSTANT)/(length+1)
        assert deterministic<=target/2
        # This is an explicit sufficient onset, evaluated in log coordinates.
        # It is not a claim that tori of this size were constructed or sampled.
        with localcontext() as context:
            context.prec=70
            side=Decimal(length+1);a=Decimal(str(a0));epsilon=Decimal(str(target))
            edges=Decimal(4*(length-1)*length**3)
            log_p=edges*(-2*a-Decimal(12).ln()-3*side.ln())
            tau=1-(-Decimal(1)).exp()
            demand=(Decimal(rank)+(2/epsilon).ln())/tau
            log_n=(2*side).ln()+(demand.ln()-log_p)/4
            # M>= [N/(2(L+1))]^4 makes M*p >= demand.
            failure=(Decimal(rank)-tau*demand).exp()
            assert failure<=epsilon/2+Decimal('1e-60')
        rows.append(dict(alpha_max=a0,target_expected_participation=target,fixed_low_mode_rank=rank,
                         chosen_box_side=length,polynomial_density_ceiling=density,
                         coherence_term_ceiling=deterministic,failure_term_ceiling=float(failure),
                         log_box_success_lower=str(log_p),sufficient_log_period=str(log_n),
                         mathematical_onset_only=True,torus_at_onset_constructed=False))
    return rows


def main():
    record=dict(status='rare_mode_obstruction_checks_passed',haar_scalar=haar_scalar_checks(),
                holonomy_frustration=holonomy_checks(),local_coercivity=coercivity_checks(),
                guarded_planted_trials=planted_trial_checks(),original_noise_participation=noisy_participation_checks(),
                constructive_onsets=constructive_onset_checks(),
                uniform_over_original_predictors_and_latent_tag_mixtures_analytic=True,
                auxiliary_fixed_low_eigenvalues_vanish_with_period_analytic=True,
                fixed_low_mode_subspace_l1_participation_fraction_vanishes_analytic=True,
                nonlinear_coherent_schur_bound_uniform_in_period_refuted_analytic=True,
                exact_two_haar_holonomy_frustration_cdf='delta/2-delta^2/16 for 0<=delta<=4',
                low_energy_subspace_expected_coherence_ceiling='min(1,8*M0*sqrt(energy_threshold))',
                low_energy_expected_rank_per_site_ceiling='min(3,48*M0^2*energy_threshold)',
                normalized_axis_angle_failure_claimed=False,exponential_spatial_localization_proved=False,
                physical_hamiltonian_spectrum_identified_with_auxiliary_laplacian=False,
                selected_history_constructed=False,actual_evolved_posterior_curvature_bounded=False,
                full_wilson_measure_sampled=False,new_statements_lean_verified=False,mass_gap_proved=False)
    local=['scripts/probe_yang_mills_rare_mode_obstruction.py','scripts/probe_yang_mills_global_axis_response.py',
           'data/yang_mills_global_axis_response_diagnostic.json','scripts/probe_yang_mills_covariant_noise.py',
           'scripts/probe_yang_mills_flux_instability.py','scripts/probe_yang_mills_flux_orbit.py',
           'scripts/probe_yang_mills_linearized_blocking.py','scripts/probe_yang_mills_noise_transport.py',
           'scripts/probe_yang_mills_rooted_escape.py']
    record['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in local}
    record['upstream_source_sha256']={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest()
                                    for p in ['YM/Lattice/Scale.lean','YM/RG/History.lean','YM/RG/Block.lean']}
    record['primary_background_sources']=['https://arxiv.org/abs/hep-lat/0504008']
    (ROOT/'data/yang_mills_rare_mode_obstruction_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    groups=['haar_scalar','holonomy_frustration','local_coercivity','guarded_planted_trials',
            'original_noise_participation','constructive_onsets']
    print(json.dumps(dict(status=record['status'],cases={k:len(record[k]) for k in groups},mass_gap_proved=False)))


if __name__=='__main__':main()
