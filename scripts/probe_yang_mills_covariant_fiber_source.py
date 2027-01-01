#!/usr/bin/env python3
"""Check a covariant flat-prediction fiber source bound for exact SU2 noise.

Analytic proof is in the integration README. Finite lattice calculations verify
the coefficient geometry and whitening identities, not a Yang--Mills measure or
a numerical estimate of a rare-event probability. No new Lean proof is claimed.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_localized_fiber import sphere_minimum
from probe_yang_mills_posterior_concentration import unit
from probe_yang_mills_quantitative_fiber import fit

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE=np.array([1.,0.,0.,0.])
PAIRS=list(itertools.combinations(range(4),2))
PARAMETERS=np.concatenate((np.eye(4),-np.eye(4),
                           np.array([(np.eye(4)[i]+np.eye(4)[j])/np.sqrt(2) for i,j in PAIRS])))


def features(q):
    return np.concatenate((q*q,np.array([np.sqrt(2)*q[i]*q[j] for i,j in PAIRS]),-q))


def geometry(profile):
    f=profile.shape[0]
    axis=1
    faces=[]; n1=n2=0
    for x in itertools.product(range(f),repeat=4):
        for i,j in PAIRS:
            if axis not in (i,j):
                continue
            xi=list(x); xi[i]=(xi[i]+1)%f
            xj=list(x); xj[j]=(xj[j]+1)%f
            edges=[(x,i),(tuple(xi),j),(tuple(xj),i),(x,j)]
            active=[e[1]==axis and bool(profile[e[0]]) for e in edges]
            if sum(active):
                faces.append((edges,active))
                n1+=sum(active)==1; n2+=sum(active)==2
    keys=sorted(set(e for edges,_ in faces for e in edges))
    indices={e:k for k,e in enumerate(keys)}
    incidence=np.array([[indices[e] for e in edges] for edges,_ in faces])
    active=np.array([a for _,a in faces])
    # Greedy coloring of the edge-sharing graph, with a verified disjointness check.
    edge_colors={}
    colors=[]
    for edges in incidence:
        used=set().union(*(edge_colors.get(int(e),set()) for e in edges))
        color=next(c for c in range(21) if c not in used)
        colors.append(color)
        for e in edges:
            edge_colors.setdefault(int(e),set()).add(color)
    for color in set(colors):
        chosen=incidence[np.array(colors)==color].ravel()
        assert len(np.unique(chosen))==len(chosen)
    return keys,incidence,active,int(n1),int(n2),len(set(colors))


def first_order_checks():
    rng=np.random.default_rng(2026111378)
    f=4
    grid=np.indices((f,)*4)
    profiles=dict(singleton=np.all(grid==0,axis=0),cube=np.all(grid<2,axis=0),
                  slab=grid[0]<2)
    gauge=unit(rng,(f,)*4)
    flat=np.broadcast_to(ONE,(f,)*4+(4,4)).copy()
    pure=np.empty_like(flat); toron=np.empty_like(flat)
    angles=[.17,.31,.23,.41]
    for i in range(4):
        pure[...,i,:]=qmul(gauge,qinv(np.roll(gauge,-1,axis=i)))
        link=qexp(np.array([angles[i],0.,0.]))
        toron[...,i,:]=qmul(qmul(gauge,link),qinv(np.roll(gauge,-1,axis=i)))
    feature_matrix=np.stack([features(q) for q in PARAMETERS])
    assert np.linalg.matrix_rank(feature_matrix)==14
    rows=[]
    predictions=dict(identity=flat,pure_gauge=pure,flat_holonomy=toron)
    for amplitude in [.0005,.001]:
        predictions[f'near_flat_{amplitude}']=qmul(qexp(amplitude*rng.normal(size=(f,)*4+(4,3))),toron)
    for p_name,predicted in predictions.items():
        for profile_name,profile in profiles.items():
            keys,incidence,active,n1,n2,color_count=geometry(profile)
            p=np.array([predicted[x+(i,)] for x,i in keys])[incidence]
            nf=len(incidence)
            def placed(factors,q):
                return np.where(active[...,None],qmul(factors,q),factors)
            def loops(factors):
                return qmul(qmul(qmul(factors[:,0],factors[:,1]),qinv(factors[:,2])),qinv(factors[:,3]))
            def action(q):
                return float(np.sum(1-loops(placed(p,q))[:,0]))
            def coefficient(q):
                out=np.zeros((len(keys),4))
                base=placed(p,q)
                for slot in range(4):
                    for coordinate in range(4):
                        varied=base.copy()
                        link=qmul(np.eye(4)[coordinate],p[:,slot])
                        varied[:,slot]=np.where(active[:,slot,None],qmul(link,q),link)
                        np.add.at(out[:,coordinate],incidence[:,slot],-loops(varied)[:,0])
                return out
            a,ell=fit(action)
            is_flat=not p_name.startswith('near_flat')
            if is_flat:
                z=ONE
                shift=ell[0]/2-a[0,0]
                h=a+shift*np.eye(4)
                minimum=action(ONE)
            else:
                z,h,minimum,_=sphere_minimum(a,ell)
            base=coefficient(z)
            counts=np.bincount(incidence.ravel(),minlength=len(keys))
            qenergy=float(np.sum((loops(p)-ONE)**2))
            threshold=n1*n1/(576*(n1+4*n2))
            assert qenergy<=threshold
            if is_flat:
                assert np.max(np.abs(base+counts[:,None]*ONE))<2e-13
                assert np.max(np.linalg.norm(loops(p)-ONE,axis=1))<3e-14
            values=np.stack([coefficient(q).ravel() for q in PARAMETERS])
            mapping=np.linalg.solve(feature_matrix,values)
            gram=mapping@mapping.T
            eig,rotation=np.linalg.eigh(gram)
            keep=eig>1e-9*max(1.,float(eig[-1]))
            inv_sqrt=(rotation[:,keep]/np.sqrt(eig[keep]))@rotation[:,keep].T
            coefficients=mapping@rng.normal(size=4*len(keys))
            whitened=inv_sqrt@coefficients
            # The range assertion is checked independently of sampled directions.
            assert np.linalg.norm(coefficients-rotation[:,keep]@(rotation[:,keep].T@coefficients))<2e-9
            assert np.linalg.eigvalsh(h)[0]>=(n1/2 if is_flat else 7*n1/16)-2e-10
            max_fit=max_gram=max_whitening=0.
            directions=list(unit(rng,(20,)))
            directions += [qmul(z,qexp(t*unit(rng,())[1:])) for t in [1e-4,.01,.1]]
            at_min=loops(placed(p,z))
            minimum_qenergy=float(np.sum((at_min-ONE)**2))
            assert minimum_qenergy<=qenergy+1e-10
            metric_constant=48 if is_flat else 108
            max_relative_flattening_error=0.
            for q in directions:
                feature=features(q)-features(z)
                direct=(coefficient(q)-base).ravel()
                predicted_delta=feature@mapping
                energy=float((q-z)@h@(q-z))
                gram_value=float(feature@gram@feature)
                max_fit=max(max_fit,float(np.max(abs(direct-predicted_delta))))
                max_gram=max(max_gram,gram_value-metric_constant*energy)
                # Gram Cauchy--Schwarz, including singular coefficient covariance.
                value=float(feature@coefficients)**2
                rhs=float(whitened@whitened)*gram_value
                max_whitening=max(max_whitening,value-rhs)
                assert abs(gram_value-direct@direct)<2e-8
                assert gram_value<=metric_constant*energy+2e-8
                assert value<=rhs+2e-8
                assert abs(action(q)-minimum-energy)<2e-10
                flattened=.5*float(np.sum((qmul(loops(placed(p,q)),qinv(at_min))-ONE)**2))
                flatten_error=abs(energy-flattened)-flattened/12
                max_relative_flattening_error=max(max_relative_flattening_error,flatten_error)
                assert flatten_error<2e-10
            assert max_fit<2e-10
            rows.append(dict(prediction=p_name,profile=profile_name,one_active_faces=n1,
                             two_active_faces=n2,edge_disjoint_colors=color_count,
                             coefficient_rank=int(keep.sum()),maximum_polynomial_error=max_fit,
                             gram_bound_violation=max_gram,whitening_bound_violation=max_whitening,
                             minimum_predictor_shift=float(np.linalg.eigvalsh(h)[0]),
                             is_flat=is_flat,predicted_plaquette_energy=qenergy,
                             minimum_plaquette_energy=minimum_qenergy,explicit_threshold=threshold,
                             first_order_metric_constant=metric_constant,
                             flattening_comparison_violation=max_relative_flattening_error))
    return rows


def higher_order_checks():
    rng=np.random.default_rng(2026111379)
    rows=[]
    for mean in [.5,.9,.99]:
        for active in [[True,False,False,False],[False,False,True,False],
                       [True,False,True,False],[False,True,False,True]]:
            active=np.array(active)
            predicted,noise=unit(rng,(4,)),unit(rng,(4,))
            centered=noise-mean*ONE
            total_matrix=np.zeros((4,4)); total_linear=np.zeros(4)
            term_norm_sum=0.
            for subset in itertools.chain.from_iterable(itertools.combinations(range(4),k) for k in [2,3,4]):
                factors=np.array([centered[i] if i in subset else mean*ONE for i in range(4)])
                factors=qmul(factors,predicted)
                def term(q):
                    u=np.where(active[:,None],qmul(factors,q),factors)
                    return -float(qmul(qmul(qmul(u[0],u[1]),qinv(u[2])),qinv(u[3]))[0])
                matrix,linear=fit(term)
                matrix-=np.trace(matrix)*np.eye(4)/4
                total_matrix+=matrix; total_linear+=linear
                term_norm_sum+=math.sqrt(float(np.sum(matrix*matrix)+linear@linear))
            squared_noise=float(np.sum(centered*centered))
            combined=math.sqrt(float(np.sum(total_matrix*total_matrix)+total_linear@total_linear))
            assert combined<=term_norm_sum+1e-12 and term_norm_sum<=9*squared_noise+1e-12
            rows.append(dict(mean_parameter=mean,active_occurrences=int(active.sum()),
                             combined_coefficient_norm=combined,term_norm_sum=term_norm_sum,
                             quadratic_noise_majorant=9*squared_noise))
    return rows


def constant_checks():
    d,colors,k,b=14,21,288,2**16
    source=Fraction(1,32*b*b)
    rate=Fraction(1,8*b*b)
    assert source==Fraction(1,2**37)
    assert Fraction(16,15)**8<2
    assert b*b>k*k*5*d*168 and b*b>k*k*5*d*colors*colors
    assert 672*source<Fraction(1,2)  # first-order doubled-source MGF <2.
    assert 2*29<8**2
    assert 8/(1-384*source)<9  # center good part <9; bad part <1.
    assert source<Fraction(1,192)
    near_source=Fraction(1,2**39)
    assert 1512*source<Fraction(1,2)
    assert 3*near_source<=source
    assert 8*29<7**3
    assert Fraction(3,2)+162*near_source<=2
    assert 7/(1-384*near_source)<8
    rows=[]
    for alpha,r in itertools.product([16.,32.,128.,1024.],[1,2,8,32,128]):
        n1,nf=6*r**3,3*(r+1)*r**3
        if alpha*n1<nf:
            continue
        a=float(ive(2,alpha)/ive(1,alpha))**4
        for u in [1.,100.,1e5,1e10,1e14]:
            x=float(rate)*u
            bernstein=b/alpha*(math.sqrt(nf*x)+x)
            needed=max(math.sqrt(a*n1*u/alpha),u/(2*alpha))
            assert bernstein<=needed*(1+1e-14)
            near_needed=max(math.sqrt((7*a/8)*n1*u/alpha),u/(2*alpha))
            assert bernstein<=near_needed*(1+1e-14)
        first=(1-96*float(source))**(-7)
        assert first<2
        rows.append(dict(alpha=alpha,cube_side=r,coercivity_margin=alpha*n1/nf,
                         first_order_mgf=first,output_mgf_ceiling=8,center_mgf_ceiling=10))
    return dict(coefficient_dimension=d,dependency_colors=colors,psi1_multiplier=k,
                bernstein_multiplier=b,higher_order_tail_rate=str(rate),
                uniform_source=str(source),output_mgf_ceiling=8,center_mgf_ceiling=10,
                near_flat_source=str(near_source),near_flat_output_prefactor=7,
                near_flat_center_prefactor=9,near_flat_prediction_source_multiplier=2,
                parameter_cases=rows)


def main():
    result=dict(status='covariant_fiber_source_checks_passed',
                first_order_geometry=first_order_checks(),higher_order_coefficients=higher_order_checks(),
                constants=constant_checks(),arbitrary_flat_prediction_exponential_bound_analytic=True,
                near_flat_conditional_exponential_transfer_analytic=True,
                actual_nonflat_prediction_source_moment_bounded=False,
                actual_selected_history_center_source_bounded=False,
                universal_statements_lean_verified=False,actual_yang_mills_measure_sampled=False,
                mass_gap_proved=False)
    paths=['scripts/probe_yang_mills_covariant_fiber_source.py',
           'scripts/probe_yang_mills_posterior_concentration.py',
           'data/yang_mills_posterior_concentration_diagnostic.json',
           'scripts/probe_yang_mills_localized_fiber.py',
           'scripts/probe_yang_mills_quantitative_fiber.py',
           'scripts/probe_yang_mills_linearized_blocking.py']
    result['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    upstream=['YM/RG/Block.lean','YM/RG/History.lean','YM/RG/Patch.lean','YM/Lattice/Scale.lean']
    result['upstream_source_sha256']={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest() for p in upstream}
    (ROOT/'data/yang_mills_covariant_fiber_source_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],geometry_cases=len(result['first_order_geometry']),
                         flat_cases=sum(x['is_flat'] for x in result['first_order_geometry']),
                         near_flat_cases=sum(not x['is_flat'] for x in result['first_order_geometry']),
                         higher_order_cases=len(result['higher_order_coefficients']),
                         source=result['constants']['uniform_source'],mass_gap_proved=False)))


if __name__=='__main__':
    main()
