#!/usr/bin/env python3
"""Round26 complete collar/form diagnostics; analytical scope retained in note."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from collections import Counter
from pathlib import Path
import json
import numpy as np
from scipy.special import logsumexp
from numpy.polynomial.legendre import leggauss
from probe_yang_mills_interacting_uv_form import radial_nodes, radial_kernel, ratio
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp

ROOT=Path(__file__).resolve().parents[1]
RNG=np.random.default_rng(202611162626)


def add(x, axis, sign=1):
    y=list(x); y[axis]+=sign; return tuple(y)


def edge_word(start, directions):
    x=start; result=[]
    for axis, sign in directions:
        nxt=add(x,axis,sign)
        result.append(((x if sign==1 else nxt,axis),sign)); x=nxt
    return result,x


def incidence(word):
    c=Counter()
    for e,s in word: c[e]+=s
    return Counter({e:s for e,s in c.items() if s})


def route(x):
    return [(i,1 if q>0 else -1) for i,q in enumerate(x) for _ in range(abs(q))]


def tree_filling_case(radius):
    dim=4; origin=(0,)*dim; total_edges=0; max_area=0
    coords=list(product(range(-radius,radius+1),repeat=dim))
    for x in coords:
        for axis in range(dim):
            if x[axis]==radius: continue
            target=add(x,axis); initial=route(x)+[(axis,1)]
            oldword,_=edge_word(origin,initial)
            targetword,_=edge_word(origin,route(target))
            boundary=incidence(oldword+[(e,-s) for e,s in targetword])
            current=initial[:]; position=len(current)-1; filler=Counter(); area=0
            while position>0 and current[position-1][0]>axis:
                prefix,_=edge_word(origin,current[:position-1])
                _,base=edge_word(origin,current[:position-1])
                a=current[position-1]; b=current[position]
                w1,end1=edge_word(base,[a,b]); w2,end2=edge_word(base,[b,a])
                assert end1==end2
                face=incidence(w1+[(e,-s) for e,s in w2])
                assert len(face)==4 and all(abs(s)==1 for s in face.values())
                for (root,mu),s in face.items():
                    assert all(-radius<=v<=radius for v in root)
                    assert all(-radius<=v<=radius for v in add(root,mu))
                    filler[(root,mu)]+=s
                current[position-1],current[position]=b,a
                position-=1; area+=1
            reduced=[]
            for item in current:
                if reduced and reduced[-1]==(item[0],-item[1]): reduced.pop()
                else: reduced.append(item)
            assert reduced==route(target)
            assert incidence(list(filler.items()))==boundary
            assert area==sum(abs(x[i]) for i in range(axis+1,dim))<=3*radius
            max_area=max(max_area,area); total_edges+=1
    return dict(kind='exact_full4D_tree_original_plaquette_filling', radius=radius,
                vertices=len(coords), edges=total_edges, maximum_original_faces=max_area,
                bound=3*radius, all_fillings_inside_original_cube=True)


def spatial_collar(side):
    X=set(product(range(side),repeat=3)); faces=set()
    for x in X:
        for mu in range(3):
            for nu in range(mu+1,3):
                for a,b in product((0,1),repeat=2):
                    p=list(x);p[mu]-=a;p[nu]-=b;faces.add((tuple(p),mu,nu))
    words=[]; edges=set()
    for p,mu,nu in sorted(faces):
        word=[((p,mu),1),((add(p,mu),nu),1),((add(p,nu),mu),-1),((p,nu),-1)]
        words.append(word); edges.update(e for e,_ in word)
    return words,sorted(edges)


def word_value(U, word):
    v=np.array([1.,0.,0.,0.])
    for e,s in word: v=qmul(v,U[e] if s==1 else qinv(U[e]))
    return v


GL_X,GL_W=leggauss(96)
MOLL_X=GL_X/4
MOLL_W=GL_W*np.exp(-1/(1-16*MOLL_X**2)); MOLL_W/=MOLL_W.sum()


def eta(s):
    return float(MOLL_W @ np.clip(2*(s-MOLL_X)-.5,0,1))


def partition(chords,theta):
    eps=theta/(4*(1+np.log(len(chords))))
    smooth=eps*logsumexp(np.sqrt(chords**2+eps**2)/eps)
    assert max(chords)-1e-14<=smooth<=max(chords)+theta/4+1e-14
    omega=np.pi/2*eta(2*(smooth/theta-1.25))
    return np.array([np.cos(omega),np.sin(omega)]),smooth


def collar_sensitivity_case(side):
    words,edges=spatial_collar(side)
    b=len(edges); assert b<=3*(side+2)**3
    vertices=set(x for x,mu in edges)|{add(x,mu) for x,mu in edges}
    maximum_ratio=0.; maximum_invariance_error=0.
    theta=.4
    for trial in range(16):
        u={e:qexp(RNG.normal(size=3)*(.025+.012*trial)) for e in edges}
        v={e:qmul(u[e],qexp(RNG.normal(size=3)*.04)) for e in edges}
        g={x:qexp(RNG.normal(size=3)*.2) for x in vertices}
        gv={e:qmul(qmul(g[e[0]],v[e]),qinv(g[add(*e)])) for e in edges}
        ru=np.array([np.linalg.norm(word_value(u,w)-[1,0,0,0]) for w in words])
        rv=np.array([np.linalg.norm(word_value(v,w)-[1,0,0,0]) for w in words])
        rg=np.array([np.linalg.norm(word_value(gv,w)-[1,0,0,0]) for w in words])
        maximum_invariance_error=max(maximum_invariance_error,float(max(abs(rv-rg))))
        cu,su=partition(ru,theta);cv,sv=partition(rv,theta)
        a=sum(max(0.,1-float(np.dot(u[e],gv[e]))) for e in edges)
        assert (su-sv)**2<=8*a+1e-11
        lhs=1-float(cu@cv); rhs=16*np.pi**2*a/theta**2
        assert lhs<=rhs+1e-11
        if rhs: maximum_ratio=max(maximum_ratio,lhs/rhs)
        if max(ru)<=theta: assert abs(cu[0]-1)<1e-14
        if cu[0]>1e-12: assert max(ru)<2*theta
    return dict(kind='complete_spatial_collar_smooth_chord_partition',side=side,
                touched_original_faces=len(words),complete_union_links=b,
                cardinality_bound=3*(side+2)**3,
                maximum_sensitivity_ratio=maximum_ratio,
                gauge_invariance_error=maximum_invariance_error,
                mollifier_scope='positive quadrature of specified C-infinity convolution; Lipschitz bound analytic')


def temporal_form_case(beta,beta_sp,theta):
    x,weights=radial_nodes(80); c,d,_=radial_kernel(beta,x)
    xy=np.outer(x,x); ab=np.outer(np.sqrt(1-x*x),np.sqrt(1-x*x));s=beta*ab
    threshold=(1-theta**2/2-xy)/ab
    fraction=np.empty_like(c)
    fraction[threshold<=-1]=1; fraction[threshold>=1]=0
    mid=(threshold>-1)&(threshold<1)
    fraction[mid]=-np.expm1(s[mid]*(threshold[mid]-1))/(-np.expm1(-2*s[mid]))
    good=c*fraction
    weight=np.sqrt(weights)*np.exp(-beta_sp*(1-x)/2)
    raw=weight[:,None]*c*weight[None,:]
    eigenvalues,eigenvectors=np.linalg.eigh(raw)
    T=raw/eigenvalues[-1]; h=eigenvectors[:,-1]
    if h.sum()<0: h=-h
    Tg=weight[:,None]*good*weight[None,:]/eigenvalues[-1]
    k=1-ratio(1,beta); temporal_error=float(np.linalg.norm(T-Tg,2))
    assert temporal_error<=2*k/theta**2+2e-12
    assert np.linalg.norm(Tg,2)<=1+1e-12
    chi=np.array([partition(np.array([np.sqrt(2*(1-u))]),theta)[0] for u in x]).T
    Tsp=sum(v[:,None]*T*v[None,:] for v in chi)
    loc=sum(v[:,None]*Tg*v[None,:] for v in chi)
    eps=float(np.linalg.norm(T-Tsp,2)); combined=float(np.linalg.norm(T-loc,2))
    assert combined<=eps+temporal_error+1e-12
    assert np.linalg.norm(loc,2)<=1+1e-12
    ledger=[]
    for r in (2,5,11):
        err=float(np.linalg.norm(np.linalg.matrix_power(T,r)-np.linalg.matrix_power(loc,r),2))
        assert err<=r*combined+2e-11
        ledger.append(dict(steps=r,error=err,bound=r*combined))
    # Actual absolute-transfer bands of this cubature, including its own vacuum.
    avals,avecs=np.linalg.eigh(np.eye(len(x))-T)
    dcut=.4; low=avecs[:,avals<=.04]; high=avecs[:,avals>dcut]
    worst=0.
    for psi in low.T:
        leak=sum(np.linalg.norm(high.T@(v*psi))**2 for v in chi)
        energy=float(psi@(np.eye(len(x))-T)@psi)
        assert leak<=(max(0.,energy)+eps)/dcut+2e-12
        worst=max(worst,float(leak))
    # Discharged finite-model local coercivity gives the exact noncommuting glue.
    E=np.outer(h,h); gap=max(0.,float(avals[1])); F=sum(v[:,None]*E*v[None,:] for v in chi)
    remainder=(np.eye(len(x))-T)-gap*(np.eye(len(x))-F)+eps*np.eye(len(x))
    assert np.linalg.eigvalsh(remainder)[0]>-2e-12
    return dict(kind='original_temporal_restriction_actual_Perron_and_form_ledger',
                beta=beta,beta_spatial=beta_sp,theta=theta,radial_nodes=len(x),
                temporal_operator_error=temporal_error,temporal_error_bound=2*k/theta**2,
                spatial_IMS_error=eps,combined_error=combined,
                retained_bad_spatial_sector=True,ledger=ledger,
                actual_absolute_band_localization_leak=worst,
                physical_gluing_min_eigenvalue=float(np.linalg.eigvalsh(remainder)[0]),
                scope='finite original radial cubature; no full Wilson band or actual RG rank claim')


def score_bound_case(M,R,epsilon):
    # Independent universal score inequality for arbitrary unit-quaternion frames.
    h=qexp(RNG.normal(size=(M,3))*.1); h[0]=[1,0,0,0]
    routes=qexp(RNG.normal(size=(M,M,3))*epsilon)
    routes_norm=np.linalg.norm(routes-np.array([1,0,0,0]),axis=-1)
    actual_max=float(routes_norm.max()); assert actual_max<=8*R*epsilon
    via=qmul(qmul(h[:,None,:],routes),qinv(h[None,:,:]))
    su=float(np.mean(1-via[:,:,0])); zero=qmul(h[:,None,:],qinv(h[None,:,:]))
    s0=float(np.mean(1-zero[:,:,0]))
    assert s0<=2*su+64*R*R*epsilon*epsilon+1e-14
    assert max(np.linalg.norm(h-[1,0,0,0],axis=-1))**2<=2*M*M*s0+1e-12
    return dict(kind='universal_noncommuting_anchored_frame_score_inequality',points=M,
                patch_radius=R,link_radius_parameter=epsilon,unframed_route_max=actual_max,
                original_score=su,zero_field_score=s0,
                selected_minimum_not_numerically_assumed=True)


def monitor_scale_case():
    values=[]
    for logbeta in (10.,20.,40.,80.):
        x=np.log(logbeta)
        log_error=-2*x*x
        # Log ratio error / the OLD e^(-2 beta) certificate.
        log_ratio=2*np.exp(logbeta)-2*x*x
        values.append(dict(log_beta=logbeta,log_monitor_error=log_error,
                           log_ratio_to_old_one_link_certificate=log_ratio))
    for L in (3,5,11,51,101):
        s=np.sin(np.pi/(2*L)); deficit=2*s*(np.sqrt(1+s*s)-s)
        assert deficit>=1/L
    return dict(kind='monitor_cost_and_actual_reference_clock',values=values,
                old_conditional_certificate_paid_by_delay=False,
                Nyquist_lower_checked=[3,5,11,51,101])


def run():
    cases=[tree_filling_case(r) for r in (1,2)]
    cases += [collar_sensitivity_case(s) for s in (1,2,4)]
    cases += [temporal_form_case(*args) for args in ((1.,.4,1.2),(4.,2.,1.1),(12.,3.,1.0))]
    cases += [score_bound_case(*args) for args in ((8,1,.03),(12,2,.02))]
    cases.append(monitor_scale_case())
    return dict(status='PASS',high_level_checks=len(cases),cases=cases,
                complete_original_collar_retained=True,large_spatial_histories_discarded=False,
                actual_minimizing_branch_certificate_analytical=True,
                physical_RG_observation_angle_proved=False,continuum_mass_gap_proved=False)

if __name__=='__main__':
    result=run();path=ROOT/'tmp/ym-collective-uv-coercivity-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],diagnostic=str(path))))
