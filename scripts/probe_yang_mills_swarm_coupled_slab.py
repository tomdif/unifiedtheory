#!/usr/bin/env python3
"""Original Wilson slab with nine integrated relative constant increments.

The first model uses the fixed central logarithmic slice and fixes its
constant midpoint to zero. Hard Gaussian/radial states remain variable.
This is a local test-matrix-element coefficient, not a physical spectrum.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT, real_fourth_moment, detjet, direct_entry
from probe_yang_mills_swarm_interacting_remainder import modes, PAIRS, cubic_real
from probe_yang_mills_swarm_grouped_cancellation import word, covariance_jets, coefficient


def restored_covariance_jets(data, left, right, variance=1.):
    out = covariance_jets(data, left, right)
    # u(0)=-c/2 and v(0)=c/2, with all nine c components integrated.
    L = left[0, :, :3]-left[0, :, 3:6]
    R = right[0, :, :3]-right[0, :, 3:6]
    out[0, 0] += (variance/4)*(L@R.conj().T)
    return out


def word_list(data):
    return [(kind, axis, .5 if kind != 'temporal' else 1., word(data, kind, axis))
            for kind in ('u', 'v', 'temporal')
            for axis in (PAIRS if kind != 'temporal' else range(3))]


def direct_soft_change(data, variance=1.):
    n, N = data['n'], data['N']
    rho = math.exp(-2*float(np.min(data['f'][1:])))
    words = word_list(data)
    quartic = dict(u=0., v=0., temporal=0.)
    cubic = dict(spatial_spatial=0., spatial_temporal=0., temporal_temporal=0.)
    reality = 0.
    for kind, axis, weight, W in words:
        old = covariance_jets(data, W, W).mean(axis=1)
        new = restored_covariance_jets(data, W, W, variance).mean(axis=1)
        value = (real_fourth_moment(new.real[:, None])-real_fourth_moment(old.real[:, None]))[3, 0]
        quartic[kind] -= weight*N*float(value)/(6*rho)
    for i, (kind, axis, weight, W) in enumerate(words):
        L = W[:, :3]+W[:, 1:]
        for j in range(i, len(words)):
            kind2, axis2, weight2, W2 = words[j]
            R = W2[:, :3]+W2[:, 1:]
            old = covariance_jets(data, L, R)
            new = restored_covariance_jets(data, L, R, variance)
            old = np.fft.ifftn(old.reshape(4, n, n, n, 3, 3), axes=(1,2,3)).reshape(4, N, 3, 3)
            new = np.fft.ifftn(new.reshape(4, n, n, n, 3, 3), axes=(1,2,3)).reshape(4, N, 3, 3)
            reality = max(reality, float(np.max(abs(old.imag))), float(np.max(abs(new.imag))))
            value = float((detjet(new.real)-detjet(old.real))[3].sum())
            key = ('temporal_temporal' if kind == kind2 == 'temporal' else
                   'spatial_temporal' if 'temporal' in (kind, kind2) else 'spatial_spatial')
            cubic[key] -= (1 if i == j else 2)*weight*weight2*N*value/(2*rho)
    return dict(quartic=quartic, cubic_square=cubic,
                original_word_soft_change=sum(quartic.values())+sum(cubic.values()),
                covariance_reality_error=reality)


def closed_coefficients(n):
    delta = 4*math.sin(math.pi/n)**2
    sigma = 1/math.sqrt(delta*(delta+4))
    q = math.exp(-2*math.asinh(math.sqrt(delta)/2))
    N = n**3
    spatial_quartic = sigma/N*(8-7*delta/3)
    temporal_quartic = 4*sigma/(3*N)*(delta-1)
    spatial_cubic = -sigma*q*delta*(4-delta)/N
    temporal_cubic = -4*sigma*(4+delta)/(N*delta)
    Delta_J = 4*sigma/N*(2/3+8/delta)
    E = sigma/N*(4-delta)*q*(2-q)
    assert 0 <= E <= 1/(2*n*n)+1e-15
    return dict(spatial_quartic=spatial_quartic, temporal_quartic=temporal_quartic,
        spatial_cubic_square=spatial_cubic, temporal_cubic_square=temporal_cubic,
        spatial_temporal_cross=0.,
        original_word_soft_change=spatial_quartic+temporal_quartic+spatial_cubic+temporal_cubic,
        Delta_J=Delta_J, finite_remainder=E, remainder_upper=1/(2*n*n))


def run(n):
    data = modes(n)
    old = coefficient(n)
    new = direct_soft_change(data)
    delta = old['quotient_Jacobian']['moving_constant_extra_coefficient']
    lam = float(data['lam'][np.flatnonzero(data['soft'])[0]])
    sigma = float(data['sigma'][np.flatnonzero(data['soft'])[0]])
    B = 16*sigma*(1+lam/2)/(n**3*lam)
    total = old['conditional_hard_cluster_form']-delta+new['original_word_soft_change']
    exact = closed_coefficients(n)
    errors = dict(spatial_quartic=abs(new['quartic']['u']+new['quartic']['v']-exact['spatial_quartic']),
        temporal_quartic=abs(new['quartic']['temporal']-exact['temporal_quartic']),
        spatial_cubic=abs(new['cubic_square']['spatial_spatial']-exact['spatial_cubic_square']),
        temporal_cubic=abs(new['cubic_square']['temporal_temporal']-exact['temporal_cubic_square']),
        mixed_cubic=abs(new['cubic_square']['spatial_temporal']),
        matched_identity=abs(total-old['conditional_hard_cluster_form']+1.5*delta-exact['finite_remainder']))
    assert max(errors.values()) < 2e-11
    return dict(side=n, frozen_conditional=old['conditional_hard_cluster_form'],
        moving_density_extra=delta, missing_mode_B=B, **new,
        fixed_log_midpoint_restored_form=total,
        restored_change_plus_B=new['original_word_soft_change']+B,
        exact_closed_coefficients=exact, original_word_formula_errors=errors)


def dense_slab_case(n):
    """Independent real scalar modes, with three constant noises per color."""
    N = n**3
    points = np.indices((n,n,n)).reshape(3,-1).T
    index = np.arange(N).reshape(n,n,n)
    D = np.zeros((3*N,N)); curl = np.zeros((3*N,3*N)); faces=[]; target=[]
    source=np.repeat(np.arange(N),3)
    for x,point in enumerate(points):
        for mu in range(3):
            neighbor=point.copy();neighbor[mu]=(neighbor[mu]+1)%n
            y=index[tuple(neighbor)];target.append(y)
            D[3*x+mu,x]+=1;D[3*x+mu,y]-=1
        for j,(mu,nu) in enumerate(PAIRS):
            xm=point.copy();xm[mu]=(xm[mu]+1)%n
            xn=point.copy();xn[nu]=(xn[nu]+1)%n
            face=[3*x+mu,3*index[tuple(xm)]+nu,3*index[tuple(xn)]+mu,3*x+nu]
            faces.append(face);curl[3*x+j,face]+=[1,1,-1,-1]
    faces=np.array(faces);target=np.array(target)
    Q=linalg.null_space(np.column_stack((D[:,1:],np.tile(np.eye(3),(N,1)))).T)
    lam,U=linalg.eigh(Q.T@curl.T@curl@Q);Q=Q@U
    q=np.exp(-2*np.arcsinh(np.sqrt(lam)/2));sigma=1/(2*np.sqrt(lam+lam*lam/4))
    r=len(lam);m=int(np.count_nonzero(abs(lam-lam[0])<1e-11))
    W=linalg.null_space(np.ones((1,N)));ev,U=linalg.eigh(W.T@D.T@D@W)
    gauge=W@(U/np.sqrt(ev))@U.T
    dimension=2*r+N-1+3
    u=np.zeros((3*N,dimension));v=u.copy();z=np.zeros((N,dimension))
    u[:,:r]=Q*np.sqrt(sigma)
    v[:,:r]=Q*(q*np.sqrt(sigma));v[:,r:2*r]=Q*np.sqrt(q)
    z[:,2*r:2*r+N-1]=gauge
    signs=np.array([1,1,-1,-1]);S=np.eye(m)/math.sqrt(m)
    values=[]
    for restored in (False,True):
        if restored:
            constant=np.tile(np.eye(3),(N,1))/(2*math.sqrt(N))
            u[:,-3:]=-constant;v[:,-3:]=constant
        words=np.concatenate((u[faces]*signs[None,:,None],v[faces]*signs[None,:,None],
            np.stack((z[source],v,-z[target],-u),axis=1)))
        weights=np.r_[np.full(6*N,.5),np.ones(3*N)]
        data=dict(r=r,m=m,q=q,sigma=sigma,words=words,weights=weights,
            triples=words[:,:3]+words[:,1:],fields=np.zeros((0,dimension)),haar=np.zeros(0))
        values.append(direct_entry(S,S,data))
    difference=values[1]-values[0];exact=closed_coefficients(n)
    cubic_error=abs(difference[0]-exact['spatial_cubic_square']-exact['temporal_cubic_square'])
    quartic_error=abs(difference[1]-exact['spatial_quartic']-exact['temporal_quartic'])
    assert max(cubic_error,quartic_error)<2e-11
    return dict(side=n, real_slab_cubic_change=float(difference[0]),
        real_slab_quartic_change=float(difference[1]),
        cubic_formula_error=float(cubic_error),quartic_formula_error=float(quartic_error))


def original_cubic_cases():
    rng=np.random.default_rng(2026111801);rows=[]
    for n in (2,3,4):
        data=modes(n);N=n**3
        for trial in range(3):
            fields=[]
            for _ in range(2):
                raw=rng.normal(size=(n,n,n,3,3))
                A=np.fft.fftn(raw,axes=(0,1,2),norm='ortho').reshape(N,3,3)
                A=np.einsum('nij,nja->nia',data['P'],A)
                fields.append(np.fft.ifftn(A.reshape(n,n,n,3,3),axes=(0,1,2),norm='ortho').real)
            u,v=fields;c=rng.normal(size=(3,3));z=rng.normal(size=(n,n,n,3));z-=z.mean(axis=(0,1,2))
            def current(A):
                F=np.fft.fftn(A,axes=(0,1,2),norm='ortho').reshape(N,3,3)
                result=np.zeros((3,3))
                for color in range(3):
                    b,d=(color+1)%3,(color+2)%3
                    pair=np.sum(F[:,:,b]*F[:,:,d].conj(),axis=1)
                    result[:,color]=(-4j*np.sin(data['p']).T@pair).real
                return result
            predicted_spatial=float(np.sum(c*(current(v)-current(u))))/(4*math.sqrt(N))
            def temporal(U,V):
                total=0.
                for mu in range(3):
                    a=z;b=V[...,mu,:];cc=-np.roll(z,-1,axis=mu);d=-U[...,mu,:]
                    total+=float(np.sum((a+b)*np.cross(b+cc,cc+d)))
                return total
            predicted_temporal=0.
            for mu in range(3):
                predicted_temporal+=float(np.sum(c[mu]*np.cross(z+np.roll(z,-1,axis=mu),u[...,mu,:]+v[...,mu,:])))/(2*math.sqrt(N))
            errors=[]
            for t in (-.7,.4,1.2):
                um=u-t*c/(2*math.sqrt(N));vp=v+t*c/(2*math.sqrt(N))
                actual_spatial=.5*(cubic_real(um)+cubic_real(vp)-cubic_real(u)-cubic_real(v))
                actual_temporal=temporal(um,vp)-temporal(u,v)
                errors.append(max(abs(actual_spatial-t*predicted_spatial),abs(actual_temporal-t*predicted_temporal)))
            assert max(errors)<3e-11
            rows.append(dict(side=n,trial=trial,original_word_constant_current_error=max(errors)))
    return rows


def soft_test_cases():
    rows=[]
    for n in (2,4,16):
        exact=closed_coefficients(n)
        for beta in (10.,100.,1000.):
            omega=2.;eps=beta**(-1/3)/n
            variance=1/(1+omega*eps/2)
            correction=(1-variance)*(exact['Delta_J']/2-exact['finite_remainder'])
            bound=omega*eps/12
            assert 0<=correction<=bound+1e-14
            rows.append(dict(side=n,beta=beta,quartic_soft_energy_scale=eps,
                normalized_soft_increment_variance=variance,
                coefficient_fractional_correction=correction,
                coefficient_correction_upper=bound,
                energy_correction=correction/beta,
                energy_correction_upper=omega/(12*n*beta**(4/3))))
    return rows


def moving_chart_jet_cases():
    from probe_yang_mills_swarm_nonflat_measure import model, real_covariance
    from probe_yang_mills_swarm_soft_propagation import transition, gauge_fix
    from probe_yang_mills_flat_quotient_geometry import constant_symbols
    from probe_yang_mills_linearized_blocking import qexp,qmul
    from check_yang_mills_transverse_jacobian import cross
    rng=np.random.default_rng(2026111802);rows=[]
    for n in (2,3):
        data=model(n,[0.,0.,0.]);N=n**3;Q=data['Q'];r=Q.shape[1]
        covariance=Q.T@real_covariance(data)@Q
        ev,U=linalg.eigh(covariance);soft=U[:,abs(ev-ev[-1])<1e-11];Psoft=soft@soft.T
        for trial in range(3):
            u=rng.normal(size=r);u/=np.linalg.norm(u)
            c=rng.normal(size=9);c/=np.linalg.norm(c)
            A=(Q@u).reshape(N,3,3);qmat=transition(data,A)['q']
            C=linalg.block_diag(*[cross(x) for x in np.tile(c.reshape(3,3)/math.sqrt(N),(N,1,1)).reshape(-1,3)])
            rotation=Q.T@C@Q
            def values(g):
                chart=constant_symbols(n,g*c.reshape(3,3)/math.sqrt(N))
                Fourier=np.fft.fftn(Q.reshape(n,n,n,9,r),axes=(0,1,2),norm='ortho').reshape(N,9,r)
                projected=np.einsum('nij,njk->nik',chart['P'],Fourier)
                projected=np.fft.ifftn(projected.reshape(n,n,n,9,r),axes=(0,1,2),norm='ortho').real.reshape(9*N,r)
                gram=Q.T@projected;ev,vec=linalg.eigh(gram)
                frame=projected@(vec/np.sqrt(ev))@vec.T
                moved=(g*frame@u).reshape(N,3,3)
                links=qmul(qexp(chart['angles'])[None],qexp(moved))
                logs=gauge_fix(data,links).ravel()
                return data['Z'].T@logs,Q.T@logs
            estimates=[]
            for g in (.04,.02):
                plus,minus=values(g),values(-g)
                soft3=((plus[0]-minus[0])/(2*g)-c)/(g*g)
                hard2=(plus[1]+minus[1])/(2*g*g)
                estimates.append((soft3,hard2))
            soft3=(4*estimates[1][0]-estimates[0][0])/3
            hard2=(4*estimates[1][1]-estimates[0][1])/3
            soft_error=float(np.max(abs(soft3+qmat@c)))
            hard_error=float(np.max(abs(hard2-rotation@u)))
            vacuum_error=float(np.max(abs(rotation@covariance-covariance@rotation)))
            radial_error=float(np.max(abs(rotation@Psoft-Psoft@rotation)))
            assert max(soft_error,hard_error)<3e-8 and max(vacuum_error,radial_error)<3e-12
            rows.append(dict(side=n,trial=trial,original_chart_soft_cubic_jet_error=soft_error,
                original_chart_hard_quadratic_jet_error=hard_error,
                Gaussian_rotation_commutator_error=vacuum_error,
                radial_rotation_commutator_error=radial_error))
    return rows


if __name__ == '__main__':
    with threadpool_limits(limits=1):
        rows = [run(n) for n in (2,3,4,8,16,32)]
        dense=[dense_slab_case(n) for n in (2,3)]
        raw=original_cubic_cases()
        soft=soft_test_cases()
        chart=moving_chart_jet_cases()
    result = dict(status='PASS', rows=rows, independent_real_slabs=dense,
        original_cubic_words=raw, normalized_quartic_scale_soft_tests=soft,
        moving_chart_original_quaternion_jets=chart,
        high_level_checks=len(rows)+len(dense)+len(raw)+len(soft)+len(chart),
        limitations=['Fixed central midpoint and specified central Gaussian/radial tests.',
                    'Equality of the moving and fixed-log midpoint coefficients uses the stated coordinate Ward identity.',
                    'Not the background-dependent dressed vacuum, full physical spectrum, or a uniform nonlinear remainder.'])
    path = ROOT/'tmp/ym-swarm-coupled-slab-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
