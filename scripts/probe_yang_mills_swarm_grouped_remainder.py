#!/usr/bin/env python3
"""Finite-momentum grouped Wilson identity and conditional remainder checks.

Keeps the missing gauge momentum, moving-constant density, and exact
double-soft terms. No full periodic physical spectrum is identified.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT, PERMS, real_fourth_moment
from probe_yang_mills_swarm_interacting_remainder import modes, contracted_vertex, vertex, PAIRS
from probe_yang_mills_swarm_grouped_cancellation import (
    word, covariance_jets, local_quartic, temporal_square, quotient_metric)


def local_quartic_single(data, kind):
    rho = math.exp(-2*float(np.min(data['f'][1:])))
    result = 0.
    for axis in (PAIRS if kind == 'u' else range(3)):
        W = word(data, kind, axis)
        G = covariance_jets(data, W, W).mean(axis=1)
        G[1:3] = 0
        result -= data['N']*float(real_fourth_moment(G.real[:, None])[3, 0])/(6*rho)
    return result


def spatial_parts(data):
    theta = float(np.min(data['f'][1:])); single = 0.; multiple = 0.
    for ik in np.flatnonzero(data['soft']):
        ir, C = contracted_vertex(data, ik)
        count = 1+data['soft'].astype(int)+data['soft'][ir].astype(int)
        keep = (np.arange(data['N']) != 0) & (ir != 0)
        energy = theta+data['f'][keep]+data['f'][ir[keep]]
        plus = 1/np.tanh(energy/2)
        minus = 1/np.tanh((energy-2*theta)/2)
        single -= float(np.sum(C[keep]*(plus+minus)))/(data['m']*data['N'])
        multiple -= float(np.sum(C[keep]*(count[keep]-1)*minus))/(data['m']*data['N'])
    return single, multiple


def scalar_temporal_group(data):
    n, N = data['n'], data['N']; soft = np.flatnonzero(data['soft'])
    delta = float(data['lam'][soft[0]]); sigstar = float(data['sigma'][soft[0]])
    c = 1+delta/2; total = 0.; hard = 0.
    for ik in soft:
        shifted = data['index'][tuple(((data['points']+data['points'][ik]) % n).T)]
        keep = (np.arange(N) != 0) & (shifted != 0)
        p = data['p'][keep]; lam = data['lam'][keep]; shifted_lam = data['lam'][shifted[keep]]
        sigma = data['sigma'][keep]; shifted_sigma = data['sigma'][shifted[keep]]
        q = np.exp(-data['f'][keep]); shifted_q = np.exp(-data['f'][shifted[keep]])
        axis = int(np.flatnonzero(data['points'][ik])[0])
        for mu in range(3):
            if mu == axis:
                continue
            u = 4*np.sin(p[:, mu]/2)**2; H = 4-u
            contraction = ((1+c)*u*H/(lam*shifted_lam)
                +H/lam*(1-u/shifted_lam)*shifted_sigma*(1-c*shifted_q)
                +H/shifted_lam*(1-u/lam)*sigma*(1-c*q))
            total += float(contraction.sum())
            hard += float(np.sum(H*shifted_sigma*(c*(shifted_lam-u)+
                                            delta*(1-u/shifted_lam))/lam))
    temporal_single = -4*sigstar*total/(data['m']*N)
    lam = data['lam'][1:]; sigma = data['sigma'][1:]
    Q4 = (19-3*c)/2-36*c/lam-((5-3*c)*lam+2*delta)*sigma
    temporal_quartic_single = -4*sigstar*float(Q4.sum())/(9*N)
    quartic_hard = float(np.sum(((5-3*c)*lam+2*delta)*sigma))/(9*N)
    missing = 16*sigstar*c/(N*delta)
    finite_scalar = delta/4+(5/6-c/2)/N
    grouped = missing+4*sigstar*(finite_scalar+hard/(data['m']*N)+quartic_hard)
    if n == 2:
        double = -.125
    else:
        double = -8*(5-delta)/(N*delta*(4-delta))
    # Independent finite soft-pair gauge sum, including the exactly absent
    # zero momentum. This also handles n2 without a singular denominator.
    pair_sum = 0.
    for ik in soft:
        for il in soft:
            point = (-data['points'][ik]-data['points'][il]) % n
            ip = data['index'][tuple(point)]
            if ip == 0:
                continue
            for mu in range(3):
                pair_sum += (data['P'][ik, mu, mu].real*data['P'][il, mu, mu].real*
                             abs(1+np.exp(1j*data['p'][ip, mu]))**2/data['lam'][ip])
    pair_double = -2*pair_sum/(data['m']*N)
    assert abs(double-pair_double) < 2e-12
    return dict(delta=delta, sigma_star=sigstar, c=c,
        temporal_cubic_single=temporal_single, temporal_quartic_single=temporal_quartic_single,
        temporal_cubic_double=double, independent_soft_pair_double=pair_double,
        missing_gauge_momentum_term=missing, finite_scalar=finite_scalar,
        hard_shifted_average=hard/(data['m']*N), temporal_quartic_hard_average=quartic_hard,
        grouped_temporal_plus_gauge_Jacobian=grouped)


def finite_reconstruction(n, check_fft=True):
    data = modes(n); group = scalar_temporal_group(data)
    s3_single, s3_multiple = spatial_parts(data)
    s4_single = local_quartic_single(data, 'u')
    s4_full = local_quartic(data, 'u'); t4_full = local_quartic(data, 'temporal')
    t4_single_independent = local_quartic_single(data, 'temporal')
    quartic_error = abs(t4_single_independent-group['temporal_quartic_single'])
    assert quartic_error < 3e-10
    fft_errors = None
    if check_fft:
        t3_full, t3_single, _ = temporal_square(data)
        fft_errors = dict(single_error=abs(t3_single-group['temporal_cubic_single']),
            double_error=abs(t3_full-t3_single-group['temporal_cubic_double']))
        assert max(fft_errors.values()) < 3e-10
    else:
        t3_full = group['temporal_cubic_single']+group['temporal_cubic_double']
    jac = quotient_metric(data)
    half_relation = 20*group['sigma_star']/(3*data['N'])
    half_relation_error = abs(group['missing_gauge_momentum_term']-
                              jac['moving_constant_extra_coefficient']/2-half_relation)
    assert half_relation_error < 3e-12
    direct = s3_single+s3_multiple+s4_full+t4_full+t3_full+jac['coefficient']
    double4 = s4_full-s4_single+t4_full-group['temporal_quartic_single']
    grouped = (jac['moving_constant_extra_coefficient']+
        group['grouped_temporal_plus_gauge_Jacobian']+s3_single+s4_single+
        s3_multiple+double4+group['temporal_cubic_double'])
    identity_error = abs(direct-grouped)
    assert identity_error < 3e-10
    lam = data['lam'][1:]; p = data['p'][1:]; sigma = data['sigma'][1:]
    second = -(lam+2)/(lam*(lam+4))**1.5
    laplacian = (6-lam)*sigma+4*np.sum(np.sin(p)**2, axis=1)*second
    leading = 4*group['sigma_star']*(4/3)*float(laplacian.sum())/data['N']
    remainder = grouped-jac['moving_constant_extra_coefficient']-group['missing_gauge_momentum_term']
    return dict(side=n, conditional_cluster_form=grouped,
        moving_constant_term=jac['moving_constant_extra_coefficient'],
        missing_gauge_momentum_term=group['missing_gauge_momentum_term'],
        missing_minus_half_moving=half_relation,
        missing_half_moving_identity_error=half_relation_error,
        exact_grouped_remainder=remainder, lattice_divergence_contribution=leading,
        normalized_remainder=n*remainder/(1+math.log(n)),
        spatial_multiple_soft_term=s3_multiple, quartic_double_source_term=double4,
        temporal_double_soft_term=group['temporal_cubic_double'],
        finite_group_identity_error=identity_error, original_temporal_quartic_error=quartic_error,
        original_FFT_temporal_errors=fft_errors, scalar_group=group)


def symbol(p):
    p = np.asarray(p); d = 1-np.exp(1j*p); lam = float(np.vdot(d, d).real)
    P = np.eye(3)-np.outer(d, d.conj())/lam
    sigma = 1/math.sqrt(lam*(lam+4)); f = 2*math.asinh(math.sqrt(lam)/2)
    return lam, P, sigma, f


def temporal_covariance(mu, p):
    lam, P, sigma, f = symbol(p)
    z = np.array([1., -np.exp(1j*p[mu]), -np.exp(1j*p[mu])])
    u = np.array([0., 0., -1.]); v = np.array([1., 1., 0.])
    return (np.outer(z, z.conj())/lam+sigma*P[mu, mu].real*
        (np.outer(u,u)+np.outer(v,v)+math.exp(-f)*(np.outer(u,v)+np.outer(v,u))))


def cofactor_source(S, G, H):
    value = 0j
    for perm, sign in PERMS:
        for a in range(3):
            b, c = [x for x in range(3) if x != a]
            value += sign*S[a,perm[a]]*(G[b,perm[b]]*H[c,perm[c]]+
                                        H[b,perm[b]]*G[c,perm[c]])/2
    return float(value.real)


def original_vertex_checks():
    rows=[];rng=np.random.default_rng(2026111670)
    for case in range(48):
        axis=case%3;mu=(axis+1+case//3%2)%3
        s=rng.uniform(.03,.6);k=np.eye(3)[axis]*s
        p=rng.uniform(-math.pi,math.pi,3);q=-p-k
        lam,P,sigma,f=symbol(p);other,_,sp,fp=symbol(q)
        delta=4*math.sin(s/2)**2;c=1+delta/2
        S=np.array([[1.,1.,-c],[1.,1.,-c],[-c,-c,1.]])
        original=cofactor_source(S,temporal_covariance(mu,p),temporal_covariance(mu,q))
        u=4*math.sin(p[mu]/2)**2;H=4-u
        exact=((1+c)*u*H/(lam*other)+H/lam*(1-u/other)*sp*(1-c*math.exp(-fp))+
               H/other*(1-u/lam)*sigma*(1-c*math.exp(-f)))
        error=abs(original-exact)
        assert error<3e-11
        bare=u*H/(lam*other)+(c*H/2)*(1/lam+1/other)
        hard=H/lam*(1-u/other)*(c*other/2+delta/2)*sp
        hard+=H/other*(1-u/lam)*(c*lam/2+delta/2)*sigma
        grouped_error=abs(exact-bare+hard)
        assert grouped_error<3e-11
        rows.append(dict(case=case,axis=axis,orientation=mu,external_angle=s,
            original_determinant_response_error=error,finite_bare_gauge_identity_error=grouped_error))
    return rows


def spatial_loop(axis,s,p,theta):
    k=np.eye(3)[axis]*s;r=-p-k
    lam,P,sigma,f=symbol(p);lr,Pr,sr,fr=symbol(r)
    Pi=np.eye(3)-np.outer(np.eye(3)[axis],np.eye(3)[axis])
    T=vertex(k,p[None],r[None])[0]
    T=np.einsum('ijk,ia,jb,kc->abc',T,Pi,P,Pr)
    energy=f+fr
    return float(np.sum(abs(T)**2))*sigma*sr*(1/math.tanh((energy+theta)/2)+
                                             1/math.tanh((energy-theta)/2))


def hard_loop(axis,mu,s,p,delta):
    shifted=p+np.eye(3)[axis]*s
    lam,_,_,_=symbol(p);other,_,sigma,_=symbol(shifted)
    u=4*math.sin(p[mu]/2)**2;H=4-u;c=1+delta/2
    return H*sigma*(c*(other-u)+delta*(1-u/other))/lam


def infrared_difference_checks():
    rows=[];rng=np.random.default_rng(2026111671)
    for radius in (1.,.3,.1,.03,.01):
        for axis in range(3):
            direction=rng.normal(size=3);direction/=np.linalg.norm(direction)
            p=radius*direction;a=math.sqrt(symbol(p)[0]);h=a/32
            delta=4*math.sin(h/2)**2;theta=2*math.asinh(math.sqrt(delta)/2)
            base=spatial_loop(axis,0,p,0)
            shifted=(spatial_loop(axis,h,p,theta)+spatial_loop(axis,-h,p,theta))/2
            mu=(axis+1)%3
            hard_base=hard_loop(axis,mu,0,p,0)
            hard_shifted=(hard_loop(axis,mu,h,p,delta)+hard_loop(axis,mu,-h,p,delta))/2
            scaled_spatial=abs(shifted-base)*a**3/h**2
            scaled_hard=abs(hard_shifted-hard_base)*a**3/h**2
            assert scaled_spatial<1e8 and scaled_hard<1e8
            rows.append(dict(radius=radius,axis=axis,
                scaled_spatial_cubic_symmetric_difference=scaled_spatial,
                scaled_grouped_hard_symmetric_difference=scaled_hard))
    return rows


def main():
    with threadpool_limits(limits=1):
        vertices=original_vertex_checks();infrared=infrared_difference_checks()
        finite=[]
        for n in (2,3,4,8,16,32,64):
            row=finite_reconstruction(n,check_fft=(n<=16));finite.append(row)
            print(json.dumps(dict(side=n,coefficient=row['conditional_cluster_form'],
                moving=row['moving_constant_term'],missing=row['missing_gauge_momentum_term'],
                remainder=row['exact_grouped_remainder'])),flush=True)
    out=dict(status='PASS',original_finite_momentum_vertex_checks=vertices,
        infrared_symmetric_difference_checks=infrared,finite_grouped_reconstructions=finite,
        analytic_conditional_coefficient_limit=3/math.pi**3,
        missing_gauge_mode_limit=1/math.pi**3,
        moving_constant_limit=2/math.pi**3,
        conditional_remainder_order='O((1+log n)/n), analytically derived; not fitted',
        full_periodic_physical_spectrum_identified=False,
        uniform_finite_beta_transfer_remainder_proved=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-grouped-remainder-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(vertices),len(infrared),len(finite)])))


if __name__=='__main__':
    main()
