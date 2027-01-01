#!/usr/bin/env python3
"""Finite-matrix diagnostics for noncircular retained-spectrum certificates.

Floating-point tests audit formulas; they are not interval certificates for
continuous Yang--Mills. Cubature tail inputs are independently bounded by
Frobenius norms, not imported from a continuous smoothing theorem or a
numerically known Perron state.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def blocks(K,F):
    Q=linalg.null_space(F.T)
    C=F.T@K@F;B=F.T@K@Q;D=Q.T@K@Q
    W=F.T@(K@K)@F;M0=W-C@C
    assert np.max(abs(M0-B@B.T))<2e-12
    return Q,C,B,D,W,M0


def moments(B,D,m):
    result=[];power=np.eye(len(D))
    for _ in range(m+1):
        result.append(B@power@B.T);power=power@D
    return result


def scalar_majorant(c,d,b):
    return .5*(c+d+math.sqrt((c-d)**2+4*b*b))


def spectral_test(K,F,p0,p2,d,b,m):
    Q,C,B,D,W,M0=blocks(K,F);r=len(C)
    M=moments(B,D,2*m)
    def truncated(p):
        answer=p*np.eye(r)-C
        for k in range(m):answer=answer-M[k]/p**(k+1)
        return (answer+answer.T)/2
    errors=[];counts=[]
    for p in (p0,p2):
        Fm=truncated(p);epsilon=b*b*(d/p)**m/(p-d)
        exact=p*np.eye(r)-C-B@linalg.solve(p*np.eye(len(D))-D,B.T,assume_a='pos')
        lower_min=float(linalg.eigvalsh(exact-Fm+epsilon*np.eye(r))[0])
        upper_min=float(linalg.eigvalsh(Fm-exact)[0])
        assert lower_min>-4e-12 and upper_min>-4e-12
        actual_count=int(np.sum(linalg.eigvalsh(K)>p))
        schur_count=int(np.sum(linalg.eigvalsh(exact)<0))
        assert actual_count==schur_count
        errors.append(epsilon);counts.append(actual_count)
    eval0,evec0=linalg.eigh(truncated(p0));lower2=truncated(p2)-errors[1]*np.eye(r)
    second=float(linalg.eigvalsh(lower2)[1]) if r>1 else math.inf
    assert eval0[0]<0 and second>0
    eigen=linalg.eigvalsh(K)[::-1]
    assert eigen[0]>p0 and eigen[1]<p2
    # Explicit finite word trial, with residual and normalization computed
    # independently both in full space and from retained moments.
    u=evec0[:,0];Y=np.zeros((len(D),r));power=np.eye(len(D))
    for k in range(m):Y+=power@B.T/p0**(k+1);power=power@D
    z=F@u+Q@(Y@u);norm2=float(z@z)
    predicted_norm=1.
    for i in range(m):
        for j in range(m):predicted_norm+=float(u@M[i+j]@u)/p0**(i+j+2)
    residual=float(np.linalg.norm((p0*np.eye(len(K))-K)@z)**2)
    predicted_residual=float(np.linalg.norm(truncated(p0)@u)**2+u@M[2*m]@u/p0**(2*m))
    assert abs(norm2-predicted_norm)<3e-11
    assert abs(residual-predicted_residual)<3e-11
    v=z/math.sqrt(norm2);rayleigh=float(v@K@v)
    variance=float(np.linalg.norm(K@v-rayleigh*v)**2)
    assert rayleigh>p0
    temple=rayleigh+variance/(rayleigh-p2)
    assert eigen[0]<=temple+3e-11
    h=linalg.eigh(K)[1][:,-1]
    angle=max(0.,1-float(h@v)**2)
    assert angle<=variance/(rayleigh-p2)**2+3e-10
    return dict(memory_depth=m,p0=p0,p2=p2,positive_lower_second_eigenvalue=second,
        negative_upper_first_eigenvalue=float(eval0[0]),tail_at_p2=errors[1],
        verified_model_spectral_counts=counts,actual_top=eigen[0],actual_second=eigen[1],
        certified_log_gap=math.log(p0/p2),actual_log_gap=math.log(eigen[0]/eigen[1]),
        finite_trial_rayleigh=rayleigh,finite_trial_variance=variance,Temple_upper=temple,
        trial_angle_squared=angle,norm_identity_error=abs(norm2-predicted_norm),
        residual_identity_error=abs(residual-predicted_residual))


def hidden_vacuum_case(delta):
    h=np.ones(4)/2;v=np.array([1.,1.,-1.,-1.])/2
    w=np.array([1.,-1.,0.,0.])/math.sqrt(2);z=np.array([0.,0.,1.,-1.])/math.sqrt(2)
    K=np.outer(h,h)+(1-delta)*np.outer(v,v)+.2*(np.outer(w,w)+np.outer(z,z))
    assert K.min()>0
    F=np.column_stack((math.cos(.2)*h+math.sin(.2)*w,math.cos(.25)*v+math.sin(.25)*z))
    Q,C,B,D,W,M0=blocks(K,F)
    # Fixed explicit model bounds: ||QK||<=.6 and ||Qh||²<=.06,
    # justified directly by the displayed two-plane construction.
    rho=.6;eta=.06;c0=float(linalg.eigvalsh(C)[-1]);U=c0/(1-eta);d=rho*U
    b=float(linalg.svdvals(B)[0]);p0=1-delta/4;p2=1-3*delta/4
    assert d<p2 and float(linalg.svdvals(Q.T@K)[0])<=rho
    m=0
    while b*b*(d/p2)**m/(p2-d)>delta/100:m+=1
    row=spectral_test(K,F,p0,p2,d,b,m)
    row.update(model='strict_positive_hidden_vacuum',delta=delta,raw_Galerkin_top=c0,
        raw_Galerkin_top_below_actual_excitation=c0<1-delta,
        normalization_upper=U,tail_inputs='Explicit fixed rho=.6, eta=.06 from model two-plane angles, not Perron oracle.')
    # Noncommuting compressed-power recursion checked independently.
    X=[F.T@np.linalg.matrix_power(K,j)@F for j in range(7)]
    direct=moments(B,D,4);recovered=[]
    for k in range(5):
        val=X[k+2]-C@X[k+1]
        for j in range(k):val-=recovered[j]@X[k-j]
        recovered.append(val)
    row['raw_moment_recursion_error']=max(float(np.max(abs(a-b))) for a,b in zip(direct,recovered))
    assert row['raw_moment_recursion_error']<2e-12
    return row


def random_case(seed):
    rng=np.random.default_rng(seed);n=9;r=4
    eigen=np.array([1.,.7,.55,.4,.2,.15,.1,.07,.02])
    O=linalg.qr(rng.normal(size=(n,n)))[0];K=(O*eigen)@O.T
    skew=rng.normal(size=(n,n));skew=.03*(skew-skew.T)
    F=O@linalg.expm(skew)[:,:r]
    Q,C,B,D,W,M0=blocks(K,F);d=float(linalg.eigvalsh(D)[-1])+1e-10
    b=float(linalg.svdvals(B)[0])+1e-10
    row=spectral_test(K,F,.9,.8,d,b,5)
    # Validate matrix-error bracket with explicit norm-bounded perturbations.
    EC=rng.normal(size=C.shape);EC=(EC+EC.T)/2;EC*=1e-7/linalg.norm(EC,2)
    EW=rng.normal(size=W.shape);EW=(EW+EW.T)/2;EW*=2e-7/linalg.norm(EW,2)
    Chat=C+EC;What=W+EW;Mhat=What-Chat@Chat
    errM=2e-7+1e-7*(2*linalg.norm(Chat,2)+1e-7)
    assert linalg.norm(M0-Mhat,2)<=errM+2e-13
    p=.8;exact=p*np.eye(r)-C-B@linalg.solve(p*np.eye(len(D))-D,B.T)
    lower=p*np.eye(r)-Chat-Mhat/(p-d)-(1e-7+errM/(p-d))*np.eye(r)
    upper=p*np.eye(r)-Chat-Mhat/p+(1e-7+errM/p)*np.eye(r)
    assert linalg.eigvalsh(exact-lower)[0]>-2e-12
    assert linalg.eigvalsh(upper-exact)[0]>-2e-12
    row.update(model='noncommuting_PSD_operator',seed=seed,matrix_error_brackets=True)
    return row


def wilson_case(beta):
    nodes=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    indices=np.array(list(itertools.product(range(8),repeat=3)));links=nodes[indices];n=len(indices)
    spatial=np.zeros(n)
    for mu,nu in itertools.combinations(range(3),2):spatial+=1-np.sum(links[:,mu]*links[:,nu],axis=1)
    spatial+=2*np.sum(1-links[:,:,0],axis=1)
    temporal=sum(1-links[:,mu]@links[:,mu].T for mu in range(3))
    weight=np.exp(-beta*spatial/2)
    K=weight[:,None]*np.exp(-beta*temporal)*weight[None,:]/n
    low=np.column_stack((np.ones(8)/math.sqrt(8),nodes/math.sqrt(2)))
    local=np.column_stack((low,linalg.null_space(low.T)))
    basis=np.kron(np.kron(local,local),local);single=np.array([0.]+[3.]*4+[8.]*3)
    energies=(single[:,None,None]+single[None,:,None]+single[None,None,:]).reshape(-1)
    F=basis[:,energies<=486*beta]
    Q,C,B,D,W,M0=blocks(K,F)
    cval,cvec=linalg.eigh(C);c0=float(cval[-1]);trial=cvec[:,-1]
    # Independent finite-matrix overbound: no h or lambda0 is used here.
    tau=float(linalg.norm(Q.T@K,'fro'))
    rho=math.sqrt(.5);eta=1/12
    assert tau/c0<=min(rho,math.sqrt(eta))
    U=c0/(1-eta);d=rho*U;b=float(linalg.svdvals(B)[0])
    if len(C)>1:
        R=linalg.null_space(trial[None,:]);cp=float(linalg.eigvalsh(R.T@C@R)[-1])
        bp=math.sqrt(max(0.,float(linalg.eigvalsh(R.T@M0@R)[-1])))
        u2=scalar_majorant(cp,d,bp)
    else:u2=d
    assert u2<c0
    p2=(u2+c0)/2;p0=(p2+c0)/2
    # C itself gives the negative upper direction; m1 adds the measured M0.
    row=spectral_test(K,F,p0,p2,d,b,1)
    oracle=linalg.eigvalsh(K)[::-1]
    assert c0<=oracle[0]+2e-12 and oracle[0]<=U+2e-12 and oracle[1]<=u2+2e-12
    row.update(model='original_word_positive_quaternion_cubature',beta=beta,retained_rank=F.shape[1],
        raw_Galerkin_top=c0,Perron_bootstrap_upper=U,scalar_second_upper=u2,
        independent_Frobenius_relative_tail=tau/c0,
        tail_inputs='rho=sqrt(.5), eta=1/12 independently certified in this finite model by ||QK||_F/c0; continuous Fisher not imported into cubature.')
    return row


if __name__=='__main__':
    with threadpool_limits(limits=1):
        hidden=[hidden_vacuum_case(delta) for delta in (.01,.0001,.000001,.00000001)]
        random=[random_case(seed) for seed in range(6)]
        original=[]
        for beta in (.005,.01,.02,.03):
            row=wilson_case(beta);original.append(row);print(json.dumps(row),flush=True)
    result=dict(status='PASS',date='2026-11-16',high_level_cases=len(hidden)+len(random)+len(original),
        hidden_vacuum_scale_cases=len(hidden),noncommuting_matrix_cases=len(random),original_word_cubature_cases=len(original),
        hidden_vacuum_rows=hidden,noncommuting_rows=random,original_word_rows=original,
        continuous_Wilson_interval_certificate_completed=False,physical_continuum_mass_gap_proved=False,
        scope='Floating-point algebra diagnostics with independently specified tail bounds. Dense eigenpairs are output oracles only; continuous integrals have not been interval certified.')
    (ROOT/'tmp/ym-swarm-certified-spectrum-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
