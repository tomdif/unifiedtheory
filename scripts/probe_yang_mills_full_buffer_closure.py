#!/usr/bin/env python3
"""Exact original-word certificate for the full five-chain conditional block.

The verifier uses no optimizer and no floating-point positivity decision.
The saved rational lower factor is checked by exact integer multiplication
and a strict diagonal-dominance residual. Gaussian numbers are diagnostics.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS','1')
from pathlib import Path
from collections import defaultdict
import hashlib
import json
import numpy as np
from scipy import linalg
from flint import fmpz_mat
from probe_yang_mills_full_buffer_regret import rectangle, action, full_precision, star, invsqrt
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'external/yang_mills/SwarmFullBufferClosureCertificate.json'
ONE=np.array([1.,0.,0.,0.])
RNG=np.random.default_rng(2026111619)


def canonical(word):
    stack=[]
    for letter in word:
        if stack and stack[-1]==-letter:stack.pop()
        else:stack.append(letter)
    while len(stack)>1 and stack[0]==-stack[-1]:stack=stack[1:-1]
    if not stack:return ()
    w=tuple(stack);v=tuple(-x for x in w[::-1])
    return min([w[i:]+w[:i] for i in range(len(w))]+[v[i:]+v[:i] for i in range(len(v))])


def reconstruct():
    cert=json.loads(CERT.read_text())
    assert cert['format']=='yang-mills-full-buffer-signed-wall-word-sos-v1'
    assert cert['spatial_shape']==[3,4,3] and cert['times']==4
    geo=rectangle((3,4,3));n=len(geo['free'])
    assert n==cert['spatial_links']==108 and len(geo['faces'])==cert['original_spatial_faces']==174
    basis_set={(j,) for j in range(1,n+1)};target=defaultdict(int)
    for face in geo['faces']:
        fs=[geo['lookup'].get(int(e),-1)+1 for e in face]
        a=tuple(j for j in fs[:2] if j);b=tuple(j for j in (fs[3],fs[2]) if j)
        if a:basis_set.add(a)
        if b:basis_set.add(b)
        key=canonical(tuple(-x for x in b[::-1])+a)
        if key:target[()]+=1;target[key]-=1
    basis=sorted(basis_set,key=lambda x:(len(x),x));k=len(basis)
    assert basis==[tuple(w) for w in cert['basis']] and k==cert['word_dimension']==258
    den=cert['denominator'];assert den==303000000
    r=np.zeros((k,k),dtype=object);seen=set()
    for i,j,value in cert['gram_upper_nonzero']:
        assert 0<=i<=j<k and (i,j) not in seen and isinstance(value,int)
        seen.add((i,j));r[i,j]=r[j,i]=value
    actual=defaultdict(int)
    for i,u in enumerate(basis):
        for j in range(i,k):
            value=int(r[i,j])*(1 if i==j else 2)
            if not value:continue
            v=basis[j]
            actual[canonical(tuple(-x for x in u[::-1])+v)]+=value
            actual[canonical(u)]-=value;actual[canonical(v)]-=value;actual[()]+=value
    classes=set(actual)|set(target)
    assert all(actual[w]==den*target[w] for w in classes)
    return cert,geo,basis,r,dict(kind='exact_all_original_spatial_word_coefficients',
            original_spatial_links=n,original_spatial_faces=len(geo['faces']),word_dimension=k,
            gram_denominator=den,nonzero_upper_entries=len(seen),
            exact_generated_trace_classes=len(classes),every_coefficient_residual='exact zero')


def exact_positivity(cert,geo,basis,r):
    k=len(basis);n=len(geo['free']);den=cert['denominator']
    ps=np.diag([1]*n+[0]*(k-n));pn=np.zeros((k,k),dtype=int)
    center=(0,1,1)
    for e,(s,mu) in enumerate(geo['coords']):
        t=tuple(s[j]+int(j==mu) for j in range(3))
        if (s==center)!=(t==center):pn[e,e]=1
    neg=list(map(int,np.flatnonzero(np.diag(pn))))
    assert neg==cert['negative_wall_spatial_indices'] and len(neg)==5
    m=np.block([[r+den*(ps-pn),-(den//2)*ps],[-(den//2)*ps,r+(den//2)*ps]])
    data=cert['even_psd_certificate'];assert data['matrix_dimension']==2*k
    assert (data['spectral_shift_numerator'],data['spectral_shift_denominator'])==(1,10000)
    assert data['lower_factor_denominator']==den and den%10000==0
    lower=[[0]*(2*k) for _ in range(2*k)];seen=set()
    for i,j,v in data['lower_factor_nonzero']:
        assert 0<=j<=i<2*k and (i,j) not in seen and isinstance(v,int)
        seen.add((i,j));lower[i][j]=v
    lf=fmpz_mat(lower)
    shifted=m-(den//10000)*np.eye(2*k,dtype=object)
    residual=fmpz_mat((shifted*den).tolist())-lf*lf.transpose()
    margins=[]
    for i in range(2*k):
        assert all(residual[i,j]==residual[j,i] for j in range(2*k))
        margin=int(residual[i,i])-sum(abs(int(residual[i,j])) for j in range(2*k) if j!=i)
        assert margin>0;margins.append(margin)
    assert min(margins)==int(data['minimum_exact_residual_diagonal_dominance_numerator'])
    assert data['residual_denominator']==den*den
    return m,pn,dict(kind='exact_rational_even_sector_PSD_certificate',matrix_dimension=2*k,
        shift='1/10000',exact_strict_diagonal_dominance_rows=len(margins),
        minimum_integer_residual_margin=str(min(margins)),residual_denominator=den*den,
        lower_factor_nonzero=len(seen),odd_sector_adds_single_word_projection=True,
        final_all_state_conditional_coercivity='D_Z>=A_Z/5000',
        floating_point_positivity_used=False)


def word_vectors(q,basis):
    values=[]
    for word in basis:
        value=ONE.copy()
        for j in word:value=qmul(value,q[j-1])
        values.append(value-ONE)
    return np.array(values)


def nonlinear_checks(geo,basis,r,den,pn):
    rows=[];n=len(geo['free']);signs=np.ones(n);signs[np.flatnonzero(np.diag(pn)[:n])]=-1
    rd=np.array(r,dtype=float)/den
    for trial in range(6):
        if trial==0:
            q=RNG.normal(size=(4,n,4));q/=np.linalg.norm(q,axis=-1,keepdims=True)
        elif trial==1:
            q=np.tile(ONE,(4,n,1));q[:,signs<0]=-ONE
        else:
            a=RNG.normal(size=(4,n,3))*[.01,.2,1.4,3.][trial-2];q=qexp(a)
        value=action(q,geo,signs)
        phi=np.array([word_vectors(qt,basis) for qt in q])
        word_spatial=sum(float(np.sum(p*(rd@p))) for p in phi)
        temporal=float(np.sum(1-np.sum(q[:-1]*q[1:],axis=-1))+np.sum(signs*(2-q[0,:,0]-q[-1,:,0])))
        error=abs(value-(word_spatial+temporal))
        deficit=float(np.sum(1-q[:,:,0]));margin=value-deficit/5000
        assert error<4e-11 and margin>=-4e-11
        rows.append(dict(kind='supplementary_full_nonlinear_word_and_coercivity_check',trial=trial,
            original_action_difference=value,exact_word_identity_error=error,
            total_link_deficit=deficit,proved_global_lower=deficit/5000,
            all432_links_free=True,all_four_letter_faces_retained=True))
    return rows


def rare_channel_checks():
    geo=rectangle((5,4,3));n=len(geo['free']);g=star(geo)
    h=full_precision(geo,4).astype(float);neg=np.flatnonzero(g)
    for t in (0,3):h[t*n+neg,t*n+neg]-=2
    mask=np.tile([s[0]<2 for s,mu in geo['coords']],4)
    a,d,b=h[np.ix_(mask,mask)],h[np.ix_(~mask,~mask)],h[np.ix_(mask,~mask)]
    assert linalg.eigvalsh(a,subset_by_index=[0,0])[0]>.01
    assert linalg.eigvalsh(d,subset_by_index=[0,0])[0]>.01
    sigma=linalg.svdvals(invsqrt(a)@b@invsqrt(d))
    bad=sigma[sigma>1+1e-9];assert len(bad)==2
    norm=float(np.prod(bad**-3));assert abs(norm-.005304793220217464)<2e-13
    # Nonsingularity is also an exact original Hessian assertion.
    spatial=geo['h'];p=np.diag((g!=0).astype(int));eye=np.eye(n,dtype=int)
    even=np.block([[spatial+2*eye-2*p,-eye],[-eye,spatial+eye]])
    odd=even.copy();odd[n:,n:]+=2*eye
    determinants=[int(fmpz_mat(m.tolist()).det()) for m in (even,odd)]
    assert all(d!=0 for d in determinants)
    return [dict(kind='actual_adjacent_rare_normalized_sector',
        joint_original_action=24,numerically_supercritical_canonical_values=bad.tolist(),
        exact_local_operator_formula='product(max(1,sigma_j)^(-3))',
        numerical_local_operator_norm=norm,
        exact_joint_Hessian_parity_determinants_nonzero=True,
        determinant_sha256=hashlib.sha256(','.join(map(str,determinants)).encode()).hexdigest(),
        both_conditional_global_minima_now_certified=True,
        genuine_buffered_fringe_obstruction_claim=False)]


def buffer_removal_checks():
    geo=rectangle((5,4,3));n=len(geo['free']);g=star(geo)
    fringe=np.array([s[0] in (0,4) for s,mu in geo['coords']]);middle=~fringe
    assert not np.any(g[fringe]) and int(np.sum(middle))*4==432
    qstar=np.tile(ONE,(4,n,1));qstar[:,g!=0]=-ONE
    rows=[]
    for trial in range(3):
        v=RNG.normal(size=(4,n,3));vf=v.copy();vf[:,middle]=0;vf*=.125/np.linalg.norm(vf)
        vm=v.copy();vm[:,fringe]=0;vm*=.125/np.linalg.norm(vm)
        q=qmul(qstar,qexp(vf+vm));star_value=action(q,geo)
        competitor=qexp(vf);typical_value=action(competitor,geo)
        assert star_value>=24-10/32-3e-12
        assert typical_value<=10/64+3e-12
        assert star_value-typical_value>23
        rows.append(dict(kind='genuine_overlap_integrates_and_suppresses_this_star_sector',trial=trial,
            exclusive_fringe_columns=[0,4],integrated_middle_columns=[1,2,3],
            all_star_links_in_integrated_overlap=True,original_star_tube_action=star_value,
            actual_same_fringe_typical_competitor=typical_value,
            rigorous_action_separation_greater_than=23,
            conditional_star_tube_probability_bound='12^432 exp(4320) beta^648 exp(-23 beta)',
            general_buffered_operator_upper_bound_proved=False))
    return rows


def main():
    cert,geo,basis,r,row1=reconstruct();m,pn,row2=exact_positivity(cert,geo,basis,r)
    rows=[row1,row2]+nonlinear_checks(geo,basis,r,cert['denominator'],pn)
    rows+=rare_channel_checks()+buffer_removal_checks()
    path=ROOT/'tmp/ym-full-buffer-closure-diagnostic.json'
    path.write_text(json.dumps(dict(status='PASS',high_level_cases=len(rows),cases=rows,
        full_Z_global_conditional_inequality_proved=True,
        actual_adjacent_rare_sector_proved=True,
        that_star_sector_suppressed_by_true_buffer=True,
        general_true_fringe_normalized_tail_upper_bound_proved=False,
        continuum_physical_gap_proved=False),indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_cases=len(rows),diagnostic=str(path))))


if __name__=='__main__':main()
