#!/usr/bin/env python3
"""Repeat the Route D W22 str2 sampler with new seeds and symmetric estimators.

Each JSON contains per-chain orbit values. Sampling errors here are descriptive,
and finite-chain bias is uncontrolled. This does not test a uniform upper bound.
Run with python3 -B scripts/wilson_score_replay.py --workers 3.
"""
import os
for env in ['VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[env] = '1'
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import hashlib
import itertools
import json
import sys
import time
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave22_score_hessian_rg.py'
sys.path.insert(0,str(SOURCE.parent))
import verify_wave22_score_hessian_rg as wave

def orbit_labels(L):
    """Signed orbit average of a scalar edge row at a reflection-symmetric field."""
    labels={}
    for d in itertools.product(range(L),repeat=4):
        for mu,nu in itertools.product(range(4),repeat=2):
            # displacement of edge midpoints in units of half a spacing
            a=[(2*d[i]+int(i==nu)-int(i==mu)+L)%(2*L)-L for i in range(4)]
            transverse=tuple(sorted(abs(a[i]) for i in range(4) if i not in (mu,nu)))
            if mu==nu:
                key=('p',abs(a[mu]))+transverse
                sign=1
            else:
                key=('o',)+tuple(sorted((abs(a[mu]),abs(a[nu]))))+transverse
                sign=0 if L in key[1:3] else int(np.sign(a[mu]*a[nu]))
            labels.setdefault(key,[]).append((d+(mu,nu),sign))
    return labels

def orbit_mean(H,labels):
    return np.array([sum(H[idx]*s for idx,s in group)/len(group)
                     for group in labels.values()])

def project(L,im,re,k):
    """Enforce both divergences using the Fourier-space transverse projection."""
    shape=(L,)*4
    im=im.reshape((-1,)+shape+(4,3))
    # The exact means are zero by global conjugation. No shared estimated mean.
    M=len(im)
    C=np.zeros(shape+(4,4),dtype=np.complex128)
    for a in range(0,M,48):
        F=np.fft.fftn(im[a:a+48],axes=(1,2,3,4))
        C+=np.einsum("mabcdip,mabcdjp->abcdij",F.conj(),F)
    H=-k*k*C/(M*(L**4)*3)+k*np.mean(re)*np.eye(4)
    # C_mu,nu(d)=E b_mu(x) b_nu(x+d). At the source the row divergence is
    # sum_nu (C_mu,nu(d)-C_mu,nu(d-nu)), so H annihilates 1-exp(-ip).
    diff=1-np.exp(-2j*np.pi*np.indices(shape).transpose(1,2,3,4,0)/L)
    denom=np.sum(abs(diff)**2,axis=-1)
    denom[denom==0]=1
    P=np.eye(4)-diff[...,None]*diff[...,None,:].conj()/denom[...,None,None]
    to_real=lambda X: np.fft.ifftn(X,axes=(0,1,2,3)).real
    labels=orbit_labels(L)
    projected=to_real(P@H@P)
    div=sum(projected[...,nu]-np.roll(projected[...,nu],1,axis=nu)
            for nu in range(4))
    assert abs(div).max()<1e-11
    return orbit_mean(to_real(H),labels),orbit_mean(projected,labels)

def sample(job):
    L,b,seed,therm,N,flip=job
    V=np.zeros((L,)*4+(4,4)); V[...,0]=1
    k=4*b
    if flip:
        V[0,0,0,0,0,0]=-1
        r,im=wave.measure_flip_e0_su2(V,2*L,b,k,therm,N,2,seed)
        vals=k*r-k*k*(im**2).sum(axis=1)/3
        return dict(seed=seed,a=float(vals.mean()),first=float(vals[:N//2].mean()),
                    second=float(vals[N//2:].mean()))
    r,im,_=wave.run_str2_su2(V,2*L,b,k,therm,N,2,seed)
    raw,pr=project(L,im,r,k)
    return dict(seed=seed,raw=raw.tolist(),projected=pr.tolist())

def stat(vals):
    vals=np.asarray(vals)
    return [float(vals.mean()),float(vals.std(ddof=1)/np.sqrt(len(vals)))]

def summarize(L,rows,flip):
    if flip:
        a=np.array([r['a'] for r in rows])
        factor=(2 if L==3 else 3)
        return dict(action_h=stat(a),BE_diag=stat(a+2),
                    BE_excess=stat(factor*(-a)-(a+2)),
                    second_minus_first=stat([r['second']-r['first'] for r in rows]))
    labels=orbit_labels(L)
    keys=list(labels)
    weights=np.array([len(v)/4 for v in labels.values()])
    diag=keys.index(('p',0,0,0,0))
    assert weights[diag]==1 and weights.sum()==4*L**4
    weights[diag]=0
    axial=keys.index(('p',2,0,0,0))
    parallel=keys.index(('p',0,0,0,2))
    perp=keys.index(('o',1,1,0,0))
    assert weights[parallel]==6 and weights[perp]==12
    res={}
    for t in ('raw','projected'):
        a=np.array([r[t] for r in rows])
        h=a[:,diag]; j=a[:,axial]
        signed=-6*a[:,parallel]+12*a[:,perp]
        if t=='projected':
            # At the source the outgoing transverse block has negative sign.
            assert abs(h-6*a[:,perp]-j).max()<1e-11
        # Split independent chains. Select the signs on a fixed training set.
        # Only the resulting linear test uses the held-out chains.
        train=len(a)//3
        test=(a[train:]*np.sign(a[:train].mean(axis=0))*weights).sum(axis=1)
        # A signed axial correction uses the identity and a Lipschitz potential
        # on the transverse bulk. For L=3 the two axial edges have equal value.
        lower=3*h-(j if L==3 else 0)
        res[t]=dict(h=stat(h),j=stat(j),signed_shell=stat(signed),
                    support_test=stat(test),ward_signed=stat(lower),
                    ward_residual=stat(h-6*a[:,perp]-j),
                    raw_orbit_abs_sum=float(abs(a.mean(axis=0))@weights),
                    shell_excess_over_BE=stat(signed-2-h))
    return res

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--chains',type=int,default=15)
    p.add_argument('--therm',type=int,default=300)
    p.add_argument('--samples',type=int,default=1800)
    p.add_argument('--output',type=Path,default=ROOT/'data'/'wilson_score_replay.json')
    p.add_argument('--runs',nargs='+',default=['3,1.50,0','3,1.75,0','3,1.75,1',
                    '4,1.50,0','4,1.75,0','4,1.75,1','4,1.85,0','4,1.85,1'])
    a=p.parse_args()
    out=dict(source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
             therm=a.therm,samples=a.samples,skip=2,chains=a.chains,runs={})
    with ProcessPoolExecutor(max_workers=a.workers) as pool:
        for spec in a.runs:
            l,t,flip=spec.split(','); L=int(l); b=float(t); flip=int(flip)
            seed=12600000+int(b*100)*1000+L*100+flip*50
            jobs=[(L,b,seed+i,a.therm,a.samples,flip) for i in range(a.chains)]
            start=time.time()
            rows=list(pool.map(sample,jobs))
            summary=summarize(L,rows,flip)
            out['runs'][spec]=dict(summary=summary,rows=rows)
            if not flip:
                out['runs'][spec]['keys']=list(orbit_labels(L))
            print(spec,round(time.time()-start,1),summary,flush=True)
            tmp=a.output.with_suffix('.partial')
            tmp.write_text(json.dumps(out,indent=2)+'\n')
            tmp.replace(a.output)

if __name__=='__main__':
    main()
