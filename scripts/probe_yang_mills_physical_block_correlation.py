#!/usr/bin/env python3
"""Actual-law block algebra diagnostics; no continuum spectral certificate."""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import linalg
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qmul, qinv

ROOT = Path(__file__).resolve().parents[1]


def rectangle(logc):
    # Max over x,x',y,y' of the log cross ratio, without a 4D array.
    return max(float(np.ptp(logc[i]-logc[j]))
               for i in range(len(logc)) for j in range(len(logc)))


def conditional_lemma(rng):
    rows=[]
    for nx,ny in ((2,2),(3,5),(7,4)):
        for strength in (.1,.5,1.,2.):
            logc=strength*rng.normal(size=(nx,ny))
            joint=np.exp(logc+rng.normal(size=(nx,1))+rng.normal(size=(1,ny)))
            joint/=joint.sum();px=joint.sum(axis=1);py=joint.sum(axis=0)
            normalized=joint/np.sqrt(px[:,None]*py[None,:])
            singular=linalg.svdvals(normalized)
            diameter=rectangle(logc);bound=math.tanh(diameter/4)
            assert abs(singular[0]-1)<2e-12
            assert singular[1]<=bound+2e-12
            forward=joint/px[:,None];reverse=joint.T/py[:,None]
            tv=lambda p:max(.5*float(np.sum(abs(p[i]-p[j]))) for i in range(len(p)) for j in range(len(p)))
            assert max(tv(forward),tv(reverse))<=bound+2e-12
            rows.append(dict(shape=[nx,ny],strength=strength,diameter=diameter,
                             maximal_correlation=float(singular[1]),bound=bound))
    return rows


def quaternion_grid_cases(rng):
    q=rng.normal(size=(4,4));q/=np.linalg.norm(q,axis=1)[:,None]
    indices=np.array(list(itertools.product(range(4),repeat=2)))
    configurations=q[indices]
    comm=qmul(qmul(qmul(configurations[:,0],configurations[:,1]),qinv(configurations[:,0])),qinv(configurations[:,1]))
    spatial=1-comm[:,0]
    gram=np.einsum('ied,jed->ij',configurations,configurations)
    rows=[]
    for beta in (.1,.5,1.,2.):
        for bias in (0.,.7):
            endpoint=np.exp(-beta*spatial/2+bias*rng.normal(size=len(indices)))
            kinetic=np.exp(beta*(gram-2))
            kernel=endpoint[:,None]*kinetic*endpoint[None,:]
            ev,U=linalg.eigh(kernel);h=U[:,-1]
            if h.sum()<0:h=-h
            assert h.min()>0
            T=kernel/ev[-1];pi=h*h
            for block in ((0,),(0,1)):
                outside=[i for i in range(2) if i not in block]
                E=np.zeros_like(T)
                for i in range(len(indices)):
                    keep=np.ones(len(indices),dtype=bool)
                    for axis in outside:keep&=indices[:,axis]==indices[i,axis]
                    E[i,keep]=h[i]*h[keep]/pi[keep].sum()
                Q=np.eye(len(T))-E
                assert np.linalg.norm(Q@Q-Q)<2e-12
                assert np.linalg.norm(Q@h)<2e-12
                k=math.tanh(beta*len(block));c=1-k*k
                norm=float(linalg.svdvals(T@Q)[0])
                global2=float(linalg.eigvalsh(np.eye(len(T))-T@T-c*Q)[0])
                global1=float(linalg.eigvalsh(np.eye(len(T))-T-.5*c*Q)[0])
                qe,qu=linalg.eigh(Q);frame=qu[:,qe>.5]
                fast=float(linalg.eigvalsh(frame.T@(np.eye(len(T))-T)@frame)[0])
                assert norm<=k+3e-11
                assert min(global1,global2)>-3e-11
                assert fast>=1-k-3e-11
                rows.append(dict(beta=beta,endpoint_bias=bias,block_size=len(block),
                    actual_grid_conditional_norm=norm,correlation_bound=k,compressed_gap=fast,
                    fast_gap_lower=1-k,global_one_step_min=global1,global_two_step_min=global2))
    return rows


def temporal_word_cases(rng):
    n=2;N=n**3;points=np.indices((n,n,n)).reshape(3,-1).T;index=np.arange(N).reshape(n,n,n)
    target=np.empty((N,3),int)
    for x,p in enumerate(points):
        for mu in range(3):
            y=p.copy();y[mu]=(y[mu]+1)%n;target[x,mu]=index[tuple(y)]
    def randomq(shape):
        a=rng.normal(size=tuple(shape)+(4,));return a/np.linalg.norm(a,axis=-1,keepdims=True)
    inputs=randomq((4,N,3));gauges=randomq((24,N));base=randomq((N,3));rows=[]
    for b in (1,3,6):
        outputs=np.repeat(base[None],4,axis=0).reshape(4,3*N,4)
        outputs[:,:b]=randomq((4,b));outputs=outputs.reshape(4,N,3,4)
        real=np.empty((4,4,len(gauges)))
        for i,u in enumerate(inputs):
            for j,v in enumerate(outputs):
                for k,g in enumerate(gauges):
                    hol=qmul(qmul(qmul(g[:,None,:],v),qinv(g[target])),qinv(u))
                    real[i,j,k]=hol[...,0].sum()
        for beta in (.2,1.,3.):
            logc=logsumexp(beta*real,axis=2)-math.log(len(gauges))
            diameter=rectangle(logc)
            assert diameter<=4*beta*b+2e-12
            rowosc=max(float(np.ptp(row)) for row in logc)
            assert rowosc<=2*beta*b+2e-12
            rows.append(dict(block_size=b,beta=beta,positive_gauge_quadrature_diameter=diameter,
                             exact_bound=4*beta*b,row_oscillation=rowosc))
    return rows


def sharpness_cases():
    rows=[]
    signs=np.array([-1.,1.])
    for t in (.05,.2,1.,3.):
        C=np.exp(t*signs[:,None]*signs[None,:]);P=C/C.sum(axis=1,keepdims=True)
        k=float(linalg.eigvalsh(P)[0]);target=math.tanh(t)
        assert abs(k-target)<2e-12
        assert abs(rectangle(np.log(C))-4*t)<2e-12
        rows.append(dict(beta_times_block=t,exact_second_eigenvalue=k,
                         tanh_bound=target,exact_gap=1-k))
    return rows


def main():
    rng=np.random.default_rng(2026111606)
    with threadpool_limits(limits=1):
        lemma=conditional_lemma(rng);grids=quaternion_grid_cases(rng)
        words=temporal_word_cases(rng);sharp=sharpness_cases()
    result=dict(status='PASS',high_level_checks=len(lemma)+len(grids)+len(words)+len(sharp),
        conditional_correlation=lemma,finite_quaternion_kernel_quadratures=grids,
        original_temporal_word_diameters=words,sharp_scalar_comparisons=sharp,
        finite_quadrature_spectra_are_physical_certificates=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-physical-block-correlation-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=result['high_level_checks'],
                         groups=[len(lemma),len(grids),len(words),len(sharp)])))


if __name__=='__main__':main()
