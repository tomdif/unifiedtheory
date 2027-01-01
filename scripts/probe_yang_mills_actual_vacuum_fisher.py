#!/usr/bin/env python3
"""Independent S3 Fisher/IBP and original spatial word diagnostics."""
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import roots_jacobi
from threadpoolctl import threadpool_limits

from probe_yang_mills_linearized_blocking import qexp,qmul,qinv

ROOT=Path(__file__).resolve().parents[1]


def fisher_cases():
    x,weights=roots_jacobi(200,.5,.5)
    rows=[]
    for beta in (.2,1.,4.):
        for magnetic in (0.,.7,2.):
            for asymmetry in (0.,.5):
                y=beta*x+asymmetry
                F=magnetic*beta*x+np.logaddexp(y,-y)-math.log(2)
                first=magnetic*beta+beta*np.tanh(y)
                second=beta*beta/np.cosh(y)**2
                prob=weights*np.exp(2*(F-F.max()));prob/=prob.sum()
                # Conditional on q0=x, E(q1^2)=(1-x^2)/3.
                fisher=float(np.dot(prob,(1-x*x)*first*first/3))
                logh_second=float(np.dot(prob,(1-x*x)*second/3-x*first))
                error=abs(fisher+.5*logh_second)
                # In this one-link example the sharper curvature bound
                # is -(magnetic+1)*beta, below the general9beta bound.
                bound=.5*(magnetic+1)*beta
                assert error<2e-11
                assert fisher<=bound+2e-12
                rows.append(dict(beta=beta,spatial_field=magnetic,mixture_bias=asymmetry,
                    exact_integral_Fisher=fisher,independent_IBP_error=error,
                    one_link_upper=bound,general_upper=4.5*beta))
    return rows


def spatial_action(U):
    value=0.
    for mu in range(3):
        for nu in range(mu+1,3):
            a=U[...,mu,:];b=np.roll(U[...,nu,:],-1,axis=mu)
            c=qinv(np.roll(U[...,mu,:],-1,axis=nu));d=qinv(U[...,nu,:])
            value+=float(np.sum(1-qmul(qmul(qmul(a,b),c),d)[...,0]))
    return value


def spatial_cases():
    rng=np.random.default_rng(2026111607);rows=[]
    for n in (2,3):
        for trial in range(4):
            U=rng.normal(size=(n,n,n,3,4));U/=np.linalg.norm(U,axis=-1,keepdims=True)
            a=rng.normal(size=(n,n,n,3,3));a/=np.linalg.norm(a)
            step=.002
            val=lambda t:spatial_action(qmul(U,qexp(t*a)))
            second=(-val(2*step)+16*val(step)-30*val(0)+16*val(-step)-val(-2*step))/(12*step*step)
            assert abs(second)<=16+1e-6
            rows.append(dict(side=n,trial=trial,original_word_second_derivative=second,
                             absolute_analytic_bound=16.))
    return rows


def main():
    with threadpool_limits(limits=1):
        f=fisher_cases();w=spatial_cases()
    out=dict(status='PASS',high_level_checks=len(f)+len(w),S3_integrals=f,
             original_Wilson_spatial_words=w,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-actual-vacuum-fisher-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=out['high_level_checks'],
                         max_IBP_error=max(r['independent_IBP_error'] for r in f))))


if __name__=='__main__':main()
