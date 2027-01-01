#!/usr/bin/env python3
"""SU2 noise inversion and actual-observer algebra diagnostics.

The SU2 convolution is the actual Wilson penalty noise. The finite tag
mixtures and Q8 boundary experiments test the general algebra; they are
explicitly not simulations of the accepted nonlinear RG predictor.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.special import roots_jacobi, eval_chebyu, iv, factorial
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp

ROOT=Path(__file__).resolve().parents[1]
RNG=np.random.default_rng(2026111622)


def su2_matrix(q):
    w,x,y,z=np.moveaxis(np.asarray(q),-1,0)
    return np.stack((np.stack((w+1j*x,y+1j*z),axis=-1),
                     np.stack((-y+1j*z,w-1j*x),axis=-1)),axis=-2)


def adjoint_matrix(q):
    q=np.asarray(q);columns=[]
    for i in range(3):
        axis=np.zeros_like(q);axis[...,i+1]=1
        columns.append(qmul(qmul(q,axis),qinv(q))[...,1:])
    return np.stack(columns,axis=-1)


def central_quadrature(t):
    x,w=roots_jacobi(64,.5,.5);w=w/w.sum()
    tilted=w*np.exp(t*x);z=float(tilted.sum());tilted/=z
    axes=np.asarray(list(product((-1.,1.),repeat=3)))/np.sqrt(3)
    q=np.concatenate((np.repeat(x,8)[:,None],
                      (np.sqrt(1-x*x)[:,None,None]*axes[None,:,:]).reshape(-1,3)),axis=1)
    probability=np.repeat(tilted/8,8)
    return x,tilted,z,q,probability


def noise_case(t):
    x,w,z,q,p=central_quadrature(t)
    exact_z=2*iv(1,t)/t
    coefficients=np.asarray([np.dot(w,eval_chebyu(l,x))/(l+1) for l in range(11)])
    exact=np.asarray([iv(l+1,t)/iv(1,t) for l in range(11)])
    error=float(np.max(np.abs(coefficients-exact)))
    assert abs(z-exact_z)<2e-12*exact_z and error<3e-13
    fundamental=np.einsum('n,nij->ij',p,su2_matrix(q))
    adjoint=np.einsum('n,nij->ij',p,adjoint_matrix(q))
    assert np.max(np.abs(fundamental-exact[1]*np.eye(2)))<3e-14
    assert np.max(np.abs(adjoint-exact[2]*np.eye(3)))<3e-14
    assert np.all(exact>0)
    return dict(kind='actual_SU2_central_noise_Fourier_coefficients',t=t,
                representation_labels=list(range(11)),
                maximum_character_quadrature_error=error,
                independent_fundamental_and_adjoint_matrix_integrals=True,
                normalized_Haar_and_penalty_partition_retained=True)


def mixture_case(t):
    # Several outputs share the same tags; no edgewise mixture is taken.
    _,_,_,noise,probability=central_quadrature(t)
    base=qexp(RNG.normal(size=(4,3))*.6)
    alternatives=qexp(RNG.normal(size=(2,4,3))*.8)
    tag_values=list(product((0,1),repeat=2))
    weights=[];predictions=[]
    for s0,s1 in tag_values:
        # Input-dependent, nonfactorized positive probabilities.
        weight=np.exp(.7*(2*s0-1)*base[0,0]+.4*(2*s1-1)*base[1,0]
                      +.3*(2*s0-1)*(2*s1-1)*base[2,0])
        weights.append(weight)
        out=[]
        for e in range(4):
            chosen=alternatives[(s0+s1+e)%2,e]
            # Two best-like deterministic outputs and two tag-dependent
            # fallback-like outputs. This is an algebra model only.
            if e<2:chosen=qexp(np.array([.1*(e+1),-.2,.15]))
            out.append(qmul(qmul(base[e],chosen),qinv(base[(e+1)%4])))
        predictions.append(np.asarray(out))
    weights=np.asarray(weights);weights/=weights.sum()
    outputs=[]
    for l,representation in ((1,su2_matrix),(2,adjoint_matrix)):
        lam=iv(l+1,t)/iv(1,t)
        direct=0j;noisy=0j
        for weight,prediction in zip(weights,predictions):
            target=representation(prediction)
            averaged=[]
            for q in prediction:
                v=qmul(noise,np.broadcast_to(q,noise.shape))
                averaged.append(np.einsum('n,nij->ij',probability,representation(v)))
            def loop(matrices):
                return np.trace(matrices[0]@matrices[1]@matrices[2].conj().T@matrices[3].conj().T)
            direct+=weight*loop(target)
            noisy+=weight*loop(averaged)
        restored=noisy/lam**4
        error=float(abs(restored-direct));assert error<2e-10
        outputs.append(dict(label=l,exact_inverse_multiplier=float(lam**-4),
                            deconvolved_shared_tag_error=error))
    return dict(kind='support_preserving_invariant_loop_noise_inverse_with_all_model_tags',
                t=t,shared_tag_choices=4,all_shared_tag_weights_retained=True,
                accepted_nonlinear_predictor_simulated=False,checks=outputs)


def inverse_bound_case(t):
    entries=[]
    for n in (1,2,4,10,20):
        lead=(t/2)**n/factorial(n,exact=False)
        ratio=iv(n,t)/lead
        upper=np.exp(t*t/(4*(n+1)))
        assert ratio>=1-2e-14 and ratio<=upper*(1+2e-14)
        inverse=iv(1,t)/iv(n,t)
        leading_inverse=iv(1,t)/lead
        assert leading_inverse/upper<=inverse*(1+2e-14)
        assert inverse<=leading_inverse*(1+2e-14)
        entries.append(dict(n=n,series_to_leading=float(ratio),
                            upper=float(upper),loop4_inverse=float(inverse**4)))
    return dict(kind='positive_series_inverse_cost_bounds',t=t,
                finite_window_only=True,checks=entries)


GROUP=tuple(tuple(sign if i==axis else 0 for i in range(4))
            for axis in range(4) for sign in (1,-1))


def multiply(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)


def inverse(q):return (q[0],-q[1],-q[2],-q[3])


def range_projection(matrix):
    columns=matrix.columnspace()
    if not columns:return sp.zeros(matrix.rows)
    basis=sp.Matrix.hstack(*columns)
    return basis*(basis.T*basis).inv()*basis.T


def boundary_case(activity,tag_mass):
    # Actual finite group Wilson noise, plus a deliberately simple random
    # predictor. Uniform prior is an actual stationary one-link rotor prior.
    a=sp.Rational(activity)
    weights=sp.Matrix([[a**multiply(v,inverse(q))[0] for v in GROUP] for q in GROUP])
    normalizer=sum(weights[0,j] for j in range(8));noise=weights/normalizer
    assert noise==noise.T and all(x>0 for x in noise.eigenvals())
    identity=sp.eye(8);flip=sp.zeros(8)
    for i,q in enumerate(GROUP):flip[i,GROUP.index(tuple(-x for x in q))]=1
    mass=sp.Rational(tag_mass)
    predictor=mass*identity+(1-mass)*flip
    noisy=predictor*noise
    p0=range_projection(predictor);pt=range_projection(noisy)
    assert p0==pt and noisy*noise.inv()==predictor
    assert predictor.T.nullspace()==noisy.T.nullspace()
    assert predictor*sp.ones(8,1)==sp.ones(8,1)
    assert noisy*sp.ones(8,1)==sp.ones(8,1)
    rank=predictor.rank();assert rank==(4 if mass==sp.Rational(1,2) else 8)
    return dict(kind='exact_rational_boundary_observer_kernel_and_image',
                exp_noise_parameter=activity,tag_mass=str(mass),
                predictor_rank=rank,noisy_rank=noisy.rank(),
                positive_noise_spectrum={str(k):v for k,v in noise.eigenvals().items()},
                exact_same_nullspace_and_physical_range=True,
                remaining_random_predictor_mixture_retained=True,
                accepted_RG_observability_proved=False)


def main():
    rows=[]
    for t in (.2,1.7,6.):
        rows.extend((noise_case(t),mixture_case(t),inverse_bound_case(t)))
    for activity in (2,5):
        for mass in (sp.Rational(1,2),sp.Rational(7,10)):
            rows.append(boundary_case(activity,mass))
    result=dict(status='PASS',high_level_cases=len(rows),cases=rows,
                actual_noise_checked=True,accepted_complete_predictor_simulated=False,
                finite_cutoff_physical_completeness_proved=False,
                continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-coarse-boundary-observability-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_cases=len(rows),diagnostic=str(path))))


if __name__=='__main__':main()
