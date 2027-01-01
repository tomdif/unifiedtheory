#!/usr/bin/env python3
"""Exact finite push/marker checks, not a continuum Yang--Mills gap test.

The finite model uses a Q8 Wilson plaquette and stochastic product-noise
kernels of the accepted algebraic form.  Its chosen predictors are not
claimed to be the construction's branch algorithm.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
Q = np.concatenate((np.eye(4), -np.eye(4)))


def qmul(a, b):
    return np.concatenate(((a[..., :1]*b[..., :1] - np.sum(a[..., 1:]*b[..., 1:], axis=-1, keepdims=True)),
                           a[..., :1]*b[..., 1:] + b[..., :1]*a[..., 1:] + np.cross(a[..., 1:], b[..., 1:])), axis=-1)


def qinv(a):
    return a * np.array([1., -1., -1., -1.])


def noise(prediction, t):
    ex = t * (prediction @ Q.T)
    w = np.exp(ex - np.max(ex, axis=-1, keepdims=True))
    return w / np.sum(w, axis=-1, keepdims=True)


def model(beta, t1=.7, t2=.4):
    states = np.array(list(itertools.product(range(8), repeat=4)))
    u = Q[states]
    word = qmul(qmul(qmul(u[:, 0], u[:, 1]), qinv(u[:, 2])), qinv(u[:, 3]))
    h = np.exp(-beta * (1-word[:, 0]))
    mu = h/h.sum()
    pairs = np.array(list(itertools.product(range(8), repeat=2)))
    p0, p1 = qmul(u[:, 0], u[:, 1]), qmul(u[:, 2], u[:, 3])
    p0b, p1b = qmul(u[:, 1], u[:, 0]), qmul(u[:, 3], u[:, 2])
    n0, n1, n0b, n1b = noise(p0,t1),noise(p1,t1),noise(p0b,t1),noise(p1b,t1)
    lam = .2+.3*(1+word[:,0])
    K1 = lam[:,None]*n0[:,pairs[:,0]]*n1[:,pairs[:,1]]+(1-lam[:,None])*n0b[:,pairs[:,0]]*n1b[:,pairs[:,1]]
    K2 = noise(qmul(Q[pairs[:,0]],Q[pairs[:,1]]),t2)
    assert np.max(abs(K1.sum(axis=1)-1))<1e-14
    assert np.max(abs(K2.sum(axis=1)-1))<1e-14
    return dict(states=states,u=u,word=word,h=h,mu=mu,pairs=pairs,K1=K1,K2=K2)


def posterior(mu, K):
    coarse = mu@K
    C = (mu[:,None]*K).T/coarse[:,None]
    return coarse,C


def push_density(h,K):
    return K.shape[1]/K.shape[0]*(h@K)


def exact_push_checks():
    results=[]
    for beta in (.1,.8,2.,7.):
        x=model(beta)
        h,mu,K1,K2=x['h'],x['mu'],x['K1'],x['K2']
        K=K1@K2
        mc,C=posterior(mu,K)
        rho1=push_density(h,K1)
        rho0=push_density(rho1,K2)
        z=h.mean()
        assert abs(rho1.mean()-z)<1e-14
        assert abs(rho0.mean()-z)<1e-14
        assert np.max(abs(rho0/rho0.sum()-mc))<1e-14
        f=x['word'][:,0]+.2j*x['word'][:,0]**2
        g=x['word'][:,0]**2-.3*x['word'][:,0]
        cf,cg=C@f,C@g
        kap=C@(f.conj()*g)-cf.conj()*cg
        covfine=np.dot(mu,f.conj()*g)-np.dot(mu,f).conjugate()*np.dot(mu,g)
        covcoarse=np.dot(mc,cf.conj()*cg)-np.dot(mc,cf).conjugate()*np.dot(mc,cg)
        error=abs(covfine-covcoarse-np.dot(mc,kap))
        assert error<2e-14
        Dg=g-K@(C@g)
        assert abs(np.dot(mu,f.conj()*Dg)-np.dot(mc,kap))<2e-14
        variance=np.dot(mu,abs(f)**2)-np.dot(mc,abs(cf)**2)
        assert variance>=-1e-14
        collision=C@(abs(f)**2)-abs(cf)**2
        assert collision.min()>1e-5
        assert abs(np.dot(mc,cf)-np.dot(mu,f))<1e-14
        results.append(dict(beta=beta,partition_mass_error=float(abs(rho0.mean()-z)),
                            total_covariance_error=float(error),
                            posterior_variance_min=float(collision.min()),
                            eliminated_L2_variance=float(variance)))
    return results


def marker_checks():
    x=model(.9)
    h,K1,K2=x['h'],x['K1'],x['K2']
    aN,a1,a0=1/30,1/6,1/2
    f0=x['word'][:,0]+.4
    g0=x['word'][:,0]**2+.2j*x['word'][:,0]
    results=[]
    for d1,d2 in ((0,0),(1,2),(3,4),(5,2)):
        d=d1+d2
        f=f0/aN**d1
        g=g0/aN**d2
        DN=aN**d*h*f*g
        D1=(a1/aN)**d*push_density(DN,K1)
        D0=(a0/a1)**d*push_density(D1,K2)
        exact=a0**d*push_density(h*f*g,K1@K2)
        err=float(np.max(abs(D0-exact))/max(1.,np.max(abs(exact))))
        assert err<2e-13
        physical=a0**(-d)*D0.mean()/h.mean()
        target=np.dot(x['mu'],f*g)
        masserr=abs(physical-target)/max(1.,abs(target))
        assert masserr<2e-13
        results.append(dict(degrees=[d1,d2],pointwise_joint_marker_relative_error=err,
                            common_partition_normalization_error=float(masserr)))
    return results


def conditional_noise_checks():
    results=[]
    t=.7
    for beta in (.1,1.,6.,30.):
        x=model(beta,t1=t)
        coarse=x['mu']@x['K1']
        joint=coarse.reshape(8,8)
        conditional=joint/joint.sum(axis=0,keepdims=True)
        floor=math.exp(-2*t)/8
        assert conditional.min()>=floor-1e-14
        # Condition the second coarse link to every possible exterior value.
        bad=conditional[4,:]
        assert bad.min()>=floor-1e-14
        rho=64*coarse
        density_ratio=rho/rho[0]
        assert density_ratio.min()>=math.exp(-2*t*2)-1e-13
        assert density_ratio.max()<=math.exp(2*t*2)+1e-13
        results.append(dict(fine_beta=beta,last_noise_t=t,
                            all_exterior_bad_probability_min=float(bad.min()),
                            exact_derived_floor=floor,
                            full_density_ratio_min=float(density_ratio.min()),
                            full_density_ratio_max=float(density_ratio.max())))
    for eta in (.1,.5,1.,1.9):
        theta=2*math.asin(eta/2)
        bad_haar=1-(theta-math.sin(2*theta)/2)/math.pi
        bound=math.exp(-8*t)*bad_haar
        assert 0<bound<1
        results.append(dict(plaquette_chord_threshold=eta,Haar_bad_probability=bad_haar,
                            continuous_SU2_four_link_floor=bound))
    return results


def defect_checks():
    results=[]
    x=model(1.4)
    mu=x['mu'];K=x['K1']@x['K2'];mc,C=posterior(mu,K)
    f=x['word'][:,0]+.7j*x['word'][:,0]**2
    for threshold in (-.5,.5):
        bad=(x['word'][:,0]<threshold).astype(float)
        for power in (1,2):
            g=(x['word'][:,0]+.3)**power
            full=f.conj()*g
            jgood=C@(full*(1-bad));jbad=C@(full*bad)
            residual=np.dot(mc,jbad)
            expected=np.dot(mu,full*bad)
            assert abs(residual-expected)<2e-14
            assert abs(np.dot(mc,jgood+jbad)-np.dot(mu,full))<2e-14
            shortcut=(C@f).conj()*(C@g)*(C@bad)
            loss=abs(np.dot(mc,shortcut)-expected)
            assert loss>1e-4
            results.append(dict(threshold=threshold,power=power,
                                pushed_bad_expectation_error=float(abs(residual-expected)),
                                invalid_separate_push_shortcut_error=float(loss)))
    # Ordinary D>=0 does not imply positivity after an inserted reflection.
    R=np.array([[0.,1.],[1.,0.]])
    D=np.eye(2)-np.ones((2,2))/2
    f=np.array([1.,-1.])
    reflected=float((R@f)@(D@f)/2)
    assert np.linalg.eigvalsh(D).min()>=-1e-14 and reflected==-1
    results.append(dict(reflected_positive_D_form=reflected,
                        ordinary_L2_positivity_not_OS_positivity=True))
    return results


def source_budget_checks():
    results=[]
    rng=np.random.default_rng(2026111901)
    for n in (3,5,8):
        vacuum_bounds=rng.uniform(0,.1,size=n)
        marked_bounds=rng.uniform(0,.1,size=n)
        vacuum_values=vacuum_bounds*rng.uniform(-1,1,size=n)
        marked_values=marked_bounds*rng.uniform(-1,1,size=n)
        # Arbitrary admissibility restrictions may only decrease the absolute budget.
        actual=0.
        absolute=0.
        for mask in range(1<<n):
            subset=[i for i in range(n) if mask>>i&1]
            if mask%3==0:
                continue
            term=sum(marked_values[i]*np.prod([vacuum_values[j] for j in subset if j!=i]) for i in subset)
            actual+=term
            absolute+=abs(term)
        bound=marked_bounds.sum()*math.exp(vacuum_bounds.sum())
        assert abs(actual)<=absolute+1e-15 and absolute<=bound+1e-15
        results.append(dict(addresses=n,absolute_marked_gas=float(absolute),
                            exact_budget_upper=float(bound)))
    B=2;sigma=.6
    lengths=np.arange(1,61)
    # Intervals anchored at zero, native connected balls. k balls have diameter <=k(2B+1)-1.
    cover=np.ceil((lengths+1)/(2*B+1))
    weights=rng.uniform(.1,1,size=len(lengths));weights/=weights.sum()
    amplitudes=weights*np.exp(-sigma*cover)
    assert np.sum(amplitudes*np.exp(sigma*cover))<=1+1e-14
    for radius in (4,10,25,40):
        tail=float(amplitudes[lengths>radius].sum())
        bound=math.exp(-sigma*radius/(2*B+1))
        assert tail<=bound
        results.append(dict(native_radius=radius,connected_cover_scale=B,
                            actual_tail=tail,localization_bound=bound))
    return results


def main():
    checks=dict(exact_probability_push=exact_push_checks(),
                physical_marker_normalization=marker_checks(),
                conditional_noise_floor=conditional_noise_checks(),
                exact_defect_and_reflection_scope=defect_checks(),
                accepted_source_budget_algebra=source_budget_checks())
    data=dict(status="PASS",counts={k:len(v) for k,v in checks.items()},
              total_high_level_checks=sum(map(len,checks.values())),checks=checks,
              finite_kernel_model_not_actual_branch_algorithm=True,
              actual_common_exponential_propagation_proved=False,
              continuum_mass_gap_proved=False)
    target=ROOT/'tmp/ym-coarse-source-propagation-diagnostic.json'
    target.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='checks'},indent=2))


if __name__=='__main__':
    main()
