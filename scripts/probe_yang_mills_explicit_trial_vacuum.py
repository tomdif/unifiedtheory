#!/usr/bin/env python3
"""Independent diagnostics for ExplicitWilsonTrialVacuum.txt."""
import json
from pathlib import Path
import numpy as np
from scipy.special import roots_jacobi, iv
from threadpoolctl import threadpool_limits


def mul(a, b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]


def inv(a):
    return a*np.array([1.,-1.,-1.,-1.])


def plaquette(q):
    return 2*mul(mul(mul(q[0],q[1]),inv(q[2])),inv(q[3]))[0]


def original_cases():
    rng=np.random.default_rng(271828)
    x,weight=roots_jacobi(96,.5,.5)
    axes=np.r_[np.eye(3),-np.eye(3)]
    out=[]
    for beta in [.02,.1,.5,2.]:
        z=float((2/np.pi)*np.sum(weight*np.exp(beta*x)))
        expected_z=2*iv(1,beta)/beta
        a1=float(iv(2,beta)/iv(1,beta))
        probabilities=weight*np.exp(beta*x)
        probabilities/=probabilities.sum()
        q=rng.normal(size=(4,4));q/=np.linalg.norm(q,axis=1)[:,None]
        base=plaquette(q)
        errors=[]
        for edge in range(4):
            got=0.
            for scalar,prob in zip(x,probabilities):
                for axis in axes:
                    s=np.r_[scalar,np.sqrt(1-scalar*scalar)*axis]
                    updated=q.copy();updated[edge]=mul(q[edge],s)
                    got+=prob*plaquette(updated)/6
            errors.append(abs(got-a1*base))
        assert abs(z-expected_z)<2e-12
        assert max(errors)<2e-12
        out.append({'beta':beta,'normalization_error':abs(z-expected_z),
                    'max_original_oriented_link_error':max(errors),
                    'physical_plaquette_eigenvalue':a1**4})
    return out


def volume_cases():
    out=[]
    for beta in [.02,.1,.5,2.]:
        a1=float(iv(2,beta)/iv(1,beta))
        threshold=4*np.log(1/a1)/(3*beta)
        samples=[]
        for n in [4,8,16,32]:
            log_q_upper=-3*beta*n**3
            failed=log_q_upper<=4*np.log(a1)
            assert failed==(n**3>=threshold)
            samples.append({'side':n,'log_q_upper':log_q_upper,
                            'global_certificate_provably_fails':bool(failed)})
        assert samples[-1]['global_certificate_provably_fails']
        out.append({'beta':beta,'vertex_threshold':float(threshold),'volumes':samples})
    return out


def product_cases():
    s=.3;u=.2
    c=np.array([[1+s,1-s],[1-s,1+s]])/2
    w=np.diag([1.,np.exp(-u)])
    k=w@c@w
    phi=np.array([1.,np.exp(u)])
    row=(k@phi)/phi
    transformed=(k*phi[None,:])/(k@phi)[:,None]
    assert np.max(abs(transformed-c))<1e-14
    q=float(phi@k@phi/(phi@phi))
    assert abs(q-2/(1+np.exp(2*u)))<1e-14
    assert abs(max(row)-1)<1e-14
    one=np.linalg.eigvalsh(k)
    exact_ratio=float(one[0]/one[1])
    local_upper=s/q
    assert exact_ratio<=local_upper<1
    out=[]
    for count in [1,2,4,8]:
        full=np.ones((1,1))
        for _ in range(count):full=np.kron(full,k)
        eig=np.linalg.eigvalsh(full)
        ratio=float(eig[-2]/eig[-1])
        assert abs(ratio-exact_ratio)<2e-12
        assert ratio<=local_upper+1e-12
        out.append({'factors':count,'matrix_dimension':len(full),
                    'exact_normalized_second_eigenvalue':ratio,
                    'local_certificate_upper':local_upper,
                    'global_certificate_passes':bool(q**count>s),
                    'global_trial_rayleigh_over_max_row':q**count})
    assert out[0]['global_certificate_passes']
    assert not out[-1]['global_certificate_passes']
    return out


def main():
    with threadpool_limits(limits=1):
        result={'status':'PASS','high_level_checks':12,
                'original_oriented_plaquettes':original_cases(),
                'original_Wilson_volume_thresholds':volume_cases(),
                'independent_product_local_repair':product_cases(),
                'physical_continuum_mass_gap_proved':False}
    path=Path(__file__).resolve().parents[1]/'tmp/ym-explicit-trial-vacuum-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'high_level_checks':12,'output':str(path)}))


if __name__=='__main__':
    main()
