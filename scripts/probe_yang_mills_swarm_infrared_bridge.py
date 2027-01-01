#!/usr/bin/env python3
"""Exact Schur/norm and accumulated-gap identities; no Wilson gap claim."""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def inverse_root(M):
    values, vectors = linalg.eigh((M+M.T.conj())/2)
    assert values[0] > 0
    return (vectors/np.sqrt(values))@vectors.T.conj()


def schur(H, U, V):
    A, B, D = U.T@H@U, U.T@H@V, V.T@H@V
    K = linalg.solve(D, B.T, assume_a='pos')
    S = A-B@K
    Z = np.eye(U.shape[1])+K.T@K
    Zi = inverse_root(Z)
    next_H = Zi@S@Zi
    return dict(A=A,B=B,D=D,K=K,S=S,Z=Z,next_H=(next_H+next_H.T)/2,
                mu=float(linalg.eigvalsh(D)[0]))


def random_checks():
    rng=np.random.default_rng(2026111687); rows=[]
    for size in (3,5,8):
        for trial in range(6):
            R=rng.normal(size=(size,size)); H=R.T@R+.03*np.eye(size)
            rotation=linalg.qr(rng.normal(size=(size,size)))[0]
            count=1+trial%(size-1); U,V=rotation[:,:count],rotation[:,count:]
            data=schur(H,U,V)
            gap=float(linalg.eigvalsh(H)[0]); m=float(linalg.eigvalsh(data['next_H'])[0])
            lower=1/(1/m+1/data['mu'])
            assert lower<=gap+2e-12 and gap<=m+2e-12
            normalized_mu=data['mu']/float(linalg.eigvalsh(H)[-1])
            assert linalg.eigvalsh(data['Z'])[-1]<=1/normalized_mu+2e-12
            u=rng.normal(size=count); v=rng.normal(size=size-count)
            f=U@u+V@v
            residual=v+data['K']@u
            energy=u@data['S']@u+residual@data['D']@residual
            lift=U@u-V@data['K']@u
            assert abs(f@H@f-energy)<2e-10
            assert abs(lift@lift-u@data['Z']@u)<2e-11
            z=.2*min(m,data['mu'])
            shifted=data['D']-z*np.eye(size-count)
            Fz=data['A']-z*np.eye(count)-data['B']@linalg.solve(shifted,data['B'].T,assume_a='pos')
            remainder=z*z*data['K'].T@linalg.solve(shifted,data['K'],assume_a='pos')
            assert np.linalg.norm(Fz-(data['S']-z*data['Z']-remainder))<2e-10
            upper=z*z/(data['mu']-z)*(data['Z']-np.eye(count))
            assert linalg.eigvalsh(remainder)[0]>=-2e-11
            assert linalg.eigvalsh(upper-remainder)[0]>=-2e-11
            rows.append(dict(size=size,trial=trial,gap=gap,fast_gap=data['mu'],
                             normalized_Schur_gap=m,harmonic_lower=lower,
                             spectral_parameter=z,signed_Feshbach_remainder_norm=float(linalg.norm(remainder,2))))
    return rows


def sharpness_and_missing_norm():
    rows=[]
    for k in (1.,3.,10.,100.):
        # D=S=1 gives no uniform full gap unless Z is retained.
        H=np.array([[1+k*k,k],[k,1.]])
        gap=2/(np.trace(H)+math.sqrt(np.trace(H)**2-4))
        data=schur(H,np.eye(2)[:,:1],np.eye(2)[:,1:])
        assert abs(data['S'][0,0]-1)<1e-10
        assert abs(data['Z'][0,0]-(1+k*k))<1e-10
        assert abs(data['next_H'][0,0]-1/(1+k*k))<1e-12
        # Independent family saturating the universal harmonic bound.
        m,mu=.7,1.3
        sharp=np.array([[m*(1+k*k)+mu*k*k,mu*k],[mu*k,mu]])
        sharp_gap=2*linalg.det(sharp)/(np.trace(sharp)+math.sqrt(np.trace(sharp)**2-4*linalg.det(sharp)))
        target=m*mu/(m+mu)
        assert sharp_gap>=target-1e-10
        rows.append(dict(coupling=k,unweighted_coarse_gap=1.,fast_gap=1.,
                         actual_gap=gap,harmonic_metric=1+k*k,
                         normalized_coarse_gap=1/(1+k*k),
                         sharp_example_gap=float(sharp_gap),sharp_limit=target))
    return rows


def cycle_hierarchy(n):
    # Exact massless one-particle |curl| analogue. Its gap is known
    # analytically; the finite hierarchy is a test, not a fitted rate.
    points=np.arange(n); modes=np.exp(2j*math.pi*points[:,None]*points[None,:]/n)/math.sqrt(n)
    frequencies=2*np.sin(math.pi*points/n)
    H=(modes*frequencies)@modes.conj().T; H=H.real
    initial=float(frequencies[1]); inverse_cost=0.; levels=[]
    while len(H)>2:
        size=len(H); U=np.zeros((size,size//2)); V=U.copy()
        for j in range(size//2):
            U[2*j:2*j+2,j]=1/math.sqrt(2)
            V[2*j:2*j+2,j]=np.array([1,-1])/math.sqrt(2)
        data=schur(H,U,V); H=data['next_H']; inverse_cost+=1/data['mu']
        eigen=linalg.eigvalsh(H)
        assert abs(eigen[0])<5e-12 and eigen[1]>0
        # The vacuum/constant vector must survive every changed norm.
        assert np.linalg.norm(H@np.ones(len(H)))<2e-11
        levels.append(dict(retained_dimension=len(H),fast_gap=data['mu'],
                           coarse_gap=float(eigen[1]),largest_Z=float(linalg.eigvalsh(data['Z'])[-1])))
    terminal=float(linalg.eigvalsh(H)[1])
    lower=1/(1/terminal+inverse_cost)
    assert lower<=initial+2e-12 and initial<=terminal+2e-12
    # A literal two-half block average loses an exact lowest mode.
    phase=np.cos(2*math.pi*(points+.5)/n)
    averages=np.array([phase[:n//2].sum(),phase[n//2:].sum()])
    assert np.linalg.norm(averages)<2e-12*n
    original=(modes*frequencies)@modes.conj().T
    assert np.linalg.norm(original@phase-initial*phase)<2e-11
    return dict(side=n,exact_original_gap=initial,terminal_gap=terminal,
                accumulated_inverse_fast_gap=inverse_cost,rigorous_hierarchy_lower=lower,
                omitted_low_mode_block_average_error=float(np.linalg.norm(averages)),levels=levels)


def comparison_error_checks():
    rows=[]
    for J in (1,2,5,10,30):
        eps=np.linspace(.01,.06,J); a=1-eps
        mu=2.**(-np.arange(J)); terminal=.3*2.**(-J)
        gap=terminal
        for j in reversed(range(J)):
            gap=1/(1/(a[j]*gap)+1/mu[j])
        weight=1.; inverse=0.
        for j in range(J):
            inverse+=weight/mu[j]
            weight/=a[j]
        inverse+=weight/terminal
        assert abs(gap*inverse-1)<2e-14
        simple=math.exp(np.log(a).sum())/(1/terminal+sum(1/mu))
        assert simple<=gap*(1+1e-14)
        rows.append(dict(levels=J,exact_recursive_bound=float(gap),
                         weighted_inverse_bound=float(1/inverse),
                         summed_log_defect=float(-np.log(a).sum()),
                         simplified_bound=float(simple)))
    return rows


def main():
    with threadpool_limits(limits=1):
        random=random_checks(); sharp=sharpness_and_missing_norm()
        cycles=[cycle_hierarchy(n) for n in (8,16,32,64,128)]
        errors=comparison_error_checks()
    result=dict(status='PASS',scope='Exact abstract physical-form bridge and explicitly massless comparison; no actual Wilson fast/terminal estimate.',
                high_level_checks=len(random)+len(sharp)+len(cycles)+len(errors),
                random_Schur_checks=random,missing_norm_and_sharpness=sharp,
                massless_hierarchies=cycles,relative_error_weights=errors)
    path=ROOT/'tmp'/'ym-swarm-infrared-bridge-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],
                         diagnostic=str(path),largest_massless_case=cycles[-1]),indent=2))


if __name__=='__main__':
    main()
