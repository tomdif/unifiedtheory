#!/usr/bin/env python3
"""Original cubic first-vacuum corrector: Fourier and real Hermite audits.

This is the derivative forced by the hard Gaussian transfer jet. No
uniform interacting-vacuum expansion or physical mass gap is inferred.
"""
import itertools
import json
import math
import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_interacting_remainder import modes, contracted_vertex, vertex, PAIRS


def dressing_coefficient(n):
    data=modes(n);variance=corrector=first_transfer=energy_moment=0.
    for ip in range(1,data['N']):
        ir,C=contracted_vertex(data,ip)
        keep=(np.arange(data['N'])!=0)&(ir!=0)
        E=data['f'][ip]+data['f'][keep]+data['f'][ir[keep]]
        weights=C[keep]/data['N']
        variance+=float(np.sum(weights))
        corrector+=float(np.sum(weights/np.tanh(E/2)**2))/4
        first_transfer+=float(np.sum(weights*(1+np.exp(-E))**2))/4
        energy_moment+=float(np.sum(weights*E/np.tanh(E/2)**2))/4
    assert corrector>=variance/4-2e-12
    assert corrector<=22508*data['N']
    return dict(side=n,volume=data['N'],original_cubic_variance=variance,
                first_transfer_source_norm_squared=first_transfer,
                first_vacuum_corrector_norm_squared=corrector,
                corrector_norm_squared_per_volume=corrector/data['N'],
                corrector_H0_energy=energy_moment,
                uniform_upper_bound=22508*data['N'])


def real_hermite_check(n,expected):
    N=n**3;points=np.indices((n,n,n)).reshape(3,-1).T
    index=np.arange(N).reshape(n,n,n)
    D=np.zeros((3*N,N));curl=np.zeros((3*N,3*N));rows=[]
    for x,point in enumerate(points):
        for mu in range(3):
            target=point.copy();target[mu]=(target[mu]+1)%n
            D[3*x+mu,x]+=1;D[3*x+mu,index[tuple(target)]]-=1
        for j,(mu,nu) in enumerate(PAIRS):
            xp=point.copy();xp[mu]=(xp[mu]+1)%n
            xq=point.copy();xq[nu]=(xq[nu]+1)%n
            a,b,c,d=3*x+mu,3*index[tuple(xp)]+nu,3*index[tuple(xq)]+mu,3*x+nu
            curl[3*x+j,[a,b,c,d]]+=[1,1,-1,-1]
            B=np.zeros((3,3*N))
            B[0,[a,b]]+=1;B[1,b]+=1;B[1,c]-=1;B[2,[c,d]]-=1
            rows.append(B)
    Q=linalg.null_space(np.column_stack((D[:,1:],np.tile(np.eye(3),(N,1)))).T)
    lam,U=linalg.eigh(Q.T@curl.T@curl@Q)
    sigma=1/(2*np.sqrt(lam+lam*lam/4));f=2*np.arcsinh(np.sqrt(lam)/2)
    factor=(Q@U)*np.sqrt(sigma)
    triples=np.array(list(itertools.combinations(range(len(lam)),3)))
    coefficients=np.zeros(len(triples))
    for B in rows:
        columns=np.transpose((B@factor)[:,triples],(1,0,2))
        coefficients+=np.einsum('ni,ni->n',columns[:,:,0],np.cross(columns[:,:,1],columns[:,:,2]))
    energies=f[triples].sum(axis=1)
    source=-.5*(1+np.exp(-energies))*coefficients
    corrector=-.5*coefficients/np.tanh(energies/2)
    real_norm=6*float(corrector@corrector)
    real_source_norm=6*float(source@source)
    residual=(np.exp(-energies)-1)*corrector+source
    errors=dict(corrector_norm_error=abs(real_norm-expected['first_vacuum_corrector_norm_squared']),
        first_source_norm_error=abs(real_source_norm-expected['first_transfer_source_norm_squared']),
        first_eigenvector_equation_error=float(np.max(abs(residual))))
    assert max(errors.values())<3e-10
    return dict(side=n,real_spatial_modes=len(lam),three_mode_determinants=len(triples),
                real_Hermite_corrector_norm_squared=real_norm,**errors)


def projected_vertex(p,q):
    r=-p-q
    def P(k):
        d=1-np.exp(1j*k);return np.eye(3)-np.outer(d,d.conj())/float(np.vdot(d,d).real)
    u=P(p)@np.array([0.,1.,0.]);v=P(q)@np.array([1.,0.,0.])
    w=P(r)@np.array([1.,-1.,0.])/math.sqrt(2)
    return np.einsum('ijk,i,j,k->',vertex(p,q[None],r[None])[0],u,v,w)


def positive_bulk_checks():
    p0=np.array([math.pi/2,0.,0.]);q0=np.array([0.,math.pi/2,0.])
    exact=2*math.sqrt(2)*(1-1j)
    assert abs(projected_vertex(p0,q0)-exact)<3e-14
    delta=1/512;rng=np.random.default_rng(2026111604);rows=[]
    for trial in range(16):
        p=p0+rng.uniform(-delta,delta,3);q=q0+rng.uniform(-delta,delta,3)
        amplitude=projected_vertex(p,q)
        assert abs(amplitude-exact)<=792*delta+2e-12 and abs(amplitude)>=2
        rows.append(dict(trial=trial,amplitude_absolute=float(abs(amplitude)),
                         change_from_exact_center=float(abs(amplitude-exact)),
                         deterministic_change_ceiling=792*delta))
    return rows


def main():
    with threadpool_limits(limits=1):
        finite=[dressing_coefficient(n) for n in (2,3,4,6,8)]
        real=[real_hermite_check(n,finite[n-2]) for n in (2,3)]
        bulk=positive_bulk_checks()
    delta=1/512
    out=dict(status='PASS',finite_volume_corrector_cases=finite,
        independent_real_Hermite_checks=real,positive_bulk_vertex_checks=bulk,
        analytic_lower_constant=delta**6/((2*math.pi)**6*(8*math.sqrt(3))**3),
        lower_bound_side_threshold=math.ceil(2*math.pi/delta),
        uniform_upper_constant=22508,
        exact_algebraic_first_vacuum_corrector=True,
        uniform_full_vacuum_expansion_proved=False,
        true_vacuum_fidelity_asymptotic_proved=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-vacuum-dressing-norm-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(finite),len(real),len(bulk)],finite=finite)))


if __name__=='__main__':
    main()
