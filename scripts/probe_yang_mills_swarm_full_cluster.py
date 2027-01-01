#!/usr/bin/env python3
"""Complete lowest color-singlet two-quantum cluster of the local Wilson jet.

Computes every off-diagonal entry, not merely diagonal trial values.
The finite-volume perturbative cluster is not a physical mass spectrum.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT, real_fourth_moment, direct_entry, mixing_matrix, minors
from probe_yang_mills_swarm_interacting_remainder import PAIRS
from probe_yang_mills_swarm_grouped_cancellation import coefficient as radial_coefficient
from probe_yang_mills_swarm_coupled_slab import closed_coefficients


def model(n):
    N=n**3;points=np.indices((n,n,n)).reshape(3,-1).T;index=np.arange(N).reshape(n,n,n)
    D=np.zeros((3*N,N));H=D.copy();curl=np.zeros((3*N,3*N));faces=[];target=[]
    source=np.repeat(np.arange(N),3)
    for x,point in enumerate(points):
        for mu in range(3):
            neighbor=point.copy();neighbor[mu]=(neighbor[mu]+1)%n
            y=index[tuple(neighbor)];target.append(y)
            D[3*x+mu,x]+=1;D[3*x+mu,y]-=1
            H[3*x+mu,x]+=1;H[3*x+mu,y]+=1
        for j,(mu,nu) in enumerate(PAIRS):
            xm=point.copy();xm[mu]=(xm[mu]+1)%n
            xn=point.copy();xn[nu]=(xn[nu]+1)%n
            face=[3*x+mu,3*index[tuple(xm)]+nu,3*index[tuple(xn)]+mu,3*x+nu]
            faces.append(face);curl[3*x+j,face]+=[1,1,-1,-1]
    faces=np.array(faces);target=np.array(target)
    Q=linalg.null_space(np.column_stack((D[:,1:],np.tile(np.eye(3),(N,1)))).T)
    lam,U=linalg.eigh(Q.T@curl.T@curl@Q);Q=Q@U
    f=2*np.arcsinh(np.sqrt(lam)/2);q=np.exp(-f);sigma=1/(2*np.sqrt(lam+lam*lam/4))
    r=len(lam);m=int(np.count_nonzero(abs(lam-lam[0])<1e-11))
    W=linalg.null_space(np.ones((1,N)));ev,U=linalg.eigh(W.T@D.T@D@W)
    gauge=W@(U/np.sqrt(ev))@U.T
    Gamma=H@gauge@gauge.T@H.T
    dimension=2*r+N-1+3
    u=np.zeros((3*N,dimension));v=u.copy();z=np.zeros((N,dimension))
    u[:,:r]=Q*np.sqrt(sigma)
    v[:,:r]=Q*(q*np.sqrt(sigma));v[:,r:2*r]=Q*np.sqrt(q)
    z[:,2*r:2*r+N-1]=gauge
    constant=np.tile(np.eye(3),(N,1))/(2*math.sqrt(N))
    u[:,-3:]=-constant;v[:,-3:]=constant
    signs=np.array([1,1,-1,-1])
    words=np.concatenate((u[faces]*signs[None,:,None],v[faces]*signs[None,:,None],
        np.stack((z[source],v,-z[target],-u),axis=1)))
    weights=np.r_[np.full(6*N,.5),np.ones(3*N)]
    bases=[]
    for i in range(m):
        S=np.zeros((m,m));S[i,i]=1;bases.append(S)
    for i,j in itertools.combinations(range(m),2):
        S=np.zeros((m,m));S[i,j]=S[j,i]=1/math.sqrt(2);bases.append(S)
    bases=np.array(bases)
    return dict(n=n,N=N,r=r,m=m,lam=lam,f=f,q=q,sigma=sigma,Q=Q,Gamma=Gamma,
        words=words,weights=weights,triples=words[:,:3]+words[:,1:],bases=bases,
        fields=np.zeros((0,dimension)),haar=np.zeros(0),faces=faces)


def cubic_matrix(data):
    r,m=data['r'],data['m'];indices=np.array(list(itertools.combinations(range(r),3)))
    v=np.zeros(len(indices))
    # Only one complete spatial boundary, hence weight1 rather than1/2.
    for W in data['triples'][:3*data['N'],:,:r]:
        v+=minors(W,indices)
    V=np.zeros((r,r,r))
    for p in itertools.permutations(range(3)):
        sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        V[tuple(indices[:,p].T)]=sign*v
    acts=[]
    for S in data['bases']:
        act=np.zeros(len(indices))
        for i,j in zip(*np.nonzero(S)):
            for position in range(3):
                keep=indices[:,position]==i
                target=indices[keep].copy();target[:,position]=j
                act[keep]+=S[i,j]*V[tuple(target.T)]
        acts.append(act)
    acts=np.array(acts)
    energy=data['f'][indices].sum(axis=1)
    coth0=1/np.tanh(energy/2)
    cothshift=1/np.tanh((energy-2*data['f'][0])/2)
    h=np.sum(indices<m,axis=1)
    first=-2*np.sum(h*coth0*v*v)/m
    second_single=-2*np.sum(h*cothshift*v*v)/m
    second=-2*(acts*cothshift)@acts.T
    full=first*np.eye(len(acts))+second
    interaction=second-second_single*np.eye(len(acts))
    touched_norm=6*float(np.sum(v[h>=2]**2))
    bound=2/math.tanh(data['f'][0]/2)*touched_norm
    opnorm=float(np.max(abs(linalg.eigvalsh(interaction))))
    assert opnorm<=bound+2e-11
    return dict(matrix=full,interaction=interaction,single_scalar=first+second_single,
        two_lowest_leg_cubic_norm_squared=touched_norm,
        direct_interaction_bound=bound,interaction_operator_norm=opnorm)


def quartic_interaction(data):
    bases=data['bases'];words=data['words'];m=data['m'];r=data['r'];q=data['q'][0]
    # The Hessian of the complete original fourth-word expectation.
    E=np.eye(16).reshape(16,4,4)
    G=np.zeros((4,256,4,4))
    G[1]=np.repeat(E,16,axis=0);G[2]=np.tile(E,(16,1,1))
    Hess=real_fourth_moment(G)[3].reshape(16,16)
    L=words[...,:m];R=q*L+math.sqrt(1-q*q)*words[...,r:r+m]
    Cs=2*np.einsum('wip,bpq,wjq->bwij',L,bases,L,optimize=True).reshape(len(bases),len(words),16)
    Ct=2*np.einsum('wip,bpq,wjq->bwij',R,bases,R,optimize=True).reshape(len(bases),len(words),16)
    X=(Cs@Hess).reshape(len(bases),-1)
    Y=(Ct*data['weights'][None,:,None]).reshape(len(bases),-1)
    result=-X@Y.T/(6*q*q)
    assert np.max(abs(result-result.T))<3e-11
    return (result+result.T)/2


def temporal_interaction(data):
    Q=data['Q'][:,:data['m']]
    A=np.einsum('ei,bij,fj->bef',Q,data['bases'],Q,optimize=True).reshape(len(data['bases']),-1)
    return -2*(A*data['Gamma'].reshape(1,-1))@A.T


def independent_entries(data,matrix,cubic,radial):
    n,m=data['n'],data['m'];size=len(data['bases'])
    choose=list(range(size)) if n==2 else [0,1,m,m+1]
    # The mixing calculation uses the original slab; its new zero-mode
    # columns do not enter the conditional first variation.
    chosen=dict(data,bases=[data['bases'][i] for i in choose])
    mixed=mixing_matrix(chosen)
    density=radial['quotient_Jacobian']['coefficient']-closed_coefficients(n)['Delta_J']
    full=np.zeros((len(choose),len(choose)))
    for i,I in enumerate(choose):
        for j,J in enumerate(choose[:i+1]):
            direct=direct_entry(data['bases'][I],data['bases'][J],data)
            value=float(direct.sum()+mixed['quintic'][i,j]+mixed['cubic'][i,j])+(density if I==J else 0)
            full[i,j]=full[j,i]=value
    expected=matrix[np.ix_(choose,choose)]
    error=float(np.max(abs(full-expected)))
    assert error<3e-10
    return dict(independently_computed_entries=len(choose)*(len(choose)+1)//2,
        checked_basis_indices=choose,full_original_slab_matrix_error=error)


def run(n):
    data=model(n);m=data['m'];size=len(data['bases'])
    radial=radial_coefficient(n);soft=closed_coefficients(n)
    restored=radial['conditional_hard_cluster_form']-1.5*soft['Delta_J']+soft['finite_remainder']
    c=cubic_matrix(data);q4=quartic_interaction(data);t3=temporal_interaction(data)
    R=c['interaction']+q4+t3
    unit=np.r_[np.ones(m)/math.sqrt(m),np.zeros(size-m)]
    rrad=float(unit@R@unit);scalar=restored-rrad
    matrix=scalar*np.eye(size)+R
    eigen=linalg.eigvalsh(matrix)
    assert abs(float(unit@matrix@unit)-restored)<2e-12
    check=independent_entries(data,matrix,c,radial)
    return dict(side=n,spatial_lowest_dimension=m,singlet_cluster_dimension=size,
        radial_restored_coefficient=restored,single_leg_scalar=scalar,
        full_cluster_eigenvalues=eigen.tolist(),full_cluster_matrix=matrix.tolist(),
        full_cluster_operator_norm=float(max(abs(eigen))),
        interaction_operator_norm=float(max(abs(linalg.eigvalsh(R)))),
        spatial_cubic_interaction_operator_norm=c['interaction_operator_norm'],
        spatial_cubic_two_lowest_leg_norm_squared=c['two_lowest_leg_cubic_norm_squared'],
        spatial_cubic_direct_interaction_bound=c['direct_interaction_bound'],
        quartic_interaction_operator_norm=float(max(abs(linalg.eigvalsh(q4)))),
        temporal_interaction_operator_norm=float(max(abs(linalg.eigvalsh(t3)))),
        temporal_radial_interaction=float(unit@t3@unit),
        Hermitian_error=float(np.max(abs(matrix-matrix.T))),**check)


if __name__=='__main__':
    with threadpool_limits(limits=1):
        rows=[]
        for n in (2,3,4):
            row=run(n);rows.append(row)
            print(json.dumps({k:v for k,v in row.items() if k not in ('full_cluster_matrix','full_cluster_eigenvalues')}),flush=True)
    result=dict(status='PASS',rows=rows,physical_mass_gap_proved=False,
        scope='Complete lowest global-singlet cluster of a central restored local operator jet; not the full physical spectrum.')
    (ROOT/'tmp/ym-swarm-full-cluster-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
