#!/usr/bin/env python3
"""Original Wilson source-fusion coefficients and full-path influence graph.

No unknown physical Perron state is replaced by a finite cubature.
The coefficient probes audit the analytical fixed-volume expansion;
the strong-coupling theorem is the continuous comparison proof.
"""
import itertools
import json
import math

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve
from scipy.special import ive
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_swarm_local_innovation_sweep import sphere_nodes


def conditional_coefficients(field,faces,edge):
    output=[];copy=field.copy()
    for basis in np.eye(4):
        copy[edge]=basis
        output.append(gradients(copy,faces)[0][:,0])
    return np.array(output).T


def original_fusion_checks():
    rng=np.random.default_rng(202611161131)
    _,edges,faces,_,_=lattice(6,3)
    edge=edges[((0,0,0),0)]
    incident=faces[np.any(faces==edge,axis=1)]
    assert len(incident)==4
    paths=[set(int(j) for j in face if j!=edge) for face in incident]
    assert len(set.union(*paths))==12
    nodes,weights=sphere_nodes();rows=[]
    for trial in range(8):
        field=qexp(rng.normal(size=(len(edges),3)))
        staples=conditional_coefficients(field,incident,edge)
        assert np.max(abs(np.sum(staples*staples,axis=1)-1))<2e-14
        a0=staples[0];total=staples.sum(axis=0)
        loops=staples[1:]@a0
        W=nodes@a0;V=nodes@total
        gamma=a0@total-W*V
        G1=-3*W*V+gamma
        assert abs(weights@G1)<2e-13
        expected=(1+loops.sum())/4
        assert abs(weights@(W*V)-expected)<2e-14
        exacts=[]
        for beta in (.01,.005):
            probability=weights*np.exp(beta*V);probability/=probability.sum()
            conditional=float(probability@W)
            fieldnorm=np.linalg.norm(total)
            exact=(ive(2,beta*fieldnorm)/ive(1,beta*fieldnorm))*(a0@total)/fieldnorm
            assert abs(conditional-exact)<2e-13
            # Assemble only the analytically derived coefficients of Pg;
            # this is not a numerical computation of the unknown vacuum.
            a1=ive(2,beta)/ive(1,beta)
            retained=(-3*a1**4*conditional+3*beta**5/1024)/beta**5
            exacts.append(retained)
        extrapolated=(4*exacts[1]-exacts[0])/3
        predicted=-3*loops.sum()/1024
        assert abs(extrapolated-predicted)<2e-10
        rows.append(dict(trial=trial,original_spatial_faces=4,
                         fused_loop_values=loops.tolist(),conditional_linear_coefficient=expected,
                         retained_beta5_coefficient=predicted,
                         independent_Bessel_assembly=extrapolated))
    return rows


def exact_Haar_channel_checks():
    # Q8 is an exact degree-two quaternion cubature. The four disjoint
    # original three-edge paths have independent Haar product holonomies.
    nodes=np.concatenate((np.eye(4),-np.eye(4)))
    indices=np.array(list(itertools.product(range(8),repeat=4)))
    a=nodes[indices];loops=np.einsum('id,ijd->ij',a[:,0],a[:,1:])
    gram=loops.T@loops/len(loops)
    assert np.max(abs(gram-np.eye(3)/4))<1e-15
    assert np.max(abs(loops.mean(axis=0)))<1e-15
    leading=-3*loops.sum(axis=1)/1024
    norm=float(leading@leading/len(leading))
    assert abs(norm-27/2**22)<1e-18
    # The Perron-current constant is the exact3/4 self-channel.
    total=a.sum(axis=1)
    gamma_average=.75*np.einsum('id,id->i',a[:,0],total)
    assert abs(gamma_average.mean()-.75)<1e-15
    return [dict(disjoint_path_tuples=len(indices),fused_loop_Gram=gram.tolist(),
                 retained_source_beta10_norm=norm,predicted_norm=27/2**22,
                 Perron_current_Haar_constant=float(gamma_average.mean()))]


def original_temporal_influence_checks():
    rng=np.random.default_rng(202611161132)
    _,edges,faces,_,_=lattice(4,4)
    edge=edges[((0,0,0,0),0)]
    incident=faces[np.any(faces==edge,axis=1)]
    assert len(incident)==6
    neighbors=set(int(j) for face in incident for j in face if j!=edge)
    assert len(neighbors)==18
    nodes,weights=sphere_nodes();rows=[]
    for trial,beta in enumerate((.01,.03,.05,.1,.3,1.)):
        field=qexp(rng.normal(size=(len(edges),3)))
        chosen=sorted(neighbors)[trial]
        assert np.count_nonzero(np.any(incident==chosen,axis=1))==1
        old=conditional_coefficients(field,incident,edge).sum(axis=0)
        field[chosen]=qexp(rng.normal(size=3))
        new=conditional_coefficients(field,incident,edge).sum(axis=0)
        oscillation=2*beta*np.linalg.norm(new-old)
        assert oscillation<=4*beta+2e-13
        p=weights*np.exp(beta*(nodes@old));p/=p.sum()
        q=weights*np.exp(beta*(nodes@new));q/=q.sum()
        tv=float(abs(p-q).sum()/2)
        assert tv<=math.tanh(beta)+2e-7
        rows.append(dict(beta=beta,original_incident_faces=6,distinct_neighbors=18,
                         changed_neighbor=chosen,conditional_log_oscillation=oscillation,
                         quadrature_TV=tv,uniform_bound=math.tanh(beta)))
    return rows


def augmented_slab_graph(n,depth):
    sites=list(itertools.product(range(n),repeat=3));edges={};time=[]
    for t in range(depth):
        for x in sites:
            for mu in range(3):
                edges[(x,t,mu)]=len(time);time.append(t)
            if t+1<depth:
                edges[(x,t,3)]=len(time);time.append(t)
    def move(x,mu):
        y=list(x);y[mu]=(y[mu]+1)%n;return tuple(y)
    faces=[]
    for t in range(depth):
        for x in sites:
            for mu in range(3):
                for nu in range(mu+1,3):
                    faces.append([edges[(x,t,mu)],edges[(move(x,mu),t,nu)],
                                  edges[(move(x,nu),t,mu)],edges[(x,t,nu)]])
                if t+1<depth:
                    faces.append([edges[(x,t,mu)],edges[(move(x,mu),t,3)],
                                  edges[(x,t+1,mu)],edges[(x,t,3)]])
    adj=sparse.lil_matrix((len(edges),len(edges)))
    for face in faces:
        for i in face:
            for j in face:
                if i!=j:adj[i,j]=1
    return edges,np.array(time),adj.tocsr()


def physical_time_tail_checks():
    rows=[];n=4
    for depth,beta in ((5,.02),(5,.04),(9,.02),(9,.04)):
        edges,time,adj=augmented_slab_graph(n,depth)
        degree=np.asarray(adj.sum(axis=0)).ravel()
        assert degree.max()==18
        rr,cc=adj.nonzero();assert np.max(abs(time[rr]-time[cc]))<=1
        x=(0,0,0);xm=(1,0,0);xn=(0,1,0)
        def square(t):return [edges[(x,t,0)],edges[(xm,t,1)],edges[(xn,t,0)],edges[(x,t,1)]]
        start=square(0);source=np.zeros(len(edges));source[start]=1
        c=18*math.tanh(beta);assert c<1
        response=spsolve(sparse.eye(len(edges))-math.tanh(beta)*adj,source)
        tails=[]
        for k in (1,depth//2,depth-1):
            value=float(response[square(k)].sum())
            bound=4*c**k/(1-c)
            assert value<=bound+1e-12
            tails.append(dict(time_steps=k,actual_influence_column_sum=value,common_rate_bound=bound))
        rows.append(dict(spatial_side=n,temporal_slices=depth,beta=beta,variables=len(edges),
                         max_original_degree=float(degree.max()),c_beta=c,temporal_tails=tails))
    return rows


def main():
    with threadpool_limits(limits=1):
        fusion=original_fusion_checks();haar=exact_Haar_channel_checks()
        influence=original_temporal_influence_checks();time=physical_time_tail_checks()
    result=dict(status='PASS',high_level_checks=sum(map(len,(fusion,haar,influence,time))),
                scope='Original Wilson retained-source coefficients and actual augmented-path strong-coupling comparison; no continuum beta-to-infinity bound.',
                original_source_fusion=fusion,exact_Haar_retained_channels=haar,
                original_conditional_influences=influence,augmented_physical_time_tails=time)
    dest=ROOT/'tmp'/'ym-swarm-wilson-source-closure-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],
                         diagnostic=str(dest),physical_strong_coupling_threshold=math.atanh(1/18)),indent=2))


if __name__=='__main__':main()
