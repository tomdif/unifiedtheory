#!/usr/bin/env python3
"""Full bridge matrices and actual-vacuum Wilson conditional ratio checks.

The graph calculations are finite exact-form diagnostics of the analytical
counterexample, not Wilson examples. The positive quaternion cubatures
audit original-word conditional identities, not continuous spectra.
"""
import itertools
import json
import math

import networkx as nx
import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_connected_physical import wilson_cubature


def girth(graph):
    answer=len(graph)+1
    for source in graph:
        distance={source:0};parent={source:None};queue=[source]
        for u in queue:
            for v in graph[u]:
                if v not in distance:
                    distance[v]=distance[u]+1;parent[v]=u;queue.append(v)
                elif parent[u]!=v and parent[v]!=u:
                    answer=min(answer,distance[u]+distance[v]+1)
    return answer


def bridge_matrix(P):
    # C=B*B in ordinary Euclidean coordinates, which have the same
    # operator matrix as L2(uniform). Do not insert a spurious 1/M.
    count=len(P);two=P@P
    products=P[:,:,None]*P[None,:,:]
    # products[a,x,b], now rows (a,b), columns x.
    products=products.transpose(0,2,1).reshape(count*count,count)
    denominator=two.reshape(-1)
    nonzero=denominator>1e-15
    B=products[nonzero]/np.sqrt(denominator[nonzero,None])
    C=B.T@B
    assert np.max(abs(C-C.T))<3e-14
    assert np.max(abs(C.sum(axis=1)-1))<2e-12
    return np.eye(count)-C


def graph_case(name,graph,bipartition=False):
    degree=set(dict(graph.degree()).values())
    assert len(degree)==1
    d=degree.pop();g=girth(graph);assert g>8
    adjacency=nx.to_numpy_array(graph,nodelist=range(len(graph)))
    R=adjacency/d;fullP=R@R
    if bipartition:
        colors=nx.algorithms.bipartite.color(graph)
        keep=np.array([i for i in range(len(graph)) if colors[i]==0])
    else:
        keep=np.arange(len(graph))
    P0=fullP[np.ix_(keep,keep)];count=len(P0)
    assert np.max(abs(P0.sum(axis=1)-1))<1e-14
    r0=(2*d-1)/d**3;r2=(3*d-2)/d**4
    s2=(2*d*d+d-2)/d**8
    c2=r2+s2*(1/r0-1/r2);c4=1/(d**5*(2*d-1))
    eye=np.eye(count)
    predicted=d*d*(eye-P0)@((c2+c4*(d-1)*(d-2))*eye+c4*d*d*P0)
    L0=bridge_matrix(P0)
    polynomial_error=float(np.max(abs(predicted-L0)))
    assert polynomial_error<2e-13
    pd=1-(1-1/d)**3
    assert linalg.eigvalsh(pd*eye-L0)[0]>-3e-13
    # Independently enumerate the event that endpoints are distance4.
    full_distance=np.array([[nx.shortest_path_length(graph,a,b)
                            for b in keep] for a in keep])
    good=full_distance==4
    good_given_middle=np.einsum('xa,xb,ab->x',P0,P0,good)
    reconstruction_probability_error=float(np.max(abs(good_given_middle-(1-1/d)**3)))
    assert reconstruction_probability_error<2e-13
    rows=[]
    for epsilon in (0.,1e-5,.003,.05):
        P=(1-epsilon)*P0+epsilon*np.ones((count,count))/count
        L=bridge_matrix(P);A=eye-P@P
        spectral=linalg.eigvalsh(P)
        assert spectral[0]>-5e-13
        if epsilon>0: assert P.min()>0
        forward=float(linalg.eigvalsh(A-L)[0]);assert forward>-8e-13
        upper=(1-epsilon)**2*pd+4*(2*epsilon-epsilon**2)
        norm=float(linalg.eigvalsh(L)[-1]);assert norm<=upper+3e-12
        gap=float(linalg.eigvalsh(A)[1])
        # Full centered generalized eigenvalues, not matrix diagonals.
        Q=linalg.null_space(np.ones((1,count)))
        centeredL=Q.T@L@Q;centeredA=Q.T@A@Q
        reverse_constant=float(linalg.eigvalsh(centeredA,centeredL)[-1])
        rows.append(dict(epsilon=epsilon,minimum_transition=float(P.min()),
            minimum_transfer_eigenvalue=float(spectral[0]),physical_two_step_gap=gap,
            innovation_norm=norm,certified_innovation_upper=upper,
            forward_form_minimum=forward,full_centered_reverse_constant=reverse_constant))
    return dict(name=name,original_vertices=len(graph),transfer_states=count,degree=d,
        girth=g,restricted_to_bipartition=bipartition,polynomial_error=polynomial_error,
        reconstruction_probability_error=reconstruction_probability_error,
        full_bridge_matrix_cases=rows)


def wilson_case(beta,magnetic_ratio,block):
    data=wilson_cubature(beta,magnetic_ratio)
    indices=data['indices'];h=data['h'];pi=data['pi'];P=data['P'];C=data['C'];w=data['w']
    r=h/w;outside=[mu for mu in range(3) if mu not in block]
    _,groups=np.unique(indices[:,outside],axis=0,return_inverse=True)
    ngroups=int(groups.max()+1)
    rng=np.random.default_rng(2026112000+int(100*beta)+len(block)+int(magnetic_ratio))
    upper=8*beta*len(block);lower=math.exp(-upper)
    maximum_identity_error=0.;maximum_log_ratio_osc=0.;minimum_ratio=math.inf
    maximum_variance_defect=-math.inf;maximum_r_osc=0.
    for group in range(ngroups):
        keep=np.flatnonzero(groups==group)
        maximum_r_osc=max(maximum_r_osc,float(np.ptp(np.log(r[keep]))))
    assert maximum_r_osc<=2*beta*len(block)+2e-11
    for _ in range(96):
        a,b=rng.integers(len(P),size=2)
        group=int(rng.integers(ngroups));keep=np.flatnonzero(groups==group)
        # Direct actual Markov bridge, conditioned also on slice exterior.
        nu=P[a,keep]*P[keep,b];nu/=nu.sum()
        conditional_pi=pi[keep]/pi[keep].sum()
        factor=C[a,keep]*C[keep,b]/r[keep]**2
        ratio=factor/(conditional_pi@factor)
        direct_ratio=nu/conditional_pi
        maximum_identity_error=max(maximum_identity_error,
            float(np.max(abs(direct_ratio-ratio)/np.maximum(1.,abs(ratio)))))
        maximum_log_ratio_osc=max(maximum_log_ratio_osc,float(np.ptp(np.log(factor))))
        minimum_ratio=min(minimum_ratio,float(direct_ratio.min()))
        assert direct_ratio.min()>=lower*(1-4e-11)
        assert np.ptp(np.log(factor))<=upper+4e-11
        f=rng.normal(size=len(keep))
        vpi=conditional_pi@(f-(conditional_pi@f))**2
        vnu=nu@(f-(nu@f))**2
        maximum_variance_defect=max(maximum_variance_defect,float(lower*vpi-vnu))
        assert lower*vpi<=vnu+2e-13
    assert maximum_identity_error<1e-11
    return dict(beta=beta,magnetic_ratio=magnetic_ratio,block=list(block),
        original_quaternion_cubature_states=len(P),sampled_actual_conditionals=96,
        normalized_ratio_relative_error=maximum_identity_error,
        log_ratio_oscillation=maximum_log_ratio_osc,log_ratio_oscillation_upper=upper,
        actual_density_ratio_minimum=minimum_ratio,certified_density_lower=lower,
        maximum_variance_lower_bound_defect=maximum_variance_defect,
        maximum_log_r_oscillation=maximum_r_osc)


if __name__=='__main__':
    with threadpool_limits(limits=1):
        # An explicitly given LCF graph; regularity and girth are computed,
        # not assumed from its conventional name. Independent published
        # generator: GraphStream Tutte12CageGraphGenerator.
        shifts=[17,27,-13,-59,-35,35,-11,13,-53,53,-27,21,57,11,-21,-57,59,-17]
        cage=nx.LCF_graph(126,shifts,7)
        graph_rows=[graph_case('cycle9',nx.cycle_graph(9)),
                    graph_case('cycle11',nx.cycle_graph(11)),
                    graph_case('cubic_girth12_bipartition',cage,True)]
        for row in graph_rows: print(json.dumps(row),flush=True)
        wilson_rows=[]
        for beta,magnetic,block in itertools.product((.2,.8,1.5),(1.,3.),((0,),(0,1))):
            row=wilson_case(beta,magnetic,block);wilson_rows.append(row)
            print(json.dumps(row),flush=True)
    result=dict(status='PASS',date='2026-11-16',
        high_level_complete_graph_cases=len(graph_rows),
        nested_full_bridge_matrices=sum(len(x['full_bridge_matrix_cases']) for x in graph_rows),
        high_level_Wilson_cubature_cases=len(wilson_rows),
        nested_conditional_ratio_checks=sum(x['sampled_actual_conditionals'] for x in wilson_rows),
        graph_rows=graph_rows,Wilson_rows=wilson_rows,
        graph_scope='Abstract reversible PSD transfers, not Wilson configurations; asymptotic theorem proved analytically with cited graph existence.',
        Wilson_scope='Actual Perron law of positive eight-point SU(2) original-word cubatures; continuous comparison proved analytically, spectra not certified by cubature.',
        physical_continuum_mass_gap_proved=False)
    (ROOT/'tmp/ym-swarm-retained-innovation-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
