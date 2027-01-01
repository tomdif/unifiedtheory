#!/usr/bin/env python3
"""Local path sweeps: original Wilson collars and projection algebra.

Finite quaternion cubatures audit exact algebra, not continuum spectra.
The continuous pair-angle estimate is proved in the companion note.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from scipy.special import roots_jacobi, roots_legendre
from scipy.sparse.linalg import svds
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_energy_generator import gradients


def projection_checks():
    rng = np.random.default_rng(20261116731)
    rows = []
    for r in (2, 3, 6):
        for dimension in (11, 23):
            I = np.eye(dimension)
            Q = []
            for j in range(r):
                frame, _ = linalg.qr(rng.normal(size=(dimension, dimension)))
                rank = 2 + (3*j) % (dimension-3)
                Q.append(frame[:, :rank] @ frame[:, :rank].T)
            D = sum((I-q for q in Q), start=np.zeros_like(I))
            R = I.copy()
            for q in Q:
                R = q @ R
            S = R.T @ R
            lower = float(linalg.eigvalsh(I-S-2*D/(r*(r+1)))[0])
            upper = float(linalg.eigvalsh(4*D-(I-S))[0])
            disturbance = float(linalg.eigvalsh(D-(I-R).T@(I-R))[0])
            assert min(lower, upper, disturbance) > -3e-12
            F = rng.normal(size=dimension)
            current = F.copy(); ds = []
            for q in Q:
                updated = q @ current
                ds.append(current-updated); current = updated
            loss = F@F-current@current
            identity = 2*sum(float(((I-q)@F)@d) for q,d in zip(Q,ds))
            assert abs(identity-loss-np.linalg.norm(F-current)**2) < 1e-11
            assert abs(loss-sum(d@d for d in ds)) < 1e-11
            for k in (1, 2, 7):
                Sk = np.linalg.matrix_power(S, k)
                assert linalg.eigvalsh(k*(I-S)-(I-Sk)@(I-Sk))[0] > -3e-12
            rows.append(dict(layers=r, dimension=dimension, lower_margin=lower,
                             upper_margin=upper, disturbance_margin=disturbance))
    return rows


def conditional_projection(indices, mass, block):
    outside = [j for j in range(indices.shape[1]) if j not in block]
    keys = indices[:, outside] if outside else np.zeros((len(indices),1), int)
    _, inverse = np.unique(keys, axis=0, return_inverse=True)
    total = np.bincount(inverse, weights=mass)
    root = np.sqrt(mass)
    same = inverse[:,None] == inverse[None,:]
    return same * root[:,None]*root[None,:] / total[inverse[:,None]]


def original_collar_checks():
    # Three parallel central-slice links at0,e1,e2; every other original
    # four-dimensional link is I. All16 incident faces remain present.
    _, edges, faces, _, _ = lattice(4,4)
    selected = [edges[((0,0,0,1),0)], edges[((0,1,0,1),0)],
                edges[((0,0,1,1),0)]]
    touched = np.any(np.isin(faces,selected),axis=1)
    assert int(touched.sum()) == 16
    rng = np.random.default_rng(20261116732)
    originals = []
    for trial in range(5):
        q,r,s = qexp(rng.normal(size=(3,3)))
        field = np.zeros((len(edges),4)); field[:,0] = 1
        field[selected] = [q,r,s]
        actual = float(gradients(field,faces[touched])[0][:,0].sum())
        expected = float(4*q[0]+5*r[0]+5*s[0]+q@r+q@s)
        assert abs(actual-expected) < 3e-13
        originals.append(dict(trial=trial, original_faces=16,
                              original_trace_sum=actual, collar_trace_sum=expected))
    # A positive finite cubature of that same original collar. Its
    # complete conditional projections and angles are computed directly.
    nodes = np.concatenate((np.eye(4)[:3],-np.eye(4)[:3]))
    ix = np.array(list(itertools.product(range(len(nodes)),repeat=3)))
    fields = nodes[ix]
    score = (4*fields[:,0,0]+5*fields[:,1,0]+5*fields[:,2,0]
             +np.sum(fields[:,0]*fields[:,1],axis=1)
             +np.sum(fields[:,0]*fields[:,2],axis=1))
    I = np.eye(len(ix)); rows = []
    for beta in (0., .05, .2, 1.):
        mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
        vacuum = np.sqrt(mass); Qall = np.outer(vacuum,vacuum)
        Q = [conditional_projection(ix,mass,(j,)) for j in range(3)]
        assert np.linalg.norm(Q[1]@Q[2]-Q[2]@Q[1]) < 2e-13
        angle = []
        for j in (1,2):
            Qpair = conditional_projection(ix,mass,(0,j))
            kappa = float(linalg.svdvals(Q[0]@Q[j]-Qpair)[0])
            p,q = I-Q[0],I-Q[j]
            margin = float(linalg.eigvalsh(p@q+q@p+kappa*(p+q))[0])
            assert margin > -3e-12
            angle.append(kappa)
        D = sum((I-q for q in Q),start=np.zeros_like(I))
        gap = float(linalg.eigvalsh(D)[1])
        lam = 1-sum(angle)
        assert gap >= lam-4e-12
        # Two active colors plus four empty layers, preserving the r6 bound.
        layers = [Q[0],Q[1]@Q[2],I,I,I,I]
        R = I.copy()
        for q in layers:
            R = q@R
        S = R.T@R
        loss = I-S
        energy = R.T@D@R
        # Actual noncommuting degree is2 for the central star.
        detect_margin = float(linalg.eigvalsh(4*loss-energy)[0])
        assert detect_margin > -5e-12
        contraction = float(linalg.eigvalsh(S-Qall)[-1])
        assert contraction <= 4/(4+gap)+4e-12
        Dlayer = sum((I-q for q in layers),start=np.zeros_like(I))
        assert linalg.eigvalsh(loss-Dlayer/21)[0] > -5e-12
        assert linalg.eigvalsh(4*Dlayer-loss)[0] > -5e-12
        rows.append(dict(beta=beta, states=len(ix), exact_pair_angles=angle,
                         conditional_link_gap=gap, overlap_lower_bound=lam,
                         sweep_contraction_squared=contraction,
                         measured_gap_detectability_bound=4/(4+gap),
                         detectability_form_margin=detect_margin))
    return originals, rows


def sphere_nodes():
    t,wt = roots_jacobi(8,.5,.5); wt /= wt.sum()
    z,wz = roots_legendre(6); wz /= wz.sum()
    phi = np.arange(12)*2*np.pi/12
    nodes=[]; weights=[]
    for a,wa in zip(t,wt):
        for b,wb in zip(z,wz):
            for c in phi:
                nodes.append([a,math.sqrt(1-a*a)*math.sqrt(1-b*b)*math.cos(c),
                              math.sqrt(1-a*a)*math.sqrt(1-b*b)*math.sin(c),
                              math.sqrt(1-a*a)*b])
                weights.append(wa*wb/len(phi))
    return np.array(nodes),np.array(weights)


def continuous_pair_quadratures():
    q,w = sphere_nodes(); gram = q@q.T
    cases = [(0.,np.zeros(4),np.zeros(4)),
             (.1,np.zeros(4),np.zeros(4)),
             (1.,np.zeros(4),np.zeros(4)),
             (2.,np.array([1.,-.2,.3,.7]),np.array([-.3,.8,.2,-.4])),
             (4.,np.array([2.,-1.,.4,.7]),np.array([-.8,1.,.3,-.4]))]
    rows=[]
    for beta,A,B in cases:
        log = beta*gram+(q@A)[:,None]+(q@B)[None,:]
        joint = w[:,None]*w[None,:]*np.exp(log-log.max())
        joint /= joint.sum(); left=joint.sum(axis=1); right=joint.sum(axis=0)
        centered=joint/np.sqrt(left[:,None]*right[None,:])-np.sqrt(left[:,None]*right[None,:])
        kappa = float(svds(centered,k=1,which='LM',return_singular_vectors=False,
                           random_state=20261116)[0])
        bound = beta/math.sqrt(beta*beta+4)
        assert kappa <= bound+2e-7
        rows.append(dict(beta=beta,A=A.tolist(),B=B.tolist(),nodes=len(q),
                         quadrature_pair_angle=kappa,continuous_theorem_bound=bound))
    return rows


def locality_checks():
    rows=[]
    for n in (4,6):
        _, edges, faces, _, _ = lattice(n,3)
        count=len(edges); neighbors=[set() for _ in range(count)]
        color=np.empty(count,int)
        for (x,mu),e in edges.items():
            color[e]=2*mu+sum(x[nu] for nu in range(3) if nu!=mu)%2
        for face in faces:
            assert len(set(color[face]))==4
            for e in face:
                neighbors[e].update(int(f) for f in face if f!=e)
        assert {len(s) for s in neighbors}=={12}
        support={edges[((0,0,0),0)]}; collar=set(support)
        sizes=[]
        for j in list(range(6))+list(reversed(range(6))):
            old=set(support)
            active={e for e in old if color[e]==j}
            support=old.union(*(neighbors[e] for e in active))
            collar=collar.union(*(neighbors[e] for e in collar))
            assert support<=collar
            assert support-old <=set().union(*(neighbors[e] for e in active))
            sizes.append(len(support))
        # Actual4D incidence proves the only introduced time slices are±1.
        _, edges4, faces4, _, _=lattice(n,4)
        inverse={e:key for key,e in edges4.items()}
        e0=edges4[((0,0,0,1),0)]
        incident=faces4[np.any(faces4==e0,axis=1)]
        assert len(incident)==6
        times={inverse[int(e)][0][3] for e in incident.flat}
        assert times<={0,1,2}
        rows.append(dict(side=n,spatial_neighbors_per_link=12,
                         palindromic_layer_support_sizes=sizes,
                         original_incident_faces=len(incident),
                         introduced_time_coordinates=sorted(times)))
    return rows


def main():
    with threadpool_limits(limits=1):
        projections=projection_checks()
        original,collar=original_collar_checks()
        pair=continuous_pair_quadratures()
        locality=locality_checks()
    result=dict(status='PASS',high_level_checks=sum(map(len,(projections,original,collar,pair,locality))),
                scope='Exact projection algebra and original Wilson conditionals; finite quadratures are diagnostics, no physical gap claim.',
                general_projection_algebra=projections,original_word_collar=original,
                exact_cubature_conditional_sweeps=collar,
                continuous_pair_quadratures=pair,original_locality=locality)
    dest=ROOT/'tmp'/'ym-swarm-local-innovation-sweep-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],
                         diagnostic=str(dest),strong_coupling_threshold=2/math.sqrt(143)),indent=2))


if __name__=='__main__':
    main()
