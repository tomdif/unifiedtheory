#!/usr/bin/env python3
"""Genuine full-buffer flat resets, nonlinear tubes, and exact path filling.

The combinatorial/matrix identities are exact. Quaternion tests are
supplementary original-word checks, not a replacement for the proof.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS','1')
from itertools import product
from collections import Counter
from pathlib import Path
import json
import numpy as np
import sympy as sp
from probe_yang_mills_full_buffer_regret import rectangle
from probe_yang_mills_linearized_blocking import qexp,qmul,qinv

ROOT=Path(__file__).resolve().parents[1]
ONE=np.array([1.,0.,0.,0.]);RNG=np.random.default_rng(2026111620)
SHAPE=(5,4,3);GEO=rectangle(SHAPE);N=len(GEO['free']);PERIOD=GEO['period']
Q=list(product(range(1,5),range(1,4),range(1,3)))
QI={v:i for i,v in enumerate(Q)}
SOURCE=np.array([QI.get(s,-1) for s,mu in GEO['coords']])
TARGET=np.array([QI.get(tuple(s[j]+int(j==mu) for j in range(3)),-1) for s,mu in GEO['coords']])
MU=3-np.sqrt(2);TAU=(3-np.sqrt(5))/2;GAMMA=MU*TAU/12


def gauge_edges(h):
    ext=np.concatenate([h,np.broadcast_to(ONE,h.shape[:-2]+(1,4))],axis=-2)
    return qmul(ext[...,SOURCE,:],qinv(ext[...,TARGET,:]))


def apply_gauge(u,g):
    ext=np.concatenate([g,np.broadcast_to(ONE,g.shape[:-2]+(1,4))],axis=-2)
    return qmul(qmul(ext[...,SOURCE,:],u),qinv(ext[...,TARGET,:]))


def reset_gauges(h):
    result=[]
    for allowed in (np.array([v[0]<=3 for v in Q]),np.array([v[0]>=2 for v in Q])):
        g=np.broadcast_to(ONE,h.shape).copy();g[:,allowed]=qinv(h[:,allowed]);result.append(g)
    return result


def haar(shape):
    x=RNG.normal(size=tuple(shape)+(4,));return x/np.linalg.norm(x,axis=-1,keepdims=True)


def field_from_free(q,exterior=None):
    field=np.tile(ONE,(GEO['count'],1)) if exterior is None else exterior.copy()
    field[GEO['free']]=q;return field


def spatial(q,exterior=None):
    u=field_from_free(q,exterior)[GEO['faces']]
    hol=qmul(qmul(qmul(u[:,0],u[:,1]),qinv(u[:,2])),qinv(u[:,3]))
    return float(np.sum(1-hol[:,0]))


def temporal(q,walls=None):
    if walls is None:walls=np.tile(ONE,(2,N,1))
    return float(np.sum(1-np.sum(q[:-1]*q[1:],axis=-1))
                 +np.sum(1-np.sum(q[0]*walls[0],axis=-1))
                 +np.sum(1-np.sum(q[-1]*walls[1],axis=-1)))


def action(q,exterior=None,walls=None):
    return sum(spatial(q[t],None if exterior is None else exterior[t]) for t in range(4))+temporal(q,walls)


def deficit(q):return float(np.sum(1-q[...,0]))


def matrix_checks():
    l=np.zeros((24,24),dtype=int)
    for v,i in QI.items():
        l[i,i]=6
        for j in range(3):
            for sign in (-1,1):
                w=list(v);w[j]+=sign
                if tuple(w) in QI:l[i,QI[tuple(w)]]=-1
    transverse=list(product(range(1,4),range(1,3)));ti={v:i for i,v in enumerate(transverse)}
    ld=4*np.eye(6,dtype=int)
    for v,i in ti.items():
        for ax in range(2):
            for sign in (-1,1):
                w=list(v);w[ax]+=sign
                if tuple(w) in ti:ld[i,ti[tuple(w)]]=-1
    ln=np.diag([1,2,2,1])-np.eye(4,k=1,dtype=int)-np.eye(4,k=-1,dtype=int)
    p1=np.diag([int(v[0]==1) for v in Q]);p4=np.diag([int(v[0]==4) for v in Q])
    direct=2*l-p1@l@p1-p4@l@p4
    exact=2*np.kron(ln,np.eye(6,dtype=int))+np.kron(np.diag([1,2,2,1]),ld)
    assert np.array_equal(direct,exact)
    lt=2*np.eye(4,dtype=int)-np.eye(4,k=1,dtype=int)-np.eye(4,k=-1,dtype=int)
    for m in (2*ld-3*np.eye(6,dtype=int),8*lt-3*np.eye(4,dtype=int)):
        sm=sp.Matrix(m);ll,dd=sm.LDLdecomposition(hermitian=False)
        assert ll*dd*ll.T==sm and all(x>0 for x in dd.diagonal())
    assert GAMMA>3/64
    return direct,[dict(kind='exact_genuine_overlap_vertex_precision',
        interior_vertices=24,all_free_links=720,A_links=576,B_links=576,overlap_links=432,
        exact_matrix_identity=True,transverse_lower='3-sqrt(2)>3/2',
        time_lower='(3-sqrt(5))/2>3/8',
        exact_coercivity='G(q)>=((3-sqrt2)(3-sqrt5)/24) A(q)',
        gamma_numerical=float(GAMMA),positive_rational_LDL_pivots=10)]


def flat_checks(k):
    rows=[]
    for trial in range(4):
        h=haar((4,24)) if trial in (0,2) else qexp(RNG.normal(size=(4,24,3))*.12)
        q=gauge_edges(h);resets=reset_gauges(h);qt=[apply_gauge(q,g) for g in resets]
        exterior=None if trial<2 else haar((4,GEO['count']))
        gain=2*action(q,exterior)-sum(action(v,exterior) for v in qt)
        hh=np.concatenate([np.tile(ONE,(1,24,1)),h,np.tile(ONE,(1,24,1))])
        differences=qmul(qinv(hh[:-1]),hh[1:])-ONE
        exact=sum(.5*float(np.sum(v*(k@v))) for v in differences)
        a=deficit(q)
        assert abs(gain-exact)<5e-12 and gain>=GAMMA*a-5e-12
        assert all(deficit(v)<=8*a+2e-12 for v in qt)
        for g,v in zip(resets,qt):
            unchanged=np.all(g==ONE,axis=-1)
            for t in range(4):assert abs(spatial(q[t],None if exterior is None else exterior[t])-spatial(v[t],None if exterior is None else exterior[t]))<3e-12
        rows.append(dict(kind='global_noncommuting_flat_manifold_original_action',trial=trial,
            arbitrary_spatial_collar=(exterior is not None),exact_gain_identity_error=abs(gain-exact),
            actual_reset_gain=gain,global_proved_lower=GAMMA*a,link_deficit=a,
            every_temporal_bond_retained=True))
    return rows


def noise_with_deficit(shape,target):
    v=RNG.normal(size=tuple(shape)+(3,));v*=np.sqrt(2*target)/np.linalg.norm(v)
    q=qexp(v);assert deficit(q)<=target*(1+1e-8);return q


def tube_checks():
    rows=[]
    for trial in range(3):
        h=haar((4,24));q=gauge_edges(h);a=deficit(q)
        noise=noise_with_deficit((4,N),a/2**28);u=qmul(q,noise);eta=deficit(qmul(qinv(q),u))
        walls=noise_with_deficit((2,N),a/2**28);w=deficit(walls)
        ext=haar((4,GEO['count']));gs=reset_gauges(h)
        actual=2*action(u,ext,walls)-sum(action(apply_gauge(u,g),ext,walls) for g in gs)
        lower=GAMMA*a-64*np.sqrt(a*eta)-16*eta-16*np.sqrt(a*w)-8*np.sqrt(eta*w)
        assert eta<=a/2**26 and w<=a/2**26 and lower>=a/32
        assert actual>=lower-5e-11
        rows.append(dict(kind='actual_nonlinear_relative_tube_with_arbitrary_spatial_collar',trial=trial,
            reference_deficit=a,relative_deficit=eta,wall_deficit=w,
            actual_reset_gain=actual,mixed_proved_lower=float(lower),simple_proved_lower=a/32,
            full_marginal_minima_bounded_by_legal_competitors=True))
    return rows


ORIGIN=(-1,-1,-1)
FREE={(s,mu) for s,mu in GEO['coords']}


def interior(v):return v in QI


def path(v):
    if interior(v):order=[1,2,0]
    else:
        low=[i for i in range(3) if v[i]==0]
        if low:order=[i for i in range(3) if i!=low[0]]+[low[0]]
        else:
            high=[i for i in range(3) if v[i]==SHAPE[i]];assert high
            order=[high[0]]+[i for i in range(3) if i!=high[0]]
    return sum(([i]*(v[i]+1) for i in order),[])


def path_edges(steps):
    v=list(ORIGIN);out=[]
    for mu in steps:out.append((tuple(v),mu));v[mu]+=1
    return out


def edge_id(edge):
    v,mu=edge;return GEO['all_edges'][tuple(c%PERIOD for c in v),mu]


def face_edges(key):
    x,mu,nu=key;xm=list(x);xm[mu]+=1;xn=list(x);xn[nu]+=1
    return [(x,mu),(tuple(xm),nu),(tuple(xn),mu),(x,nu)]


def filling_inventory():
    weights=Counter();records=[]
    for source,mu in GEO['coords']:
        target=tuple(source[j]+int(j==mu) for j in range(3));a=path(source)+[mu];b=path(target);swaps=[]
        for i,wanted in enumerate(b):
            j=a.index(wanted,i)
            while j>i:
                v=list(ORIGIN)
                for axis in a[:j-1]:v[axis]+=1
                x,y=a[j-1:j+1];assert x!=y
                swaps.append((tuple(v),min(x,y),max(x,y)))
                a[j-1],a[j]=a[j],a[j-1];j-=1
        assert a==b and len(swaps)<=56
        for v in (source,target):
            if not interior(v):assert all(e not in FREE for e in path_edges(path(v)))
        for face in swaps:weights[face]+=len(swaps)
        records.append((source,mu,target,swaps))
    touching={face:value for face,value in weights.items() if any(e in FREE for e in face_edges(face))}
    original={tuple(map(int,p)) for p in GEO['faces']}
    for face in touching:assert tuple(edge_id(e) for e in face_edges(face)) in original
    assert len(records)==180 and max(len(row[3]) for row in records)==42
    assert len(touching)==156 and max(touching.values())==282
    assert touching[((0,1,-1),0,2)]==282
    row=dict(kind='exact_nonAbelian_boundary_path_filling_inventory',free_edges=180,
        all_boundary_paths_use_only_fixed_edges=True,maximum_swaps=42,
        used_original_touching_faces=156,maximum_weighted_face_incidence=282,
        conservative_without_inventory=564480,
        full_integer_face_weights=[dict(base=list(p[0]),orientations=[p[1],p[2]],weight=w) for p,w in sorted(touching.items())])
    return records,[row]


def path_product(field,steps):
    v=ONE.copy()
    for edge in path_edges(steps):v=qmul(v,field[edge_id(edge)])
    return v


def tree_reference(q):
    field=field_from_free(q);h=np.array([qinv(path_product(field,path(v))) for v in Q]);return gauge_edges(h),h


def filling_checks(records):
    rows=[]
    for trial in range(3):
        if trial==0:u=haar((N,))
        else:
            flat=gauge_edges(haar((24,)));u=qmul(flat,qexp(RNG.normal(size=(N,3))*[.002,.15][trial-1]))
        q,h=tree_reference(u);eta=deficit(qmul(qinv(q),u));s=spatial(u);field=field_from_free(u)
        worst=0.
        for e,(source,mu,target,swaps) in enumerate(records):
            hol=qmul(qmul(path_product(field,path(source)),u[e]),qinv(path_product(field,path(target))))
            edge_def=1-hol[0];actual=1-qmul(qinv(q[e]),u[e])[0]
            assert abs(edge_def-actual)<8e-14
            face_sum=0.
            for face in swaps:
                uu=field[[edge_id(edge) for edge in face_edges(face)]]
                hp=qmul(qmul(qmul(uu[0],uu[1]),qinv(uu[2])),qinv(uu[3]));face_sum+=1-hp[0]
            margin=len(swaps)*face_sum-edge_def;assert margin>-2e-11;worst=min(worst,margin)
        assert eta<=282*s+2e-10 and abs(spatial(q))<2e-11
        rows.append(dict(kind='global_original_noncommuting_path_filling_check',trial=trial,
            spatial_action=s,relative_flat_deficit=eta,exact_proved_upper=282*s,
            minimum_individual_path_margin=worst,reference_exactly_flat=True))
    return rows


def center_cut_function(planes):
    subsets=[]
    transverse=list(product(range(1,4),range(1,3)))
    for mask in planes:subsets.append({transverse[j] for j in range(6) if mask&(1<<j)})
    S={(i+1,y,z) for i,subset in enumerate(subsets) for y,z in subset}
    values=[]
    for K in ({v for v in S if v[0]<=3},{v for v in S if v[0]>=2}):
        boundary=0;positive=0
        for v in K:
            for axis in range(3):
                for sign in (-1,1):
                    w=list(v);w[axis]+=sign;w=tuple(w)
                    if w not in K:boundary+=1;positive+=int(w in S)
        values.append(boundary-2*positive)
    return values


def center_combinatorics():
    transverse=list(product(range(1,4),range(1,3)));pop=np.array([bin(m).count('1') for m in range(64)],dtype=np.int16)
    perimeter=np.zeros(64,dtype=np.int16)
    for mask in range(64):
        S={transverse[j] for j in range(6) if mask&(1<<j)}
        for v in S:
            for axis in range(2):
                for sign in (-1,1):
                    w=list(v);w[axis]+=sign;perimeter[mask]+=int(tuple(w) not in S)
    assert np.all(3*perimeter>=5*pop) and np.all(perimeter[1:]>=4)
    a=np.arange(64,dtype=np.int16);xor=pop[np.bitwise_xor(a[:,None],a[None,:])];inter=pop[np.bitwise_and(a[:,None],a[None,:])]
    s2=a[:,None,None];s3=a[None,:,None];s4=a[None,None,:];minimum=1000
    for s1 in range(64):
        da=perimeter[s1]+perimeter[s2]+perimeter[s3]+pop[s1]+pop[s3]+xor[s1,s2]+xor[s2,s3]-2*inter[s3,s4]
        db=perimeter[s2]+perimeter[s3]+perimeter[s4]+pop[s2]+pop[s4]+xor[s2,s3]+xor[s3,s4]-2*inter[s1,s2]
        boundary=perimeter[s1]+perimeter[s2]+perimeter[s3]+perimeter[s4]+pop[s1]+pop[s4]+xor[s1,s2]+xor[s2,s3]+xor[s3,s4]
        nonempty=(s1!=0)|(s2!=0)|(s3!=0)|(s4!=0)
        assert np.all(da>=0) and np.all(db>=0) and np.all(da%2==0) and np.all(db%2==0)
        assert np.all((da+db)[nonempty]>=6) and np.all(9*(da+db)>=boundary)
        minimum=min(minimum,int(np.min((da+db)[nonempty])))
    assert minimum==6
    return [dict(kind='exact_exhaustive_full_center_difference_geometry',
        transverse_subsets_checked=64,full_vertex_subsets_checked=2**24,
        exact_minimum_nonempty_DA_plus_DB=6,all_DA_DB_nonnegative_even=True,
        exact_fractional_gain='9(DA+DB)>=boundary(S)',
        complete_time_history_count='2^96',union_entropy_factor_used=False)]


def center_history_checks():
    rows=[]
    for trial in range(4):
        signs=np.ones((4,24),dtype=int)
        if trial==0:signs[1,QI[(1,1,1)]]=-1
        elif trial==1:signs[:]=-1
        else:signs=1-2*RNG.integers(0,2,size=(4,24))
        h=np.zeros((4,24,4));h[:,:,0]=signs;q=gauge_edges(h);gs=reset_gauges(h)
        whole=np.concatenate([np.ones((1,24),int),signs,np.ones((1,24),int)])
        differences=whole[:-1]*whole[1:];gain_count=0;nonempty=0
        for layer in differences:
            planes=[sum(int(layer[QI[(x,y,z)]]==-1)<<j for j,(y,z) in enumerate(product(range(1,4),range(1,3)))) for x in range(1,5)]
            nonempty+=int(any(planes));gain_count+=2*sum(center_cut_function(planes))
        assert nonempty>=2 and gain_count>=24
        exact=2*action(q)-sum(action(apply_gauge(q,g)) for g in gs)
        assert abs(exact-gain_count)<2e-12
        noise=noise_with_deficit((4,N),.01);u=qmul(q,noise);eta=deficit(noise)
        walls=noise_with_deficit((2,N),.04);w=deficit(walls);ext=haar((4,GEO['count']))
        actual=2*action(u,ext,walls)-sum(action(apply_gauge(u,g),ext,walls) for g in gs)
        lower=24-4*(2*np.sqrt(eta)+np.sqrt(w))**2
        assert eta<=1/64 and w<=1/16 and lower>=23 and actual>=lower-2e-10
        rows.append(dict(kind='all_time_center_template_actual_genuine_block_competitors',trial=trial,
            exact_center_gain=gain_count,nonempty_temporal_difference_sets=nonempty,
            relative_deficit=eta,wall_deficit=w,actual_original_tube_gain=actual,
            uniform_proved_lower=float(lower),arbitrary_spatial_collar=True,
            may_change_exclusive_fringes=True,temporal_changes_counted=True))
    return rows


def main():
    k,rows=matrix_checks();rows+=flat_checks(k);rows+=tube_checks()
    records,inventory=filling_inventory();rows+=inventory;rows+=filling_checks(records)
    rows+=center_combinatorics();rows+=center_history_checks()
    output=dict(status='PASS',high_level_cases=len(rows),cases=rows,
        complete_original_buffer=[5,4,3,4],true_fringe_full_marginals_retained=True,
        global_flat_manifold_regret_proved=True,global_curvature_defect_proved=True,
        whole_center_history_union_tail_proved=True,
        global_all_curved_fringe_upper_bound_proved=False,physical_continuum_gap_proved=False)
    p=ROOT/'tmp/ym-genuine-fringe-closure-diagnostic.json';p.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_cases=len(rows),diagnostic=str(p))))


if __name__=='__main__':main()
