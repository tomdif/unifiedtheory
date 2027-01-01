#!/usr/bin/env python3
"""Original full4D quaternion/finite-Haar diagnostics for the local gauge bridge."""
import itertools
import json
import math
from collections import Counter
import numpy as np
from scipy import integrate
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_gauge_covariant_collar import geometry, canonical

ONE=np.array([1.,0.,0.,0.]); Q8=np.concatenate((np.eye(4),-np.eye(4)))
RNG=np.random.default_rng(20261116191)


def lattice4(spatial, times):
    dims=(times,spatial,spatial,spatial)
    verts=list(itertools.product(*[range(n) for n in dims])); vi={v:i for i,v in enumerate(verts)}
    edges=[(v,mu) for v in verts for mu in range(4)]; ei={e:i for i,e in enumerate(edges)}
    def step(v,mu):
        z=list(v);z[mu]=(z[mu]+1)%dims[mu];return tuple(z)
    source=np.array([vi[v] for v,mu in edges]);target=np.array([vi[step(v,mu)] for v,mu in edges])
    faces=[]
    for v in verts:
        for mu in range(4):
            for nu in range(mu+1,4):
                faces.append([ei[v,mu],ei[step(v,mu),nu],ei[step(v,nu),mu],ei[v,nu]])
    return dict(dims=dims,verts=verts,vi=vi,edges=edges,ei=ei,source=source,target=target,faces=np.array(faces))


def edge_index(lat,key):
    t,x,mu=key;n=lat['dims'][1]
    return lat['ei'][(t,)+tuple(c%n for c in x),mu+1]


def transform(field,gauge,lat):
    return qmul(qmul(gauge[lat['source']],field),qinv(gauge[lat['target']]))


def gauge_fix(field,lat,geo):
    gauge=np.tile(ONE,(len(lat['verts']),1)); forest=[];n=lat['dims'][1]
    for x in geo['vertices']:
        xx=tuple(c%n for c in x);p=ONE.copy()
        for t in range(geo['times']+1):
            e=lat['ei'][(t,)+xx,0];forest.append(e)
            p=qmul(p,field[e]);gauge[lat['vi'][(t+1,)+xx]]=p
    return transform(field,gauge,lat),gauge,np.array(forest)


def full_action(field,lat):
    u=field[lat['faces']]
    h=qmul(qmul(qmul(u[:,0],u[:,1]),qinv(u[:,2])),qinv(u[:,3]))
    return float(np.sum(1-h[:,0]))


def holonomy(field,lat,x):
    p=ONE.copy()
    for t in range(lat['dims'][0]):p=qmul(p,field[lat['ei'][(t,)+x,0]])
    return p


def full_original_cases():
    rows=[]
    for m,tmax in ((1,1),(2,1),(2,2),(3,2),(2,4)):
        geo=geometry(m,tmax);lat=lattice4(max(5,m+3),tmax+3)
        raw=qexp(RNG.normal(size=(len(lat['edges']),3)))
        w,g,forest=gauge_fix(raw,lat,geo)
        tree_error=float(np.max(np.linalg.norm(w[forest]-ONE,axis=1)))
        back=transform(w,qinv(g),lat)
        inverse_error=float(np.max(np.linalg.norm(back-raw,axis=1)))
        action_error=abs(full_action(raw,lat)-full_action(w,lat))
        x=(0,0,0);poly0=holonomy(raw,lat,x);poly1=holonomy(w,lat,x)
        assert tree_error<3e-14 and inverse_error<5e-14 and action_error<2e-9
        assert np.linalg.norm(poly0-poly1)<3e-14
        changed=w.copy();free=np.array([edge_index(lat,key) for key in geo['free']])
        changed[free]=qexp(RNG.normal(size=(len(free),3)))
        raw_changed=transform(changed,qinv(g),lat)
        outside=np.ones(len(raw),bool);outside[free]=False
        outside_error=float(np.max(np.linalg.norm(raw_changed[outside]-raw[outside],axis=1)))
        assert outside_error<5e-14
        # Full, independently time-varying original gauge; residual gauge is static ONLY on F components.
        k=qexp(2*RNG.normal(size=(len(lat['verts']),3)))
        rawk=transform(raw,k,lat);wk,gk,_=gauge_fix(rawk,lat,geo)
        residual=k.copy();n=lat['dims'][1]
        for xx in geo['vertices']:
            z=tuple(c%n for c in xx)
            for t in range(tmax+2):residual[lat['vi'][(t,)+z]]=k[lat['vi'][(0,)+z]]
        expected=transform(w,residual,lat)
        residual_error=float(np.max(np.linalg.norm(wk-expected,axis=1)))
        assert residual_error<5e-14
        wall=np.array([w[edge_index(lat,key)] for key in geo['collar']])
        wallk=np.array([wk[edge_index(lat,key)] for key in geo['collar']])
        _,_,chi,_,_=canonical(wall,geo['endpoints'])
        _,_,chik,_,_=canonical(wallk,geo['endpoints'])
        assert abs(chi-chik)<5e-14
        rows.append(dict(length=m,free_times=tmax,full_original_links=len(raw),
                         full_original_plaquettes=len(lat['faces']),forest_links=len(forest),
                         full_action_error=action_error,forest_identity_error=tree_error,
                         inverse_coordinate_error=inverse_error,
                         retained_Polyakov_holonomy_error=float(np.linalg.norm(poly0-poly1)),
                         retained_Polyakov_distance_from_I=float(np.linalg.norm(poly1-ONE)),
                         outside_sigma_inverse_error=outside_error,
                         full_gauge_to_residual_action_error=residual_error,
                         transported_good_event_invariance_error=abs(chi-chik)))
    return rows


def finite_haar_bijection():
    def index(q):
        j=int(np.argmin(np.linalg.norm(Q8-q,axis=1)));assert np.linalg.norm(Q8[j]-q)<1e-12;return j
    images=Counter();polyerror=0.
    for a,b,c,d in itertools.product(range(8),repeat=4):
        p1=Q8[a];p2=qmul(p1,Q8[b])
        wc=qmul(p1,Q8[c]);wd=qmul(p2,Q8[d])
        out=(index(p1),index(p2),index(wc),index(wd));images[out]+=1
        polyerror=max(polyerror,np.linalg.norm(qmul(qmul(Q8[a],Q8[b]),Q8[d])-wd))
    assert len(images)==8**4 and set(images.values())=={1} and polyerror==0
    return [dict(scope='Exact Q8 Haar-coordinate algebra, not continuous quadrature proof',
                 original_configurations=8**4,coordinate_images=len(images),
                 multiplicity_each=1,closed_temporal_holonomy_error=polyerror)]


def batched_action(factors,base,keys,values):
    lookup={key:i for i,key in enumerate(keys)};result=np.zeros(len(values))
    for word in factors:
        q=ONE
        for key,sign in word:
            u=values[:,lookup[key]] if key in lookup else base[key]
            q=qmul(q,u if sign==1 else qinv(u))
        result+=1-q[:,0] if q.ndim==2 else 1-q[0]
    return result


def normalized_conditional_cases():
    rows=[];geo=geometry(2,1);lat=lattice4(5,4)
    states=np.array(list(itertools.product(range(8),repeat=6)),dtype=np.int16)
    values=Q8[states];freekeys=geo['free'];freeidx=[edge_index(lat,key) for key in freekeys]
    touch=lat['faces'][np.any(np.isin(lat['faces'],freeidx),axis=1)]
    factors4=[[(int(e),s) for e,s in zip(face,(1,1,-1,-1))] for face in touch]
    assert len(factors4)==len(geo['factors'])==28
    for family,beta in (('ordinary_near_flat',.3),('antipodal_walls',.8),('nonnegative_wall_sum',1.1)):
        w=np.tile(ONE,(len(lat['edges']),1))
        for key in geo['collar']:
            if key[0]==1:w[edge_index(lat,key)]=qexp(.03*RNG.normal(size=3))
        for x,mu in sorted(geo['free_spatial']):
            lower=qexp(RNG.normal(size=3))
            if family=='ordinary_near_flat':lower=qexp(.02*RNG.normal(size=3));upper=qexp(.02*RNG.normal(size=3))
            elif family=='antipodal_walls':upper=-lower
            else:
                lower=qexp(.5*RNG.normal(size=3));upper=qinv(lower)
            w[edge_index(lat,(0,x,mu))]=lower;w[edge_index(lat,(2,x,mu))]=upper
        gamma=np.tile(ONE,(len(lat['verts']),1))
        for x in geo['vertices']:
            xx=tuple(c%5 for c in x)
            for t in (1,2):gamma[lat['vi'][(t,)+xx]]=Q8[RNG.integers(8)]
        raw=transform(w,qinv(gamma),lat)
        recovered,gg,ff=gauge_fix(raw,lat,geo)
        assert np.max(np.linalg.norm(recovered-w,axis=1))<3e-14
        rawbase={i:raw[i] for i in set(int(e) for face in touch for e in face)}
        reducedbase={key:w[edge_index(lat,key)] for key in geo['free']+geo['collar']}
        sr=batched_action(factors4,rawbase,freeidx,values)
        st=batched_action(geo['factors'],reducedbase,freekeys,values)
        # Original raw free coordinates become per-link Q8 permutations, using the SAME forest for both blocks.
        perms=[]
        for e in freeidx:
            mapped=qmul(qmul(gamma[lat['source'][e]],Q8),qinv(gamma[lat['target'][e]]))
            p=np.argmin(np.linalg.norm(mapped[:,None,:]-Q8[None,:,:],axis=2),axis=1)
            assert len(set(p.tolist()))==8;perms.append(p)
        mapped=np.column_stack([perms[j][states[:,j]] for j in range(6)])
        whole=np.sum(mapped*(8**np.arange(5,-1,-1))[None,:],axis=1)
        worderror=float(np.max(np.abs(sr-st[whole])));assert worderror<3e-13
        def normalized(s):
            ww=np.exp(-beta*(s-s.min())).reshape(512,512);pp=ww/ww.sum()
            px=pp.sum(axis=1);pz=pp.sum(axis=0)
            cc=pp/np.sqrt(px[:,None]*pz[None,:])
            assert np.max(np.abs(cc@np.sqrt(pz)-np.sqrt(px)))<3e-14
            return cc,px,pz
        cr,pr,qr=normalized(sr);ct,pt,qt=normalized(st)
        triple=np.array(list(itertools.product(range(8),repeat=3)))
        left=sum(perms[j][triple[:,j]]*8**(2-j) for j in range(3))
        right=sum(perms[j+3][triple[:,j]]*8**(2-j) for j in range(3))
        kernelerror=float(np.max(np.abs(cr-ct[np.ix_(left,right)])))
        assert kernelerror<3e-14
        rows.append(dict(scope='Exact original Wilson-word Q8 conditional model; continuous theorem is analytic',
                         collar_family=family,beta=beta,free_configurations=len(states),
                         all_original_touching_faces=len(touch),
                         full_original_to_product_action_error=worderror,
                         BOTH_actual_marginal_normalizations_retained=True,
                         common_forest_conditional_kernel_unitary_error=kernelerror,
                         left_marginal_error=float(np.max(np.abs(pr-pt[left]))),
                         right_marginal_error=float(np.max(np.abs(qr-qt[right])))))
    return rows


def gauge_covariant_resultant_cases():
    rows=[];geo=geometry(2,1);lat=lattice4(5,4)
    for pin in (0.,.7,2.):
        w=np.tile(ONE,(len(lat['edges']),1))
        for x,mu in sorted(geo['free_spatial']):
            axis=RNG.normal(size=3);axis/=np.linalg.norm(axis)
            lower=np.r_[pin/2,math.sqrt(1-pin*pin/4)*axis];upper=qinv(lower)
            if pin==0:
                lower=qexp(2*RNG.normal(size=3));upper=-lower
            w[edge_index(lat,(0,x,mu))]=lower;w[edge_index(lat,(2,x,mu))]=upper
        g=np.tile(ONE,(len(lat['verts']),1))
        for x in geo['vertices']:
            xx=tuple(c%5 for c in x)
            for t in (1,2):g[lat['vi'][(t,)+xx]]=qexp(2*RNG.normal(size=3))
        raw=transform(w,qinv(g),lat)
        # Apply a genuinely independently varying full4D gauge, then fix the temporal forest again.
        kk=qexp(2*RNG.normal(size=(len(g),3)));rawk=transform(raw,kk,lat)
        wk,_,_=gauge_fix(rawk,lat,geo)
        ckeys=[key for key in geo['collar'] if key[0]==1]
        endpoints=[(x,tuple(x[j]+int(j==mu) for j in range(3))) for t,x,mu in ckeys]
        moved,trans,chi,tree,components=canonical(np.array([wk[edge_index(lat,key)] for key in ckeys]),endpoints)
        assert components==1 and chi<5e-14
        err=0.
        for x,mu in sorted(geo['free_spatial']):
            y=tuple(x[j]+int(j==mu) for j in range(3))
            total=wk[edge_index(lat,(0,x,mu))]+wk[edge_index(lat,(2,x,mu))]
            aligned=qmul(qmul(trans[x],total),qinv(trans[y]))
            err=max(err,float(np.linalg.norm(aligned-pin*ONE)))
        assert err<8e-14
        rows.append(dict(reference_resultant_pin=pin,independent_full4D_gauge=True,
                         transported_spatial_tree_radius=chi,
                         aligned_wall_sum_error=err,all_collar_endpoints_in_forest=True))
    return rows


def temporal_update_cases():
    rows=[];lat=lattice4(3,3);edge=lat['ei'][((0,0,0,0),0)]
    incident=lat['faces'][np.any(lat['faces']==edge,axis=1)]
    assert len(incident)==6
    errors=[];polyerrors=[]
    spatial=np.array([mu!=0 for v,mu in lat['edges']])
    for _ in range(12):
        raw=np.tile(ONE,(len(lat['edges']),1));u=qexp(RNG.normal(size=3));raw[edge]=u
        errors.append(abs(full_action(raw,lat)-6*(1-u[0])))
        adjoint0=4*holonomy(raw,lat,(0,0,0))[0]**2-1
        raw[spatial]=qexp(RNG.normal(size=(int(spatial.sum()),3)))
        adjoint1=4*holonomy(raw,lat,(0,0,0))[0]**2-1
        polyerrors.append(abs(adjoint0-adjoint1))
    assert max(errors)<3e-13 and max(polyerrors)==0
    rows.append(dict(scope='Original full4D temporal update and center-neutral kernel witness',
                     original_temporal_incident_faces=len(incident),noncommuting_trials=12,
                     six_face_conditional_action_error=max(errors),
                     adjoint_Polyakov_invariance_under_ALL_spatial_changes=max(polyerrors)))
    for beta in (.1,1.,5.):
        # Continuous SU2 single-temporal-link conditional: all SIX original plaquettes are present.
        den=integrate.quad(lambda th:math.sin(th)**2*math.exp(6*beta*(math.cos(th)-1)),0,math.pi,epsabs=1e-13)[0]
        mean=integrate.quad(lambda th:math.cos(th)*math.sin(th)**2*math.exp(6*beta*(math.cos(th)-1)),0,math.pi,epsabs=1e-13)[0]/den
        second=integrate.quad(lambda th:math.cos(th)**2*math.sin(th)**2*math.exp(6*beta*(math.cos(th)-1)),0,math.pi,epsabs=1e-13)[0]/den
        assert second-mean**2>0 and mean<1
        rows.append(dict(beta=beta,original_temporal_incident_plaquettes=6,
                         conditional_plaquette_mean=mean,conditional_variance=second-mean**2,
                         gauge_orbit_average_fixes_invariant_plaquette=True,
                         ordinary_temporal_resampling_equals_gauge_average=False))
    return rows


def main():
    with threadpool_limits(limits=1):
        groups=dict(full_original_forest=full_original_cases(),finite_Haar_bijection=finite_haar_bijection(),
                    original_normalized_conditionals=normalized_conditional_cases(),
                    transported_correlated_good_events=gauge_covariant_resultant_cases(),
                    temporal_update_distinction=temporal_update_cases())
    out=dict(status='PASS',cases=sum(map(len,groups.values())),groups=groups,
             scope='Exact full4D original-law local spatial projection bridge; no physical gap or global spatial-only coercivity claim.')
    path=ROOT/'tmp/ym-local-temporal-gauge-bridge-diagnostic.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',cases=out['cases'],diagnostic=str(path))))

if __name__=='__main__':main()
