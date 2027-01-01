#!/usr/bin/env python3
"""Actual product-kinetic patch geometry and the low-mode upper witness.

No Gaussian numerical spectrum is labeled a finite-beta Wilson gap.
"""
import itertools
import json
import math
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul, qinv, qexp


def shift(x, mu, amount=1):
    y=list(x); y[mu]+=amount; return tuple(y)


def geometry(L):
    sites=list(itertools.product(range(L),repeat=3))
    edgekeys=[(x,mu) for x in sites for mu in range(3)]
    edge={key:i for i,key in enumerate(edgekeys)}; m=len(edge)
    facekeys=[(x,a,b) for x in sites for a,b in itertools.combinations(range(3),2)]
    for a,b in itertools.combinations(range(3),2):
        for fixed in (a,b):
            for other in itertools.product(range(L),repeat=2):
                it=iter(other);x=tuple(-1 if j==fixed else next(it) for j in range(3))
                facekeys.append((x,a,b))
    faces=[];rows=[];cols=[];vals=[]
    for p,(x,a,b) in enumerate(facekeys):
        ids=[]
        for key,sgn in zip(((x,a),(shift(x,a),b),(shift(x,b),a),(x,b)),(1,1,-1,-1)):
            if key not in edge:edge[key]=len(edge);edgekeys.append(key)
            e=edge[key];ids.append(e)
            if e<m:rows.append(p);cols.append(e);vals.append(sgn)
        faces.append(ids)
    C=sparse.coo_matrix((vals,(rows,cols)),shape=(len(faces),m)).tocsr()
    Hsp=(C.T@C).astype(float).tocsr()
    w=lambda j: math.sin(math.pi*(j+1)/L)**2 if 0<=j<=L-2 else 0.
    f=np.array([math.prod(w(v) for v in x) if (a,b)==(0,1) else 0. for x,a,b in facekeys])
    ell=np.asarray(C.T@f).ravel()
    Lt=sparse.diags((-np.ones(L-1),2*np.ones(L),-np.ones(L-1)),(-1,0,1)).tocsr()
    H=sparse.kron(sparse.eye(L),Hsp)+sparse.kron(Lt,sparse.eye(m))
    paths={}
    for p in np.flatnonzero(f):
        x=facekeys[p][0];loc=(0,0,0);path=[]
        for mu in range(3):
            for _ in range(x[mu]):path.append(edge[loc,mu]);loc=shift(loc,mu)
        assert all(e<m for e in path) and all(e<m for e in faces[p])
        paths[p]=path
    return dict(L=L,m=m,edgekeys=edgekeys,edge=edge,faces=np.array(faces),facekeys=facekeys,
                C=C,Hsp=Hsp,H=H.tocsr(),ell=ell,f=f,paths=paths)


def spatial_words(field,faces):
    v=field[:,faces]
    return qmul(qmul(qmul(v[:,:,0],v[:,:,1]),qinv(v[:,:,2])),qinv(v[:,:,3]))


def action(field,geo,lower=None,upper=None):
    L,m=geo['L'],geo['m']
    out=float(np.sum(1-spatial_words(field,geo['faces'])[...,0]))
    one=np.zeros((m,4));one[:,0]=1
    lower=one if lower is None else lower;upper=one if upper is None else upper
    chain=np.concatenate((lower[None],field[:,:m],upper[None]),axis=0)
    return out+float(np.sum(1-np.sum(chain[:-1]*chain[1:],axis=-1)))


def observable(field,geo):
    hol=spatial_words(field,geo['faces']);total=0.
    for t in range(geo['L']):
        v=np.zeros(3)
        for p,path in geo['paths'].items():
            transport=np.array([1.,0.,0.,0.])
            for e in path:transport=qmul(transport,field[t,e])
            rooted=qmul(qmul(transport,hol[t,p]),qinv(transport))
            v+=geo['f'][p]*rooted[1:]
        total+=float(v@v)
    return total


def geometric_cases():
    rng=np.random.default_rng(2026112801);rows=[]
    for L in (3,4,5):
        g=geometry(L);m=g['m'];ne=len(g['edgekeys'])
        spatial_occ=int(np.count_nonzero(g['faces']>=m))*L
        temporal_occ=2*m
        assert spatial_occ==24*L**3 and temporal_occ==6*L**3
        assert np.all(g['Hsp'].diagonal()==4) and np.all(g['H'].diagonal()==6)
        xi=rng.normal(size=(L,m,3));xi/=np.linalg.norm(xi)
        quadratic=.5*sum(float(xi[:,:,c].ravel()@(g['H']@xi[:,:,c].ravel())) for c in range(3))
        def at(step):
            u=np.zeros((L,ne,4));u[:,:,0]=1;u[:,:m]=qexp(step*xi);return u
        step=1e-3
        jet=(action(at(step),g)+action(at(-step),g))/(2*step**2)
        assert abs(jet-quadratic)<2e-7
        G=float(np.sum(np.einsum('e,tec->tc',g['ell'],xi)**2))
        obsjet=(observable(at(step),g)+observable(at(-step),g))/(2*step**2)
        assert abs(obsjet-G)<2e-7
        field=at(0);field[:,:m]=qexp(.8*rng.normal(size=(L,m,3)))
        angles=np.arccos(np.clip(field[:,:m,0],-1,1))
        lam1=4*math.sin(math.pi/(2*(L+1)))**2
        lower=(2/math.pi**2)*lam1*float(np.sum(angles**2))
        assert action(field,g)>=lower-1e-10
        # Independent site gauge transformations at every time: observable only.
        vertices=set(x for x,mu in g['edgekeys'])|set(shift(x,mu) for x,mu in g['edgekeys'])
        gauges={(t,x):qexp(rng.normal(size=3)) for t in range(L) for x in vertices}
        moved=field.copy()
        for t in range(L):
            for e,(x,mu) in enumerate(g['edgekeys']):
                moved[t,e]=qmul(qmul(gauges[t,x],field[t,e]),qinv(gauges[t,shift(x,mu)]))
        gauge_error=abs(observable(moved,g)-observable(field,g))
        assert gauge_error<2e-10
        # Nonflat original-collar action comparison, with all outside occurrences.
        eta=.01;pert=field.copy()
        z=rng.normal(size=(L,ne-m,3));z*=eta/np.maximum(np.linalg.norm(z,axis=-1,keepdims=True),1e-30)
        pert[:,m:]=qexp(z)
        zl=rng.normal(size=(m,3));zl*=eta/np.linalg.norm(zl,axis=1)[:,None]
        zu=rng.normal(size=(m,3));zu*=eta/np.linalg.norm(zu,axis=1)[:,None]
        difference=abs(action(pert,g,qexp(zl),qexp(zu))-action(field,g))
        assert difference<=30*L**3*eta+1e-10
        rows.append(dict(L=L,free_links=L*m,spatial_exterior_occurrences=spatial_occ,
            temporal_exterior_occurrences=temporal_occ,actual_hessian_jet_error=abs(jet-quadratic),
            invariant_observable_jet_error=abs(obsjet-G),independent_time_gauge_error=gauge_error,
            global_action=action(field,g),global_temporal_lower=lower,
            nonflat_collar_action_change=difference,collar_change_ceiling=30*L**3*eta))
    return rows


def gaussian_cases():
    rows=[]
    for L in (3,4,5,8,12):
        g=geometry(L);ell=g['ell'];norm=float(ell@ell)
        s=4*math.sin(math.pi/L)**2*(5/3-1/L)
        assert abs(norm-(9/64)*L**3*math.sin(math.pi/L)**2)<2e-10
        assert abs(float(ell@(g['Hsp']@ell))/norm-s)<2e-12
        eigen=4*np.sin(math.pi*np.arange(1,L+1)/(2*(L+1)))**2
        cs=np.array([float(ell@spsolve(g['Hsp']+v*sparse.eye(g['m']),ell)) for v in eigen])
        assert np.all(cs>=norm/(s+eigen)-2e-9)
        assert np.all(cs<=norm/eigen+2e-9)
        quotient=((norm/3)*cs.sum()-(L/36)*np.sum(ell**4))/float(cs@cs)
        bound=L*(L+2)/(18*np.sum((s+eigen)**-2))
        assert quotient<=bound+2e-12
        if L==3:
            Sigma=np.linalg.inv(g['H'].toarray())
            G=np.kron(np.eye(L),np.outer(ell,ell))
            trace=float(np.trace(G@Sigma@G@Sigma))
            direct=(np.trace(G@Sigma@G)/3-np.sum(np.diag(G)**2)/36)/trace
            assert abs(direct-quotient)<2e-12
            assert abs(trace-float(cs@cs))<2e-10
        rows.append(dict(L=L,scope='Exact Gaussian limiting witness, not finite-beta spectrum',
            actual_limiting_rayleigh=quotient,proved_upper=bound,
            current_limiting_boundary_threshold=14/L-2/L**2,
            gaussian_variance=6*float(cs@cs)))
    return rows


def threshold_cases():
    s5=sum((Fraction(1,1)/(Fraction(j*j)+Fraction(20,3))**2 for j in range(1,6)),Fraction())
    bound=Fraction(22,7)**4/(18*s5)
    assert bound<166
    rows=[]
    for L in (14,15,20,50,100):
        B=166*(1+2/L)/L**2;threshold=14/L-2/L**2
        assert threshold-B>=float(Fraction(30,7))/L**2-2e-15
        rows.append(dict(L=L,rational_profile_constant_upper=float(bound),
            coarse_witness_upper=B,boundary_threshold=threshold,positive_margin=threshold-B))
    for L in (2,7,13):
        threshold=14/L-2/L**2
        assert 6/math.sqrt(40)*threshold>1
        rows.append(dict(L=L,exact_single_free_link_upper=1.,beta6_threshold=6/math.sqrt(40)*threshold))
    alpha=Fraction(1,50)
    powers={'density':9*alpha-Fraction(1,2),'relative_variance':17*alpha-Fraction(1,2),
            'quotient':21*alpha-Fraction(1,2),'scaled_quotient':23*alpha-Fraction(1,2)}
    assert all(x<0 for x in powers.values())
    rows.append(dict(scope='Exact exponent bookkeeping, not empirical convergence',
                     beta_powers={k:str(v) for k,v in powers.items()}))
    return rows


def main():
    with threadpool_limits(limits=1):
        cases=dict(original_geometry=geometric_cases(),gaussian_algebra=gaussian_cases(),
                   threshold_and_remainder=threshold_cases())
    out=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},
        total_high_level_checks=sum(map(len,cases.values())),cases=cases,
        physical_mass_gap_proved=False,
        scope='Original patch geometry/action/observable checks and limiting algebra; actual convergence is analytic.')
    (ROOT/'tmp/ym-wilson-patch-low-modes-diagnostic.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'}))


if __name__=='__main__':main()
