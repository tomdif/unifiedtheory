#!/usr/bin/env python3
"""Pinned Wilson slab checks and its finite-box Gaussian transfer limit.

This does not compute a finite-beta Wilson eigenvalue. The convergence
and spectral upper-witness argument are analytical in the companion note.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy import linalg, sparse
from scipy.integrate import quad
from threadpoolctl import threadpool_limits

from probe_yang_mills_covariant_noise import face_value
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import jet, mul, inv
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def step(x, mu, sign=1):
    y = list(x); y[mu] += sign
    return tuple(y)


def geometry(n):
    sites = list(itertools.product(range(n), repeat=3))
    keys = [(x, mu) for x in sites for mu in range(3)]
    edges = {key:i for i, key in enumerate(keys)}
    count = len(edges)
    face_keys = [(x, a, b) for x in sites for a, b in itertools.combinations(range(3), 2)]
    for a, b in itertools.combinations(range(3), 2):
        for fixed in (a, b):
            for other in itertools.product(range(n), repeat=2):
                values = iter(other)
                x = tuple(-1 if mu == fixed else next(values) for mu in range(3))
                face_keys.append((x, a, b))
    faces, rows, cols, vals = [], [], [], []
    for p, (x, a, b) in enumerate(face_keys):
        face = []
        for key, sign in zip(((x,a),(step(x,a),b),(step(x,b),a),(x,b)), (1,1,-1,-1)):
            if key not in edges:
                edges[key] = len(edges); keys.append(key)
            e = edges[key]; face.append(e)
            if e < count:
                rows.append(p); cols.append(e); vals.append(sign)
        faces.append(face)
    curl = sparse.csr_matrix((vals,(rows,cols)),shape=(len(faces),count),dtype=np.int64)
    inside = list(itertools.product(range(1,n),repeat=3))
    ii = {x:i for i,x in enumerate(inside)}
    rows,cols,vals = [],[],[]
    for e,(x,mu) in enumerate(keys[:count]):
        for y,sgn in ((x,1),(step(x,mu),-1)):
            if y in ii:
                rows.append(e); cols.append(ii[y]); vals.append(sgn)
    D=sparse.csr_matrix((vals,(rows,cols)),shape=(count,len(inside)),dtype=np.int64)
    tree=np.array([edges[(step(x,0,-1),0)] for x in inside], dtype=np.int64)
    non_tree=np.array([e for e in range(count) if e not in set(tree)])
    J=np.eye(count)[:,non_tree]
    source=np.array([ii.get(x,-1) for x,mu in keys])
    target=np.array([ii.get(step(x,mu),-1) for x,mu in keys])
    assert count==3*n**3 and len(faces)==3*n**3+6*n**2
    assert np.count_nonzero(np.diff(curl.indptr)==1)==6*n**2
    zero=curl@D; zero.eliminate_zeros(); assert zero.nnz==0
    assert np.all((curl.T@curl).diagonal()==4)
    # The anchored tree submatrix is triangular, with diagonal -1.
    Dt=D[tree].toarray()
    assert np.all(np.diag(Dt)==-1) and np.all(np.triu(Dt,1)==0)
    return dict(n=n,keys=keys,edges=edges,count=count,face_keys=face_keys,
        faces=np.array(faces),curl=curl,D=D,tree=tree,J=J,
        non_tree=non_tree,inside=inside,source=source,target=target)


def exact_checks():
    n, lam, q = sp.symbols('n lam q',positive=True)
    m1=lam/3; m2=lam**2*(n-1)/(3*n)
    assert sp.factor(m2/m1+2*m1-lam*(sp.Rational(5,3)-1/n))==0
    alpha=(q+1/q)/2; omega=(1/q-q)/2
    assert sp.factor(alpha**2-omega**2-1)==0
    assert sp.factor(2*omega*q-(1-q*q))==0
    assert sp.factor(q-1/(2*omega)+q*q/(2*omega))==0
    return dict(symbolic_identities=4, profile_quotient='4sin(pi/n)^2*(5/3-1/n)',
        neutral_Mehler_eigenvalue='q^2', normalized_ground_variance='1/(2omega)')


def quotient_checks():
    rng=np.random.default_rng(2026111605)
    rows=[]
    for n in (3,4,5):
        d=geometry(n); D=d['D'].toarray(); J=d['J']
        B=(d['curl'].T@d['curl']).toarray()
        gram=D.T@D
        Pi=np.eye(d['count'])-D@np.linalg.solve(gram,D.T)
        M=J.T@B@J; W=J.T@Pi@J
        Q=linalg.qr(D,mode='full')[0][:,D.shape[1]:]
        L=Q.T@B@Q
        spectral=linalg.eigvalsh(L)
        generalized=linalg.eigvalsh(M,W)
        error=float(np.max(abs(spectral-generalized)))
        assert spectral[0]>0 and error<3e-12
        assert np.linalg.norm(Pi@Pi-Pi)<3e-12
        assert np.linalg.norm(D.T@Q)<3e-12
        # The gauge integral determinant cancels the quotient coordinate
        # Jacobian, up to the common Gaussian constant; neither is omitted.
        determinant_error=abs(float(np.linalg.slogdet(W)[1]+np.linalg.slogdet(gram)[1]))
        assert determinant_error<3e-11
        square_error=0.
        for _ in range(4):
            diff=J@rng.normal(size=J.shape[1]); z=rng.normal(size=D.shape[1])
            optimum=-np.linalg.solve(gram,D.T@diff)
            left=float(np.linalg.norm(diff+D@z)**2)
            right=float(diff@Pi@diff+(z-optimum)@gram@(z-optimum))
            square_error=max(square_error,abs(left-right)/(1+left))
        assert square_error<3e-14
        witness=4*math.sin(math.pi/n)**2*(5/3-1/n)
        assert spectral[0]<=witness+3e-13
        rows.append(dict(side=n,spatial_edges=d['count'],interior_gauges=D.shape[1],
            quotient_dimension=L.shape[0],Gaussian_minimum_frequency_squared=float(spectral[0]),
            explicit_profile_upper=witness,
            Gaussian_neutral_energy=4*math.asinh(math.sqrt(float(spectral[0]))/2),
            generalized_eigenvalue_error=error,
            electric_square_completion_relative_error=square_error,
            log_determinant_cancellation_error=determinant_error))
    return rows


def slab_action(U,V,g,d):
    gfull=np.vstack((g,ONE))
    gx=gfull[d['source'][:d['count']]]; gy=gfull[d['target'][:d['count']]]
    temporal=qmul(qmul(qmul(gx,V[:d['count']]),qinv(gy)),qinv(U[:d['count']]))
    return float(.5*np.sum(1-face_value(U[d['faces']])[:,0])+
        .5*np.sum(1-face_value(V[d['faces']])[:,0])+np.sum(1-temporal[:,0]))


def gauge_field(U,a,d):
    full=np.vstack((a,ONE))
    return qmul(qmul(full[d['source']],U),qinv(full[d['target']]))


def quaternion_checks():
    rng=np.random.default_rng(2026111606)
    rows=[]
    for n in (3,4):
        d=geometry(n); count=d['count']; D=d['D']; C=d['curl']
        identity=np.tile(ONE,(len(d['keys']),1))
        for trial in range(4):
            u=rng.normal(size=(count,3)); v=rng.normal(size=(count,3))
            z=rng.normal(size=(len(d['inside']),3))
            u[d['tree']]=0; v[d['tree']]=0
            norm=math.sqrt(float(np.sum(u*u)+np.sum(v*v)+np.sum(z*z)))
            u/=norm; v/=norm; z/=norm
            uf=np.zeros((len(d['keys']),3)); vf=uf.copy()
            uf[:count]=u; vf[:count]=v
            zf=np.vstack((z,np.zeros(3)))
            zx=zf[d['source'][:count]]; zy=zf[d['target'][:count]]
            temporal_jet=mul(mul(mul(jet(identity[:count],zx),jet(identity[:count],v)),
                                  inv(jet(identity[:count],zy))),inv(jet(identity[:count],u)))
            second=-.5*np.sum(word_jet(identity,d['faces'],uf)[2][:,0])
            second-=.5*np.sum(word_jet(identity,d['faces'],vf)[2][:,0])
            second-=np.sum(temporal_jet[2][:,0])
            predicted=.5*np.sum((C@u)**2)+.5*np.sum((C@v)**2)+np.sum((v-u+D@z)**2)
            jet_error=abs(float(second-predicted))
            assert jet_error<3e-13
            spatial_speed_u=np.linalg.norm(uf[d['faces']],axis=2).sum(axis=1)
            spatial_speed_v=np.linalg.norm(vf[d['faces']],axis=2).sum(axis=1)
            temporal_speed=(np.linalg.norm(zx,axis=1)+np.linalg.norm(v,axis=1)+
                np.linalg.norm(zy,axis=1)+np.linalg.norm(u,axis=1))
            cubic_bound=float(np.sum(spatial_speed_u**3+spatial_speed_v**3)/12+
                              np.sum(temporal_speed**3)/6)
            for amplitude in (.001,.01,.05,.2):
                value=slab_action(qexp(amplitude*uf),qexp(amplitude*vf),qexp(amplitude*z),d)
                remainder=abs(value-amplitude**2*predicted/2)
                assert remainder<=cubic_bound*amplitude**3+3e-12
                rows.append(dict(side=n,trial=trial,amplitude=amplitude,
                    exact_slab_second_derivative_error=jet_error,
                    actual_slab_quadratic_remainder=remainder,
                    paid_third_derivative_bound=cubic_bound*amplitude**3))
            U=identity.copy(); V=identity.copy()
            U[:count]=qexp(rng.normal(size=(count,3)))
            V[:count]=qexp(rng.normal(size=(count,3)))
            g=qexp(rng.normal(size=z.shape)); a=qexp(rng.normal(size=z.shape))
            b=qexp(rng.normal(size=z.shape))
            transformed_g=qmul(qmul(a,g),qinv(b))
            gauge_error=abs(slab_action(gauge_field(U,a,d),gauge_field(V,b,d),transformed_g,d)
                            -slab_action(U,V,g,d))
            assert gauge_error<3e-12
            rows[-1]['full_nonlinear_slab_gauge_error']=gauge_error
    return rows


def profile_checks():
    rows=[]
    for n in (3,4,5,6,8):
        d=geometry(n); C=d['curl']; B=C.T@C
        w=np.sin(math.pi*np.arange(1,n)/n)**2
        f=np.zeros(len(d['faces'])); supported=[]
        for p,(x,a,b) in enumerate(d['face_keys']):
            if (a,b)==(0,1) and all(0<=j<=n-2 for j in x):
                f[p]=float(np.prod(w[list(x)])); supported.append(p)
        ell=C.T@f
        vertices=sorted({y for x,mu in d['keys'][:d['count']] for y in (x,step(x,mu))})
        index={x:i for i,x in enumerate(vertices)}
        rr,cc,vv=[],[],[]
        for e,(x,mu) in enumerate(d['keys'][:d['count']]):
            for y,sign in ((x,1),(step(x,mu),-1)):
                rr.append(e); cc.append(index[y]); vv.append(sign)
        full_D=sparse.csr_matrix((vv,(rr,cc)),shape=(d['count'],len(vertices)),dtype=np.int64)
        zero=full_D.T@C.T[:,supported]; zero.eliminate_zeros(); assert zero.nnz==0
        norm2=float(ell@ell); energy=float(ell@(B@ell))
        lam=4*math.sin(math.pi/n)**2; N0=3*n/8
        exact_norm=2*lam/3*N0**3
        exact_ratio=lam*(5/3-1/n)
        assert abs(norm2-exact_norm)<3e-12
        assert abs(energy/norm2-exact_ratio)<3e-13
        bound=4*math.asinh(math.sin(math.pi/n)*math.sqrt(5/3-1/n))
        assert bound<=4*math.pi*math.sqrt(5/3)/n
        rows.append(dict(side=n,exact_integer_full_divergence_zero=True,
            profile_norm_squared=norm2,profile_Rayleigh=energy/norm2,
            profile_formula_error=abs(energy/norm2-exact_ratio),
            explicit_neutral_energy_upper=bound))
    return rows


def mehler_checks():
    rows=[]
    for lam in (.01,.2,1.,4.,10.):
        alpha=1+lam/2; omega=math.sqrt(alpha*alpha-1)
        q=1/(alpha+omega); top=math.sqrt(2*math.pi/(alpha+omega))
        for scaled_x in (-2.,0.,.7,2.):
            x=scaled_x/math.sqrt(omega)
            def integrand(y,excited):
                weight=math.exp(-alpha*(x*x+y*y)/2+x*y-omega*y*y/2)/top
                return weight*(y*y-1/(2*omega) if excited else 1.)
            ground=quad(lambda y:integrand(y,False),-np.inf,np.inf,epsabs=2e-12)[0]
            second=quad(lambda y:integrand(y,True),-np.inf,np.inf,epsabs=2e-12)[0]
            exact_ground=math.exp(-omega*x*x/2)
            exact_second=q*q*(x*x-1/(2*omega))*exact_ground
            error=max(abs(ground-exact_ground),abs(second-exact_second))
            assert error<3e-10
            assert abs(-2*math.log(q)-4*math.asinh(math.sqrt(lam)/2))<3e-14
            rows.append(dict(frequency_squared=lam,scaled_coordinate=scaled_x,
                ground_and_second_Hermite_integral_error=error,
                three_color_singlet_eigenvalue=q*q))
    return rows


def main():
    with threadpool_limits(limits=1):
        data=dict(status='PASS',exact_symbolic=exact_checks(),
            quotient_metric_cases=quotient_checks(),
            full_Wilson_slab_cases=quaternion_checks(),
            exact_profile_cases=profile_checks(),Mehler_cases=mehler_checks(),
            limitations=['Fixed-box weak-coupling operator convergence is analytical.',
                'No joint n,beta error or finite-beta onset certified.',
                'Identity spatial exterior differs from the periodic construction.',
                'Computed spectra are Gaussian quotient matrices, not finite-beta Wilson spectra.',
                'No continuum mass gap or physical gaplessness proved.',
                'No new Lean formalization.'])
    path=ROOT/'tmp/ym-pinned-transfer-diagnostic.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',output=str(path),
        counts={key:len(value) for key,value in data.items() if key.endswith('_cases')})))


if __name__=='__main__':
    main()
