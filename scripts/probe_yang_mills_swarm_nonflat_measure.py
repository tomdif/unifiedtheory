#!/usr/bin/env python3
"""Moving hard-slice Haar density and its augmented positive chart.

Independent quaternion coordinate derivatives, coefficient-square variance,
and matrix-concavity checks. No interacting Wilson-vacuum comparison.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_flat_quotient_geometry import constant_symbols, flat_angles, hard_project, rooted_geometry
from probe_yang_mills_holonomy_chamber import background
from check_yang_mills_transverse_jacobian import cross, quaternion_log
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv


def model(n, alpha):
    data = constant_symbols(n, flat_angles(n, alpha))
    root = rooted_geometry(data, frame=True)
    N = n**3
    W = np.kron(linalg.null_space(np.ones((1, N))/math.sqrt(N)), np.eye(3))
    D = root['D']; H = np.zeros_like(D)
    index = np.arange(N).reshape(n, n, n)
    for x, point in enumerate(data['points']):
        for mu in range(3):
            target = point.copy(); target[mu] = (target[mu]+1) % n
            y = index[tuple(target)]; sl = slice(9*x+3*mu, 9*x+3*mu+3)
            H[sl, 3*x:3*x+3] += data['O'][mu]
            H[sl, 3*y:3*y+3] += np.eye(3)
    Dh, Hh = D@W, H@W
    G = Dh.T@Dh
    ev, vec = linalg.eigh(G)
    Gi = (vec/np.sqrt(ev))@vec.T
    T, J = Dh@Gi, Hh@Gi
    Z = root['Z']/math.sqrt(N)
    V = np.column_stack((T, Z))
    assert np.max(abs(V.T@V-np.eye(V.shape[1]))) < 2e-12
    data.update(root=root, W=W, H=H, Dh=Dh, Hh=Hh, G=G, Gi=Gi,
                T=T, J=J, Z=Z, V=V, Q=root['Q'], alpha=np.asarray(alpha))
    return data


def b_matrix(X):
    blocks=[]
    for x in X.reshape(-1, 3):
        r=float(np.linalg.norm(x)); C=cross(x)
        a=1/3+r*r/45+2*r**4/945+r**6/4725 if r<1e-3 else (1-r/math.tan(r))/(r*r)
        blocks.append(np.eye(3)+a*C@C)
    return linalg.block_diag(*blocks)


def augmented(data, X):
    C=linalg.block_diag(*[cross(x) for x in X.reshape(-1, 3)])
    Rgg=-data['T'].T@C@data['J']
    B=data['J'].T@C@data['Z']
    R=np.block([[Rgg,B],[B.T,np.zeros((9,9))]])
    assert np.max(abs(R-R.T))<2e-12
    b=b_matrix(X)
    M=data['V'].T@b@data['V']+R
    return dict(C=C,b=b,R=R,M=M,B=B,Rgg=Rgg)


def haar_log(X):
    r=np.linalg.norm(X.reshape(-1,3),axis=1)
    return float(2*np.log(np.sinc(r/math.pi)).sum())


def shifted_constant_data(data, tangent, step):
    B=qmul(qexp(data['angles']),qexp(step*tangent))
    return constant_symbols(data['n'],quaternion_log(B)), B


def full_coordinate_check(data,X):
    n,N=data['n'],data['N']; base=qexp(data['angles'])
    mats=augmented(data,X); C,b=mats['C'],mats['b']
    gauge=b@data['root']['D']-C@data['H']
    soft=np.zeros((9*N,9)); dt=2e-6
    soft_formula=np.zeros_like(soft)
    for j in range(9):
        tangent=np.eye(9)[j].reshape(3,3)
        plus,Bplus=shifted_constant_data(data,tangent,dt)
        minus,Bminus=shifted_constant_data(data,tangent,-dt)
        Xplus=hard_project(plus,X); Xminus=hard_project(minus,X)
        Uplus=qmul(Bplus[None],qexp(Xplus))
        Uminus=qmul(Bminus[None],qexp(Xminus))
        logplus=quaternion_log(qmul(qinv(base)[None],Uplus).reshape(-1,4))
        logminus=quaternion_log(qmul(qinv(base)[None],Uminus).reshape(-1,4))
        soft[:,j]=((logplus-logminus)/(2*dt)).ravel()
        # D'(C)*X= -2 sum_source O^T C(X) zeta.
        source=np.zeros((N,3))
        for mu in range(3):
            source+=2*np.einsum('ab,nb->na',data['O'][mu].T,
                              np.cross(X[:,mu],tangent[mu]))
        correction=data['Dh']@linalg.solve(data['G'],data['W'].T@source.ravel(),assume_a='pos')
        z=np.tile(tangent,(N,1,1)).ravel()
        soft_formula[:,j]=(b-C)@z+correction
    derivative_error=float(np.max(abs(soft-soft_formula)))
    columns=np.column_stack((gauge[:,3:],soft,data['Q']))
    base_columns=np.column_stack((data['root']['D'][:,3:],data['root']['Z'],data['Q']))
    direct=np.linalg.slogdet(columns)[1]-np.linalg.slogdet(base_columns)[1]+haar_log(X)
    predicted=np.linalg.slogdet(mats['M'])[1]+haar_log(X)
    jacobian_error=abs(direct-predicted)
    # Cross-check the group gauge derivative directly in a random rooted direction.
    rng=np.random.default_rng(2026111641+n); xi=rng.normal(size=(N,3));xi[0]=0;xi/=np.linalg.norm(xi)
    U=qmul(base[None],qexp(X)).reshape(n,n,n,3,4)
    def moved(sign):
        g=qexp(sign*dt*xi).reshape(n,n,n,4)
        source=np.repeat(g[...,None,:],3,axis=-2)
        target=np.stack([np.roll(g,-1,axis=mu) for mu in range(3)],axis=-2)
        V=qmul(qmul(source,U),qinv(target)).reshape(N,3,4)
        return quaternion_log(qmul(qinv(base)[None],V).reshape(-1,4)).ravel()
    fd=(moved(1)-moved(-1))/(2*dt)
    gauge_error=float(np.max(abs(fd-gauge@xi.ravel())))
    assert derivative_error<3e-9 and jacobian_error<2e-8 and gauge_error<2e-9
    return dict(moving_constant_derivative_error=derivative_error,
                full_anchored_coordinate_Jacobian_error=jacobian_error,
                quaternion_gauge_derivative_error=gauge_error,
                exact_log_density_ratio=predicted)


def field_cases():
    rows=[];rng=np.random.default_rng(2026111640)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data=model(n,alpha)
            for amplitude in (.04,.2,.45):
                X=hard_project(data,rng.normal(size=(n**3,3,3)))
                X*=amplitude/np.max(np.linalg.norm(X,axis=-1))
                out=augmented(data,X);R,M=out['R'],out['M']
                total=float(np.sum(X*X));trace_error=abs(float(np.trace(R)))
                hs=float(np.sum(R*R));minimum=float(linalg.eigvalsh(M)[0])
                rmin=float(linalg.eigvalsh(R)[0])
                assert trace_error<2e-11 and hs<=32*total+2e-11
                assert minimum>=1+rmin-amplitude**2/2-2e-12
                row=dict(side=n,holonomy=alpha,max_link_amplitude=amplitude,
                         norm_squared=total,augmented_linear_minimum=rmin,
                         exact_augmented_minimum=minimum,linear_trace_error=trace_error,
                         augmented_HS_squared=hs,uniform_HS_ceiling=32*total)
                if rmin>=-.5:
                    logratio=np.linalg.slogdet(M)[1]+haar_log(X)
                    assert -66*total-2e-12<=logratio<=-total/3+2e-12
                    row.update(good_augmented_chamber=True,lower_log_density=-66*total,
                               upper_log_density=-total/3,**full_coordinate_check(data,X))
                else:
                    row['good_augmented_chamber']=False
                rows.append(row)
    return rows


def real_covariance(data):
    old=background(data['n'],data['alpha']);n,N=data['n'],data['N']
    symbol=old['covariance']
    kernel=np.fft.ifftn(symbol.reshape(n,n,n,9,9),axes=(0,1,2))
    delta=(data['points'][:,None]-data['points'][None,:])%n
    blocks=kernel[tuple(delta.transpose(2,0,1))]
    assert np.max(abs(blocks.imag))<3e-13
    return blocks.real.transpose(0,2,1,3).reshape(9*N,9*N)


def variance_cases():
    rows=[]
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data=model(n,alpha);cov=real_covariance(data)
            eigen,vectors=linalg.eigh(cov);keep=eigen>1e-11
            assert np.count_nonzero(keep)==6*(n**3-1)
            factor=vectors[:,keep]*np.sqrt(eigen[keep])
            d=3*(n**3-1)+9;variance=np.zeros((d,d))
            for column in factor.T:
                R=augmented(data,column.reshape(n**3,3,3))['R']
                variance+=R@R
            value=float(linalg.eigvalsh(variance)[-1])
            h=sum(1/j for j in range(1,n//2+1))
            p=2*math.pi*np.indices((n,n,n))/n
            lam=(4*np.sum(np.sin(p/2)**2,axis=0)).ravel()[1:]
            S=float(np.sum(lam**(-1.5))/n**3)
            upper=32*S+1.5
            off=float(np.max(abs(variance[:-9,-9:])))
            assert value<=upper+2e-11 and upper<=14.5*h+2e-11 and off<3e-12
            rows.append(dict(side=n,holonomy=alpha,real_Gaussian_coefficient_count=factor.shape[1],
                augmented_dimension=d,exact_variance_parameter=value,convolution_ceiling=upper,
                harmonic_ceiling=14.5*h,expected_gauge_soft_cross_error=off,
                soft_variance_maximum=float(linalg.eigvalsh(variance[-9:,-9:])[-1])))
    return rows


def concavity_cases():
    rows=[];rng=np.random.default_rng(2026111642)
    for case in range(80):
        # Include almost-parallel directions, where termwise convexity fails.
        X=rng.normal(size=3);X*=rng.uniform(0,.5)/np.linalg.norm(X)
        v=rng.normal(size=3);v/=np.linalg.norm(v)
        if case%4==0:
            v=X/max(np.linalg.norm(X),1e-12)
        t=float(X@X);P=np.eye(3)-np.outer(v,v);u=float(X@P@X)
        poles=(math.pi*np.arange(1,3001))**2-t
        q=2*float(np.sum(1/poles))
        qp=2*float(np.sum(1/poles**2));qpp=4*float(np.sum(1/poles**3))
        # q's omitted positive tail only improves the analytic PSD bound.
        Hess=2*q*P+4*qp*(np.outer(X,P@X)+np.outer(P@X,X))
        Hess+=2*qp*u*np.eye(3)+4*qpp*u*np.outer(X,X)
        minimum=float(linalg.eigvalsh(Hess)[0])
        assert minimum>-2e-14 and 4*t*qp<=q+2e-14
        Y=rng.normal(size=3);Y*=rng.uniform(0,.5)/np.linalg.norm(Y)
        mix=.37
        gap=(b_matrix((mix*X+(1-mix)*Y).reshape(1,3))-
             mix*b_matrix(X.reshape(1,3))-(1-mix)*b_matrix(Y.reshape(1,3)))
        eigen=float(linalg.eigvalsh(gap)[0])
        assert eigen>-2e-13
        rows.append(dict(case=case,radius=math.sqrt(t),deficit_Hessian_minimum=minimum,
                         derivative_margin=q-4*t*qp,matrix_concavity_margin=eigen))
    return rows


def density_symmetry_cases():
    rows=[];rng=np.random.default_rng(2026111643)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data=model(n,alpha)
            for trial in range(3):
                fields=[]
                for _ in range(2):
                    X=hard_project(data,rng.normal(size=(n**3,3,3)))
                    X*=.7/np.max(np.linalg.norm(X,axis=-1));fields.append(X)
                X,Y=fields;mix=.37
                def log_density(A):
                    M=augmented(data,A)['M'];minimum=float(linalg.eigvalsh(M)[0])
                    assert minimum>0
                    return np.linalg.slogdet(M)[1]+haar_log(A),minimum
                lx,mx=log_density(X);ly,my=log_density(Y)
                lm,mm=log_density(mix*X+(1-mix)*Y)
                margin=lm-mix*lx-(1-mix)*ly
                shifted=np.roll(X.reshape(n,n,n,3,3),1,axis=trial).reshape(n**3,3,3)
                ls,ms=log_density(shifted)
                translation_error=abs(ls-lx)
                spectrum_error=abs(ms-mx)
                assert margin>-2e-11 and max(translation_error,spectrum_error)<3e-11
                rows.append(dict(side=n,holonomy=alpha,trial=trial,
                    exact_log_density_concavity_margin=float(margin),
                    translation_density_error=float(translation_error),
                    translation_chart_eigenvalue_error=float(spectrum_error)))
    return rows


def main():
    with threadpool_limits(limits=1):
        fields=field_cases();variance=variance_cases();concavity=concavity_cases()
        symmetry=density_symmetry_cases()
    out=dict(status='PASS',field_cases=fields,exact_variance_cases=variance,
             matrix_concavity_cases=concavity,density_concavity_and_translation_cases=symmetry,
             full_interacting_Wilson_vacuum_identified=False,
             physical_mass_gap_proved=False,
             scope='Local moving-slice Haar density, augmented Gaussian chamber, normalized geometric Gaussian reference only.')
    path=ROOT/'tmp/ym-swarm-nonflat-measure-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(fields),len(variance),len(concavity),len(symmetry)])))


if __name__=='__main__':
    main()
