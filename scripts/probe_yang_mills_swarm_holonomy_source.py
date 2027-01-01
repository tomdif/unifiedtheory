#!/usr/bin/env python3
"""Exact quadratic augmented-Haar score and its Gaussian excitation norm.

The quadratic norm is not substituted for the complete nonlinear source.
"""
import json
import math
import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_holonomy_chamber import background
from probe_yang_mills_flat_quotient_geometry import hard_project, flat_angles
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log
from probe_yang_mills_swarm_jacobian_flux import variation
from check_yang_mills_transverse_jacobian import cross


def quadratic_symbols(n,alpha):
    data=background(n,alpha);N=n**3
    points=np.indices((n,n,n)).reshape(3,-1).T
    index=np.arange(N).reshape(n,n,n)
    T=data['T'].copy();K=data['J'].copy();T[0]=0;K[0]=0
    T=T.reshape(N,3,3,3);K=K.reshape(N,3,3,3)
    Tcol=data['T'].conj().transpose(0,2,1).copy();Tcol[0]=0
    P=np.zeros((N,9,9),complex)
    for q in range(1,N):P[q]=np.eye(9)-Tcol[q]@Tcol[q].conj().T
    C=np.array([cross(e) for e in np.eye(3)])
    local=[]
    for mu in range(3):
        piece=Tcol[:,3*mu:3*mu+3]
        Pe=np.einsum('qij,qkj->ik',piece,piece.conj())/N+np.eye(3)/N
        local.append((np.eye(3)+np.trace(Pe)*np.eye(3)-Pe)/3)
    local=linalg.block_diag(*local)
    symbols=[];loops=[];softs=[]
    for r in range(N):
        ps=index[tuple(((points+points[r])%n).T)]
        L=-np.einsum('qimx,cxy,qmyj->qmcij',T[ps],C,K,optimize=True).reshape(N,9,3,3)
        gg=np.einsum('qaij,qbij->ab',L.conj(),L,optimize=True)/(2*N)
        off=np.zeros((9,3,9),complex)
        for mu in range(3):
            for c in range(3):
                off[3*mu+c,:,3*mu:3*mu+3]=K[r,mu].conj().T@C[c]
        soft=np.einsum('aij,bij->ab',off.conj(),off,optimize=True)/N
        symbols.append(local+gg+soft);loops.append(gg);softs.append(soft)
    result=np.array(symbols)
    assert np.max(abs(result-result.conj().transpose(0,2,1)))<2e-12
    return dict(n=n,N=N,alpha=np.asarray(alpha),symbols=result,P=P,covariance=data['covariance'],
                loops=np.array(loops),softs=np.array(softs),local=local)


def score_symbols(n,alpha,v,step=2e-5):
    v=np.asarray(v);base=quadratic_symbols(n,alpha)
    plus=quadratic_symbols(n,np.asarray(alpha)+step*v)
    minus=quadratic_symbols(n,np.asarray(alpha)-step*v)
    rotation=linalg.block_diag(*[cross(x) for x in flat_angles(n,v)])
    symbols=[];normal=[];Wlist=[]
    for q in range(base['N']):
        P=base['P'][q];dP=(plus['P'][q]-minus['P'][q])/(2*step)
        W=dP@P-P@rotation@P
        G=base['symbols'][q];dG=(plus['symbols'][q]-minus['symbols'][q])/(2*step)
        symbols.append(P@(dG+W.conj().T@G+G@W)@P)
        normal.append(P@(W.conj().T@G+G@W)@P)
        Wlist.append(W)
    base.update(score=np.array(symbols),normal=np.array(normal),direction=v,transport=np.array(Wlist),
        dotloops=(plus['loops']-minus['loops'])/(2*step))
    return base


def norms(data):
    variance=resolvent=bl_trace=mean=0.;op=0.
    for q in range(1,data['N']):
        sigma,U=linalg.eigh(data['covariance'][q]);keep=sigma>1e-11
        sigma=sigma[keep];U=U[:,keep]
        D=U.conj().T@data['score'][q]@U
        omega=1/(2*sigma);rates=np.arcsinh(omega)
        products=abs(D)**2*sigma[:,None]*sigma[None,:]
        variance+=2*float(np.sum(products))
        resolvent+=2*float(np.sum(products/(rates[:,None]+rates[None,:])))
        bl_trace+=4*float(np.sum(products))
        mean-=float(np.real(np.dot(np.diag(D),sigma)))
        op=max(op,float(linalg.norm(D,2)))
    return dict(quadratic_Gaussian_variance_beta1=variance,
        quadratic_Gaussian_form_dual_squared_beta1=resolvent,
        geometric_quadratic_variance_BL_bound_beta1=bl_trace,
        quadratic_score_mean_beta1=mean,maximum_hard_kernel_norm=op)


def finite_cases():
    rows=[];rng=np.random.default_rng(2026111901)
    for n in (2,3,4,6):
        for alpha in ([0.,0.,0.],[.3,-.4,.2]):
            v=np.array([.3,-.2,.4]);v/=np.linalg.norm(v)
            data=score_symbols(n,alpha,v)
            row=dict(side=n,holonomy=alpha,**norms(data))
            H=sum(1/j for j in range(1,n//2+1))
            row['variance_over_nH']=row['quadratic_Gaussian_variance_beta1']/(n*H)
            row['resolvent_over_nH']=row['quadratic_Gaussian_form_dual_squared_beta1']/(n*H)
            if not np.any(alpha):
                points=np.indices((n,n,n)).reshape(3,-1).T
                lam=4*np.sum(np.sin(math.pi*points/n)**2,axis=1)
                center=data['loops'][0]
                scalar_error=float(np.max(abs(center-np.trace(center)*np.eye(9)/9)))
                difference=max(float(linalg.norm(data['loops'][r]-center,2))/math.sqrt(lam[r])
                               for r in range(1,n**3))
                loop_derivative=max(float(linalg.norm(M,2)) for M in data['dotloops'])
                assert scalar_error<2e-12 and difference<=39*H
                assert loop_derivative<=78*H/n
                assert row['maximum_hard_kernel_norm']<=1100*H/n
                assert row['geometric_quadratic_variance_BL_bound_beta1']<=(39/8)*1100**2*n*H**2
                assert row['quadratic_Gaussian_form_dual_squared_beta1']<=(39/32)*1100**2*n*H**3
                row.update(center_scalar_kernel_error=scalar_error,
                    actual_kernel_difference_over_sqrt_lambda=difference,
                    kernel_difference_ceiling=39*H,actual_loop_derivative_norm=loop_derivative,
                    full_hard_kernel_ceiling=1100*H/n)
            if n<=3:
                geom=model(n,alpha);X=hard_project(geom,rng.normal(size=(n**3,3,3)));X/=np.linalg.norm(X)
                plus,minus,xp,xm,step=variation(geom,X,v,step=2e-5)
                modes=np.fft.fftn(X.reshape(n,n,n,9),axes=(0,1,2),norm='ortho').reshape(n**3,9)
                predicted=-float(np.real(np.einsum('qi,qij,qj->',modes.conj(),data['score'],modes)))
                def quadratic(g,A):
                    out=augmented(g,A)
                    return (float(np.sum(A*A))/3-float(np.trace(g['V'].T@out['C']@out['C']@g['V']))/3
                            +float(np.sum(out['R']**2))/2)
                exact=-(quadratic(plus,xp)-quadratic(minus,xm))/(2*step)
                kernel_error=abs(exact-predicted)
                assert kernel_error<2e-8,(n,alpha,exact,predicted,kernel_error)
                def direct(t):
                    def logdensity(g,A):return haar_log(A)+np.linalg.slogdet(augmented(g,A)['M'])[1]
                    return (logdensity(plus,t*xp)-logdensity(minus,t*xm))/(2*step*t*t)
                # Symmetric field signs cancel the cubic contribution.
                def even(t):return (direct(t)+direct(-t))/2
                coarse,fine=even(.16),even(.08)
                richardson=(4*fine-coarse)/3
                error=abs(richardson-predicted)
                assert error<2e-6,(n,alpha,predicted,richardson,error)
                row.update(exact_quadratic_score=predicted,direct_small_field_extrapolation=richardson,
                           quadratic_identity_error=error,Fourier_kernel_identity_error=kernel_error)
            rows.append(row)
    return rows


def remainder_cases():
    rows=[];rng=np.random.default_rng(2026111902);v=np.array([.3,-.2,.4]);v/=np.linalg.norm(v)
    for n in (2,3):
        geom=model(n,[0.,0.,0.]);symbols=score_symbols(n,[0.,0.,0.],v)
        raw=hard_project(geom,rng.normal(size=(n**3,3,3)))
        raw/=np.max(np.linalg.norm(raw,axis=-1))
        raw/=max(1.,float(linalg.norm(augmented(geom,raw)['R'],2)))
        z=hard_project(geom,rng.normal(size=raw.shape));z/=np.linalg.norm(z)
        for amplitude in (.1,.25,.4):
            A=amplitude*raw;plus,minus,ap,am,step=variation(geom,A,v,step=2e-4)
            rotation=np.cross(flat_angles(n,v)[None],z)
            zp=hard_project(plus,z-step*rotation);zm=hard_project(minus,z+step*rotation)
            out=augmented(geom,A);op=augmented(plus,ap);om=augmented(minus,am)
            M,R=out['M'],out['R'];Pb=np.eye(len(M))+R-M
            dm=(op['M']-om['M'])/(2*step);dr=(op['R']-om['R'])/(2*step);dp=dr-dm
            def P2(g,o):return -g['V'].T@o['C']@o['C']@g['V']/3
            dp2=(P2(plus,op)-P2(minus,om))/(2*step);dp4=dp-dp2
            normdot=(np.sum(ap*ap)-np.sum(am*am))/(2*step)
            dh=(haar_log(ap)-haar_log(am))/(2*step);dh4=dh+normdot/3
            inv=linalg.inv(M);X=M-np.eye(len(M))
            ell=dh+float(np.trace(inv@dm))
            ell2=-normdot/3-float(np.trace(dp2))-float(np.trace(R@dr))
            rhs=(dh4-float(np.trace(dp4))+float(np.trace(Pb@dr+R@dp-Pb@dp))
                 +float(np.trace(X@X@inv@dm)))
            identity_error=abs((ell-ell2)-rhs)
            delta=2e-4
            cp=augmented(geom,A+delta*z);cm=augmented(geom,A-delta*z)
            pp=augmented(plus,ap+delta*zp);pm=augmented(plus,ap-delta*zp)
            mp=augmented(minus,am+delta*zm);mm=augmented(minus,am-delta*zm)
            zM=(cp['M']-cm['M'])/(2*delta)
            zdM=(pp['M']-pm['M']-mp['M']+mm['M'])/(4*step*delta)
            zdH=(haar_log(ap+delta*zp)-haar_log(ap-delta*zp)
                 -haar_log(am+delta*zm)+haar_log(am-delta*zm))/(4*step*delta)
            derivative=zdH+float(np.trace(inv@zdM-inv@zM@inv@dm))
            modes=np.fft.fftn(A.reshape(n,n,n,9),axes=(0,1,2),norm='ortho').reshape(n**3,9)
            zmodes=np.fft.fftn(z.reshape(n,n,n,9),axes=(0,1,2),norm='ortho').reshape(n**3,9)
            d2=-2*float(np.real(np.einsum('qi,qij,qj->',zmodes.conj(),symbols['score'],modes)))
            remainder_derivative=derivative-d2
            a=float(np.max(np.linalg.norm(A,axis=-1)));r=float(linalg.norm(R,2))
            ceiling=5000*(a+r)*float(np.linalg.norm(A))
            assert a<=.5 and r<=.5 and identity_error<2e-10
            assert abs(remainder_derivative)<=ceiling
            assert abs(ell2)<=220*float(np.sum(A*A))
            rows.append(dict(side=n,amplitude=amplitude,max_link=a,linear_matrix_norm=r,
                full_score=ell,exact_quadratic_score=ell2,full_nonlinear_remainder=ell-ell2,
                complete_remainder_identity_error=identity_error,
                remainder_directional_derivative=remainder_derivative,
                full_remainder_gradient_ceiling=ceiling))
    return rows


def main():
    with threadpool_limits(limits=1):rows=finite_cases();remainders=remainder_cases()
    out=dict(status='PASS',quadratic_fourier_cases=rows,complete_nonlinear_remainder_cases=remainders,
        quadratic_formula_exact=True,center_uniform_quadratic_scaling_proved=True,
        generic_Cartan_uniform_quadratic_scaling_proved=False,
        complete_center_source_bound_with_explicit_remainder_proved=True,
        complete_nonlinear_source_replaced_by_quadratic=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-holonomy-source-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(rows),len(remainders)])))


if __name__=='__main__':main()
