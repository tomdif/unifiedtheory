#!/usr/bin/env python3
"""Exact original two-tile sectors at unbounded temporal thickness.

Checks full quaternion words, the nonlinear chord identities, complete
Gaussian channels and explicit analytical error budgets. No continuum
or fixed-beta/unbounded-thickness spectral conclusion is inferred.
"""
import json
import math
import numpy as np
import mpmath as mp
import sympy as sp
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul,qinv,qexp
from probe_yang_mills_reflection_critical import lattice

ONE=np.array([1.,0.,0.,0.]);SITES,EDGES,FACES,TARGETS,_=lattice(4)
FREE=np.array([EDGES[x,mu] for x in ((0,0,0),(1,0,0)) for mu in range(3)])
TOUCH=FACES[np.any(np.isin(FACES,FREE),axis=1)]
assert len(TOUCH)==16
P=5*np.eye(3)-np.ones((3,3));B=np.array([[0,1,1],[0,-1,0],[0,0,-1.]])
HSP=np.block([[P,B],[B.T,P]]);KSP=np.block([[P,2*B],[2*B.T,P]])


def haar(rng,shape):
    q=rng.normal(size=shape+(4,));return q/np.linalg.norm(q,axis=-1,keepdims=True)


def flat_collar(T):
    return np.tile(ONE,(T,len(EDGES),1)),np.tile(ONE,(6,1)),np.tile(ONE,(6,1))


def spatial(u,b):
    field=b.copy();field[:,FREE]=u;v=field[:,TOUCH]
    hol=qmul(qmul(qmul(v[:,:,0],v[:,:,1]),qinv(v[:,:,2])),qinv(v[:,:,3]))
    return .5*np.sum((hol-ONE)**2,axis=(1,2))


def temporal(u,lo,hi):
    c=np.concatenate((lo[None],u,hi[None]),axis=0)
    return float(.5*np.sum((c[1:]-c[:-1])**2))


def action(u,b,lo,hi):return float(spatial(u,b).sum()+temporal(u,lo,hi))


def J(u,b,lo,hi):
    q=u.copy();q[:,:3]=ONE;r=u.copy();r[:,3:]=ONE
    return 2*action(u,b,lo,hi)-action(q,b,lo,hi)-action(r,b,lo,hi)


def chord_frames(u):
    x=u[:,:3]-ONE;y=qmul(u[:,0,None,:],u[:,3:]-ONE)
    return np.concatenate((x,y),axis=1)


def exact_algebra():
    a=5*sp.eye(3)-sp.ones(3);b=sp.Matrix(B.astype(int))
    vals=(a.inv()*b*a.inv()*b.T).eigenvals()
    assert vals=={sp.Rational(0):1,sp.Rational(1,25):1,sp.Rational(6,25):1}
    assert sp.Rational(6)<sp.Rational(49,20)**2
    f=2*(1-2*math.sqrt(6)/5)
    assert f>1/25
    return [dict(canonical_squared_values=['0','1/25','6/25'],
                 exact_spatial_lower=2*(1-math.sqrt(6)/5),
                 exact_comparison_lower=f,rational_comparison_lower=1/25,
                 actual_comparison_min_eigenvalue=float(np.linalg.eigvalsh(KSP)[0]))]


def original_checks():
    rng=np.random.default_rng(2026120201);out=[]
    for T in (1,2,3,4,8,16):
        b,lo,hi=flat_collar(T);u=haar(rng,(T,6));v=chord_frames(u)
        ss=spatial(u,b)
        quad=.5*np.einsum('tac,ab,tbc->t',v,HSP,v)
        qq=u.copy();qq[:,:3]=ONE;rr=u.copy();rr[:,3:]=ONE
        jsp=2*ss-spatial(qq,b)-spatial(rr,b)
        jq=.5*np.einsum('tac,ab,tbc->t',v,KSP,v)
        assert np.max(abs(ss-quad))<5e-13 and np.max(abs(jsp-jq))<5e-13
        jt=J(u,b,lo,hi);retained=float(jsp.sum()+temporal(u,lo,hi))
        assert abs(jt-retained)<2e-12
        deficit=float(np.sum(1-u[...,0]));lam=4*math.sin(math.pi/(2*(T+1)))**2
        assert jt>=(1/25+lam)*deficit-2e-12
        assert action(u,b,lo,hi)>=(1+lam)*deficit-2e-12
        out.append(dict(T=T,free_SU2_links=6*T,original_spatial_faces=16*T,
                         temporal_bonds=6*(T+1),moving_frame_action_error=float(np.max(abs(ss-quad))),
                         moving_frame_regret_error=float(np.max(abs(jsp-jq))),
                         exact_temporal_retention_error=abs(jt-retained),
                         positive_global_F_comparison_coefficient=1/25+lam,
                         previous_termwise_coefficient=lam-.5))
    return out


def nonflat_checks():
    rng=np.random.default_rng(2026120202);out=[]
    for T,eta in ((2,.003),(4,.007),(9,.01)):
        flat,lo0,hi0=flat_collar(T)
        d=rng.normal(size=(T,len(EDGES),3));d/=np.linalg.norm(d,axis=-1,keepdims=True)
        b=qexp(eta*d);b[:,FREE]=ONE
        d0=rng.normal(size=(6,3));d0/=np.linalg.norm(d0,axis=1)[:,None]
        d1=rng.normal(size=(6,3));d1/=np.linalg.norm(d1,axis=1)[:,None]
        lo=qexp(eta*d0);hi=qexp(eta*d1)
        u=haar(rng,(T,6));a=float(np.sum(1-u[...,0]));j=J(u,b,lo,hi)
        j0=J(u,flat,lo0,hi0);bound=14*eta*np.sum(np.linalg.norm(u-ONE,axis=-1))
        assert abs(j-j0)<=bound+2e-12
        assert j>=a/50-29400*T*eta**2-2e-12
        iid=np.tile(ONE,(T,6,1));diff=action(u,b,lo,hi)-action(iid,b,lo,hi)
        assert diff>=a/2-1176*T*eta**2-2e-12
        out.append(dict(T=T,eta=eta,mixed_collar_difference=abs(j-j0),
                         mixed_collar_bound=float(bound),global_regret_margin=j-a/50+29400*T*eta**2,
                         global_joint_margin=diff-a/2+1176*T*eta**2))
    return out


def gaussian_checks():
    out=[]
    for T in (1,2,4,8,20):
        lt=np.diag(2*np.ones(T))+np.diag(-np.ones(T-1),1)+np.diag(-np.ones(T-1),-1)
        h=np.kron(np.eye(T),HSP)+np.kron(lt,np.eye(6))
        x=np.array([6*t+j for t in range(T) for j in range(3)])
        z=np.array([6*t+j for t in range(T) for j in range(3,6)])
        aa=h[np.ix_(x,x)];bb=h[np.ix_(z,z)];cc=h[np.ix_(x,z)]
        ea,ua=np.linalg.eigh(aa);eb,ub=np.linalg.eigh(bb)
        cross=(ua/np.sqrt(ea))@ua.T@cc@(ub/np.sqrt(eb))@ub.T
        sig=np.linalg.svd(cross,compute_uv=False)
        lam=np.linalg.eigvalsh(lt)
        s1=1/(lam+5);s2=np.sqrt(3*(lam+4)/((lam+5)**2*(lam+2)))
        expected=np.sort(np.concatenate((np.zeros(T),s1,s2)))
        assert np.max(abs(np.sort(sig)-expected))<5e-14
        loghs=1.5*(np.linalg.slogdet(aa)[1]+np.linalg.slogdet(bb)[1]-np.linalg.slogdet(h)[1])
        product=-1.5*np.sum(np.log1p(-s1*s1)+np.log1p(-s2*s2))
        assert abs(loghs-product)<1e-12
        assert loghs<=3*T*math.log(25/19)+1e-12<T
        assert max(sig)<math.sqrt(6)/5
        out.append(dict(T=T,full_color_tangent_dimension=18*T,
                         canonical_singular_value_error=float(np.max(abs(np.sort(sig)-expected))),
                         exact_limiting_centered_angle=float(max(sig)),uniform_angle_ceiling=math.sqrt(6)/5,
                         actual_log_gaussian_HS_norm=float(loghs),coarse_log_HS_ceiling=3*T*math.log(25/19)))
    return out


def explicit_error_checks():
    out=[]
    for T,M0,logbeta in ((1,0.,1024.),(2,0.,2048.),(4,0.,4096.),(4,.1,8000.),(2,1.,250000.)):
        with mp.workdps(60):
            x=mp.mpf(logbeta);m0=mp.mpf(M0);tt=mp.mpf(T);beta=mp.exp(x)
            f=mp.mpf(1)/25;c=1/mp.pi**2;b=f/mp.pi**2;d=18*tt;V=14*mp.sqrt(6*tt)*m0
            R2=x/b;U2=(2352*tt*m0*m0+d*mp.log(40/c)+20*R2+2*V*mp.sqrt(R2)+4*x)/c
            t=(9*m0*U2+12*U2**mp.mpf('1.5'))/mp.sqrt(beta)+U2/beta
            nu=mp.expm1(t)+2/beta**2
            logA=6*tt*mp.log(12*mp.exp(10)/(2*mp.pi**2))
            logB=logA/2+588*tt/f*m0*m0+d/4*mp.log(2*mp.pi/b)
            G=(mp.mpf(25)/19)**(3*T)
            eps=2*G*nu/(1-nu)+2*mp.exp(logB-x/4)
            assert U2<=beta and nu<1
            assert logB<(64+14700*m0*m0)*tt
            assert tt<=x/(8*(64+14700*m0*m0))
            assert mp.sqrt(6)/5+eps<mp.mpf(2)/3
            out.append(dict(T=T,M0=M0,log_beta=logbeta,log_U_squared=float(mp.log(U2)),
                             log_nu=float(mp.log(nu)),log_B=float(logB),
                             log_full_normalized_error_bound=float(mp.log(eps)),
                             scope='Evaluation of proved analytical budget, not finite-beta spectral sampling'))
    return out


def main():
    with threadpool_limits(limits=1):
        cases=dict(exact_spatial_algebra=exact_algebra(),original_arbitrary_time=original_checks(),
                   original_nonflat_bounds=nonflat_checks(),full_gaussian_channels=gaussian_checks(),
                   explicit_normalized_errors=explicit_error_checks())
    out=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},total_high_level_checks=sum(map(len,cases.values())),cases=cases,
             original_complete_rectangles=True,arbitrary_T_flat_normalized_exponent_proved=True,
             growing_T_nonlinear_bound_scope='T <= log(beta)/(8(64+14700 M0^2))',
             all_T_fixed_beta_angle_bound_proved=False,arbitrary_collar_control_proved=False,
             physical_continuum_mass_gap_proved=False)
    p=ROOT/'tmp/ym-temporal-normalized-sectors-diagnostic.json';p.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'},indent=2));print(p)


if __name__=='__main__':main()
