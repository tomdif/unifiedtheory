#!/usr/bin/env python3
"""Original wider-strip transfer identities and explicit Perron error budgets.

No finite cubature is substituted for the continuous SU2 spectrum.
"""
import json
import math
import numpy as np
import mpmath as mp
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul,qinv,qexp
from probe_yang_mills_reflection_critical import lattice

ONE=np.array([1.,0.,0.,0.])

def haar(rng,shape):
    q=rng.normal(size=shape+(4,));return q/np.linalg.norm(q,axis=-1,keepdims=True)

def a(q):return .5*np.sum((q-ONE)**2,axis=-1)

def time_energy(q):
    walls=np.tile(ONE,(1,)+q.shape[1:-1]+(1,))
    chain=np.concatenate((walls,q,walls),axis=0)
    return float(.5*np.sum((chain[1:]-chain[:-1])**2))

def rung(s):
    p,q=s[:,0],s[:,1]
    qp=np.concatenate((q[:,1:],np.tile(ONE,(len(q),1,1))),axis=1)
    return float(np.sum(a(p))+np.sum(a(q[:,0]))+
                 np.sum(a(qmul(qmul(p,qp),qinv(q))))+time_energy(s))

def edge(l,s,r):
    lp=np.concatenate((l[:,1:],np.tile(ONE,(len(l),1,1))),axis=1)
    wordp=qmul(qmul(qmul(l,r[:,0]),qinv(lp)),qinv(s[:,0]))
    wordq=qmul(qmul(l,r[:,1]),qinv(s[:,1]))
    return float(np.sum(a(l))+np.sum(a(l[:,0]))+np.sum(a(wordp))+np.sum(a(wordq))+time_energy(l))

def edge_action(l,s,r):return .5*rung(s)+edge(l,s,r)+.5*rung(r)

def lam(n):return 4*math.sin(math.pi/(2*(n+1)))**2

def original_checks():
    rng=np.random.default_rng(2026121601);out=[]
    for M,W,T in ((2,1,1),(2,2,1),(3,2,4),(2,3,3),(3,4,2),(2,5,8)):
        n=max(M+2,W+2,4);_,edges,faces,_,_=lattice(n)
        free=np.array([edges[(x,y,0),mu] for x in range(M) for y in range(W) for mu in range(3)])
        touch=faces[np.any(np.isin(faces,free),axis=1)]
        u=haar(rng,(T,M,W,3));field=np.tile(ONE,(T,len(edges),1));field[:,free]=u.reshape(T,-1,4)
        v=field[:,touch]
        hol=qmul(qmul(qmul(v[:,:,0],v[:,:,1]),qinv(v[:,:,2])),qinv(v[:,:,3]))
        original=float(np.sum(a(hol)))+time_energy(u)
        s=np.transpose(u[:,:,:,1:,:],(1,0,3,2,4));l=np.transpose(u[:,:,:,0,:],(1,0,2,3))
        iid=np.tile(ONE,(T,2,W,1))
        factored=sum(rung(s[x])+edge(l[x],s[x],s[x+1] if x+1<M else iid) for x in range(M))+float(np.sum(a(s[0])))
        error=abs(original-factored);assert error<1e-10
        out.append(dict(M=M,W=W,T=T,free_SU2_links=3*M*W*T,
                         original_spatial_words=len(touch)*T,temporal_bonds=3*M*W*(T+1),
                         full_original_factorization_error=error))
    return out

def global_checks():
    rng=np.random.default_rng(2026121602);out=[]
    for W,T in ((2,1),(2,3),(3,4),(5,2),(4,9)):
        s=haar(rng,(T,2,W));r=haar(rng,(T,2,W));l=haar(rng,(T,W))
        delta=lam(W)/4+lam(T)
        rr=rung(s);aa=float(np.sum(a(s)))
        ee=edge_action(l,s,r);bound=.5*delta*(aa+float(np.sum(a(r))))+float(np.sum(a(l)))
        sym=abs(edge(l,s,r)-edge(qinv(l),r,s))
        assert rr>=delta*aa-1e-10 and ee>=bound-1e-10 and sym<1e-10
        out.append(dict(W=W,T=T,rung_global_margin=rr-delta*aa,
                         raw_kernel_global_margin=ee-bound,original_inversion_symmetry_error=sym))
    return out

def matrices(W,tau):
    d=np.eye(W)-np.diag(np.ones(W-1),1);lw=d.T@d;lw[0,0]+=1
    rr=np.block([[(2+tau)*np.eye(W),-d],[-d.T,lw+tau*np.eye(W)]])
    al=(2+tau)*np.eye(W)+lw;j=np.vstack((d,np.eye(W)))
    bb=np.eye(2*W)-j@np.linalg.solve(al,j.T)
    return d,lw,rr,al,j,bb

def hessian_checks():
    rng=np.random.default_rng(2026121603);out=[]
    for W,T in ((2,1),(2,4),(3,2),(5,3)):
        d,lw,r0,a0,j0,_=matrices(W,0)
        lt=np.diag(2*np.ones(T))+np.diag(-np.ones(T-1),1)+np.diag(-np.ones(T-1),-1)
        rr=np.kron(np.eye(T),r0)+np.kron(lt,np.eye(2*W))
        al=np.kron(np.eye(T),a0)+np.kron(lt,np.eye(W));j=np.kron(np.eye(T),j0)
        eye=np.eye(2*W*T)
        hh=np.block([[rr/2+eye,-eye,-j],[-eye,rr/2+eye,j],[-j.T,j.T,al]])
        z=rng.normal(size=(5*W*T,3));z/=np.linalg.norm(z)
        s=z[:2*W*T].reshape(T,2,W,3);r=z[2*W*T:4*W*T].reshape(T,2,W,3);l=z[4*W*T:].reshape(T,W,3)
        eps=2e-4
        hnum=(edge_action(qexp(eps*l),qexp(eps*s),qexp(eps*r))+edge_action(qexp(-eps*l),qexp(-eps*s),qexp(-eps*r)))/eps**2
        exact=float(np.einsum('ic,ij,jc',z,hh,z));err=abs(hnum-exact)
        assert err<2e-7 and np.linalg.eigvalsh(hh)[-1]<24
        schur=hh[:4*W*T,:4*W*T]-hh[:4*W*T,4*W*T:]@np.linalg.solve(al,hh[4*W*T:,:4*W*T])
        bb=eye-j@np.linalg.solve(al,j.T)
        target=np.block([[rr/2+bb,-bb],[-bb,rr/2+bb]])
        serr=float(np.max(abs(schur-target)));assert serr<1e-12
        out.append(dict(W=W,T=T,all_color_edge_dimension=15*W*T,
                         original_symmetric_second_variation_error=err,full_longitudinal_Schur_error=serr))
    return out

def spectral_data(W,T):
    kappas=[];logperron=0.;loghsratio=0.;beigs=[]
    for k in range(1,T+1):
        tau=4*math.sin(math.pi*k/(2*(T+1)))**2
        d,lw,rr,al,j,bb=matrices(W,tau)
        kap=eigh(rr,bb,eigvals_only=True);kappas.extend(kap)
        beigs.extend(np.linalg.eigvalsh(bb))
        assert kap[0]>=lam(W)/4+tau-1e-10
        assert kap[0]<=6*(lam(W)+2*tau)+1e-10
        omega=np.sqrt(kap*(kap+4));mu=np.arccosh(1+kap/2);rat=np.exp(-mu)
        logperron+=3*(W/2*math.log(2*math.pi)-.5*np.linalg.slogdet(al)[1]-.5*np.linalg.slogdet(bb)[1]+
                      .5*np.sum(np.log(4*math.pi/(kap+2+omega))))
        loghsratio+=-1.5*np.sum(np.log1p(-rat*rat))
    assert min(beigs)>=1/6-1e-12 and max(beigs)<=1+1e-12
    mu=float(np.arccosh(1+min(kappas)/2));c=min(lam(W)/4+lam(T),1)/math.pi**2
    LN=W*T*(9+1.5*math.log(2)+4.5*math.log(math.pi/c))
    assert logperron>-9*W*T and loghsratio<LN
    return mu,logperron,loghsratio

def spectral_checks():
    out=[]
    for W,T in ((1,1),(1,6),(2,1),(2,4),(3,7),(4,4),(8,8),(16,16),(32,32)):
        mu,lp,hs=spectral_data(W,T);mass=2*mu
        lower=2*math.acosh(1+(lam(W)/4+lam(T))/2)
        upper=2*math.acosh(1+3*(lam(W)+2*lam(T)))
        assert lower<=mass+1e-12<=upper+1e-12
        if W==1:
            aa=4+lam(T);A=aa-1-4/aa;B=1-2/aa
            ref=2*B/(A+math.sqrt(A*A-4*B*B))
            assert abs(math.exp(-mu)-ref)<1e-13
        out.append(dict(W=W,T=T,full_Gaussian_color_modes=6*W*T,
                         actual_limiting_GI_mass=mass,limiting_GI_ratio=math.exp(-mass),
                         scaled_inverse_width_mass=mass/(1/(W+1)+1/(T+1)),
                         mass_lower=lower,mass_upper=upper,full_log_Perron=lp,
                         full_log_HS_over_Perron=hs))
    return out

def invariant_checks():
    rng=np.random.default_rng(2026121604);out=[]
    for W,T in ((2,2),(3,4),(5,5)):
        mu,_,_=spectral_data(W,T);r=math.exp(-mu)
        omega=2*math.sinh(mu);x=rng.normal(size=3)
        lhs=r*r*np.dot(x,x)+3*(1-r*r)/omega-3/omega
        rhs=r*r*(np.dot(x,x)-3/omega)
        assert abs(lhs-rhs)<1e-12
        h=haar(rng,(2*W*T,));g=haar(rng,());v=rng.normal(size=len(h))
        hg=qmul(qmul(g,h),qinv(g))
        f=np.linalg.norm(v@h[:,1:])**2;fg=np.linalg.norm(v@hg[:,1:])**2
        pair=qmul(h[:,None,:],qinv(h[None,:,:]))[...,0]-h[:,None,0]*h[None,:,0]
        loop=float(v@pair@v)
        assert abs(f-fg)<1e-10 and abs(f-loop)<1e-10
        out.append(dict(W=W,T=T,radial_Mehler_eigenidentity_error=abs(lhs-rhs),
                         based_loop_gauge_invariance_error=abs(f-fg),loop_color_contraction_error=abs(f-loop)))
    return out

def error_checks():
    out=[]
    for W,T,x in ((2,2,2000),(2,8,8000),(4,4,10000),(8,8,40000),(16,12,150000)):
        with mp.workdps(80):
            xx=mp.mpf(x);beta=mp.exp(xx);N=W*T
            lW=4*mp.sin(mp.pi/(2*(W+1)))**2;lT=4*mp.sin(mp.pi/(2*(T+1)))**2
            c=min(lW/4+lT,mp.mpf(1))/mp.pi**2
            LN=N*(9+mp.mpf('1.5')*mp.log(2)+mp.mpf('4.5')*mp.log(mp.pi/c))
            R2=4*xx/c;eps=12*R2**mp.mpf('1.5')/mp.sqrt(beta)+R2/beta
            delta=mp.exp(LN)*(mp.expm1(eps)+2/beta**2)
            assert R2<=beta and LN<N*(26+9*mp.log(W+1))<=xx/8
            assert delta<mp.mpf('0.01')
            out.append(dict(W=W,T=T,log_beta=x,log_relative_full_kernel_error=float(mp.log(delta)),
                             log_R_squared=float(mp.log(R2)),log_dimension_prefactor=float(LN),
                             scope='Evaluation of proved budget, not a sampled SU2 spectrum'))
    return out

def main():
    with threadpool_limits(limits=1):
        cases=dict(original_factorization=original_checks(),global_bounds_and_symmetry=global_checks(),
                   original_hessian_and_longitudinal_integration=hessian_checks(),
                   complete_Perron_scaling=spectral_checks(),GI_channel=invariant_checks(),
                   explicit_operator_errors=error_checks())
    out=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},total_high_level_checks=sum(map(len,cases.values())),
             cases=cases,original_complete_width_W_strip=True,actual_Perron_vacuum_retained=True,
             fixed_width_continuous_operator_convergence_proved=True,
             growing_window='WT(26+9log(W+1)) <= log(beta)/8',
             arbitrary_collar_control_proved=False,physical_size_limit_proved=False,
             physical_continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-transverse-transfer-scaling-diagnostic.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'},indent=2));print(path)

if __name__=='__main__':main()
