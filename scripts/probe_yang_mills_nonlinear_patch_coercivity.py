#!/usr/bin/env python3
"""Check actual Wilson geometry and the globally corrected block-proposal algebra.

Finite checks do not certify a continuum gap, a single-link patch gap,
or an overlapping collective-sum gap.
"""
import json
import math
import numpy as np
import mpmath as mp
import torch
from scipy.special import logsumexp, roots_jacobi
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_wilson_patch_modes import geometry, action


def t_mul(q,r):
    s=q[...,:1]*r[...,:1]-(q[...,1:]*r[...,1:]).sum(-1,keepdim=True)
    v=q[...,:1]*r[...,1:]+r[...,:1]*q[...,1:]+torch.linalg.cross(q[...,1:],r[...,1:],dim=-1)
    return torch.cat((s,v),-1)


def t_conj(q):
    return torch.cat((q[...,:1],-q[...,1:]),-1)


def collar(L,eta,rng):
    geo=geometry(L);m=geo['m'];ne=len(geo['edgekeys'])
    field=np.zeros((L,ne,4));field[...,0]=1
    z=rng.normal(size=(L,ne-m,3));z/=np.linalg.norm(z,axis=-1,keepdims=True)
    field[:,m:]=qexp(eta*z)
    lo=rng.normal(size=(m,3));lo/=np.linalg.norm(lo,axis=1)[:,None]
    hi=rng.normal(size=(m,3));hi/=np.linalg.norm(hi,axis=1)[:,None]
    return geo,field,qexp(eta*lo),qexp(eta*hi)


def torch_jet(geo,field,lo,hi):
    L,m=geo['L'],geo['m'];d=L*m*3
    ext=torch.tensor(field[:,m:],dtype=torch.float64)
    low=torch.tensor(lo,dtype=torch.float64);high=torch.tensor(hi,dtype=torch.float64)
    faces=torch.tensor(geo['faces'],dtype=torch.long)
    def fun(flat):
        a=flat.reshape(L,m,3)
        # The exact exponential's two-jet; enough for the action gradient/Hessian.
        free=torch.cat((1-.5*(a*a).sum(-1,keepdim=True),a),-1)
        u=torch.cat((free,ext),1);v=u[:,faces]
        words=t_mul(t_mul(t_mul(v[:,:,0],v[:,:,1]),t_conj(v[:,:,2])),t_conj(v[:,:,3]))
        chain=torch.cat((low[None],free,high[None]),0)
        return (1-words[...,0]).sum()+(1-(chain[:-1]*chain[1:]).sum(-1)).sum()
    zero=torch.zeros(d,dtype=torch.float64,requires_grad=True)
    b=torch.autograd.functional.jacobian(fun,zero).detach().numpy()
    h=torch.autograd.functional.hessian(fun,zero,vectorize=True).detach().numpy()
    return b,h


def geometry_checks():
    rng=np.random.default_rng(2026112901);out=[]
    for L,eta in ((2,0.),(3,.02),(4,.04)):
        g,u,lo,hi=collar(L,eta,rng);m=g['m'];lam=4*math.sin(math.pi/(2*(L+1)))**2
        worst_lo=math.inf;worst_hi=math.inf
        for scale in (.02,.4,2.,6.):
            u[:,:m]=qexp(scale*rng.normal(size=(L,m,3)))
            A=float(np.sum(1-u[:,:m,0]));S=action(u,g,lo,hi)
            lower=(lam if eta==0 else lam/2)*A-(lam/2)*L*m*eta**2
            upper=20*A+54*L**3*eta**2
            assert S>=lower-1e-10 and S<=upper+1e-10
            worst_lo=min(worst_lo,S-lower);worst_hi=min(worst_hi,upper-S)
        out.append(dict(L=L,eta=eta,full_free_links=L*m,global_lower_margin=worst_lo,
                        global_upper_margin=worst_hi,scope='Original compact-group words, including large fields'))
    return out


def hessian_checks():
    rng=np.random.default_rng(2026112902);out=[]
    for eta in (.005,.02):
        L=2;g,u,lo,hi=collar(L,eta,rng);m=g['m'];d=3*L*m
        b,H=torch_jet(g,u,lo,hi);H0=np.kron(g['H'].toarray(),np.eye(3))
        op=float(np.max(np.abs(np.linalg.eigvalsh(H-H0))))
        assert op<=18*eta+1e-11
        assert b@b<=612*L**3*eta**2+1e-11
        lam=4*math.sin(math.pi/(2*(L+1)))**2
        assert np.linalg.eigvalsh(H)[0]>=lam-18*eta-1e-11
        v=rng.normal(size=d);v/=np.linalg.norm(v);step=2e-4
        plus=u.copy();minus=u.copy()
        plus[:,:m]=qexp(step*v.reshape(L,m,3));minus[:,:m]=qexp(-step*v.reshape(L,m,3))
        s0=action(u,g,lo,hi)
        fd1=(action(plus,g,lo,hi)-action(minus,g,lo,hi))/(2*step)
        fd2=(action(plus,g,lo,hi)+action(minus,g,lo,hi)-2*s0)/step**2
        assert abs(fd1-b@v)<1e-7 and abs(fd2-v@H@v)<3e-6
        a=.5*rng.normal(size=d);a*=.6/np.linalg.norm(a)
        moved=u.copy();moved[:,:m]=qexp(a.reshape(L,m,3))
        rem=abs(action(moved,g,lo,hi)-s0-b@a-.5*a@H@a)
        assert rem<=12*np.linalg.norm(a)**3+1e-11
        angles=np.linalg.norm(a.reshape(-1,3),axis=1)
        logjac=float(np.sum(2*np.log(np.sinc(angles/np.pi))))
        assert -a@a-1e-12<=logjac<=1e-12
        out.append(dict(L=L,eta=eta,hessian_difference_norm=op,hessian_bound=18*eta,
                        gradient_squared=float(b@b),gradient_bound=612*L**3*eta**2,
                        gradient_jet_error=abs(fd1-b@v),hessian_jet_error=abs(fd2-v@H@v),
                        actual_action_taylor_remainder=rem))
    return out


def log_z1(k):
    if k==0:return 0.
    with mp.workdps(75):
        x=mp.mpf(str(k))
        return float(mp.log(2*mp.besseli(1,x)/x)-x)


def scalar_proposal_checks():
    # An ACTUAL single free original link with its six surrounding staples I.
    # It tests normalizers and rare-field pointwise ratios, not a full-patch gap.
    out=[];p=50.;a=1.5;H=6.;D=3
    for beta in (1e10,1e14,1e18,1e24):
        B=1.5*math.log(20/a);logdelta=-p*math.log(beta)
        r=max(math.sqrt(math.pi**2*(B+p*math.log(beta))/(2*a)),
              math.sqrt((2/6)*(2*D+4*p*math.log(beta))))
        eps=12*r**3/math.sqrt(beta)+r*r/beta
        logC0=2*eps-math.log1p(-math.exp(logdelta))
        logC=float(np.logaddexp(logC0,logdelta));c=math.exp(-logC)
        lz=log_z1(6*beta);lznu=log_z1(a*beta)
        max_ratio=-math.inf;tail_margin=math.inf
        samples=[0.,.1,1.,r/2,.999*r,1.001*r,2*r]
        thetas=[z/math.sqrt(beta) for z in samples]+[.01,.7,math.pi-1e-8]
        logp=[];logt=[]
        for theta in thetas:
            energy=2*math.sin(theta/2)**2;xi=math.sqrt(beta)*theta
            lp=-6*beta*energy-lz;lnu=-a*beta*energy-lznu
            if xi<=r:
                lj=2*math.log(np.sinc(theta/math.pi))
                lg=1.5*math.log(beta)+math.log(2*math.pi**2)+1.5*math.log(H/(2*math.pi))-.5*H*xi**2-lj
            else:
                lg=-math.inf
                tail_margin=min(tail_margin,logdelta+lnu-lp)
                assert lp<=logdelta+lnu+1e-7*max(1,abs(lp))
            lt=float(np.logaddexp(logC0+lg,logdelta+lnu))-logC
            assert lp-lt<=logC+1e-7
            max_ratio=max(max_ratio,lp-lt);logp.append(lp);logt.append(lt)
        # Exact accepted-flow cancellation at central and rare points.
        for i in range(len(logp)):
            for j in range(len(logp)):
                lhs=logp[i]+min(logt[j],logp[j]+logt[i]-logp[i])
                rhs=logp[j]+min(logt[i],logp[i]+logt[j]-logp[j])
                assert abs(lhs-rhs)<=5e-14*max(1,abs(lhs),abs(rhs))
        out.append(dict(beta=beta,epsilon=eps,minorization=c,max_log_density_ratio=max_ratio,
                        logarithmic_ceiling=logC,min_tail_log_margin=tail_margin,
                        actual_single_link_normalizer_retained=True))
    return out


def kernel_checks():
    # Finite quadrature surrogate of the actual one-link radial conditional.
    # Only the exact independence-MH operator lemma is tested here.
    x,w=roots_jacobi(50,.5,.5);w=w/w.sum();theta=np.arccos(x);out=[]
    for beta in (1.,4.,12.):
        p=np.exp(np.log(w)+6*beta*x-logsumexp(np.log(w)+6*beta*x))
        nu=np.exp(np.log(w)+beta*x-logsumexp(np.log(w)+beta*x))
        g=w*np.exp(-3*beta*theta**2)*np.where(theta>0,(theta/np.sin(theta))**2,1.)
        g/=g.sum();t=.7*g+.2*nu # Subprobability proposal; remaining .1 holds.
        C=float(np.max(p/t));c=1/C
        K=np.minimum(t[None,:],p[None,:]*t[:,None]/p[:,None]);np.fill_diagonal(K,0.)
        K[np.diag_indices_from(K)]=1-K.sum(axis=1)
        Pi=np.tile(p,(len(p),1))
        assert np.min(K-c*Pi)>-1e-14
        balance=np.max(np.abs(p[:,None]*K-p[None,:]*K.T));assert balance<2e-14
        sym=np.sqrt(p[:,None]/p[None,:])*(K-Pi)
        norm=float(np.max(np.abs(np.linalg.eigvalsh(sym))))
        assert norm<=1-c+2e-13
        out.append(dict(beta=beta,minorization=c,operator_error=norm,error_ceiling=1-c,
                        detailed_balance_error=float(balance),scope='Finite quadrature operator algebra only'))
    return out


def scaling_checks():
    out=[]
    for L in (2,3,8,20):
        lam=4*math.sin(math.pi/(2*(L+1)))**2
        margins=[]
        for beta in (0.,.01,1.,100.,1e7):
            lhs=log_z1(20*beta)-log_z1(lam*beta)
            rhs=1.5*math.log(lam/20)
            assert lhs>=rhs-2e-10;margins.append(lhs-rhs)
        out.append(dict(L=L,minimum_one_link_scaling_margin=min(margins),
                        coarse_uniform_log_gap=(9*L**4/2)*math.log(lam/20)))
    from fractions import Fraction
    alpha=Fraction(1,50)
    powers=dict(cubic=Fraction(21,2)*alpha-Fraction(1,2),
                haar=7*alpha-1,chart=Fraction(7,2)*alpha-Fraction(1,2),
                hessian=2*alpha-Fraction(1,2))
    assert powers['cubic']==Fraction(-29,100) and all(v<0 for v in powers.values())
    out.append(dict(exact_growing_window_powers={k:str(v) for k,v in powers.items()}))
    return out


def main():
    torch.set_num_threads(1)
    with threadpool_limits(limits=1):
        cases=dict(original_action=geometry_checks(),original_collar_hessian=hessian_checks(),
                   exact_one_link_proposal=scalar_proposal_checks(),mh_operator_algebra=kernel_checks(),
                   scaling=scaling_checks())
    result=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},
                total_high_level_checks=sum(map(len,cases.values())),cases=cases,
                original_single_link_patch_gap_proved=False,overlapping_collective_gap_proved=False,
                physical_continuum_mass_gap_proved=False,
                scope='Finite algebra and original geometry checks; the global operator theorem is analytical.')
    path=ROOT/'tmp/ym-nonlinear-patch-coercivity-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='cases'},indent=2))
    print(path)


if __name__=='__main__':main()
