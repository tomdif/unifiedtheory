#!/usr/bin/env python3
"""Actual six-link Wilson regret bounds and normalized-overlap upper mechanism.

These diagnostics do not certify a numerical all-beta margin, large tiles,
or a physical continuum mass gap.
"""
import json
import math
import numpy as np
import sympy as sp
import torch
from scipy.optimize import root
from scipy.special import roots_legendre, logsumexp, ive
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul,qinv,qexp
from probe_yang_mills_reflection_critical import lattice

ONE=np.array([1.,0.,0.,0.]);ETA0=1/20000000
SITES,EDGES,FACES,TARGETS,_=lattice(4)
FREE=np.array([EDGES[x,mu] for x in ((0,0,0),(1,0,0)) for mu in range(3)])
TOUCH=FACES[np.any(np.isin(FACES,FREE),axis=1)]
assert len(TOUCH)==16 and np.count_nonzero(~np.isin(TOUCH,FREE))==40
P=7*np.eye(3)-np.ones((3,3));C=np.array([[0,1,1],[0,-1,0],[0,0,-1.]])
H0=np.kron(np.block([[P,C],[C.T,P]]),np.eye(3))


def haar(rng,shape):
    q=rng.normal(size=shape+(4,));return q/np.linalg.norm(q,axis=-1,keepdims=True)


def collar(rng,eta):
    n=len(EDGES);direc=rng.normal(size=(n,3));direc/=np.linalg.norm(direc,axis=1)[:,None]
    b=qexp(eta*direc);b[FREE]=ONE
    d=rng.normal(size=(6,2,3));d/=np.linalg.norm(d,axis=-1,keepdims=True)
    return b,qexp(eta*d)


def original_action(u,b,walls):
    field=b.copy();field[FREE]=u
    v=field[TOUCH]
    hol=qmul(qmul(qmul(v[:,0],v[:,1]),qinv(v[:,2])),qinv(v[:,3]))
    # Chord form avoids cancellation for the actual tiny collar cases.
    return float(.5*np.sum((hol-ONE)**2)+.5*np.sum((u[:,None,:]-walls)**2))


def identity_action(u):
    q1,q2,q3,r1,r2,r3=u;a=1-u[:,0]
    pairs=sum(1-float(x@y) for x,y in ((q2,q3),(r1,r2),(r1,r3),(r2,r3)))
    cross=sum(1-qmul(qmul(q1,r),qinv(q))[0] for r,q in ((r2,q2),(r3,q3)))
    return float(4*np.sum(a[:3])+4*a[3]+3*np.sum(a[4:])+pairs+cross)


def J_value(u,b,walls):
    q=u.copy();q[:3]=ONE;r=u.copy();r[3:]=ONE
    return 2*original_action(u,b,walls)-original_action(q,b,walls)-original_action(r,b,walls)


def t_mul(q,r):
    return torch.cat((q[...,:1]*r[...,:1]-(q[...,1:]*r[...,1:]).sum(-1,keepdim=True),
                      q[...,:1]*r[...,1:]+r[...,:1]*q[...,1:]+torch.linalg.cross(q[...,1:],r[...,1:],dim=-1)),-1)


def t_conj(q):return torch.cat((q[...,:1],-q[...,1:]),-1)


def t_exp(y):
    s=(y*y).sum(-1,keepdim=True);r=torch.sqrt(torch.clamp(s,min=1e-16))
    c=torch.where(s<1e-8,1-s/2+s*s/24-s*s*s/720,torch.cos(r))
    v=torch.where(s<1e-8,1-s/6+s*s/120-s*s*s/5040,torch.sin(r)/r)
    return torch.cat((c,v*y),-1)


def torch_action(b,walls):
    full=torch.tensor(b,dtype=torch.float64);wall=torch.tensor(walls,dtype=torch.float64)
    free=torch.tensor(FREE,dtype=torch.long);touch=torch.tensor(TOUCH,dtype=torch.long)
    one=torch.tensor(ONE,dtype=torch.float64)
    def fun(y):
        u=t_exp(y.reshape(6,3));f=full.clone();f[free]=u
        v=f[touch];hol=t_mul(t_mul(t_mul(v[:,0],v[:,1]),t_conj(v[:,2])),t_conj(v[:,3]))
        return .5*((hol-one)**2).sum()+.5*((u[:,None]-wall)**2).sum()
    return fun


def solve_stationary(fun,initial,fixed=None,free=None):
    initial=np.array(initial,dtype=float)
    def value(z):
        if fixed is None:y=z
        else:
            y=torch.tensor(fixed,dtype=torch.float64);y[free]=z
        return fun(y)
    def grad(z):
        t=torch.tensor(z,dtype=torch.float64,requires_grad=True)
        return torch.autograd.functional.jacobian(value,t).detach().numpy()
    def hess(z):
        t=torch.tensor(z,dtype=torch.float64,requires_grad=True)
        return torch.autograd.functional.hessian(value,t,vectorize=True).detach().numpy()
    result=root(grad,initial,jac=hess,tol=1e-11)
    assert np.linalg.norm(grad(result.x))<1e-11
    return result.x,hess(result.x)


def regret_checks():
    rng=np.random.default_rng(2026120101);out=[]
    for eta in (0.,ETA0/2,ETA0):
        b,wall=collar(rng,eta);minimum=math.inf;pertmargin=math.inf;actionerr=0.
        for mode in range(20):
            u=haar(rng,(6,)) if mode<18 else np.tile(ONE if mode==18 else -ONE,(6,1))
            a=float(np.sum(1-u[:,0]));j=J_value(u,b,wall)
            bound=4*a/3-28*math.sqrt(3)*eta*math.sqrt(a)
            assert j>=bound-4e-13
            minimum=min(minimum,j-bound)
            j0=J_value(u,np.tile(ONE,(len(EDGES),1)),np.tile(ONE,(6,2,1)))
            pertmargin=min(pertmargin,14*eta*np.sum(np.linalg.norm(u-ONE,axis=1))-abs(j-j0))
            assert pertmargin>-5e-13
            if eta==0:actionerr=max(actionerr,abs(original_action(u,b,wall)-identity_action(u)))
        assert actionerr<2e-13
        out.append(dict(eta=eta,random_and_center_cases=20,minimum_global_regret_margin=minimum,
                         minimum_mixed_collar_margin=pertmargin,original_word_expansion_error=actionerr))
    return out


def nearflat_checks():
    rng=np.random.default_rng(2026120102);out=[]
    for eta in (0.,ETA0/2,ETA0):
        b,wall=collar(rng,eta);fun=torch_action(b,wall)
        minimum,H=solve_stationary(fun,np.zeros(18))
        assert np.linalg.norm(minimum)<=6*math.pi*eta+1e-12
        hdiff=float(np.linalg.norm(H-H0,ord=2));assert hdiff<1376*eta+1e-12
        lam=float(np.linalg.eigvalsh(H)[0]);assert lam>=1
        smin=float(fun(torch.tensor(minimum)))
        minratio=math.inf
        for scale in (2e-7,2e-5,4e-5):
            y=scale*rng.normal(size=18);y*=scale/np.linalg.norm(y)
            z,_=solve_stationary(fun,np.zeros(9),fixed=y,free=np.arange(9,18))
            q,_=solve_stationary(fun,np.zeros(9),fixed=y,free=np.arange(9))
            yz=y.copy();yz[9:]=z;yq=y.copy();yq[:9]=q
            F=float(2*fun(torch.tensor(y))-fun(torch.tensor(yz))-fun(torch.tensor(yq)))
            distance=float(np.sum((y-minimum)**2));assert F>=distance/882-1e-18
            minratio=min(minratio,F/distance)
            action=float(fun(torch.tensor(y))-smin)
            assert action>=distance/(4*math.pi**2)-1e-18
        # Actual limiting angle at the perturbed joint minimum.
        a=H[:9,:9];bb=H[9:,9:];cross=H[:9,9:]
        ea,ua=np.linalg.eigh(a);eb,ub=np.linalg.eigh(bb)
        ir=(ua/np.sqrt(ea))@ua.T@cross@(ub/np.sqrt(eb))@ub.T
        sig=float(np.linalg.svd(ir,compute_uv=False)[0]);assert sig<1/3
        out.append(dict(eta=eta,joint_minimum_log_norm=float(np.linalg.norm(minimum)),
                         minimum_hessian=lam,hessian_perturbation=hdiff,
                         minimum_sampled_F_over_distance_squared=minratio,limiting_gaussian_angle=sig,
                         conditional_roots_scope='Diagnostics; analytical global bounds establish globality'))
    return out


def block_conditional_ratio(beta,n):
    # At Q=I the exact Z conditional is three O4 spins with field4 and all pair bonds.
    # Integrate one spin exactly; the remaining exact Haar integral has three scalars.
    upper=math.pi*math.sqrt(beta);cut=min(12.,upper)
    g,w=roots_legendre(n);u=(g+1)*cut/2;weights=w*cut/2
    if upper>cut:
        g2,w2=roots_legendre(35);u=np.concatenate((u,cut+(g2+1)*(upper-cut)/2));weights=np.concatenate((weights,w2*(upper-cut)/2))
    theta=u/math.sqrt(beta);dx=-2*np.sin(theta/2)**2;st=np.sin(theta)
    gt,wt=roots_legendre(60)
    dd=dx[:,None,None]+dx[None,:,None]+dx[:,None,None]*dx[None,:,None]+st[:,None,None]*st[None,:,None]*gt
    dsum=dx[:,None,None]+dx[None,:,None]
    shift=8*dsum+2*dd;klen=np.sqrt(36+shift);km6=shift/(klen+6)
    energy=-4*dsum-dd-km6
    k=beta*klen;logz=np.log(2*ive(1,k)/k)
    logmeasure=np.log(weights)+math.log(2/(math.pi*math.sqrt(beta)))+2*np.log(st)
    logi=logsumexp(logmeasure[:,None,None]+logmeasure[None,:,None]+np.log(wt/2)-beta*energy+logz)
    lp=3*math.log(1/(2*math.pi**2))+4.5*math.log(2*math.pi/beta)-1.5*np.linalg.slogdet(P)[1]
    return float(math.exp(logi-lp))


def normalizer_checks():
    out=[]
    for beta in (5.,50.,500.,5000.):
        r=block_conditional_ratio(beta,75);fine=block_conditional_ratio(beta,105)
        assert abs(r-fine)<3e-9 and abs(r-1)<2/beta
        out.append(dict(beta=beta,actual_conditional_over_gaussian_prefactor=r,
                         quadrature_refinement_error=abs(r-fine),scaled_origin_kernel_over_limit=1/r,
                         scope='Exact scalar reduction, finite quadrature; no all-beta numerical gap certificate'))
    return out


def gaussian_checks():
    ps=7*sp.eye(3)-sp.ones(3);cs=sp.Matrix(C.astype(int));sq=ps.inv()*cs*ps.inv()*cs.T
    assert sq.eigenvals()=={sp.Rational(0):1,sp.Rational(1,49):1,sp.Rational(9,98):1}
    out=[];x,w=roots_legendre(180);x*=14;w*=14
    for sigma in (0.,1/7,3/(7*math.sqrt(2))):
        k=np.exp(-.25*(1+sigma*sigma)*(x[:,None]**2+x[None,:]**2)-sigma*x[:,None]*x[None,:])/math.sqrt(2*math.pi)
        mat=np.sqrt(w[:,None]*w[None,:])*k
        vac=((1-sigma*sigma)/(2*math.pi))**.25*np.exp(-(1-sigma*sigma)*x*x/4)*np.sqrt(w)
        centered=mat-np.outer(vac,vac)
        norm=float(np.max(np.abs(np.linalg.eigvalsh(centered))))
        assert abs(norm-sigma)<2e-12 and abs(vac@vac-1)<1e-12
        out.append(dict(canonical_sigma=sigma,normalized_centered_factor_norm=norm,
                         true_gaussian_vacuum_norm=float(vac@vac)))
    R=1/1000;r=R/20;eta=ETA0
    assert 18*eta+72*R<1
    assert math.pi*math.sqrt(5)*r+7*math.pi*eta+r<R
    assert 28*math.sqrt(3)*eta <(2/3)*math.sqrt(2)*r/math.pi
    assert 1376*eta+3/(7*math.sqrt(2))<1/3
    out.append(dict(explicit_eta0=eta,convex_radius=R,inner_radius=r,
                     gaussian_limiting_angle=3/(7*math.sqrt(2)),
                     uniform_nearflat_gaussian_ceiling=3/(7*math.sqrt(2))+1376*eta,
                     all_beta_numerical_margin_certified=False))
    return out


def main():
    torch.set_num_threads(1)
    with threadpool_limits(limits=1):
        cases=dict(original_global_regret=regret_checks(),nearflat_conditional_coercivity=nearflat_checks(),
                   actual_marginal_normalizers=normalizer_checks(),normalized_gaussian_angles=gaussian_checks())
    out=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},total_high_level_checks=sum(map(len,cases.values())),cases=cases,
             original_complete_six_link_region=True,full_normalized_kernel_upper_convergence_proved=True,
             all_beta_numerical_margin_certified=False,arbitrary_collar_contraction_proved=False,
             physical_continuum_mass_gap_proved=False)
    p=ROOT/'tmp/ym-normalized-sector-upper-diagnostic.json';p.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'},indent=2));print(p)


if __name__=='__main__':main()
