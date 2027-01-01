#!/usr/bin/env python3
"""Original flat-collar star geometry and normalized rare-sector kernel checks.

The conditional-Laplace theorem is analytical. Quadrature checks are
not promoted to full-tile overlap or continuum-gap certificates.
"""
import itertools
import json
import math
import numpy as np
from scipy.special import roots_legendre, logsumexp
from threadpoolctl import threadpool_limits
from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qmul,qinv,qexp


def shift(x,mu,k=1):
    a=list(x);a[mu]+=k;return tuple(a)


def star_geometry():
    o=(0,0,0)
    keys=[(o,mu) if sign==1 else (shift(o,mu,-1),mu)
          for mu in range(3) for sign in (1,-1)]
    signs=np.tile([1,-1],3);index={k:i for i,k in enumerate(keys)}
    fs=set()
    for x,mu in keys:
        for nu in range(3):
            if nu==mu:continue
            a,b=sorted((mu,nu));fs.add((x,a,b));fs.add((shift(x,nu,-1),a,b))
    faces=[];pairs=[]
    for x,a,b in sorted(fs):
        word=[((x,a),1),((shift(x,a),b),1),((shift(x,b),a),-1),((x,b),-1)]
        ids=[index.get(k,-1) for k,s in word]
        free=[i for i in ids if i>=0];assert len(free)==2
        pairs.append(tuple(sorted(free)));faces.append(word)
    assert len(faces)==12 and len(set(pairs))==12
    G=np.zeros((6,6))
    for i,j in pairs:G[i,i]+=1;G[j,j]+=1;G[i,j]-=1;G[j,i]-=1
    assert np.all(np.diag(G)==4)
    return keys,signs,index,faces,G


def original_action(q,geo):
    keys,signs,index,faces,G=geo;T=q.shape[0];one=np.array([1.,0,0,0]);S=0.
    for t in range(T):
        for word in faces:
            h=one.copy()
            for key,sgn in word:
                if key in index:
                    i=index[key];v=q[t,i] if signs[i]==1 else qinv(q[t,i])
                else:v=one
                if sgn==-1:v=qinv(v)
                h=qmul(h,v)
            S+=1-h[0]
    chain=np.concatenate((np.broadcast_to(one,(1,6,4)),q,np.broadcast_to(one,(1,6,4))),0)
    return float(S+np.sum(1-np.sum(chain[:-1]*chain[1:],axis=-1)))


def dot_action(q,G):
    out=0.
    for i in range(6):
        for j in range(i+1,6):
            if G[i,j]<0:out+=np.sum(1-np.sum(q[:,i]*q[:,j],axis=-1))
    one=np.zeros((1,6,4));one[...,0]=1
    c=np.concatenate((one,q,one),0)
    return float(out+np.sum(1-np.sum(c[:-1]*c[1:],axis=-1)))


def matrices(T=4):
    G=star_geometry()[-1]
    tm=np.diag([0]+[2]*(T-2)+[0])+np.diag(-np.ones(T-1),1)+np.diag(-np.ones(T-1),-1)
    H=np.kron(np.eye(T),G)+np.kron(tm,np.eye(6))
    x=np.arange(0,6*T,6);z=np.array([i for i in range(6*T) if i not in set(x)])
    A=H[np.ix_(x,x)];B=H[np.ix_(z,z)];D=H[np.ix_(x,z)]
    return G,tm,H,x,z,A,B,D


def geometry_checks():
    rng=np.random.default_rng(2026113001);geo=star_geometry();G,tm,H,x,z,A,B,D=matrices();rows=[]
    for scale in (.02,.7,3.):
        q=qexp(scale*rng.normal(size=(4,6,3)))
        so=original_action(q,geo);sd=dot_action(q,G)
        v=q.copy();v[...,0]+=1;v=v.reshape(24,4)
        chord=24+.5*sum(float(v[:,a]@H@v[:,a]) for a in range(4))
        assert abs(so-sd)<2e-12 and abs(so-chord)<2e-12
        rows.append(dict(scale=scale,original_faces=len(geo[3]),free_links=24,
                         original_vs_dot_error=abs(so-sd),global_chord_identity_error=abs(so-chord)))
    return rows


def conditional_checks():
    rng=np.random.default_rng(2026113002);geo=star_geometry();G,tm,H,x,z,A,B,D=matrices();rows=[]
    for name,idx,mat in [('one_chain',x,A),('five_chains',z,B)]:
        lam=float(np.linalg.eigvalsh(mat)[0]);assert lam>0
        for scale in (.3,2.):
            q=np.zeros((24,4));q[:,0]=-1;q[idx]=-qexp(scale*rng.normal(size=(len(idx),3)))
            v=q[idx].copy();v[:,0]+=1
            diff=original_action(q.reshape(4,6,4),geo)-24
            quad=.5*sum(float(v[:,a]@mat@v[:,a]) for a in range(4))
            assert abs(diff-quad)<2e-12 and diff>=.5*lam*float(np.sum(v*v))-2e-12
            rows.append(dict(block=name,scale=scale,global_energy_difference=diff,
                             exact_conditional_quadratic_error=abs(diff-quad),minimum_precision=lam))
    ev=np.linalg.eigvalsh(H)
    assert np.count_nonzero(ev<0)==2 and np.min(np.abs(ev))>1e-3
    return rows


def log_sinh_over_s(s):
    out=np.empty_like(s);small=s<1e-5
    out[small]=np.log1p(s[small]**2/6+s[small]**4/120)
    v=s[~small];out[~small]=v+np.log1p(-np.exp(-2*v))-np.log(2*v)
    return out


def one_chain_conditional_ratio(beta,n=180):
    # Exact radial reduction of the ORIGINAL four-spin X conditional at Z=-I.
    # Angular S2 integration gives sinh(s)/s; finite quadrature is only a check.
    upper=math.pi*math.sqrt(beta);cut=min(12.,upper)
    node,weight=roots_legendre(n)
    u=(node+1)*cut/2;w=weight*cut/2
    if upper>cut:
        n2,w2=roots_legendre(80)
        u=np.concatenate((u,cut+(n2+1)*(upper-cut)/2));w=np.concatenate((w,w2*(upper-cut)/2))
    theta=u/math.sqrt(beta);cm1=-2*np.sin(theta/2)**2;st=np.sin(theta)
    logmeasure=np.log(w)+math.log(2/(math.pi*math.sqrt(beta)))+2*np.log(st)
    s=beta*st[:,None]*st[None,:]
    logK=beta*(cm1[:,None]+cm1[None,:]+cm1[:,None]*cm1[None,:])+log_sinh_over_s(s)
    message=logmeasure+3*beta*cm1
    for h in (4,4,3):
        message=logmeasure+h*beta*cm1+logsumexp(message[:,None]+logK,axis=0)
    logJ=float(logsumexp(message))
    A=matrices()[5]
    logLaplace=4*math.log(1/(2*math.pi**2))+6*math.log(2*math.pi/beta)-1.5*np.linalg.slogdet(A)[1]
    return math.exp(logJ-logLaplace)


def normalizer_checks():
    rows=[]
    for beta in (10.,100.,1000.,10000.):
        r=one_chain_conditional_ratio(beta,160);r2=one_chain_conditional_ratio(beta,220)
        assert abs(r-r2)<2e-10
        assert abs(r-1)<.8/beta
        rows.append(dict(beta=beta,exact_radial_conditional_over_laplace=r,
                         quadrature_refinement_error=abs(r-r2),scope='Original one-block conditional normalizer quadrature, not a full-kernel certificate'))
    return rows


def kernel_checks():
    G,tm,H,x,z,A,B,D=matrices();ae=np.linalg.eigvalsh(tm)
    sa,ua=np.linalg.eigh(A);sb,ub=np.linalg.eigh(B)
    am=(ua/np.sqrt(sa))@ua.T;bm=(ub/np.sqrt(sb))@ub.T
    sigma=np.linalg.svd(am@D@bm,compute_uv=False)
    formula=2/np.sqrt(ae*ae+6*ae+4)
    assert np.max(np.abs(np.sort(sigma)-np.sort(formula)))<2e-14
    inv=np.zeros_like(H);inv[np.ix_(x,x)]=np.linalg.inv(A);inv[np.ix_(z,z)]=np.linalg.inv(B)
    HF=H@inv@H
    assert np.linalg.eigvalsh(HF)[0]>0
    num=round(np.linalg.det(tm@tm+6*tm+4*np.eye(4)))
    den=round(np.linalg.det(tm)*np.linalg.det(tm+6*np.eye(4)))
    assert num==869 and den==2173
    hs=(np.linalg.det(A)*np.linalg.det(B)/abs(np.linalg.det(H)))**3
    assert abs(hs-(869/2173)**3)<1e-14
    rows=[];nodes,weights=roots_legendre(320);nodes*=24;weights*=24
    for a,sig in zip(ae,formula):
        k=np.exp(-.25*(1+sig*sig)*(nodes[:,None]**2+nodes[None,:]**2)-sig*nodes[:,None]*nodes[None,:])/math.sqrt(2*math.pi)
        sym=np.sqrt(weights[:,None]*weights[None,:])*k
        norm=float(np.max(np.abs(np.linalg.eigvalsh(sym))));expected=1/max(1,sig)
        hsq=float(np.sum(sym*sym));hs_expected=1/abs(1-sig*sig)
        assert abs(norm-expected)<2e-12 and abs(hsq-hs_expected)<3e-12
        rows.append(dict(time_eigenvalue=float(a),canonical_sigma=float(sig),
                         one_factor_norm=norm,exact_norm=expected,one_factor_hs_squared=hsq))
    kstar=float(np.prod(1/np.maximum(1,formula))**3)
    exact=(((17-7*math.sqrt(5))*(37-9*math.sqrt(13)))/64)**1.5
    assert abs(kstar-exact)<2e-15
    lam=(3-math.sqrt(5))/2;central=2/math.sqrt(lam*lam+6*lam+4)
    assert kstar<central<1
    rows.append(dict(rare_tail_norm=kstar,rare_tail_hs_squared=hs,central_gaussian_centered_angle=central,
                     tangent_saddle_index=6,conditional_five_chain_margin=float(np.linalg.eigvalsh(B)[0]),
                     full_normalized_operator_gaussian_tail_discard_valid=False))
    return rows


def gauge_checks():
    rng=np.random.default_rng(2026113003)
    q=-qexp(.1*rng.normal(size=(4,6,3)));wall=qexp(.2*rng.normal(size=(6,3)))
    center=qexp(rng.normal(size=3));others=qexp(rng.normal(size=(6,3)))
    based=qmul(q,qinv(wall[None]))
    moved=qmul(qmul(center,q),qinv(others[None]));wm=qmul(qmul(center,wall),qinv(others))
    basedm=qmul(moved,qinv(wm[None]));expected=qmul(qmul(center,based),qinv(center))
    err=float(np.max(np.abs(basedm-expected)));assert err<2e-15
    gram=np.einsum('tic,tjc->tij',based[...,1:],based[...,1:])
    gramm=np.einsum('tic,tjc->tij',basedm[...,1:],basedm[...,1:])
    ge=float(np.max(np.abs(gram-gramm)));assert ge<3e-15
    return [dict(based_wall_gauge_error=err,color_inner_product_error=ge,scope='Static gauge dressing, not full dynamical-sector closure')]


def main():
    with threadpool_limits(limits=1):
        cases=dict(original_embedding=geometry_checks(),global_conditional_minima=conditional_checks(),
                   actual_conditional_normalizer=normalizer_checks(),normalized_gaussian_tail=kernel_checks(),
                   static_gauge=gauge_checks())
    out=dict(status='PASS',counts={k:len(v) for k,v in cases.items()},total_high_level_checks=sum(map(len,cases.values())),
             cases=cases,identity_collar_original_induced_region=True,
             largest_angle_failure_proved=False,full_two_tile_obstruction_proved=False,
             physical_continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-normalized-overlap-tails-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'},indent=2));print(path)


if __name__=='__main__':main()
