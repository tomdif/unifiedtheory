#!/usr/bin/env python3
"""Direct finite checks of the identities in WILSON_CENTER_SLOW.md.

The axial rings are synthetic transfers with the required symmetries.
The local square tests use genuine SU(2) operations. No Monte Carlo
estimate of a Yang-Mills spectral gap is made.
"""
import os
for name in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[name]='1'
import argparse
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SEED = 2026122307
ONE = np.array([1.,0.,0.,0.])
BASIS = np.eye(4)
def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def qinv(x):
    return x*np.array([1.,-1.,-1.,-1.])
def prod(x,y):
    a,b,c,d=np.moveaxis(x,-1,0)
    u,v,w,t=np.moveaxis(y,-1,0)
    return np.stack([a*u-b*v-c*w-d*t,a*v+b*u+c*t-d*w,
                     a*w-b*t+c*u+d*v,a*t+b*w-c*v+d*u],axis=-1)
def sq(x):
    return np.sum(x*x,axis=-1)
def order(values):
    x=ONE
    for y in values:
        x=prod(x,y)
    return x
def polar(x):
    n=np.linalg.norm(x,axis=-1,keepdims=True)
    return np.where(n==0,ONE,x/np.where(n==0,1,n))
def matrix(L,R):
    return np.swapaxes(prod(prod(L[...,None,:],BASIS),qinv(R[...,None,:])),-1,-2)
def block(T,M):
    size=M.shape[-1]
    s=len(T)*size
    return (T[:,:,None,None]*M).transpose((0,2,1,3)).reshape((s,s))

def axial(rng,d,N):
    # A positive semidefinite kernel, its flip, and noncommuting insertions.
    flip=np.arange(d)^1
    L=rng.uniform(.05,1,(d,d+3))
    W=L@L.T
    T=(W+W[flip][:,flip])/2
    def transport():
        B=np.full((d,d,4),np.nan)
        for i in range(d):
            for j in range(i,d):
                if not np.isnan(B[i,j,0]):
                    continue
                b=unit(rng.normal(size=4)) if i//2!=j//2 else rng.choice([-1.,1.])*ONE
                B[i,j]=B[flip[i],flip[j]]=b
                B[j,i]=B[flip[j],flip[i]]=qinv(b)
        return B
    B=transport()
    C=transport()
    D=unit(rng.normal(size=(d,4)))
    F=rng.uniform(.1,.99,d//2).repeat(2)
    A=(np.eye(d)[:,None,:]*D[:,:,None]).reshape(4*d,d)
    S=block(T,matrix(B,C))
    Sad=block(T,matrix(B,B)[:,:,1:,1:])
    assert np.allclose(S,S.T) and np.allclose(Sad,Sad.T)
    SN=np.linalg.matrix_power(S,N)
    TN=np.linalg.matrix_power(T,N)
    Z=TN.trace()
    aN=np.trace(A.T@SN@A)/Z
    a1=np.trace(A.T@S@A@np.linalg.matrix_power(T,N-1))/Z
    # Both untwisted and twisted traces with the same F at the initial slice.
    H=np.linalg.matrix_power(Sad,N).reshape((d,3,d,3))
    corr=np.einsum('iaja->ij',H)
    idx=np.indices((d,)*N).reshape(N,-1)
    err=0.
    ns=[];ds=[]
    for twist in (0,1):
        end=idx[0]^twist
        nxt=np.vstack([idx[1:],end])
        weight=np.prod(T[idx,nxt],axis=0)
        PB=order(B[idx,nxt])
        if not twist:
            PC=order(C[idx,nxt])
            left=np.average(sq(prod(PB,D[idx[0]])-prod(D[idx[0]],PC)),weights=weight)
            right=np.average(sq(prod(B[idx[0],idx[1]],D[idx[1]])-
                                prod(D[idx[0]],C[idx[0],idx[1]])),weights=weight)
            assert left<=N*right+1e-11
            err=max(err,abs(left-(2-2*aN)),abs(right-(2-2*a1)))
        Fw=F[idx[0]]*weight
        i=np.arange(d)
        pred=np.dot(F,(TN+corr)[i,i^twist])/4
        exact=np.dot(Fw,PB[:,0]**2)
        err=max(err,abs(pred-exact)/Z)
        ns.append(exact)
        ds.append(Fw.sum())
    assert ns[0]>=ds[0]/4-1e-11*Z
    assert sum(ns)>=sum(ds)/4-1e-11*Z
    assert err<3e-12
    return {'d':d,'N':N,'cyclic_histories':int(d**N),'max_abs_error':float(err),
            'period_ratio':float(left/(N*right)),
            'projected_second_moment':float(sum(ns)/sum(ds)),
            'decorated_min_eigenvalue_over_norm':float(np.linalg.eigvalsh(S)[0]/np.linalg.norm(S,2))}

def square(rng):
    # Perturb arbitrary pure gauges by epsilon. Products at four corners
    # refer to four independent frames in each parallel translated copy.
    count=240
    m=16
    G=unit(rng.normal(size=(count,4,m,4)))
    p=unit(rng.normal(size=(count,4,1,4)))
    U0=prod(qinv(G),np.roll(G,-1,axis=1))
    P0=prod(qinv(p),G)
    A=rng.normal(size=U0.shape)
    B=rng.normal(size=P0.shape)
    errors=[]
    for eps in (1.,.125,.03125,.0078125,.001953125):
        U=unit(U0+eps*A)
        P=unit(P0+eps*B)
        L=prod(prod(P,U),qinv(np.roll(P,-1,axis=1)))
        base=order(np.moveaxis(L,1,0))
        target=prod(prod(P[:,0],order(np.moveaxis(U,1,0))),qinv(P[:,0]))
        err=float(np.max(np.abs(base-target)))
        assert err<3e-14
        mean=L.mean(axis=2)
        Q=order(np.moveaxis(polar(mean),1,0))
        den=sq(L-L[:,:,:1]).mean(axis=2).sum(axis=1)
        rem=np.linalg.norm(Q-base.mean(axis=1),axis=-1)
        # Telescoping the centered product gives V_j for the four polar
        # errors and at most 3/2 sum V_j for the six pairs.
        assert np.all(rem<=2.5*den+1e-13)
        errors.append({'epsilon':eps,'max_path_error':err,
                       'max_error_over_variances':float(np.max(rem/den)),
                       'rms_polar_remainder':float(np.linalg.norm(rem)/np.sqrt(count))})
    return errors

def psd(rng):
    # The mixed derivative kernel and the two-copy shifted Gaussian CS.
    checks=[]
    for b in (.25,1.,4.,25.,200.):
        for r in (1,4,7):
            d=16
            X=unit(ONE+rng.normal(size=(d,r,4))/np.sqrt(b*r)).reshape(d,-1)
            D=X[:,None,:]-X[None,:,:]
            G=np.exp(-.5*b*sq(D))
            L=rng.uniform(size=(d,8))
            H=L@L.T
            K=block(G*H,np.eye(4*r)-b*D[:,:,:,None]*D[:,:,None,:])
            ev=np.linalg.eigvalsh(K)
            assert ev[0]>=-1e-12*ev[-1]
            p=rng.normal(size=X.shape)
            X1=X-.125*p/np.sqrt(b*r)
            cross=np.sum(H*np.exp(-.5*b*sq(X1[:,None,:]-X[None,:,:])))
            both=np.sum(H*np.exp(-.5*b*sq(X1[:,None,:]-X1[None,:,:])))
            cs=cross**2/(both*np.sum(H*G))
            assert cs<=1+1e-12
            checks.append({'b':b,'r':r,'lowest_relative_eigenvalue':float(ev[0]/ev[-1]),
                           'shifted_cs_ratio':float(cs)})
    return checks


def interval():
    from flint import arb,ctx
    ctx.prec=192
    e=arb(1).exp()
    assert e*arb(2)**(arb(9)/8)<6
    assert 64*arb(8).sqrt()/e**2<25
    assert 480+2*arb(48*5).sqrt()+10<522
    b=10**40
    N=6*10**25
    s=N//2
    R=10**10//16
    assert 64*(2*R)**3<=b and 1<=R<N and N%6==0
    q=2/(R*arb(b).sqrt())+arb(522)*R/b
    amin=arb(1)/8-3*(arb(192)*N*R/b).sqrt()
    k=9*arb(N)**2*q*q/(4*amin**2)
    h=(1+7*(1-k)).log()
    assert amin>arb('.044') and k<arb('.018') and h>arb('2.06')
    u=arb(1)/10**46
    A=1+3*b
    def bound(g,r):
        z=(-2*g*(u.sqrt()/2).asinh()).exp()
        return 12*N**3*z/(1-z*z)+(N**3//27)*A*(6*A*u)**27/(9-r)
    hs=bound(s,arb(1))
    hw=bound(s-2,arb(1)/(s-2))
    # Single-axis even projection. No replacement by a straight loop.
    delta=(arb(s)**2*N*q*q/(4*(s-1))).sqrt()
    ratio=(arb('.5')-arb(2).sqrt()*delta)**2
    assert arb('.5')>arb(2).sqrt()*delta
    twist=((1+ratio)/(1-ratio)).log()
    assert twist>arb('.50')
    assert hs<arb('1e-10') and hw<arb('1e-10')
    return {'precision':ctx.prec,'b':str(b),'N':str(N),'R':R,'s':str(s),
            'single_link_L2':str(q),'min_L2':str(amin),'loss':str(k),'H_lower':str(h),
            'u':str(u),'spatial_upper':str(hs),'winding_upper':str(hw),
            'twist_lower':str(twist)}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    rng=np.random.default_rng(SEED)
    out={'seed':SEED,'interval':interval(),'local_squares':square(rng),'square_count_per_epsilon':240,
         'axial_tests':[axial(rng,d,N) for d,N in ((4,4),(4,6),(4,8),(6,4),(6,6),(8,4))
                        for _ in range(3)],
         'kernel_tests':psd(rng)}
    assert any(t['decorated_min_eigenvalue_over_norm']<-.1 for t in out['axial_tests'])
    if args.write:
        (ROOT/'data/wilson_center_slow.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['interval'])
    print('axial checks',len(out['axial_tests']),
          'max normalized error',max(t['max_abs_error'] for t in out['axial_tests']))
    print('kernel checks',len(out['kernel_tests']),
          'lowest relative eigenvalue',min(t['lowest_relative_eigenvalue'] for t in out['kernel_tests']))
    print('squares',240*len(out['local_squares']),
          'max path error',max(t['max_path_error'] for t in out['local_squares']))
if __name__=='__main__':
    main()

