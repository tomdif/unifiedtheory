#!/usr/bin/env python3
"""Compare the all-depth curvature formula to independent cell inversions."""
import os
import sys
from pathlib import Path
from itertools import product, combinations
from argparse import ArgumentParser
import json
for k in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[k]='1'
sys.dont_write_bytecode=True
import numpy as np
from wilson_sym27_crosscheck import bloch_ops

ROOT=Path(__file__).resolve().parents[1]
pairs=list(combinations(range(4),2))
bits=np.array(list(product((0,1),repeat=4)))
eye=np.eye(4)

def R(p):
    x=np.sin(p/2)
    return np.stack([x[...,i,None]*eye[j]-x[...,j,None]*eye[i] for i,j in pairs],axis=-2)

def ext2(M):
    return np.array([[M[i,k]*M[j,l]-M[i,l]*M[j,k] for k,l in pairs] for i,j in pairs])

def aliases(k,L):
    grid=np.indices((L,)*4).reshape(4,-1).T
    p=(k+2*np.pi*grid)/L
    B=np.broadcast_to(eye,(len(p),4,4))
    z=p
    for _ in range(L.bit_length()-1):
        x=np.sin(z/2)
        t=x*x
        M=np.zeros_like(B)
        for i in range(4):
            M[:,i,i]=np.prod(1-t[:,np.arange(4)!=i],axis=1)
        for i,j in pairs:
            a,b=sorted(set(range(4))-{i,j})
            M[:,i,j]=M[:,j,i]=x[:,i]*x[:,j]*(1-(t[:,a]+t[:,b])/2+t[:,a]*t[:,b]/3)
        B=(np.cos(z/2)[:,:,None]*M)@B
        z=2*z
    return p, (1-2*(grid%2))[:,:,None]*B

def output_cov(k,L,pin,extra=0):
    p,B=aliases(k,L)
    if extra==0:
        C=eye[None,:,:]/(4*np.sum(np.sin(p/2)**2,axis=1)[:,None,None])
    else:
        C=np.array([output_cov(q,2**extra,pin)[-1] for q in p])
    V=B@C@B.transpose(0,2,1)/L**2
    noise=np.zeros((4,4))
    for j in range(L.bit_length()-1):
        _,B1=aliases(k,2**j)
        noise+=np.sum(B1@B1.transpose(0,2,1),axis=0)/(4**j*pin)
    return p,B,C,V[1:].sum(0)+noise,V.sum(0)+noise

def formula(k,L,pin,extra=0):
    p,B,C,V,Cout=output_cov(k,L,pin,extra)
    r=np.sin(k/2)
    u=np.linalg.svd(r[None,:])[2][1:].T
    Q=u@np.linalg.solve(u.T@Cout@u,u.T)
    F=2j/L**3*R(p)@C@B.transpose(0,2,1)@Q
    check=np.max(np.abs(B@np.sin(p/2)[...,None]-r[None,:,None]/L))
    assert check<5e-13
    if max(abs(k))<2:
        alt=2j/L**2*ext2(np.linalg.inv(B[0]))@(R(k)-R(k)@V@Q)
        assert np.max(np.abs(F[0]-alt))<2e-12
    assert np.max(abs(F@r))<2e-11
    return Q,p,F

def direct(k,j,pin):
    # Starting-vertex frames, Gemini's 79 path implementation, one cell
    # inversion per incoming mode. No use of the analytic block symbol.
    if j==0:
        d=(2j*np.exp(.5j*np.array([k[i]+k[l] for i,l in pairs])))[:,None]*R(k)
        d=d*np.exp(-.5j*k)[None,:]
        return (d.conj().T@d,None,None)
    curl,gauge,P=bloch_ops(k,False)
    aliases=k/2+np.pi*bits
    phases=np.exp(1j*bits@aliases.T)
    subs=[direct(p,j-1,pin) for p in aliases]
    H=np.einsum('ab,bmn,cb->amcn',phases,np.array([s[0] for s in subs]),
                phases.conj()).reshape(64,64)/16
    if j==1:
        assert np.max(abs(H-curl.conj().T@curl))<1e-12
    H=H+gauge.conj().T@gauge+pin*P.conj().T@P
    T=np.linalg.solve(H,pin*P.conj().T)
    Q=pin*(eye-P@T)
    local=np.einsum('ab,amn->bmn',phases.conj(),T.reshape(16,4,4))/16
    return Q,local,subs

def direct_fine(k,node,a):
    if a==0:
        return {tuple(np.round(k,9)):np.eye(4)}
    fields={}
    for p,mat,sub in zip(k/2+np.pi*bits,node[1],node[2]):
        for freq,M in direct_fine(p,sub,a-1).items():
            fields[freq]=M@mat
    return fields

def test(k,j,a,pin):
    d=direct(k,j+a,pin)
    fields=direct_fine(k,d,a)
    Q,p,F=formula(k,2**a,pin,j)
    phase=np.exp(.5j*k)
    A=np.array([fields[tuple(np.round(f,9))] for f in p])
    F2=2j*R(p)@(np.exp(-.5j*p)[:,:,None]*A*phase[None,None,:])
    errF=np.max(abs(F-F2))
    errQ=np.max(abs(Q-phase.conj()[:,None]*d[0]*phase[None,:]))
    assert errF<1e-10 and errQ<1e-9,(k,j,a,pin,errF,errQ)
    return dict(k=k.tolist(),j=j,a=a,alpha=pin,curvature_error=float(errF),
                precision_error=float(errQ))

def profile(k,L,alpha):
    _,p,F=formula(k,L,alpha)
    r=np.sin(k/2)
    v=np.array([.1,-.8,.4,1.2])
    v-=r*(r@v)/(r@r)
    v/=np.linalg.norm(2*R(k)@v)
    ph=np.exp(.5j*np.array([p[:,i]+p[:,j] for i,j in pairs]).T)
    coeff=(F@v)*ph
    data=np.fft.ifftn(coeff.reshape((L,)*4+(6,)),axes=(0,1,2,3))*L**4
    f=np.linalg.norm(data,axis=4)
    n2=float(np.linalg.norm(f.ravel()))
    n4=float(np.sum(f**4)**.25)
    deriv=float(2*L**2*np.sqrt(np.sum(abs(coeff)**2*np.sum(np.sin(p/2)**2,axis=1)[:,None])))
    energy=float(np.sum(abs(coeff)**2)*L**4)
    assert abs(energy-n2**2)<1e-10
    return dict(k=k.tolist(),L=L,alpha=alpha,norm2=n2,L_norm4=L*n4,
                L_gradient=L*deriv,L2_max=L**2*float(f.max()))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    freqs=[np.array(k) for k in [(1.25,-.8,.33,1.77),(0.,0.,0.,1.4),
                                  (-np.pi,0.,.21,np.pi),(-.01,.001,.02,.01)]]
    tests=[test(k,j,a,pin) for k in freqs for pin in (4,18) for j,a in [(0,1),(0,2),(1,1)]]
    print('max curvature error',max(t['curvature_error'] for t in tests),
          'max precision error',max(t['precision_error'] for t in tests))
    profiles=[profile(k,L,pin) for k in freqs[:3] for pin in (4,18) for L in (2,4,8,16)]
    for p in profiles:
        print(p)
    if args.write:
        out=ROOT/'data/wilson_sym27_cubic.json'
        out.write_text(json.dumps(dict(tests=tests,profiles=profiles),indent=2,
                                  sort_keys=True,allow_nan=False)+'\n')
