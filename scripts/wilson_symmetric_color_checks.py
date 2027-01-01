"""Diagnostics for angular exchange, conditional products, and a differentiated Wilson color test."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_rotation_current_checks import check, dot, quat
from wilson_paired_gauge_checks import rot

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_symmetric_color_checks.json"


def R(v):
    return -2*np.swapaxes(np.cross(v[...,None,:],np.eye(3)),-1,-2)


def angular(cnt,rng):
    for _ in range(72):
        Q=np.linalg.qr(rng.normal(size=(4,4)))[0]
        c=rng.normal(size=(4,3))
        for t in (-1/3,0.,.45):
            vals=[]
            for n in Q:
                B=(np.einsum("ij,k->ijk",np.eye(4),n)
                   +np.einsum("i,jk->ijk",n,np.eye(4))-2*np.einsum("i,j,k->ijk",n,n,n))
                p=np.einsum("ik,j->ijk",c,n)+t*(B@c)
                mat=R(p)
                rev=R(-p).transpose(1,0,3,2)
                sym=(mat+rev)/2
                vals.append(np.sum(sym**2)/8)
                for j in range(4):
                    a=n.astype(complex)
                    a[j]+=1e-20j
                    dn=np.outer(a,a)/dot(a,a)
                    check(dn.imag/1e-20,B[:,j,:])
                    cnt["angular_partial"]+=1
                k=rng.normal(size=4)
                ph=np.exp(1j*k@n)
                high=(np.outer(c[:,1],n)+ph*np.outer(n,c[:,1]))/2
                check(np.sum(abs(high)**2),.5*(dot(c[:,1],c[:,1])+ph.real*dot(c[:,1],n)**2))
                cnt["oscillatory_cross"]+=1
            check(np.mean(vals),(.5+(1+3*t)**2/8)*np.sum(c**2))
            cnt["angular_frame_average"]+=1


def conditional(cnt,rng):
    # Discrete, exactly centered and whitened conditional coordinates.
    for n in (5,8,17):
        for m in (4,9,14):
            def draw(size):
                w=rng.random(size)
                w/=w.sum()
                v=rng.normal(size=(size,3))
                v-=w@v
                v=v@np.linalg.inv(np.linalg.cholesky(v.T@(v*w[:,None]))).T
                check(w@v,0)
                check(v.T@(v*w[:,None]),np.eye(3))
                return w,v
            a,x=draw(n)
            b,y=draw(m)
            for _ in range(9):
                h=rng.normal(size=(n,m))
                Qi=h-a@h
                Qj=h-(h@b)[:,None]
                Qij=Qi-(Qi@b)[:,None]
                ci=Qi.T@(a[:,None]*x)
                cj=Qj@(b[:,None]*y)
                M=ci.T@(b[:,None]*y)
                Mt=cj.T@(a[:,None]*x)
                check(M,Mt.T)
                check(M,x.T@(a[:,None]*Qij)@(b[:,None]*y))
                assert np.sum(M*M) <= a@(Qij**2)@b+1e-10
                S,T=rng.normal(size=(2,3,3))
                check((M*S+Mt*T).sum(),np.sum(M*(S+T.T)))
                cnt["two_conditional_scores"]+=1

def sphere(cnt,rng):
    u,w=np.polynomial.legendre.leggauss(17)
    ang=np.arange(32)*2*np.pi/32
    x,a,b=np.meshgrid((1+u)/2,ang,ang,indexing="ij")
    q=np.stack([np.sqrt(x)*np.cos(a),np.sqrt(x)*np.sin(a),
                np.sqrt(1-x)*np.cos(b),np.sqrt(1-x)*np.sin(b)],axis=-1).reshape(-1,4)
    wt=np.broadcast_to(w[:,None,None],x.shape).ravel()
    t=quat(np.eye(4)[None,1:],q[:,None,:])
    vec=rng.normal(size=3)
    c=rot(q,vec)
    LM=rng.normal(size=(2,4,3,3))
    def test(v):
        A,B=np.einsum("nj,mjkl->mnkl",v,LM)
        Otrans=rot(v[:,None,:],np.eye(3))
        return A-B@Otrans
    V=test(q)
    div=np.zeros_like(c)
    for j in range(3):
        z=q+1e-20j*t[:,j]
        check(rot(z,vec).imag/1e-20,R(c)[:,:,j])
        div+=test(z)[:,:,j].imag/1e-20
    integrand=np.sum(V*R(c),axis=(1,2))
    for tilt in (0.,.25,1.,2.,4.,9.,14.):
        m=rng.normal(size=4)
        m/=np.linalg.norm(m)
        p=wt*np.exp(tilt*(q@m-1))
        p/=p.sum()
        score=-tilt*(t@m)
        rhs=(V@score[...,None])[...,0]-div
        check(p@rhs,0,1e-8)
        check(p@integrand,p@dot(c-p@c,rhs),1e-8)
        check(np.sum(p[:,None]*score**2,axis=0),tilt*p@(q@m),1e-8)
        cnt["sphere_conditional_divergence"]+=1
        cnt["sphere_weighted_nodes"]+=len(q)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(486)
    angular(cnt,rng)
    conditional(cnt,rng)
    sphere(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite algebra and conditional integrations only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

