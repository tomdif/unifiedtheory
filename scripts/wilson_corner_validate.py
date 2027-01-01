"""Independent validation of frozen seven-star trial functions on fresh full blocks."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
import os
import sys
import argparse
import subprocess
import tempfile
import hashlib

os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np
from wilson_corner_response import I,J,LPLUS,qmul,rev
from wilson_corner_cluster import geometry,load,moments
from wilson_corner_polynomial import N

BASE=Path(__file__).resolve().parents[1]
SOURCE=BASE/"scripts"/"wilson_corner_sampler.cpp"
DATA=BASE/"data"


def fixed(L):
    path=DATA/f"wilson_corner_cluster_L{L}.json"
    pp=DATA/"wilson_corner_polynomial.json"
    d=json.load(path.open())
    assert (d["sites"],d["cols"])==(list(map(list,geometry(L)[0])),geometry(L)[1])
    w=d["trials"]["both"]
    f=np.array(w["f"]);h=np.array(w["h"])
    p=np.array(json.load(pp.open())["models"]["0.001"]["coefficients"])
    assert abs(h@h-1)<1e-12
    assert np.allclose(np.delete(h,d["cols"]),0,atol=0)
    assert f.shape==h.shape==(197,)
    hashes=[hashlib.sha256(t.read_bytes()).hexdigest() for t in (path,pp)]
    return f,h,p,hashes


def observables(u,f,h,p):
    x=qmul(u[:,:,I],rev(u[:,:,J]))
    y=x[:,:,:,1:].reshape(len(u),196,3)
    coef=p[:28]+x[:,0,:,0]@p[28:N].reshape(28,28).T
    trial=(y*f[None,:196,None]).sum(1)+f[196]*(y[:,:28]*coef[...,None]).sum(1)
    source=(y*h[None,:196,None]).sum(1)
    return trial,source


def check_gradient(f,h,p):
    # Test the full seven-star derivative with central differences using all 168
    # coordinate directions. No reuse of the analytic Gram reduction here.
    rng=np.random.default_rng(85286)
    u=rng.normal(size=(8,7,8,4))
    u/=np.linalg.norm(u,axis=-1,keepdims=True)
    grad,cov=moments(u,p)
    e=1e-5
    g=np.zeros((len(u),7,8,3,3))
    for s in range(7):
        for a in range(8):
            for k in range(3):
                q=np.zeros(4);q[0]=np.cos(e);q[k+1]=np.sin(e)
                v=u.copy()
                v[:,s,a]=qmul(u[:,s,a],q)
                plus,_=observables(v,f,h,p)
                v[:,s,a]=qmul(u[:,s,a],rev(q))
                minus,_=observables(v,f,h,p)
                g[:,s,a,k]=(plus-minus)/(2*e)
    direct=np.einsum("nsajk,ab,nsbjk",g,LPLUS,g)/(3*len(u))
    trial,source=observables(u,f,h,p)
    variance=(trial*source).sum()/(3*len(u))
    np.testing.assert_allclose(g.sum(axis=2),0,atol=2e-9)
    assert abs(direct-f@grad@f)<1e-8 and abs(variance-f@cov@h)<1e-10
    return dict(grad_error=abs(direct-f@grad@f),cov_error=abs(variance-f@cov@h))


def evaluate(u,f,h,p):
    # Direct differentiation in the right-spoke frame, without whitening or
    # analytic pair identities. Work in small batches to keep memory bounded.
    total=0.
    cross=0.
    for k in range(0,len(u),256):
        q=u[k:k+256].astype(float)
        q/=np.linalg.norm(q,axis=-1,keepdims=True)
        trial,source=observables(q,f,h,p)
        cross+=(trial*source).sum()
        x=qmul(q[:,0,I],rev(q[:,0,J]))
        w=p[28:N].reshape(28,28)
        coeff=np.broadcast_to(f[:196].reshape(7,28),(len(q),7,28)).copy()
        coeff[:,0]+=f[196]*(p[:28]+x[:,:,0]@w.T)
        real=f[196]*np.einsum("npd,pr->nrd",x[:,:,1:],w)
        g=np.zeros((len(q),7,8,3,3))
        for r,(i,j) in enumerate(zip(I,J)):
            dx=qmul(qmul(q[:,:,i,None],np.eye(4)[None,None,1:]),rev(q[:,:,j,None]))
            dg=coeff[:,:,r,None,None]*dx[:,:,:,1:]
            dg[:,0]+=dx[:,0,:,:1]*real[:,r,None,:]
            g[:,:,i]+=dg
            g[:,:,j]-=dg
        total+=((7*g-g[:,:,np.arange(8)^1])*g).sum()/48
    return total/(3*len(u)),cross/(3*len(u))


def validate(binfile,tmp,pool,L,b,args,seed):
    f,h,p,hashes=fixed(L)
    check=check_gradient(f,h,p)
    def chain(i):
        outfile=tmp/f"s{i}.bin"
        subprocess.run([str(binfile),str(L),str(b),"champ",str(seed+6907*i),
                        str(args.warm),str(args.records),str(args.skip),str(i%2),
                        str(outfile),"cluster"],check=True)
        u,stats=load(outfile)
        outfile.unlink()
        values=evaluate(u,f,h,p)
        if i==0:
            grad,cov=moments(u,p)
            np.testing.assert_allclose([f@grad@f,f@cov@h],values,atol=1e-10,rtol=0)
        return [*values,*stats[:2]]
    raw=list(pool.map(chain,range(args.chains)))
    a,c,pi,pc=np.array(raw).T
    m=b*np.sqrt(2*L-1)/L
    def ratio(x,y):
        return m*y.mean()/np.sqrt(x.mean())
    th=ratio(a,c)
    linear=m*(c-c.mean()*(a-a.mean())/(2*a.mean()))/np.sqrt(a.mean())
    return dict(L=L,b=b,estimate=th,se=linear.std(ddof=1)/np.sqrt(len(a)),
                hot=ratio(a[::2],c[::2]),cold=ratio(a[1::2],c[1::2]),
                gradient=a.mean(),covariance=c.mean(),internal=pi.mean(),cut=pc.mean(),
                first_seed=seed,hashes=hashes,checks=check,raw=raw)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--workers",type=int,default=3)
    parser.add_argument("--chains",type=int,default=16)
    parser.add_argument("--warm",type=int,default=768)
    parser.add_argument("--skip",type=int,default=1)
    parser.add_argument("--records",type=int,default=8192)
    parser.add_argument("--seed",type=int,default=19320863)
    parser.add_argument("--cases",nargs="+",default=[
        "6/1.20","4/1.20","4/1.18","4/1.10","4/1.08","4/1.05","4/1.00","6/1.18","6/1.25"])
    args=parser.parse_args()
    result=dict(args=vars(args),tests=[])
    with tempfile.TemporaryDirectory() as root,ThreadPoolExecutor(args.workers) as pool:
        tmp=Path(root)
        binary=tmp/"sample"
        subprocess.run(["c++","-O3","-Wall","-Wextra","-Werror","-std=c++17",
                        str(SOURCE),"-o",str(binary)],check=True)
        for j,case in enumerate(args.cases):
            label,b=case.split("/")
            r=validate(binary,tmp,pool,int(label),float(b),args,args.seed+j*180013)
            print(case,r["estimate"],r["se"],r["checks"],file=sys.stderr,flush=True)
            result["tests"].append(r)
    print(json.dumps(result,indent=2))

