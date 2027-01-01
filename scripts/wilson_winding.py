#!/usr/bin/env python3
"""Direct finite tests and interval arithmetic for WILSON_WINDING.md."""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
from argparse import ArgumentParser
from pathlib import Path
import json
from flint import arb,ctx
import numpy as np

ctx.prec=192
ROOT=Path(__file__).resolve().parents[1]

def unitary(n,rng):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    q,r=np.linalg.qr(a)
    return q@np.diag(np.diag(r)/np.abs(np.diag(r)))

def logdet(K,U,nu,phi=0.):
    s,n=len(K),len(K[0])
    H=np.zeros((s*n,s*n),complex)
    for i in range(s):
        j=(i+1)%s
        a=slice(i*n,(i+1)*n)
        b=slice(j*n,(j+1)*n)
        H[a,a]+=K[i]+(2+nu)*np.eye(n)
        H[a,b]-=U[i]*np.exp(1j*phi*(i==s-1))
        H[b,a]-=U[i].conj().T*np.exp(-1j*phi*(i==s-1))
    return 2*np.log(np.diag(np.linalg.cholesky(H)).real).sum()

def thermal(lam,g,v):
    t=2*g*np.arcsinh(np.sqrt(lam)/2)
    return 2*(np.log(-np.expm1(-v*t))-v*np.log(-np.expm1(-t)))

def numeric():
    rng=np.random.default_rng(20261223)
    output=[]
    for case in ('static','twisted','mixed','gaps','single'):
        for s in (4,7,10):
            for n in (1,3,9):
                for v in (2,3,5):
                    for nu in (0.,.035):
                        idx=list(range(s))
                        if case=='gaps': idx=[i for i in idx if i%3==2 or i==0]
                        if case=='single': idx=[1]
                        ref=np.linspace(.02,.5,n)
                        K=[];U=[];ls=[]
                        for i in range(s):
                            lam=ref if case in ('static','twisted') else np.exp(rng.uniform(-6,1,n))
                            if i in idx:
                                ls.append(np.sort(lam))
                            else:
                                lam=np.zeros(n)
                            q=np.eye(n) if case in ('static','twisted') else unitary(n,rng)
                            K.append((q*lam)@q.conj().T)
                            U.append(np.eye(n) if case=='static' else unitary(n,rng))
                        base=logdet(K,U,nu)
                        cost=logdet(K*v,U*v,nu)-v*base
                        fact=sum(logdet(K,U,nu,2*np.pi*l/v)-base for l in range(1,v))
                        ords=np.array(ls)
                        scalar=sum(logdet([np.array([[x]]) for x in ords[:,j]]*v,
                                       [np.eye(1)]*len(idx)*v,0.)-
                                     v*logdet([np.array([[x]]) for x in ords[:,j]],
                                       [np.eye(1)]*len(idx),0.) for j in range(n))
                        bound=np.sum(thermal(ords,len(idx),v))/len(idx)
                        diff=abs(cost-fact)
                        if max(abs(cost)-scalar,scalar-bound,diff)>5e-10:
                            raise ArithmeticError((case,cost,scalar,bound,diff))
                        if case=='static' and nu==0 and abs(cost-bound)>5e-10:
                            raise ArithmeticError('static equality failed')
                        output.append(dict(case=case,s=s,n=n,v=v,nu=nu,actual=cost,scalar=scalar,
                                        bound=bound,factor_error=diff))
    return dict(count=len(output),max_factor_error=max(q['factor_error'] for q in output),
                max_static_error=max(abs(q['actual']-q['bound']) for q in output
                                     if q['case']=='static' and not q['nu']),
                min_first_slack=min(q['scalar']-abs(q['actual']) for q in output),
                min_second_slack=min(q['bound']-q['scalar'] for q in output),
                examples=[output[j] for j in (0,51,78,110,155,191,216,264)])

def control(N,b,micro,v=2):
    assert N%6==0 and 39*((N+39)//40)<=N
    g=N//2-2
    r=arb(v-1)
    assert 0<r<9*g and micro<=5000
    u=arb(micro)/10**6
    A=1+3*arb(str(b))
    z=(-2*g*(u.sqrt()/2).asinh()).exp()
    total=r*(12*N**3*z/(1-z*z) + (N**3//27)*A*(6*A*u)**27/(9-r/g))
    return dict(N=N,b=b,micro=micro,v=v,g=g,out=str(total),passes=bool(total<arb('0.065013165841')))

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    tests=numeric()
    print({k:v for k,v in tests.items() if k!='examples'})
    rows=[control(*t) for t in [(720,3,5000),(840,5,4383),(1200,8,2533),
            (1524,2.3,4192),(1524,3,3678),(1524,8,2123),(1524,16,1359),(3072,16,790),
            (1524,3,3678,8),(1524,8,2123,16)]]
    for rec in rows:
        print(rec)
        assert rec['passes']
    if args.write:
        (ROOT/'data'/'wilson_winding.json').write_text(json.dumps(dict(precision=ctx.prec,
            tests=tests,intervals=rows),indent=2)+'\n')
if __name__=='__main__':
    main()
