# Independent check of definitions for G = Z2 (rho = sign, d=1) on a tiny graph: brute-force partition sum
# vs trace of transfer kernel built from the Lean formulas, plus axis exchange. 4D sizes are too
# big to brute force, so use the same formulas with 1 or 2 spatial directions (2D, 3D tori).
import os
for v in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS'): os.environ.setdefault(v,'4')
import itertools, numpy as np
def Z_brute(sides,beta):
    D=len(sides); sites=list(itertools.product(*map(range,sides))); idx={s:i for i,s in enumerate(sites)}
    st=lambda s,m: tuple((c+1)%sides[j] if j==m else c for j,c in enumerate(s))
    nl=len(sites)*D; L=lambda s,m: idx[s]*D+m
    pl=[(L(s,m),L(st(s,m),k),L(st(s,k),m),L(s,k)) for s in sites for m in range(D) for k in range(m+1,D)]
    cfg=np.arange(2**nl,dtype=np.int64); act=np.zeros(2**nl)
    for p in pl:
        b=np.zeros(2**nl,dtype=np.int64)
        for l in p: b^=(cfg>>l)&1
        act+=1-2*b
    return np.exp(beta*act).mean()
def Z_transfer(sides,beta):
    t,sp=sides[0],sides[1:]; D=len(sp); sites=list(itertools.product(*map(range,sp))); idx={s:i for i,s in enumerate(sites)}
    st=lambda s,m: tuple((c+1)%sp[j] if j==m else c for j,c in enumerate(s))
    nl=len(sites)*D; us=np.array(list(itertools.product([1,-1],repeat=nl)))
    L=lambda s,m: idx[s]*D+m
    pot=sum((us[:,L(s,e)]*us[:,L(st(s,e),f)]*us[:,L(st(s,f),e)]*us[:,L(s,f)] for s in sites for e in range(D) for f in range(e+1,D)),np.zeros(len(us)))
    K=np.zeros((len(us),)*2)
    hs=list(itertools.product([1,-1],repeat=len(sites)))
    for h in hs:
        g=np.array([h[idx[s]]*h[idx[st(s,e)]] for s in sites for e in range(D)])
        K+=np.exp(beta*(us@(us*g).T))
    K=K/len(hs)*np.exp(beta/2*pot)[:,None]*np.exp(beta/2*pot)[None,:]/len(us)
    ev=np.linalg.eigvalsh((K+K.T)/2); asym=abs(K-K.T).max()/abs(K).max(); neg=ev.min()/ev.max(); print('   rel asym %.1e  min/max eig %.1e'%(asym,neg)); assert asym<1e-13 and neg>-1e-13
    return (ev**t).sum()
def brute(s,b):
    zb,zt=Z_brute(s,b),Z_transfer(s,b); assert abs(zb/zt-1)<1e-10; print(b,s,'brute force = transfer trace',zb)
def swap(s,b):
    z=Z_transfer(s,b); w=Z_transfer((s[1],s[0])+s[2:],b); assert abs(z/w-1)<1e-9; print(b,s,'axis exchange',z)
for b in (0.,.3,.9): brute((3,3),b); swap((4,3),b); swap((5,4),b)
brute((2,2,2),.5)      # all 2^24 configurations of a 3D torus
swap((3,2,2),.9)
print('PASS')
