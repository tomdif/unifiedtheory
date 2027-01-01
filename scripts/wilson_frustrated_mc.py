#!/usr/bin/env python3
# Companion to WILSON_FRUSTRATED_FIBER.md, section 7.  Usage: wilson_frustrated_mc.py L sweeps run b1,b2,...
# Heat bath for the fine field conditioned on V (12- and 34-coarse plaquettes = -1). weight exp(b sum Re f)
import numpy as np, sys, itertools
def mul(a,b):
    a0,a1,a2,a3=np.moveaxis(a,-1,0);b0,b1,b2,b3=np.moveaxis(b,-1,0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0],-1)
J=np.array([1.,-1,-1,-1]); conj=lambda a:a*J
class MC:
    def __init__(s,C,b,seed,start):
        s.C=C;s.N=N=2*C;s.b=b;s.r=np.random.default_rng(seed)
        X=np.stack(np.meshgrid(*[np.arange(N)]*4,indexing='ij'));s.X=X;par=X.sum(0)%2
        s.first=[];s.sec=[]
        for m in range(4):
            on=np.all([X[n]%2==0 for n in range(4) if n!=m],0); s.first.append(on&(X[m]%2==0)); s.sec.append(on&(X[m]%2==1))
        one=np.ones((N,)*4); s.V=[one,1-2.*((X[0]//2)%2),one,1-2.*((X[2]//2)%2)]
        s.free=[[(~s.first[m])&(~s.sec[m])&(par==p) for p in(0,1)] for m in range(4)]
        if start=='hot':
            U=s.r.normal(size=(4,)+(N,)*4+(4,)); U/=np.linalg.norm(U,axis=-1,keepdims=True)
        else:   # aligned abelian minimiser (tau=+1), then gauge rotated so that coarse links equal V
            U=np.zeros((4,)+(N,)*4+(4,)); U[...,0]=1
            S0,C0=0.86716701,0.43390285
            th=lambda i,j:np.where((i%2==0)&(j%2==0),np.pi,np.where((i%2==1)&(j%2==1),C0,S0))
            tri=lambda x:np.array([1.,0,-1,0])[x%4]
            A=[th(X[2],X[3])/8*tri(X[1])*np.array([1,1,-1,-1.])[X[0]%4], -th(X[2],X[3])/8*tri(X[0])*np.array([1,1,-1,-1.])[X[1]%4],
               th(X[0],X[1])/8*tri(X[3])*np.array([1,1,-1,-1.])[X[2]%4], -th(X[0],X[1])/8*tri(X[2])*np.array([1,1,-1,-1.])[X[3]%4]]
            U=np.stack([np.stack([np.cos(a),0*a,0*a,np.sin(a)],-1) for a in A]); s.absU=U
            # gauge transform on coarse sites: spread along a tree
            g=np.full((C,)*4,np.nan); W=[A[m]+np.roll(A[m],-1,m) for m in range(4)]; W=[w[::2,::2,::2,::2] for w in W]
            Vc=[v[::2,::2,::2,::2] for v in s.V]; g[0,0,0,0]=0
            for x in itertools.product(range(C),repeat=4):
                if x==(0,0,0,0):continue
                m=[k for k in range(4) if x[k]>0][-1]; y=list(x);y[m]-=1;y=tuple(y)
                g[x]=g[y]+W[m][y]+(np.pi if Vc[m][y]<0 else 0)     # g_y W g_x^-1 = V
            G=np.zeros((N,)*4); G[::2,::2,::2,::2]=g
            q=np.stack([np.cos(G),0*G,0*G,np.sin(G)],-1)
            U=np.stack([mul(mul(q,U[m]),conj(np.roll(q,-1,m))) for m in range(4)])
            for m in range(4):
                P=mul(U[m],np.roll(U[m],-1,m)); d=np.abs(P[s.first[m]][:,0]-s.V[m][s.first[m]]).max(); assert d<1e-9,(m,d)
        s.U=U; s.fix()
    def fix(s):
        for m in range(4):
            u2=mul(conj(np.roll(s.U[m],1,m)),np.ones(4)*np.array([1,0,0,0])*np.roll(s.V[m],1,m)[...,None]); s.U[m][s.sec[m]]=u2[s.sec[m]]
    def staple(s,m):            # Re f summed = Re(U_m * St)
        U=s.U;T=0
        for n in range(4):
            if n==m:continue
            a=np.roll(U[n],-1,m);T=T+mul(mul(a,conj(np.roll(U[m],-1,n))),conj(U[n]))
            d=np.roll(U[n],1,n);T=T+mul(mul(conj(np.roll(a,1,n)),conj(np.roll(U[m],1,n))),d)
        return T
    def hb(s,St):                # sample U ~ exp(b Re(U St))
        k=np.linalg.norm(St,axis=-1);a=s.b*k;n=len(a);x0=np.zeros(n);todo=np.arange(n)
        while len(todo):
            r=1-s.r.random((4,len(todo)));aa=a[todo]
            l=-(np.log(r[0])+np.cos(2*np.pi*r[1])**2*np.log(r[2]))/(2*aa)*1.0
            ok=r[3]**2<=1-l; x0[todo[ok]]=1-2*l[ok]; todo=todo[~ok]
        v=s.r.normal(size=(n,3));v/=np.linalg.norm(v,axis=1,keepdims=True)
        w=np.concatenate([x0[:,None],np.sqrt(np.maximum(0,1-x0**2))[:,None]*v],1)
        return mul(w,conj(St/k[:,None]))
    def sweep(s):
        for m in range(4):
            for p in(0,1):
                St=s.staple(m);M=s.free[m][p];s.U[m][M]=s.hb(St[M])
            St=s.staple(m);F=s.first[m]       # U2=U1^-1 V : Re(U2 S2)=Re(U1 (V S2^dag))... Re(U1^-1 V S2)=Re(conj(V S2) U1)
            S2=np.roll(St,-1,m); tot=St+conj(S2)*s.V[m][...,None]
            s.U[m][F]=s.hb(tot[F]); s.fix()
    def plaq(s,m,n):
        U=s.U;return mul(mul(U[m],np.roll(U[n],-1,m)),conj(mul(U[n],np.roll(U[m],-1,n))))
    def meas(s):
        e=sum((1-s.plaq(m,n)[...,0]).sum() for m in range(4) for n in range(m+1,4))/s.C**4
        O=(s.plaq(0,1)*s.plaq(2,3))[::2,::2,::2,::2][...,1:].sum(-1)
        sg=1-2*(np.indices((s.C,)*4).sum(0)%2);return e,(O*sg).mean()
if __name__=='__main__':
    C=int(sys.argv[1]);ns=int(sys.argv[2])
    if len(sys.argv)>3 and sys.argv[3]=='test':
        x=MC(C,1.,0,'cold');print('cold energy/cell',x.meas());sys.exit()
    for b in map(float,sys.argv[4].split(',')):
        for st in ('cold','hot'):
            x=MC(C,b,1,st);h=[]
            for i in range(ns):
                x.sweep()
                if i>=ns//2:h.append(x.meas())
            h=np.array(h);print('C=%d b=%5.1f %-4s E/cell %.3f  <m> %+.4f  <m^2>^.5 %.4f'%(C,b,st,h[:,0].mean(),h[:,1].mean(),np.sqrt((h[:,1]**2).mean())),flush=True)
