#!/usr/bin/env python3
# Companion to WILSON_FRUSTRATED_FIBER.md, sections 1-2 and 7. Floating point; not used in the proof.
# Classical minimisers of the fine Wilson energy at fixed straight-blocked coarse field V (hard constraint U1 U2 = V).
import torch, math, sys, itertools, numpy as np
torch.set_default_dtype(torch.float64); torch.set_num_threads(3)
def mul(a,b):
    a0,a1,a2,a3=a.unbind(-1); b0,b1,b2,b3=b.unbind(-1)
    return torch.stack([a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0],-1)
def conj(a): return a*torch.tensor([1.,-1,-1,-1])
def ex(axis,ang):
    q=torch.zeros(ang.shape+(4,)); q[...,0]=torch.cos(ang); q[...,axis]=torch.sin(ang); return q
class Fib:
    def __init__(s,C,V):          # C coarse size, V[mu][x0,x1,x2,x3]-> quaternion
        s.C=C; s.N=2*C; s.V=V
        X=torch.stack(torch.meshgrid(*[torch.arange(s.N)]*4,indexing='ij'))
        s.first=[];s.second=[]
        for m in range(4):
            on=torch.ones((s.N,)*4,dtype=torch.bool)
            for n in range(4):
                if n!=m: on&=(X[n]%2==0)
            s.first.append(on&(X[m]%2==0)); s.second.append(on&(X[m]%2==1))
        s.X=X
        s.Vf=[]
        for m in range(4):
            Y=[X[k]//2 for k in range(4)]
            s.Vf.append(V[m][Y[0],Y[1],Y[2],Y[3]])
    def links(s,q):
        q=q/q.norm(dim=-1,keepdim=True); U=[]
        for m in range(4):
            u=q[m]; prev=torch.roll(u,1,dims=m)
            sec=mul(conj(prev),s.Vf[m])
            U.append(torch.where(s.second[m][...,None],sec,u))
        return U
    def plaq(s,U,m,n):
        a=mul(U[m],torch.roll(U[n],-1,dims=m)); b=mul(U[n],torch.roll(U[m],-1,dims=n)); return mul(a,conj(b))
    def E(s,q):
        U=s.links(q); return sum((1-s.plaq(U,m,n)[...,0]).sum() for m in range(4) for n in range(m+1,4))
    def minimise(s,seed=0,q0=None,it=3000):
        torch.manual_seed(seed)
        q=(torch.randn(4,*(s.N,)*4,4) if q0 is None else q0.clone()).requires_grad_(True)
        opt=torch.optim.LBFGS([q],lr=1,max_iter=it,history_size=40,tolerance_grad=1e-11,tolerance_change=1e-16,line_search_fn='strong_wolfe')
        def cl():
            opt.zero_grad(); e=s.E(q); e.backward(); return e
        opt.step(cl); return q.detach()/q.detach().norm(dim=-1,keepdim=True)
def coarse(C,kind,phi=0.):
    x=torch.stack(torch.meshgrid(*[torch.arange(C)]*4,indexing='ij'))
    one=ex(3,torch.zeros((C,)*4)); sg=lambda e: one*(1-2*(e%2))[...,None]
    V=[one]*4
    if kind=='12': V=[one,sg(x[0]),one,one]
    if kind=='12+34': V=[one,sg(x[0]),one,sg(x[2])]
    if kind=='all': V=[one,sg(x[0]),sg(x[0]+x[1]),sg(x[0]+x[1]+x[2])]
    if kind=='12phi':
        st=(1-2*((x[2]+x[3])%2)).double()*phi/4
        V=[one,sg(x[0]),ex(3,st),ex(3,-st)]
    return V

# ---- cell minimum, explicit fields, Hessian ----
from scipy.optimize import minimize
c=math.cos; pi=math.pi
def Phi(v):
    S=v[:4];C=v[4]
    return 4*(1-c(pi/4))+sum(2*(1-c(s/4))+(1-c((pi-s)/4))+4*(1-c((s-C)/8)) for s in S)+4*(1-c(C/4))
r=minimize(Phi,[1.]*4+[.5],tol=1e-15,method='BFGS',options=dict(gtol=1e-12)); print('2*min Phi = %.12f'%(2*r.fun),' S,C=',r.x)
f=Fib(2,coarse(2,'12+34'))
q=f.minimise(0); print('numerical minimum  %.12f'%(float(f.E(q))/16))
# explicit aligned abelian configuration, both relative signs, energy in one weighted cell
S,C=r.x[0],r.x[4]
th=lambda i,j: pi if (i%2==0 and j%2==0) else (C if (i%2 and j%2) else S)
def Ecell_ab(tau):
    A={}
    for x in itertools.product(range(3),repeat=4):
        a=th(x[2],x[3])/8; b=tau*th(x[0],x[1])/8
        A[x,0]=a*(1-x[1]); A[x,1]=-a*(1-x[0]); A[x,2]=b*(1-x[3]); A[x,3]=-b*(1-x[2])
    w=lambda t:1. if t==1 else .5
    E=0
    for m in range(4):
        for n in range(m+1,4):
            for x in itertools.product(range(3),repeat=4):
                if x[m]==2 or x[n]==2: continue
                xm=list(x);xm[m]+=1;xn=list(x);xn[n]+=1
                F=A[x,m]+A[tuple(xm),n]-A[tuple(xn),m]-A[x,n]
                W=1.
                for k in range(4):
                    if k not in(m,n): W*=w(x[k])
                E+=W*(1-c(F))
    def coarse_pl(m,n,y):
        s=0
        for j in range(2):
            p=list(y);p[m]+=j;s+=A[tuple(p),m]
            p=list(y);p[m]+=2;p[n]+=j;s+=A[tuple(p),n]
            p=list(y);p[n]+=2;p[m]+=j;s-=A[tuple(p),m]
            p=list(y);p[n]+=j;s-=A[tuple(p),n]
        return s
    cp={(m,n):sorted({round(c(coarse_pl(m,n,y)),12) for y in itertools.product((0,2),repeat=4) if y[m]==0 and y[n]==0}) for m in range(4) for n in range(m+1,4)}
    return E,cp
for t in(1,-1): print('abelian tau=%+d'%t,'E=%.12f'%Ecell_ab(t)[0],'coarse plaquettes',Ecell_ab(t)[1])
# Hessian zero modes at the minimiser on the 4^4 fine torus
U=f.links(q); free=[~f.second[m] for m in range(4)]
idx=torch.stack([f.first[m]|~f.second[m] for m in range(4)]).nonzero()
n=len(idx)
def Eloc(a):
    al=torch.zeros(4,*(f.N,)*4,3).index_put(tuple(idx.T),a.reshape(n,3))
    a2=(al*al).sum(-1,keepdim=True); e=torch.cat([1-a2/2,al],-1)   # second order accurate
    qq=torch.stack([mul(U[m],e[m]) for m in range(4)])
    return f.E(qq)
from torch.func import hessian,grad,jvp,vmap
g=grad(Eloc); z=torch.zeros(3*n)
def hv(v): return jvp(g,(z,),(v,))[1]
I=torch.eye(3*n); H=torch.cat([vmap(hv)(I[i:i+48]) for i in range(0,3*n,48)])
ev=np.linalg.eigvalsh(((H+H.T)/2).numpy())
sites=f.N**4; print('free link variables',3*n,' local gauge modes',3*(sites-f.C**4),' + global orbit 2 =',3*(sites-f.C**4)+2)
k=3*(sites-f.C**4)+2; print('eigenvalues around the cut:',ev[k-3:k+3],' min',ev[0])

Emin=float(f.E(q))/16
assert abs(2*r.fun-Emin)<1e-9 and all(abs(Ecell_ab(t)[0]-Emin)<1e-9 for t in (1,-1))
assert abs(ev[:k]).max()<1e-5 and ev[k]>0.05
# ---- lower bound on random fields ----
ang=lambda r: torch.acos(r.clamp(-1,1))
def loop(U,m,n,step):  # step x step loop holonomy
    def line(m,L):
        u=U[m]; 
        for j in range(1,L): u=mul(u,torch.roll(U[m],-j,dims=m))
        return u
    a,b=line(m,step),line(n,step)
    return mul(mul(a,torch.roll(b,-step,dims=m)),conj(mul(b,torch.roll(a,-step,dims=n))))
w1=torch.tensor([1.,1.]) 
def check(q):
    U=f.links(q); out=[]
    P={(m,n):f.plaq(U,m,n)[...,0] for m in range(4) for n in range(m+1,4)}
    # energy lower bound assembled from Theta, Psi for every coarse cell
    Th=ang(loop(U,0,1,2)[...,0]); Ps=ang(loop(U,2,3,2)[...,0])
    c=torch.cos; tot=0.
    for x in itertools.product(range(0,f.N,2),repeat=4):
        for T,first in ((Th,True),(Ps,False)):
            def t(i,j):
                p=(x[0],x[1],(x[2]+i)%f.N,(x[3]+j)%f.N) if first else ((x[0]+i)%f.N,(x[1]+j)%f.N,x[2],x[3])
                return T[p]
            S=[t(1,0),t(1,2),t(0,1),t(2,1)]; C=t(1,1)
            tot+=4*(1-math.cos(pi/4))+sum(2*(1-c(s/4))+(1-c((pi-s)/4))+4*(1-c((s-C)/8)) for s in S)+4*(1-c(C/4))
    return float(f.E(q)),float(tot)
q0=f.minimise(1); worst=1e9
for sd in range(60):
    torch.manual_seed(sd)
    eps=[0.02,0.1,0.3,1,3,100][sd%6]
    q=q0+eps*torch.randn_like(q0); E,B=check(q); worst=min(worst,E-B)
    if sd<6: print('noise',eps,'E=%.6f  bound(Theta,Psi)=%.6f'%(E,B))
print('min of E-bound over 60 fields:',worst); E,B=check(q0); print('at minimiser: E-bound = %.2e'%(E-B))

assert worst>-1e-9 and abs(E-B)<1e-8
print('ALL PASS')
