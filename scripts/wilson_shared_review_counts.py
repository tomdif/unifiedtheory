"""Independent checks of WILSON_SHARED_TRANSFER.md: walk counts and pair correlation. See WILSON_SHARED_REVIEW.md."""
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[v]="2"
import numpy as np, itertools, math
from scipy.special import iv
rng=np.random.default_rng(1)
# (a) closed cyclically nonbacktracking walks on the 5^3 torus from Ihara-Bass (independent of their enumeration)
L=5;q=5
lam=[2*sum(math.cos(2*math.pi*k/L) for k in ks) for ks in itertools.product(range(L),repeat=3)]
V=L**3;E=3*V
def trB(n):
    s=0
    for l in lam:
        r=np.roots([1,-l,q]); s+=(r[0]**n+r[1]**n).real
    return s+(E-V)*(1+(-1)**n)
tr=[round(trB(n)) for n in range(1,13)]
print("Tr B^n n=1..12",tr,"sum",sum(tr),"(note: 321295500)")
# (b) maximal correlation of two unit quaternions with density exp(b x.y+h.x+k.y), |h|,|k|<=3b
B=.835
print("c1(B)",iv(2,B)/iv(1,B),"c2(4B)",iv(3,4*B)/iv(1,4*B),"claim .278199")
def quad(n=14):
    # S^3 product quadrature: chi (Gauss for sin^2), theta, phi
    k=np.arange(1,n+1); c=np.cos(k*np.pi/(n+1)); w=np.sin(k*np.pi/(n+1))**2; w/=w.sum()
    z,wz=np.polynomial.legendre.leggauss(n); wz/=2
    ph=2*np.pi*np.arange(2*n)/(2*n)
    P=[];W=[]
    for ci,wi in zip(c,w):
        si=math.sqrt(1-ci*ci)
        for zj,wj in zip(z,wz):
            sj=math.sqrt(1-zj*zj)
            for p in ph: P.append((ci,si*zj,si*sj*math.cos(p),si*sj*math.sin(p)));W.append(wi*wj/(2*n))
    return np.array(P),np.array(W)
X,Wt=quad(8)
def maxcorr(b,h,k):
    J=np.exp(b*X@X.T+(X@h)[:,None]+(X@k)[None,:])*Wt[:,None]*Wt[None,:]
    J/=J.sum();p=J.sum(1);r=J.sum(0)
    K=J/np.sqrt(p[:,None]*r[None,:])
    K-=np.sqrt(p)[:,None]*np.sqrt(r)[None,:]
    v=rng.normal(size=len(r))
    for _ in range(60):
        v=K.T@(K@v); v/=np.linalg.norm(v)
    return np.linalg.norm(K@v)
best=(0,)
for t in range(400):
    a,c=(rng.uniform(0,3*B,2) if t%2 else rng.choice([0,.3,1,2,3*B],2))
    ang=rng.uniform(0,math.pi) if t%3 else rng.choice([0,math.pi,math.pi/2])
    h=np.array([a,0,0,0]);k=c*np.array([math.cos(ang),math.sin(ang),0,0])
    m=maxcorr(B,h,k)
    if m>best[0]: best=(m,a,c,ang)
print("nodes",len(X),"max pair correlation found",best,"claim .204344")
