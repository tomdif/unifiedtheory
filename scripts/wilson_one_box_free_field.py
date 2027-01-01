# exact control: free massive / massless fields on t x (2t)^3, transfer spectrum known.
import numpy as np
from math import log,exp,log1p,asinh,pi
def logz(t,L,m,pol=1,zero=True):
    K=60; n=np.arange(-K,K+1); s=4*np.sin(pi*n/L)**2
    w2=m*m+s[:,None,None]+s[None,:,None]+s[None,None,:]
    if not zero: w2[K,K,K]=1e9
    w=2*np.arcsinh(np.sqrt(w2)/2)
    return pol*float(np.sum(-np.log1p(-np.exp(-np.minimum(w*t,700)))))
def R(t,L,*a,**k): return 2*logz(t,L,*a,**k)-logz(2*t,L,*a,**k)
def h(x): return 2*log1p(exp(-x))-log1p(exp(-2*x))
def inv(r):
    lo,hi=0,600
    if r>h(0): return None
    for _ in range(200):
        mid=(lo+hi)/2
        if h(mid)>r: lo=mid
        else: hi=mid
    return lo
print("h(11)=",h(11))
for t in (1000,4000):
    for mt in (8,12,14,16,20,30,50):
        r=R(t,2*t,mt/t); x=inv(r); ok=x is not None and x>=11
        print(t,"m*t=",mt,"R=%.3e"%r,"x=%.3f"%x if x else None,"criterion" if ok else "not met",
              "bound*t=%.3f <= true %.3f"%(x-3.01,2*asinh(mt/t/2)*t) if ok else "")
        if ok: assert x-3.01<=2*asinh(mt/t/2)*t
    print("massless, 2 polarisations, zero modes removed: R=",R(t,2*t,0,pol=2,zero=False),"-> never met")
