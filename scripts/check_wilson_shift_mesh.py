"""Finite tests for WILSON_SHIFT_MESH.md, including a gapless angular control."""
from collections import Counter
import json
import math
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are required")

counts=Counter()


def arithmetic():
    for R in range(2,13):
        B=math.lcm(*range(1,R+1))
        for L in (4*B+2,5*B+1,6*B+4,7*B,8*B+3):
            h=(L//(2*B))*B
            assert L<=4*h<=2*L and 0<=L-2*h<2*B
            for k in range(1,87):
                label=math.gcd(k,L)
                if k*h%L:
                    assert L//label>R
                    assert len({k*a%L for a in range(1,R+1)})==R
                counts["frequency_tests"]+=1
    for K in (1.,1.5,2.25,8.75,31.,115.,4000.):
        R=math.ceil(2*K)
        m=math.ceil(128*R*R*math.sqrt(K))
        assert K*(16*R*R/m)**2<=1/64+1e-16
        for t in (16*m,16*m+4,32*m-4,100*m):
            b=2*(t//(16*m))
            assert t/16/m<=b<=t/8/m and t-2*(m-1)*b>=3*t/4
            for coeff in (1.,1.1,2.,3.):
                e=coeff/(2*R**2)
                x=math.exp(math.log1p(-e)*2*b/t)
                assert -math.expm1(math.log1p(-e)*2*b/t)>=(1-1e-12)/(16*m*R**2)
                # Evaluate the filter in the angular variable.
                angle=math.asin(math.sqrt(-math.expm1(math.log1p(-e)*2*b/t)))
                value=(math.sin(m*angle)/(m*math.sin(angle)))**4
                assert 0<=value<=min(1.,(16*R*R/m)**2)+1e-18 and 0<x<=1
                counts["filter_tests"]+=1


def finite(L,h):
    assert (2*h)%L
    # Independent positive circulant transfers with unit Perron root.
    x=np.arange(L)
    w=np.exp(1.3*np.cos(2*math.pi*x/L))
    Q=w[(x[:,None]-x[None,:])%L]/w.sum()
    assert np.linalg.eigvalsh(Q)[0]>-1e-13
    length=40
    q=[np.eye(L)]
    for _ in range(length):
        q.append(q[-1]@Q)
    def shifted(T):
        return np.roll(T,-h,axis=0)
    def pair(A,B):
        return np.sum(A*B)
    z=lambda n:np.trace(q[n])
    f=lambda n:np.trace(shifted(q[n]))
    for ell in range(4,length//2+1,4):
        a,b=q[ell],shifted(q[ell])
        d,e=q[length-ell],shifted(q[length-ell])
        c=np.minimum(a,b)
        theta=(ell//2)/(length-ell-ell//2)
        p0=a*d/z(length)
        mu=(a+b)*(d+e)/(2*(z(length)+f(length)))
        signed=pair(mu,((a-b)/(a+b))**2)
        clipped=pair(p0,np.maximum(0,1-b/a)**2)
        assert abs(pair(c,a)-pair(c,b))<1e-12
        assert abs(pair(c,d)-pair(c,e))<1e-12
        assert abs(mu.sum()-1)<1e-12
        target=(f(2*ell)/(2*z(2*ell)))**(1/theta)*(z(2*ell)/z(ell//2))**((1-theta)/theta)
        assert min(1-signed,1-clipped)+1e-12>=pair(c,d)/z(length)>=target-1e-12
        assert f(2*ell)<=2*pair(c,d)**theta*z(ell//2)**(1-theta)+1e-12
        if ell==length//2:
            assert abs(clipped-1+f(length)/z(length))<1e-12
            assert abs(signed-(z(length)-f(length))/(z(length)+f(length)))<1e-12
        counts["sign_comparisons"]+=1
    for t in (8,16,24,32,40):
        for u in range(t//2+2,t+1,2):
            power=(u-t//2)/(t//2)
            assert f(u)<=f(t)**power*z(t//2)**(1-power)+1e-12
            counts["interpolations"]+=1
    for m in range(1,5):
        T=Q*((x[:,None]+2*x[None,:]+3)%7<m)
        eps=pair(T,q[-2])/z(length)
        assert np.trace(T@shifted(q[-2]))<=math.sqrt(eps)*z(length)+1e-12
        counts["event_bounds"]+=1


def walk():
    vals=[]
    for L in (62,126,254,510,1022,2046,4094):
        m=np.arange(-L//2,L//2)
        h=6*(L//12)
        assert 0<L/2-h<6
        terms=(L*math.sin(math.pi/L)/math.pi)**2
        weights=np.exp(-(L*np.sin(math.pi*m/L)/math.pi)**2)
        d=1-weights@np.cos(2*math.pi*m*h/L)/weights.sum()
        vals.append(dict(L=L,h=h,deficit=round(d,8),period_times_energy=round(terms,8)))
    k=np.arange(-30,31)
    ref=2*np.exp(-k[k%2!=0]**2).sum()/np.exp(-k**2).sum()
    assert 0<ref<1 and abs(vals[-1]['deficit']-ref)<1e-4
    return dict(limit=round(float(ref),8),rows=vals)


arithmetic()
for L in (7,9,10,12,15,22):
    for h in (1,L//2-1):
        finite(L,h)
print(json.dumps(dict(scope="Finite circulants, order and filter bounds only.",
                      counts=dict(counts),control=walk()),indent=2,sort_keys=True))
