"""Exact quaternion polynomial inequalities and outward-rounded Wilson walk bounds."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial as fac, lcm, prod

from flint import arb as A, ctx
import wilson_active_detours as dd


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_radial_walk_checks.json"

@lru_cache(None)

def sphere(i,j,k):
    if (i|j|k)&1: return Q(0)
    d=(i+j+k)//2
    return Q(prod(fac(x)//fac(x//2) for x in (i,j,k)),4**d*fac(d+1))
@lru_cache(None)

def terms(n):
    # (P,V,z,w,coefficient) for L^n
    if n==0:return [(0,0,0,0,1)]
    c=defaultdict(int)
    for i,j,k,l,b in terms(n-1):
        c[i,j,k,l]+=b
        c[i+2,j,k,l]+=b
        c[i,j+2,k,l]+=b
        c[i+1,j,k+1,l]+=2*b
        c[i,j+1,k,l+1]+=2*b
    return [(*a,b) for a,b in c.items()]

def assemble(N,G,lam):
    # Divide powers by 4^n n! (n+1)!, coefficients for Bernstein-ordinate G.
    @lru_cache(None)
    def moment(i,j,k):
        return sum(g*sphere(i+t,j,k) for t,g in enumerate(G))
    M=defaultdict(lambda:Q(0))
    def add(row,n,o,coeff,dp=0,dv=0,dz=0,dw=0,r2=0):
        if o<0:return
        for p,v,z,w,a in terms(o):
            q=moment(z+dz,w+dw,2*r2)
            if q:
                M[n,p+dp,v+dv,row]+=a*q*coeff
    for n in range(N+1):
        coef=Q(1,4**n*fac(n)*fac(n+1))
        add(0,n,n,coef*lam**(2*n))
        coef/=4+2*n
        for i in (1,4,5):add(i,n,n,coef,dz=1)
        add(2,n,n,coef,dw=1)
        add(3,n,n,-coef,dw=1)
        coef*=2*n
        add(5,n,n-1,-coef,dp=1,r2=1)
        for i,A in enumerate([[(0,0,0,0,1),(1,0,1,0,1),(0,1,0,1,1)],
                               [(0,1,1,0,1),(1,0,0,1,-1)]]):
            for j,B in enumerate([[(1,0,0,0),(0,0,1,0)],[(0,1,0,0),(0,0,0,1)]]):
                for a,b,c,d,sgn in A:
                    for f,g,h,r in B:
                        add(1+2*i+j,n,n-1,sgn*coef,a+f,b+g,c+h,d+r)
    s=lcm(*(q.denominator for q in M.values()))
    P=np.zeros((N+1,2*N+1,2*N+1,6),dtype=object)
    for key,q in M.items():P[key]=q.numerator*(s//q.denominator)
    return P,s


def along(P,A,axis):
    P=np.moveaxis(P,axis,0)
    y=A@P.reshape((len(P),-1))
    return np.moveaxis(y.reshape((len(A),)+P.shape[1:]),0,axis)

def bern(P,axis,u):
    n=P.shape[axis]-1
    a,b=u.numerator,u.denominator
    t=lcm(*(comb(n,j) for j in range(n+1)))
    g=[a**j*b**(n-j)*(t//comb(n,j)) for j in range(n+1)]
    B=np.array([[comb(i,j)*g[j] for j in range(n+1)] for i in range(n+1)],dtype=object)
    return along(P,B,axis)

def half(P,axis):
    n=P.shape[axis]-1
    B=np.array([[comb(i,j)<<(n-i) for j in range(n+1)] for i in range(n+1)],dtype=object)
    return along(P,B,axis),along(P,B[::-1,::-1],axis)

def check(P,e):
    u,v=e.numerator,e.denominator
    for d,a,b,c,f,g in P.reshape(-1,6):
        z=u*d-2*v*abs(g)
        if z<0 or z*z<v*v*max((a+f)**2+(b-c)**2,(a-f)**2+(b+c)**2):
            return False
    return True

def two_link(cnt):
    N0,D,B,lam,e=7,16,Q('1.07'),Q('1.08'),Q('.368')
    # For the common-face Taylor polynomial, exp(2B) < 27.
    error=27*B**(D+1)/fac(D+1)
    assert error<Q('1e-11')
    assert e*(1+error)+error<Q('.368001')<1
    assert e*lam**(2*(N0+1))>1
    def cells(P,depth=0):
        if check(P,e):
            cnt['two_link_boxes']+=1
            cnt['two_link_ordinates']+=P.size//6
            return
        assert depth<2
        for piece in half(P,0):
            cells(piece,depth+1)
    for k in range(D+1):
        # Power t in the degree-D Bernstein basis on [0,B], index k.
        g=[B**t*Q(comb(k,t),comb(D,t)*fac(t)) for t in range(k+1)]
        P,_=assemble(N0,g,lam)
        A0=bern(bern(P,0,(B*5)**2),2,Q(1))
        for s in (1,-1):
            cells(bern(A0,1,Q(s)))
    assert cnt['two_link_boxes']==37


def one_link(cnt):
    N0,B,lam,e=18,Q('1.07'),Q('1.12'),Q('.476065')
    coeff=[Q(0)]*(2*N0+1)
    for n in range(N0+1):
        a=Q(1,4**n*fac(n)*fac(n+1))
        coeff[2*n]=e*a*lam**(2*n)
        if n:coeff[2*n-1]=-2*n*a
    # Tail of Z', the successive-term ratio is x^2/(4 n (n+2)).
    k=N0+1
    assert (6*B)**2<2*k*(k+2)
    assert 4*k*(6*B)**(2*k-1)/(4**k*fac(k)*fac(k+1))<Q('.47607')-e
    d=lcm(*(v.denominator for v in coeff))
    f=np.array([int(d*v) for v in coeff],dtype=object).reshape((-1,1))
    def cells(P,depth=0):
        if P.min()>=0:
            cnt['one_link_boxes']+=1
            cnt['one_link_ordinates']+=P.size
            return
        assert depth<15
        for piece in half(P,0):
            cells(piece,depth+1)
    cells(bern(f,0,6*B))

@lru_cache(None)
def haar4(a):
    if any(x%2 for x in a):return Q(0)
    n=sum(a)//2
    # Multiply the even moments by the sphere recursion.
    u=Q(1)
    for j in a:
        for t in range(1,j,2):
            u*=Q(t,2*n+2)
            n-=1
    return u


def independent(cnt):
    # Direct product Haar expansion in the eight coordinates, no relative rotation.
    g=[Q(1,5**k*fac(k)) for k in range(5)]
    lam=Q(27,25)
    P,s=assemble(3,g,lam)
    def mark(x,i):
        return tuple(t+(i==j) for j,t in enumerate(x))
    for p,v in [(Q(-1),Q(0)),(Q(1,2),Q(3,4)),(Q(-1,4),Q(2,5))]:
        for n in range(4):
            D=[Q(0)]*6
            for k,t in enumerate(g):
                for i in range(k+1):
                    for j in range(k+1-i):
                        for l in range(k+1-i-j):
                            m=(i,j,l,k-i-j-l)
                            base=t*fac(k)/prod(fac(h) for h in m)
                            for a in range(2*n+1):
                                for b in range(2*n+1-a):
                                    d=2*n-a-b
                                    x=(i+a,*m[1:])
                                    y=(i+b,j+d,*m[2:])
                                    w=base*p**b*v**d/(fac(a)*fac(b)*fac(d))
                                    D[0]+=w*lam**(2*n)*haar4(x)*haar4(y)
                                    for r,(u,z) in enumerate([(0,0),(0,1),(1,0),(1,1),(2,2)],1):
                                        D[r]+=w*haar4(mark(x,u))*haar4(mark(y,z))
            for r,h in enumerate(D):
                assert h*s==sum(P[n,i,j,r]*p**i*v**j for i in range(7) for j in range(7))
                cnt['direct_component_identities']+=1

PANELS=[[1070,6512,120,[99212,102086,77964,72525,68602,101013,101754,78039,70669,68029,100000,102843,77899,71444,68184]],
[1060,6470,240,[98610,102419,78806,73153,69181,102116,102172,77826,70527,67882,100000,104219,77695,71791,68209]],
[1050,6430,330,[98333,102342,82068,73772,69569,102827,103247,77747,70373,67768,100000,105348,77665,72430,68326]],
[1040,6400,390,[97788,102533,82306,74210,69703,103676,103027,77716,70245,67562,100000,105921,78156,73008,68337]],
[1020,6310,500,[96962,102631,82479,74763,70024,105519,101905,77450,70018,67329,100000,106263,78831,73912,68487]],
[1001,6250,590,[96576,102539,82351,75342,69887,106909,100873,77225,69266,66730,100000,106392,79087,74362,68011]]]
S=10**22
U=10**14
N=6

def upper(x,d=S):
    return dd.fs.upper(x,d)
def amt(r):
    return A(r.numerator)/r.denominator
@lru_cache(None)
def score(v):
    def cut(q):
        k=sum(q)
        if k<=1:return 0
        return 2*k-4+(max(q)<2)
    v0=[i for i,k in enumerate(v) for _ in range(k)]
    n=len(v0)
    total=0
    for x in product((0,1),repeat=n):
        total+=cut([sum(y for y,j in zip(x,v0) if j==i) for i in range(3)])
    return Q(n,2)-Q(total,2**n)

def volumes(b):
    Z=(2*b.bessel_i(1)/b)**6
    D=13
    f=[(b*b/4)**k/(fac(k)*fac(k+1)) for k in range(D+1)]
    a=[A(1)]+[A(0)]*D
    for j in range(6):
        a=[sum(a[k-i]*f[i] for i in range(k+1)) for k in range(D+1)]
    assert abs(Z-sum(a))<A("1e-12")
    V=[A(1)]
    for n in range(1,N):
        p=[A(fac(k+1)*fac(n+1))/fac(k+n+1) for k in range(D+1)]
        q=1-sum(j*(1-z*z) for j,z in zip(a,p))/Z
        assert 0<q<1
        V.append((b/2)**n/fac(n+1)*q.sqrt())
    V.append((b/2)**N/fac(N+1))
    return V

def plus(s,i):return s[:i]+(s[i]+1,)+s[i+1:]
def norm(s):return s[:2]+sum(sorted([tuple(sorted(s[k:k+2])) for k in [2,4]]),())
def counts(s):return tuple(s[k:k+2].count(1) for k in range(0,6,2))
def ceil(a,b):
    return (a+b-1)//b

def certify(B,C,H,T):
    b,c,h,R=A(B)/1000,A(C)/10000,A(H)/1000,A(99999)/100000
    V=volumes(b)
    L=len(T)//3
    ph=[upper((h*k).exp(),U) for k in [1,-1]]+[U]*4
    assert len(T)==3*L and min(T)>=65000 and max(T)<=110000
    def token(j,n):
        return T[min(j,2)*L+min(n,L-1)]
    assert b*max(T)*sum(ph)<(2*R*(N+2)*min(T)*U)
    base={}
    for n in range(N+1):
        for vv in product(range(3),repeat=3):
            e=score(vv)
            assert e>=0
            charge=c**amt(e) if n<N else 1
            base[n,vv]=upper(V[n]*charge/R**n) if n>0 or e else S
    cnt=Counter()
    @lru_cache(None)
    def F(s):
        n=(sum(s)+1)//2
        G=base[n,counts(s)]
        if n==N:return G
        cnt['even' if sum(s)%2==0 else 'odd']+=1
        q=0
        for i in range(6):
            r=plus(s,i)
            tot=sum(ph[j]*token(j,r[j])*F(norm(plus(r,j))) for j in range(6))
            q=max(q,ceil(tot,U*token(i^1,s[i])))
        if n==0:return q
        return max(G,q)
    z=(0,)*6
    root=F(z)
    assert root<=S
    init=sum(ph[j]*token(j,0)*F(norm(plus(z,j))) for j in range(6))
    stop=upper(c.sqrt()*init/(S*U*min(T[::L])),10**9)
    assert stop<848000000
    assert init<3*S*U*65000*c
    assert (cnt['even'],cnt['odd'])==(966,634)
    return dict(root_e22=root,target_e9=stop,states=cnt,vertex_e15=[upper(x,10**15) for x in V[1:N]])

def cost(B,C):
    b,c=A(B)/1000,A(C)/10000
    delta=A(0)
    for j in range(1,121):
        x=b*(1+A(j)/1000)
        ms,mt,_=dd.sharpen(x,x)
        delta+=b*ms.max(mt)/1000
        if j==80:
            d=A('.368001')*(10*delta).exp()
    u=A('.47607')*(6*delta).exp()
    assert 0<u<c<1 and 0<d and d**2<c**3
    return dict(single_e12=upper(u,10**12),pair_e12=upper(d,10**12))


def prices(bits):
    ctx.prec=bits
    return [dict(B_e3=b,C_e4=c,tilt_e3=h,**cost(b,c),**certify(b,c,h,t)) for b,c,h,t in PANELS]


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write",action="store_true")
    cnt=Counter()
    one_link(cnt)
    two_link(cnt)
    independent(cnt)
    geometry=dd.geometry()
    cnt['field_means']=dd.fs.cap_poly()['tests']
    assert cnt['field_means']==680
    table=prices(160)
    assert table==prices(240)
    h={''.join(map(str,q)):str(score(q)) for q in product(range(3),repeat=3) if q[0]>=q[1]>=q[2]}
    obj=dict(counts=cnt,panels=table,geometry=geometry,credits=h,
             scope="One-link, two-link, pressure and weighted walk inequalities for a fixed-spacing area bound")
    s=json.dumps(obj,sort_keys=True,indent=2)+"\n"
    if args.parse_args().write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

