"""Check the Wilson pressure diagrams by quaternion expansion, Wick pairing and Fourier quadrature."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod
from scipy.fft import ifftn
import sympy as sp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_price_diagrams.json"

def times_unit(state, c):
    """Right product by imaginary quaternion basis element c in {1,2,3}."""
    sign, k = state
    if k == 0:
        return sign, c
    if k == c:
        return -sign, 0
    return sign * (1 if (c-k)%3 == 1 else -1), 6-c-k


@lru_cache(None)
def real_part(deg):
    # Coefficient of t^deg in Re[exp(tA) exp(tB) exp(tC) exp(tD)].
    ans = Counter()
    for powers in product(range(deg+1), repeat=4):
        if sum(powers) != deg:
            continue
        places = [j for j,k in enumerate(powers) for _ in range(k)]
        den = prod(factorial(k) for k in powers)
        for colors in product((1,2,3), repeat=deg):
            z = (1,0)
            for a in colors:
                z = times_unit(z,a)
            if z[1] == 0:
                ans[tuple(sorted(zip(places,colors)))] += F(z[0],den)
    return {k:v for k,v in ans.items() if v}


def wick4(P):
    ans = F(0)
    for term,c in real_part(4).items():
        (a,i), (b,j), (d,k), (e,l) = term
        if i==j and k==l: ans += c*P[a,b]*P[d,e]
        if i==k and j==l: ans += c*P[a,d]*P[b,e]
        if i==l and j==k: ans += c*P[a,e]*P[b,d]
    return ans


def wick33(P):
    # Each surviving monomial contains three distinct colors, never an internal pair.
    ans = F(0)
    for s,c in real_part(3).items():
        for t,d in real_part(3).items():
            a = {i:p for p,i in s}
            b = {i:p for p,i in t}
            assert set(a)==set(b)=={1,2,3}
            ans += c*d*prod(P[a[i],b[i]] for i in (1,2,3))
    return ans


def signed(cov, u, v):
    return {(i,j):si*sj*cov[a,b] for i,(a,si) in enumerate(u)
            for j,(b,sj) in enumerate(v)}


def bulk(cnt):
    z,y = sp.symbols('z y')
    P = {(i,j):z if i==j else -y if (i-j)%2==0 else 0
         for i,j in product(range(4),repeat=2)}
    assert sp.expand(wick4(P) - (16*z*z-28*z*y)) == 0
    g,ip,im,jp,jm = sp.symbols('g ip im jp jm')
    # Shared orientation and separation x. Signed boundary A, B, C, D.
    P = {(i,j):g if i==j else 0 for i,j in product(range(4),repeat=2)}
    P.update({(0,2):-jp,(2,0):-jm,(1,3):-im,(3,1):-ip})
    target = 6*((g*g-jm*jp)*(2*g+ip+im)+(g*g-ip*im)*(2*g+jp+jm))
    assert sp.expand(wick33(P)-target)==0
    cnt['symbolic_fourth_pairings'] = len(real_part(4))*3
    cnt['symbolic_cubic_products'] = len(real_part(3))**2


def grid(d,n):
    def plus(x,i):
        return tuple(t+(i==j) for j,t in enumerate(x))
    vertices=list(product(range(n), repeat=d))
    lookup={x:i for i,x in enumerate(vertices)}
    edges=[(x,i) for x in vertices for i in range(d) if x[i]+1<n]
    el={e:i for i,e in enumerate(edges)}
    faces=[]
    for x in vertices:
        for i,j in combinations(range(d),2):
            if x[i]+1==n or x[j]+1==n:
                continue
            faces.append([(el[x,i],1),(el[plus(x,i),j],1),
                          (el[plus(x,j),i],-1),(el[x,j],-1)])
    D=sp.zeros(len(edges),len(vertices))
    d1=sp.zeros(len(faces),len(edges))
    for e,(x,i) in enumerate(edges):
        D[e,lookup[x]]=-1
        D[e,lookup[plus(x,i)]]=1
    for f,w in enumerate(faces):
        for i,j in w:
            d1[f,i]=j
    return vertices,edges,faces,D,d1


def finite(d,n,cnt):
    vertices,edges,faces,D,d1=grid(d,n)
    v,e=len(vertices),len(edges)
    C=D.applyfunc(abs)
    assert (d1*D).is_zero_matrix
    cov=(d1.T*d1+D*D.T).inv()
    J=(D.T*D+sp.ones(v)/v).inv()*D.T
    PJ=D*J
    assert PJ.trace()==v-1
    assert (d1*cov*d1.T).trace()==e-v+1
    local=-sum((1+2*PJ[i,i])*cov[i,i] for i in range(e))
    def ghost(root):
        H=C*(J-sp.ones(v,1)*J.row(root))
        return 3*sum(H[i,j]*H[j,i]*cov[i,j] for i in range(e) for j in range(e))
    bound=ghost(0)
    for r in range(1,v):
        # Each root implements a different fixed endpoint convention.
        assert ghost(r)==bound
        cnt['exact_root_changes']+=1
    quartic=sum(wick4(signed(cov,x,x)) for x in faces)
    cubic=sum(wick33(signed(cov,x,y)) for x in faces for y in faces)/2
    val=sp.cancel(local+bound+quartic+cubic)
    if d==2:
        # In two dimensions all plaquettes of an open rectangle are independent.
        assert val == -sp.Rational(3,8)*len(faces), (d,n,val)
        cnt['independent_face_checks']+=len(faces)
    cnt[f'open_{d}d_{n}_total_second_coefficient']=str(val)


def periodic(n):
    q=4*np.sin(np.pi*np.arange(n)/n)**2
    p=q[:,None,None,None]+q[None,:,None,None]+q[None,None,:,None]+q[None,None,None,:]
    p[0,0,0,0]=np.inf
    G=ifftn(1/p,workers=1).real
    del p
    z=G[0,0,0,0]
    j1,j2=np.roll(G,1,axis=0),np.roll(G,-1,axis=0)
    D=G**2-j1*j2
    ghost=-12*np.sum((j1-j2)**2*G)
    del j1,j2
    cubic=36*np.sum(D*(2*G+np.roll(G,1,axis=1)+np.roll(G,-1,axis=1)))
    return float((-72*z*z+15*z+cubic+ghost)/6)


def numeric(cnt):
    reference=48*(0.0051069297-1/512)
    errors=[]
    for n in (8,12,16,20,24,32,40):
        c=periodic(n)
        errors.append(abs(c-reference))
        cnt[f'periodic_{n}_per_face']=round(c,10)
    assert all(x>y for x,y in zip(errors,errors[1:]))
    assert errors[-1]<1.3e-7
    cnt['literature_rounded_reference']=round(reference,10)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    bulk(cnt)
    for d,n in ((2,2),(2,3),(2,4),(3,2),(4,2)):
        finite(d,n,cnt)
    numeric(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact polynomial and finite-volume checks, numerical Fourier approximations. No control of the analytic limits."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

