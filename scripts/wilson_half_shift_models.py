"""Finite tests of Wilson half shifts, power bounds and corner interpolation."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from functools import lru_cache
from itertools import product, combinations
from math import exp, expm1, log1p, prod, comb


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_half_shift_models.json"


@lru_cache(maxsize=128)
def modes(m, spatial):
    # Scalar lattice oscillator energies on the complete momentum grid.
    grid=np.indices(spatial,dtype=int)
    freq2=m*m+sum(4*np.sin(np.pi*k/l)**2 for k,l in zip(grid,spatial))
    return np.arccosh(1+0.5*freq2),grid


def raw(m,t,c,mask=0):
    # Exact Fourier determinant on the four-dimensional quotient.
    # Compute spatial momenta independently of the transfer formula.
    pos=np.indices(c,dtype=float)
    v=sum(2-2*np.cos(2*np.pi*n/l) for n,l in zip(pos,c))
    offset=sum(pos[i] for i in range(3) if (mask>>i)&1)
    return float(sum(-0.5*np.log(m*m+v+2-2*np.cos(2*np.pi*(n+0.5*offset)/t)).sum()
                     for n in range(t)))


def logexc(m,t,c,mask=0):
    E,grid=modes(m,c)
    sign=1
    for i,k in enumerate(grid):
        if (mask>>i)&1:
            assert c[i]%2==0
            sign=sign*(1-2*(k%2))
    return float(-np.log1p(-np.exp(-t*E)*sign).sum())


def top(m,c):
    return -0.5*float(modes(m,c)[0].sum())


def check_modes(m,a,s,sp,count):
    for q in range(1,4):
        c=(2*s,)*q+sp[q:]
        prev=(s,)+c[1:]
        alt=(2*a,)+c[1:]
        V=expm1(logexc(m,a,c))
        _,grid=modes(m,c)
        X=expm1(logexc(m,s,c))
        W=expm1(logexc(m,2*a,c))
        r=s/a
        assert abs(raw(m,a,c)-a*top(m,c)-log1p(V)) < 5.e-9
        assert log1p(V) <= 2*logexc(m,a,prev)+log1p(X)/r+1.e-10
        ratio=s*top(m,alt)-a*top(m,c)
        assert ratio>=-1.e-9
        P=expm1(log1p(X)/r+logexc(m,2*a,prev))
        signs=np.empty(2**q)
        for J in range(2**q):
            p=logexc(m,a,c,J)
            signs[J]=expm1(p)
            z=raw(m,a,c,J)
            assert abs(z-(a*top(m,c)+p))<5.e-9
            if J:
                for i in range(q):
                    if not (J>>i)&1: continue
                    swapped=(J & ~(1<<i)) | 1
                    # Interchange axis zero with i before rotation.
                    if i and J&1:
                        swapped |= 1<<i
                    z1=raw(m,s,alt,swapped)
                    assert abs(z-z1)<5.e-9
                    assert abs(ratio+logexc(m,s,alt,swapped)-p)<5.e-9
                    count['rotated Gaussian determinants']+=1
                assert abs(signs[J])<=P+1.e-11
        ws=np.array([sum((1-2*(bin(j&i).count('1')%2))*y for j,y in enumerate(signs))
                      for i in range(2**q)])/2**q
        assert np.min(ws)>-1.e-11
        second=sum(x*x/2**bin(i).count('1') for i,x in enumerate(ws))
        b=min(P,V)
        u=(V-b)/2**q
        assert W<=second+1.e-10
        assert second<=(b+u)**2+((3/2)**q-1)*u*u+1.e-10
        assert X<=V**(2-r)*W**(r-1)+1.e-10
        count['Gaussian parity bounds']+=1
        for j in range(s,2*s+1):
            var=logexc(m,s,(j,)+c[1:])
            assert var<=j/(2*s)*logexc(m,s,c)+(2-j/s)*logexc(m,s,prev)+1.e-10
            count['clipped spatial lengths']+=1


def exact_counts(cnt):
    # Every possible choice of signs, using integer Fourier coefficients.
    for q in range(1,4):
        n=2**q
        weights=[2**(q-bin(i).count('1')) for i in range(n)]
        F=[[1-2*(bin(i&j).count('1')%2) for i in range(n)] for j in range(n)]
        for j,k in product(range(n),repeat=2):
            b=sum(w*a*d for w,a,d in zip(weights,F[j],F[k]))
            assert b==3**(q-bin(j^k).count('1')) and b>0
            cnt['positive Fourier entries']+=1
        for v in (2,5,23):
            for p in range(0,v+1):
                limit=(v+(n-1)*p)**2*2**q+(3**q-2**q)*(v-p)**2
                for y in product((-p,p),repeat=n-1):
                    w=[sum(a*b for a,b in zip(row,(v,)+y)) for row in F]
                    val=sum(d*u*u for d,u in zip(weights,w))
                    assert val<=limit
                    cnt['integer shift corners']+=1
        for s in range(2,11,2):
            for k in product(range(2*s),repeat=q):
                group={tuple((a*t)%(2*s) for a,t in zip(g,k))
                       for g in product((-1,1),repeat=q)}
                assert len(group)>=2**sum(i%2 for i in k)
                cnt['momentum orbits']+=1
    # On length six a half shift changes sign at momentum three,
    # while reflection fixes it. This explains the use of even s.
    assert (-3)%6==3 and (-1)**3==-1


def check_decoupled(a,s,cnt):
    # Four independent nearest-neighbor Ising chains per vertex, one along
    # each axis, with the normalized eigenvalues 1 and 1/3. Products are
    # compared by matching multisets of cycle lengths before evaluation.
    for q in range(1,4):
        c=(2*s,)*q+(s,)*(3-q)
        lengths=(a,)+c
        def periods(clock,spatial,mask):
            # Time translation has order clock or 2*clock on a skew quotient.
            # Traversals purely in space return after the corresponding length.
            v=clock*prod(spatial)
            return Counter({k:sum(v//l for l in (clock*(2 if mask else 1),)+spatial
                                    if l==k) for k in set((clock*(2 if mask else 1),)+spatial)})
        for J in range(1,2**q):
            assert periods(a,c,J)==periods(s,(2*a,)+c[1:],J)
            cnt['exact product chain quotients']+=1
        # Exact comparison of the shifted numerator to the Perron term.
        # The first coordinate chain gives 1+3^(-length).
        N=prod(c)
        vnum=(3**a+1)**N-3**(a*N)
        pnum=(3**(2*a)+1)**(N//2)-3**(a*N)
        wnum=(3**(2*a)+1)**N-3**(2*a*N)
        assert 0<=pnum<=vnum
        assert 2**(3*q)*wnum <= (2**q*(vnum+(2**q-1)*pnum)**2+
                                 (3**q-2**q)*(vnum-pnum)**2)
        cnt['exact product chain power bounds']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    exact_counts(cnt)
    for a,s in ((3,4),(4,6),(3,6),(6,8),(4,8),(5,10)):
        check_decoupled(a,s,cnt)
        for m in (.8,1.3,1.9):
            check_modes(m,a,s,(s,s+1,s+2),cnt)
    s=json.dumps({"counts":cnt, "scope":"finite geometry, signs and solvable models only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

