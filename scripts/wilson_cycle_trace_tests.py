"""Finite tests of the interior Hodge reduction and cycle trace."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction
from math import comb
from scipy.linalg import null_space
from scipy.integrate import quad
from scipy.special import i0e

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cycle_trace_tests.json"


def box(d,n):
    x=np.array(list(product(range(n),repeat=d)))
    e=np.array([(i,j) for i,v in enumerate(x) for j in range(d) if v[j]<n-1])
    D=np.eye(len(x))[e[:,0]+n**(d-1-e[:,1])]-np.eye(len(x))[e[:,0]]
    return x[e[:,0]],e[:,1],D


def cov(l,d,periodic=False):
    # F contains the interior-touching edges of the four-dimensional box
    # [0,3l]^4. Normal component has free ends on 3l edge slots.
    x,i,D=box(d,l)
    x=np.pad(x,((0,0),(0,4-d)))+l
    n=3*l
    U=null_space(D.T)
    C=np.zeros((len(i),len(i)))
    for j in range(d):
        idx=np.flatnonzero(i==j)
        if periodic:
            p=np.indices((n,)*4).reshape(4,-1).T*(2*np.pi/n)
            omega=4*np.sum(np.sin(p/2)**2,axis=1)
            v=np.exp(1j*(x[idx]@p.T))/n**2
            C[np.ix_(idx,idx)]=((v[:,1:]/omega[1:])@v[:,1:].T.conj()).real
        else:
            r=np.array(list(product(*[range(0 if a==j else 1,n)
                                     for a in range(4)])))
            p=r*(np.pi/n)
            omega=4*np.sum(np.sin(p/2)**2,axis=1)
            v=np.ones((len(idx),len(p)))
            for a in range(4):
                phase=x[idx,a,None]*p[:,a]
                v*=np.sqrt(2/n)
                if a==j:
                    v*=np.cos(phase+p[:,a]/2)/np.sqrt(1+(r[:,a]==0))
                else:
                    v*=np.sin(phase)
            C[np.ix_(idx,idx)]=(v/omega)@v.T
    return U.T@C@U


def kernel_test(cnt):
    for d,l in ((3,2),(3,3),(3,4),(4,2),(4,3)):
        x,i,D=box(d,l)
        curl=[]
        ids={(tuple(z),a):j for j,(z,a) in enumerate(zip(x,i))}
        for j,(z,a) in enumerate(zip(x,i)):
            for k in range(a+1,d):
                if z[k]==l-1:
                    continue
                q=np.zeros(len(i))
                za=z.copy()
                za[a]+=1
                zk=z.copy()
                zk[k]+=1
                q[j]=q[ids[tuple(za),k]]=1
                q[ids[tuple(z),k]]=q[ids[tuple(zk),a]]=-1
                curl.append(q)
        R=np.array(curl)
        assert not np.any(R@D)
        T=R.T@R+D@D.T
        for row,(z,a) in zip(T,zip(x,i)):
            match=(i==a)&(abs(z-x).sum(axis=1)==1)
            pos=ids[tuple(z),a]
            expected=-match.astype(int)
            expected[pos]=2+sum((int(z[k]>0)+int(z[k]<l-1)) for k in range(d) if k!=a)
            assert np.array_equal(row,expected)
            cnt["open_hodge_rows"]+=1
        U=null_space(D.T)
        assert U.shape[1]==len(i)-l**d+1
        simple=U.T@np.linalg.solve(T,U)
        C=cov(l,d)
        Cp=cov(l,d,True)
        assert np.linalg.eigvalsh(C)[0]>0
        for Y in (C,Cp):
            assert np.linalg.eigvalsh(simple-Y)[0]>-1.e-10
            cnt["open_green_majorants"]+=1
        assert np.linalg.eigvalsh(Cp-C)[0]>-1.e-10
        cnt["larger_box_comparisons"]+=1

def scalar_test(cnt):
    # G4 is the time integral of the on-site heat kernel.
    value,err=quad(lambda s:i0e(2*s)**4,0,np.inf,epsabs=1.e-13,epsrel=1.e-13)
    assert abs(value-0.1549333902310602)<1.e-12 and err<1.e-12
    cnt["heat_integral"]+=1
    steps=64
    # Number of returns of the simple walk on Z^d from dimension splitting.
    w=[int(k==0) for k in range(steps)]
    for d in range(1,5):
        w=[sum(comb(k,j)*comb(j,j//2)*w[k-j] for j in range(0,k+1,2))
           for k in range(steps)]
    lazy=[Fraction(sum(comb(k,j)*8**(k-j)*w[j] for j in range(k+1)),16**k)
          for k in range(steps)]
    old=Fraction(0)
    for k in range(1,33):
        val=(sum(lazy[:k])-sum(lazy[k:2*k]))/16
        assert old<val and float(val)<value
        old=val
        cnt["increasing_polynomial_integrals"]+=1
        if k<=4:
            # No wrap-around on a periodic Fourier grid of side 2k+1.
            p=2*np.pi*np.indices((2*k+1,)*4)/(2*k+1)
            t=4*np.sum(np.sin(p/2)**2,axis=0)
            tv=np.mean((1-(1-t/16)**k)**2/np.where(t==0,1,t))
            assert abs(tv-float(val))<1.e-13
            cnt["fourier_polynomial_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    kernel_test(cnt)
    scalar_test(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

