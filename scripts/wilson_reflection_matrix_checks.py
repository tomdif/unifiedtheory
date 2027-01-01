"""Finite checks of the two kernels, reflection transfer and the circle example."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_reflection_matrix_checks.json"


def modulus(a):
    _,s,v=np.linalg.svd(a,full_matrices=False)
    return (v.conj().T*s)@v


def triangle(rng,cnt):
    for m in range(2,11):
        for i in range(70):
            h=rng.random((m,i%8+1))
            H=h@h.T
            H/=np.linalg.norm(H)
            a=rng.normal(size=(m,m))+1j*rng.normal(size=(m,m))
            a-=a.T
            a*=rng.uniform(.18,2.3)/np.linalg.norm(a)
            C=modulus(a)
            err=np.linalg.norm(abs(a)-H)+np.linalg.norm(C-H)
            U=np.divide(a,abs(a),out=np.zeros_like(a),where=(a!=0))
            V=U*H
            tr3=np.trace(H@H@H)
            assert np.trace(V.conj().T@V@H).real<=tr3/2+1e-11
            assert err+1e-11>=(1-2**-.5)*np.sqrt(tr3/np.linalg.norm(H,2))
            s=rng.random((m,m))
            S=s+s.T
            S/=np.linalg.norm(S,2)
            w=H[:,:,None]*H[:,None,:]*S[None,:,:]
            wt=np.minimum(np.minimum(w,w.transpose(1,2,0)),w.transpose(2,0,1)).sum()
            trace=np.trace((H@H-V.conj().T@V)@S).real
            assert trace+1e-11>=wt/2 and err+1e-11>=wt/4
            cnt["complex_kernel_pairs"]+=1


def transfer(rng,cnt):
    for d in range(2,8):
        for count in (1,2,3):
            d2=d*d
            embed=[]
            for a,b in combinations(range(d),2):
                x=np.zeros((d,d))
                x[a,b]=2**-.5
                x[b,a]=-2**-.5
                embed.append(x.ravel())
            j=np.kron(np.eye(count),np.stack(embed,axis=1))
            for i in range(9):
                # Positive matrix superoperator M^* M, still a sum
                # of real congruences on each pair of fibers.
                M=np.zeros((d2*count,d2*count))
                for a,b in np.ndindex(count,count):
                    for _ in range(1+i%3):
                        R=rng.random((d,d))**(i+1)
                        M[a*d2:(a+1)*d2,b*d2:(b+1)*d2]+=np.kron(R,R)
                T=M.T@M
                t,g=np.linalg.eigh(T)
                T/=t[-1]
                gap=1-t[-2]/t[-1]
                psi=(np.sign(g[0,-1])*g[:,-1]).reshape(count,d,d)
                assert psi.min()>-1e-10
                assert np.max(abs(psi-psi.transpose(0,2,1)))<1e-9
                assert np.linalg.eigvalsh(psi).min()>-1e-9
                k=sum(np.trace(p@p@p)/np.linalg.norm(p,2) for p in psi)
                r,u=np.linalg.eigh(j.T@T@j)
                lam=r[-1]
                A=(j@u[:,-1]).reshape(count,d,d)
                assert np.linalg.norm(T@A.ravel()-lam*A.ravel())<1e-8
                for B in [abs(A),np.array([modulus(a) for a in A])]:
                    b=B.ravel()
                    assert b@T@b>=lam-1e-9
                    assert gap*np.linalg.norm(psi-B)**2<=2*(1-lam)+1e-9
                assert k*gap/100<=1-lam+1e-10
                cnt["positive_matrix_transfers"]+=1


def circle(cnt):
    last=None
    for k in range(5,15):
        n=2**(k+5)
        a=np.arange(n,dtype=float)*(2*np.pi/n)
        g=(1-(1-2.**(-k))*np.exp(1j*a))**(-.5)
        ref=np.fft.rfft(g.real)/n
        skew=np.fft.rfft(g.imag)/n
        assert np.min(ref.real)>-1e-11
        assert np.max(abs(ref.imag))<1e-11 and np.max(abs(skew.real))<1e-11
        err=np.abs(skew)-ref
        er2=2*np.sum(abs(err)**2)-abs(err[0])**2-abs(err[-1])**2
        assert abs(er2-1)<1e-9
        er1=np.mean((abs(g.imag)-g.real)**2)
        assert er1<1
        q=np.sqrt(np.mean(g.real**2))
        ratio=(np.sqrt(er1)+np.sqrt(er2))/q
        if last is not None:
            assert ratio<last
        last=ratio
        cnt["fourier_circle_tests"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(981)
    triangle(rng,cnt)
    transfer(rng,cnt)
    circle(cnt)
    s=json.dumps({"counts":cnt, "scope":"numerical checks of matrix formulas, no lattice extrapolation"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

