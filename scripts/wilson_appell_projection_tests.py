"""Appell matrices on a dependent list and finite positive transfers with both reflection signs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product,combinations
from math import factorial


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_appell_projection_tests.json"


def parts(indices):
    if not indices:
        yield []
        return
    first=indices[0]
    for k in range(len(indices)):
        for other in combinations(indices[1:],k):
            part=[first]+list(other)
            for rest in parts([i for i in indices if i not in part]):
                yield [part]+rest


def appell(rng,cnt):
    t=rng.normal(size=(16,2))
    t[:,1]+=t[:,0]**2
    w=rng.random(16)
    w/=w.sum()
    p=list(range(2))
    def moment(x):
        return np.dot(w,np.prod(t[:,list(x)],axis=1))
    def cumulant(x):
        return sum((-1)**(len(q)-1)*factorial(len(q)-1)*
                   np.prod([moment([x[i] for i in block]) for block in q])
                   for q in parts(list(range(len(x)))))
    def A(x):
        if not x:
            return np.ones(len(t))
        out=np.prod(t[:,list(x)],axis=1)
        for n in range(1,len(x)+1):
            for s in combinations(range(len(x)),n):
                out=out-moment([x[i] for i in s])*A([e for j,e in enumerate(x) if j not in s])
        return out
    # Reconstruct all monomials by the expected derivative formula.
    for k in [1,2,3,4]:
        for x in product(p,repeat=k):
            g=np.prod(t[:,list(x)],axis=1)
            v=moment(x)
            for d in range(1,k+1):
                for s in combinations(range(k),d):
                    v=v+A([x[i] for i in s])*moment([e for i,e in enumerate(x) if i not in s])
            assert np.max(abs(g-v))<1.e-9
            cnt["taylor_arrays"]+=1
    for a in [1,2,3]:
        for d in [1,2,3]:
            q=[b for b in parts(list(range(a+d))) if all(min(u)<a<=max(u) for u in b)]
            for x in product(p,repeat=a+d):
                def C(u):
                    return cumulant([x[i] for i in u])
                def G(u):
                    return np.dot(w*A([x[i] for i in u if i<a]),A([x[i] for i in u if i>=a]))
                actual=G(list(range(a+d)))
                expansion=sum(np.prod([C(u) for u in b]) for b in q)
                back=sum((-1)**(len(b)-1)*factorial(len(b)-1)*np.prod([G(u) for u in b]) for b in q)
                assert abs(actual-expansion)<1.e-7 and abs(back-cumulant(x))<1.e-7
                cnt["mutual_partition_checks"]+=1

def transfer(rng,cnt):
    A=rng.uniform(.2,1.,(5,6))
    Q=A@A.T+.2*np.eye(5)
    Q/=np.linalg.eigvalsh(Q)[-1]
    for T in [9,12,25]:
        Z=np.trace(np.linalg.matrix_power(Q,T))
        for w in range(T//2):
            F=rng.normal(size=(5,5))+1j*rng.normal(size=(5,5))
            if not w:
                F=np.diag(np.diag(F))
            for sign in [1,-1]:
                G=.5*(F+sign*F.T)
                J=G*np.linalg.matrix_power(Q,w)
                lam,U=np.linalg.eigh(Q)
                W=abs(U.T@J@U)**2*lam[None,:]**(T-2*w)/Z
                E=np.log(lam[None,:]/lam[:,None])
                for d in range(w,min(T,T-w+1)):
                    actual=np.trace(np.conj(J).T@np.linalg.matrix_power(Q,d-w)@J@
                                    np.linalg.matrix_power(Q,T-d-w))/Z
                    assert abs(actual-np.sum(W*np.exp(-(d-w)*E)))<1.e-9
                    assert abs(actual.imag)<1.e-10
                    cnt["transfer_comparisons"]+=1
                assert np.max(abs(W.T-W*np.exp(-(T-2*w)*E)))<1.e-9
                cnt["measure_reversals"]+=1
    for T in [5,10,24,31,65]:
        d=np.arange(T)
        for k in range(T):
            omega=2*np.pi*k/T
            for z in [.001,.2,.87,.99999,1.]:
                expected=np.dot(np.cos(omega*d),z**d+z**(T-d))
                if z<1:
                    K=(1-z**T)*(1-z*z)/((1-z)**2+2*z*(1-np.cos(omega)))
                else:
                    K=2*T if k==0 else 0.
                assert K>=0 and abs(expected-K)<1.e-7
                cnt["periodic_stieltjes_kernels"]+=1
                for w in range((T+1)//2):
                    h=d[(d>=w)&(d<=T-w)]
                    lap=np.dot(np.cos(omega*h),z**(h-w)+z**(T-w-h))
                    assert abs(lap-K)<=6*w+1.e-7
                    cnt["contact_truncations"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(70810)
    transfer(rng,cnt)
    appell(rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

