"""Check the stationary comparison, folded recursion and finite count in model examples."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_stationary_reflection_checks.json"

def check_rows(rng, cnt):
    # Positive-definite symmetric integrals with a nonuniform Perron law.
    for dim in (4, 6, 10, 16):
        for _ in range(24):
            ref=np.arange(dim)^1
            a=rng.uniform(.1,1.5,(dim,dim))
            a=a@a.T+np.diag(rng.uniform(.1,40,dim))
            if dim>=6:
                a[:2,2:]*=.001
                a[2:,:2]*=.001
            a+=a[ref[:,None],ref[None,:]]
            eig,vec=np.linalg.eigh(a)
            a=a/eig[-1]
            eig=eig/eig[-1]
            psi=abs(vec[:,-1])
            pi=psi**2
            pp=psi[:,None]*psi[None,:]
            prod=pp**2
            delta=1-eig[-2]
            assert delta>0
            for k in (2, 4, 8, 16, 64, 512):
                a1=np.linalg.matrix_power(a,k//2)
                ak=a1@a1
                z=np.trace(ak)
                station=ak*pp
                zring=np.trace(ak@ak)
                periodic=ak**2/zring
                assert abs(periodic.sum()-1)<1.e-10 and abs(station.sum()-1)<1.e-10
                assert abs((station**2/periodic).sum()-zring)<1.e-10
                assert (station*np.log(station/periodic)).sum()<=np.log(zring)+1.e-10
                cnt["interval_square"]+=1
                g=np.sqrt(((a1/pp)**2)@pi)
                assert abs(pi@g**2-z)<1.e-10
                var=pi@((g-pi@g)**2)
                assert var*delta<=(eig**k*(1-eig)).sum()+1.e-10
                bad=g>2*np.sqrt(z)
                assert pi@(g**2*bad)<=4*var+1.e-10
                cnt["nonempty_bad_row"]+=int(bad.any())
                p=ak/pp
                pr=p[:,ref]
                j=np.trace((ak@ak)[:,ref])
                assert abs((p*pr*prod).sum()-j)<1.e-10
                ov=(np.minimum(p,pr)*prod).sum()
                assert ov+1.e-9>=j/(4*z)-4*np.trace(a1)/(k*delta)
                cnt["positive_floor"]+=int(j/(4*z)>4*np.trace(a1)/(k*delta))
                cnt["thermal_rows"]+=1


def check_arms(rng, cnt):
    def unit(x):
        return x/np.linalg.norm(x)
    for m in range(2,7):
        for n in range(2,8):
            for _ in range(12):
                # The two endpoint records within an arm are one index here.
                h=unit(rng.uniform(.01,2,(m,n))**3)
                f=unit(rng.uniform(0,1,(m,m)))
                g=unit(rng.uniform(0,1,(n,n)))
                hh=np.einsum("ac,bd->abcd",h,h)
                prod=(hh*np.einsum("ab,cd->abcd",f,g)).sum()
                swap=(hh*hh.transpose(0,1,3,2)).sum()
                sv=np.linalg.svd(h,compute_uv=False)
                assert abs(swap-(sv**4).sum())<1.e-12
                assert prod<=sv[0]**2+1.e-12 and prod**2<=swap+1.e-12
                cnt["conditional_arms"]+=1
    for _ in range(80):
        joint=rng.uniform(.01,1,(5,7,4))**3
        joint/=joint.sum()
        # Variables in order L, residual of U1, passive Y from U0.
        l=joint.sum(axis=(1,2))
        lr=joint.sum(axis=2)
        ly=joint.sum(axis=1)
        y=ly.sum(axis=0)
        pair=lr[:,:,None]*ly[:,None,:]/l[:,None,None]
        reference=lr[:,:,None]*y[None,None,:]
        info=(ly*np.log(ly/(l[:,None]*y[None,:]))).sum()
        ll=np.log(pair/reference)
        assert abs((pair*ll).sum()-info)<1.e-12
        assert pair[ll>2*(info+1/np.e)].sum()<.5
        cnt["passive_record"]+=1

def check_recursion(cnt):
    # Maximal compatible next drop and the two endpoints, in rational numbers.
    for L in (1, 5, 30):
        for slack in (1024, 4096, 8192):
            A=slack*L
            for j in range(1,14):
                cap=2**j
                for d0 in (F(0), F(A,32), F(A,65), F(A,32*cap)):
                    d=d0
                    for i in range(1,30):
                        t=1
                        while t<cap and 64*t*d<=A:
                            t*=2
                        assert 32*t*d<=A
                        assert F(-A,4)+t*d+2*L<=-2
                        new=min(d,F(4*L,t))
                        if t!=cap:
                            assert 2*new<=d
                        assert new<=d/2+F(4*L,cap)
                        assert new<=d0/2**i+F(8*L,cap)
                        cnt["at_cap" if t==cap else "below_cap"]+=1
                        d=new
    for e in range(16,201):
        # Q=2^e. All numbers below are base-two exponents.
        R=64*e
        S=4*R
        B=S+2
        n3=S+e+1-13
        assert F(103,100)*(4*e+R//2)<F(61,100)*R
        assert F(103,100)*(4*e+R+2)<F(32,100)*S
        assert n3+15>=B+e and e+S+1-n3==13
        cnt["scale_exponents"]+=1


def check_classes(rng,cnt):
    def w(z):
        r=np.abs(z)
        if r.min()==0:
            return 0j
        return r.min()*np.prod(z/r)
    for q in range(1,13):
        for _ in range(32):
            idx=rng.choice(36,q,replace=False)
            d=4*int(rng.integers(1,250))
            labels=[(1<<int(i))*d*(2*int(rng.integers(-10,10))+1) for i in idx]
            modulus=d<<(1+int(max(idx)))
            sums={0}
            for p in labels:
                sums|={(v+p)%modulus for v in sums}
            assert len(sums)==1<<q
            cnt["subset_labels"]+=len(sums)
            z=rng.normal(size=(2,q))+1j*rng.normal(size=(2,q))
            if _%5==0:
                z[1,-1]=0j
            a,b=z
            assert abs(w(a)-w(b))<=2*abs(a-b).sum()+1.e-11
            cnt["minimum_products"]+=1
    for i in range(101):
        x=F(i,100)
        assert abs(x-int(2*x>=1))<=2*(x-x*x)
        cnt["rounding"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(854)
    check_rows(rng, cnt)
    check_arms(rng, cnt)
    check_recursion(cnt)
    check_classes(rng, cnt)
    assert cnt["nonempty_bad_row"] and cnt["positive_floor"]
    s=json.dumps({"counts":cnt, "scope":"finite models and arithmetic, no Wilson gap estimate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

