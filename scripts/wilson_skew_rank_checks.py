"""Check skew approximation, conditional matching and endpoint information."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_skew_rank_checks.json"


def singular(rng,cnt):
    for n in range(2,19):
        for i in range(25):
            b=rng.random((n,n))**(i+1)
            b+=np.identity(n)*2**((i%7)-2)
            b/=b.sum()
            p,q=b.sum(1),b.sum(0)
            root=np.sqrt(np.outer(p,q))
            left,s,right=np.linalg.svd(b/root)
            assert abs(s[0]-1)<1e-10
            a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            u=a-a.T
            u/=np.maximum(abs(u),1e-20)
            v=rng.permutation(n)
            z=u[np.ix_(v,v)]
            corr=np.sum((b.T@u.conj()@b)*z).real
            normed=u*np.sqrt(np.outer(p,p))
            rho=(.20,.52,.95,.995)[i%4]
            d=sum(s>rho)
            P=left[:,:d]@left[:,:d].T
            low=P@normed@P
            err=1-np.linalg.norm(normed)**2+np.linalg.norm(low-normed)**2
            assert err>=1/(24*(1+d*d))-1e-10
            assert 1-corr>=(1-rho**2)/(48*(1+d*d))-1e-10
            info=np.sum(b*np.log(b/root**2))
            h=b[:,None,:,None]*b[None,:,None,:]
            overlap=np.minimum(h,h.swapaxes(2,3)).sum()
            assert 1-abs(corr)>=overlap-1e-11
            assert overlap>=4*np.exp(-2*(1+info))-1e-11
            cnt["floating_complex_channels"]+=1
            if i%5==0:
                # Leverage may be large on rare atoms, so work on G.
                R=(normed-low)/np.sqrt(np.outer(p,p))
                D=1-abs(u)**2+abs(R)**2
                g=D@p<=2*err+1e-12
                assert p[g].sum()>=.5-1e-10
                M=(1-abs(low/np.sqrt(np.outer(p,p)))**2)*np.sqrt(np.outer(p,p))
                H=M[np.ix_(g,g)]
                assert np.linalg.matrix_rank(H,tol=1e-8)<=d*d+1
                assert abs(np.trace(H)-p[g].sum())<1e-10
                cnt["restricted_traces"]+=1

def ordered(cnt):
    for n in (2,3,5,7,11,13):
        hits=0
        # Ordered lines and the two independently chosen outputs.
        for a,b,c,d in product(range(n),repeat=4):
            nsolutions=sum((a*x+b-c*x-d)%n==0 for x in range(n))
            hits+=nsolutions**2
        assert Q(hits,n**6)==(2-Q(1,n))/n**2
        cnt["exact_incidence_examples"]+=1
    for n in range(2,120):
        assert Q(n*n-n,n*n)==1-Q(1,n)
        cnt["ordered_phase_losses"]+=1
    for count in (2,3,4):
        for p in product([1,2,3],repeat=count*2):
            # Two columns, exact min product and row inequality.
            values=[[Q(p[2*i+j],sum(p)) for j in range(2)]
                    for i in range(count)]
            cols=[sum(row[j] for row in values) for j in range(2)]
            overlap=sum(min(values[a][c]*values[b][d],values[a][d]*values[b][c])
                        for a,b,c,d in product(range(count),range(count),range(2),range(2)))
            first=sum(min(values[a][c]*cols[d],values[a][d]*cols[c])
                      for a,c,d in product(range(count),range(2),range(2)))
            assert overlap>=first**2
            cnt["exact_minimum_products"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    singular(np.random.default_rng(2111),cnt)
    ordered(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact matching products and finite numerical diagnostics, no continuum extrapolation"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

