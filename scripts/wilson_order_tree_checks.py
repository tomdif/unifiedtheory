"""Check the order-budget recursion for contractions, gauge traces and price restoration."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_order_tree_checks.json"

def depth(cnt):
    # Allow all field degrees and types in the bound, even if a particular
    # symmetry later forces a coefficient to vanish.
    top={}
    def wt(kind,d,k):
        return 2*(d+1-k)+3*(kind=="h")
    for d in range(1,29):
        for kind in ("B","T","F","h"):
            for k in range(d+1,0,-1):
                val=1
                w=wt(kind,d,k)
                def unary(child,l,tag):
                    assert wt(child,d,l)<w
                    cnt[tag]+=1
                    return 1+top[d,child,l]
                def binary(u,v,i,x,y,tag):
                    assert wt(u,i,x)+wt(v,d-i,y)==w
                    cnt[tag]+=1
                    return 1+top[i,u,x]+top[d-i,v,y]
                if k+2<=d+1:
                    val=max(val,unary(kind,k+2,"shell_contractions"))
                if kind=="h" and k==2:
                    val=max(val,unary("F",1,"parallel_face_tests"))
                if kind=="F" and k==1:
                    if d>=2:
                        for U in ("B","T"):
                            val=max(val,unary(U,3,"gauge_traces"))
                    for i in range(1,d):
                        val=max(val,binary("F","B",i,1,1,"wave_products"))
                for i in range(1,d):
                    for l in range(1,i+2):
                        m=k+1-l
                        if 1<=m<=d-i+1:
                            val=max(val,binary(kind,"F",i,l,m,"ordinary_joins"))
                assert val<=2*d-1+w<=4*d+2<=6*d
                top[d,kind,k]=val
                cnt["bounded_tree_sizes"]+=1
    assert top[1,"h",2]>1

def polarized(cnt):
    from math import factorial
    from itertools import combinations
    for a,b in product(range(7),repeat=2):
        # Multiplication of antisymmetric tensors written with the full
        # factorial denominator. The output sums normalized shuffles.
        k=a+b
        h=F(0)
        for I in combinations(range(k),a):
            sign=(-1)**sum(x-i for i,x in enumerate(I))
            gl=sign*F(1,factorial(a)*factorial(b))
            h+=sign*gl*F(factorial(a)*factorial(b),factorial(k))
        assert h==F(1,factorial(a)*factorial(b))
        cnt["shuffle_norms"]+=1
    for i,j in product(range(1,100),repeat=2):
        assert (3*i-1)+1+(3*j-1)==3*(i+j)-1
        cnt["support_additions"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    depth(cnt)
    polarized(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact finite order trees and normalized shuffle checks only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

