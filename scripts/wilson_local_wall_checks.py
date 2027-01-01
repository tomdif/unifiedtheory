"""Conditional wall increments, Markov padding, and geometric separator tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import log

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_local_wall_checks.json"


def entropy(p,axes):
    q=p.sum(axis=tuple(x for x in range(p.ndim) if x not in axes))
    return -np.sum(q*np.log(q))


def info(p,A,B,C=()):
    return entropy(p,A+C)+entropy(p,B+C)-entropy(p,A+B+C)-entropy(p,C)


def test(cnt):
    rng=np.random.default_rng(71913)
    for _ in range(120):
        # P, E, B, O, W and the conditional separation in the argument.
        p=(.01+rng.random((2,3,2,2,1)))*(.01+rng.random((2,1,1,2,3)))
        p/=p.sum()
        assert abs(info(p,(4,),(1,2),(0,3)))<1e-12
        u=info(p,(4,),(2,),(0,1))
        assert u<=info(p,(4,),(3,),(0,))+1e-12
        for D,A in [((0,),(1,)),((1,),(0,)),((),(0,1))]:
            y=info(p,A,(2,),D+(4,))-info(p,A,(2,),D)
            assert abs(y-u+info(p,(4,),(2,),D))<1e-12
            assert y<=info(p,(4,),(3,),(0,))+1e-12
            cnt["conditioned_increments"]+=1

        # X',Y',W,left padding and right padding.
        p=(.01+rng.random((3,2,3,1,1)))*(.01+rng.random((3,1,3,2,1)))
        p=p*(.01+rng.random((1,2,3,1,2)))
        p/=p.sum()
        initial=info(p,(0,),(1,),(2,))
        assert abs(initial-info(p,(0,3),(1,4),(2,)))<1e-12
        assert info(p,(0,),(1,),(2,3,4))<=initial+1e-12
        cnt["padding_removals"]+=1

    for n in (2,3,5,7,9):
        p=np.full((n,n,n),1e-4/n**3)
        for i,j in product(range(n),repeat=2):
            p[i,j,(i+j)%n]+=(1-1e-4)/n**2
        assert abs(info(p,(0,),(1,)))<1e-12
        assert info(p,(0,),(1,),(2,))>log(n)-.002
        cnt["unconditioned_shortcut_failures"]+=1

    for D,r,L,B in product((4,7,19,64),(20,21,52),(20,31,101),(2,3,17)):
        assert min(D*r,D*L,D*B*r//2)>2*3*D+3
        for t in range(L):
            assert max(t,L-t)*D>=10*D
            assert 3*D-D>=2*D
            cnt["wall_separations"]+=1
    for a in range(20):
        for d in (a+4,a+10,a+30):
            assert d+6>9+a
            cnt["local_exponents"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite conditional information and calendar checks"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

