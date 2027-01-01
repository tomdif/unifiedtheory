"""Check dyadic signed rows on all signs of a 4D sample and iterate the three scalar estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product
from math import floor

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_patch_iteration_checks.json"


def finite(cnt):
    # Columns are outcomes in a finite probability space. Spatial supremum
    # is outside the RMS. The signed test maximum lies at a cube vertex.
    sites=np.array(list(product(range(2),repeat=4)))
    n=len(sites)
    samples=np.column_stack((np.eye(n),-np.eye(n)))*4
    signs=np.array(list(product((-1,1),repeat=n)),dtype=np.int8)
    all_rows=signs@samples
    rms=np.linalg.norm(all_rows,axis=1)/np.sqrt(2*n)
    assert np.max(rms)==4
    assert np.all(rms==4)
    cnt['deterministic_sign_rows']+=len(rms)
    # A different field displays the cost of adaptive signs explicitly.
    had=np.array([[1]])
    for i in range(4):
        had=np.block([[had,had],[had,-had]])
    assert np.max(np.linalg.norm(signs@had,axis=1))==n
    assert np.linalg.norm(np.sum(abs(had),axis=0))/np.sqrt(n)==n
    assert n==4*np.max(np.linalg.norm(signs@had,axis=1))/np.sqrt(n)
    cnt['adaptive_sign_controls']+=1
    # Integer certificate for the two-region split, tested beyond a unit cube.
    pts=np.array(list(product(range(5),repeat=4)))
    for f,j in product([pts[0],pts[64],pts[124],pts[312],pts[-1]],repeat=2):
        a=1+np.max(abs(pts-f),axis=1)
        b=1+np.max(abs(pts-j),axis=1)
        c=1+max(abs(j-f))
        assert np.all(c<=a+b-1)
        assert np.all(c**3<=8*(a**3+b**3))
        assert np.all(np.where(2*a<c,c**3<=8*b**3,c**2<=4*a**2))
        cnt['kernel_triples']+=len(a)


def recurrences(cnt):
    # Worst of the three inputs. Constants and one-sided inequalities
    # are allowed to change at every iteration.
    for den in [5,6,8,12,16,21,29,40,100,400]:
        sig=Q(1,den)
        n=floor(2/sig)+1
        assert 2-n*sig<0
        assert 2*(1-sig)-n*sig<0
        cnt['iteration_exponents']+=1
    for C in (1,2,4,20):
        for x in (Q(1,10),Q(1,100),Q(1,500)):
            for M in (1,10,2000):
                F=C+C*x*(1+M)
                A=C*(1+F+x*M)
                K=C*(1+F+x*x*M+x*M)
                assert 1+F+A+K<=12*C**2*(1+x*M)
                cnt['recurrence_reductions']+=1
            m=Q(39)
            d=12*C**2
            z=Q(0)
            for i in range(17):
                assert m==d*z+(d*x)**i*39
                z=1+d*x*z
                m=d*(1+x*m)
                cnt['iterated_remainders']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    finite(cnt)
    recurrences(cnt)
    s=json.dumps({"counts":cnt, "scope":"deterministic sign rows, integer kernel splits and exact scalar recurrences only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

