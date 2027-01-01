"""Check extraction of ordinary coefficients, centered Gaussian squares and pressure powers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_longer_energy_checks.json"


def extract(cnt):
    for N in (3,4,7,13,25,65):
        # Solve for the coefficient of x^j using exact interpolation.
        pts=[Q(N,i+2*N)**2 for i in range(1,N+1)]
        assert len(set(pts))==N
        w=[Q(((j*j)%7)-3,j+1) for j in range(N)]
        vals=[sum(c*x**(j+1) for j,c in enumerate(w)) for x in pts]
        # Newton divided differences for P(x)/x.
        tab=[v/x for x,v in zip(pts,vals)]
        for j in range(1,N):
            for i in range(N-1,j-1,-1):
                tab[i]=(tab[i]-tab[i-1])/(pts[i]-pts[i-j])
        poly=[tab[-1]]
        for i in range(N-2,-1,-1):
            poly=[tab[i]-pts[i]*poly[0]]+[
                u-pts[i]*v for u,v in zip(poly,poly[1:])]+[poly[-1]]
        assert poly==w
        cnt["vandermonde_coefficients"]+=N


def gaussian(cnt):
    # Joint Gaussian pair of three-color readings.
    for k in range(-15,16):
        a=Q(2,5)
        c=Q(k,50)
        b=Q(3,7)
        assert c*c<=a*b
        e2=(3*a/2)*(3*b/2)
        raw=sum(a*b+2*c*c*(i==j) for i,j in product(range(3),repeat=2))/4
        assert raw-e2==3*c*c/2
        cnt["centered_gaussian_square_pairs"]+=1

def pressure(cnt):
    for i in range(1,100):
        w=Q(i,400)
        L=2-2*w
        X=-2*L
        assert X==-4+4*w
        assert X-1==-5+4*w
        assert X+1==-3+4*w
        assert -4*L==-8+8*w
        assert all(Q(2*j)/L-4<0 for j in range(1,4))
        assert all(Q(2*j)/L-4>0 for j in range(4,50))
        cnt["pressure_exponent_cases"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    extract(cnt)
    gaussian(cnt)
    pressure(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite rational interpolation and power checks only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

