"""Exact checks of the twist pair formula and implication on finite spectra."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Fr
from random import Random


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_twist_pair_checks.json"


def check_spectrum(values,cnt):
    z=[sum(v) for v in values]
    two=[sum(x*x for x in v) for v in values]
    twisted=[sum((-1)**bin(i&j).count("1")*u for i,u in enumerate(z)) for j in range(8)]
    t=sum(two)
    ratio=sum(x*x for x in twisted)/(8*t)-1
    y=sum(sum(v*v for v in a[1:]) for a in values)-values[0][1]**2
    x=values[0][1]
    assert ratio*t==sum(a*a-b for a,b in zip(z,two))
    assert t<=8+x*x+y
    assert ratio*t>=2*(x+y)
    assert ratio*(8+x*x)>=2*x
    if ratio<=Fr(1,12):
        assert x<Fr(4,11)
        assert 3*sum(u*u for u in twisted)<=26*t
        cnt["tube_threshold_tests"]+=1
    if ratio<Fr(2,9):
        assert x<1
        # Compare using monotonicity of 2x/(8+x^2) without taking a root.
        assert 1-8*ratio**2>0
        assert (1-ratio*x)**2>=1-8*ratio**2
        cnt["strict_spectral_tests"]+=1
    if min(twisted)>=0 and max(two)==two[0]:
        F=1-two[0]/z[0]**2
        assert F<=8*ratio/(1+8*ratio)
        cnt["positive_twist_purity_tests"]+=1
    cnt["pair_spectra"]+=1


def spectra(cnt):
    q=Fr(4,11)
    assert 2*q/(8+q*q)==Fr(11,123)>Fr(1,12)
    assert 8*(1+Fr(1,12))==Fr(26,3)
    rng=Random(12909)
    for _ in range(1500):
        values=[sorted([Fr(rng.randint(0,100),100) for _ in range(rng.randint(1,7))],
                       reverse=True) for i in range(8)]
        values[0].insert(0,Fr(1))
        check_spectrum(values,cnt)
    for i in range(101):
        x=Fr(i,100)
        # Spectrum with a neutral runner-up, otherwise one per character.
        for j in range(6):
            check_spectrum([[Fr(1),x]]+[[Fr(j,5)] for _ in range(7)],cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    spectra(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact finite spectra only, no physical Wilson estimate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

