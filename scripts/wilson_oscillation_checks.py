"""Check normalized smoothed curl and oscillation response on a Fourier grid."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_smooth_shell_checks import filters

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_oscillation_checks.json"


def modes(n,cnt):
    p=np.meshgrid(*([2*np.pi*np.fft.fftfreq(n)]*4),indexing="ij",sparse=True)
    sym=[np.exp(1j*z)-1 for z in p]
    lam=sum(abs(z)**2 for z in sym)
    inv=np.zeros_like(lam)
    good=lam>0
    inv[good]=1/lam[good]
    fl=list(filters(lam))[::3]
    assert len(fl)==6
    var0=(abs(sym[0])**2+abs(sym[1])**2)*inv
    for i in range(4):
        r=2**i
        W=r*r*(np.exp(1j*r*p[0])-1)*fl[i]
        total=np.mean(abs(W)**2*var0)
        assert total<12
        pay=0
        for j,(hi,lo) in enumerate(zip(fl,fl[1:])):
            u=2**j
            add=np.mean((hi-lo)*abs(W)**2*var0)
            pay+=add
            assert add>=-1e-12
            # d annihilates the longitudinal part of P/lambda.
            row=sum(np.sum(abs(np.fft.ifftn(W*z*(hi-lo)*inv))) for z in sym[:2])
            assert row<1e3*min(u**4/r,u*r*r)
            if j>=i:
                # Low response on an adjoint curl potential. The displacement
                # and two spatial differences supply three powers.
                kernels=[np.fft.ifftn(W*z*w*hi) for z in sym[:2] for w in sym]
                cost=sum(np.sum(abs(K)) for K in kernels)
                assert cost<1e3*(r/u)**3
                cnt["terminal_primitive_responses"]+=1
            cnt["shell_variance_checks"]+=1
        assert abs(pay+np.mean(fl[-1]*abs(W)**2*var0)-total)<2e-12
        cnt["telescoping_variances"]+=1

def cubic(cnt):
    # At a small frequency a bounded primitive gives a field that
    # can have a large almost constant curl on the two test boxes.
    for t in 2.**(-np.arange(3,23)):
        d=abs(np.expm1(1j*t))
        assert .99*t<=d<=t
        assert d**2>t**3
        assert .98*t**3<d**3<=t**3
        cnt["two_versus_three_differences"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    cubic(cnt)
    for n in (9,14,18):
        modes(n,cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite periodic Fourier diagnostics of the row estimates."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

