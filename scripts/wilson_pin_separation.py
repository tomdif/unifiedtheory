"""Uniform local separation of a last finite spin pin and a Wilson law.

The crude numerical bounds in WILSON_PIN_SEPARATION.md use Arb enclosures
of modified Bessel functions. No Monte Carlo or sampled input.
"""
import argparse
import json
from flint import arb,ctx


def check(kappa,low,high):
    K=arb(kappa)/10
    b=arb(low)/100
    d=arb(high)/100
    H=K+5*d
    a1=b.bessel_i(1)
    h1=H.bessel_i(1)
    for k in range(1,4097):
        a=b.bessel_i(k+1)/a1
        c=H.bessel_i(k+1)/h1
        gap=a-c**4
        if gap>0:
            tv=(-40*d).exp()*gap/2
            power=int((tv.log()/arb(10).log()).lower().floor().unique_fmpz())
            assert tv>arb(10)**power
            return dict(kappa_tenths=kappa,low_cents=low,high_cents=high,
                        degree=k,tv_lower_power_of_ten=power)
    raise ValueError("increase degree range")


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--bits',type=int,default=192)
    ctx.prec=ap.parse_args().bits
    cases=[(396,75,80),(414,128,133),(414,30,50),(450,1,250),(10,80,82),(40,80,82)]
    print(json.dumps([check(*values) for values in cases],indent=2))

