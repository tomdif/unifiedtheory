"""Exact arithmetic for reference spectral transport and polynomial schedules."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cubic_label_checks.json"


def ceil_log(x):
    assert x>=1
    return (x-1).bit_length()


def spectral(cnt):
    r=Random(3831)
    for _ in range(4070):
        u,v,h,e,k=[Q(r.randint(100,1000),r.randint(1,100)) for _ in range(5)]
        t=Q(r.randint(100,10000),r.randint(1,100))
        L=Q(1+ceil_log(t.numerator))
        assert t>=1 and L>=1
        def cost(a,b,E):
            return 6*t*E+2*k*a*b*L**2
        z=cost(1,1,cost(t,1,cost(t,t,e/t)))
        assert z==216*t**2*e+2*k*(36*t**4+6*t**2+1)*L**2
        assert z<=216*t**2*e+86*k*t**4*L**2
        x=3*t*e+k*u*v*L**2/2
        assert (2*L-1)*(k*u*v/2+x/L)<=6*t*e+2*k*u*v*L**2
        cnt["rational_transport"]+=1
    for a in range(1,82):
        for b in range(1,35):
            # Rational circle coordinates represented by integer numerators.
            den=a*a+b*b
            x=a*a-b*b
            y=2*a*b
            assert x*x+y*y==den*den
            p,q=den,0
            for j in range(1,13):
                denj=den**(j+1)
                p,q=x*p-y*q,y*p+x*q
                assert (p-denj)**2+q*q<=j*j*((x-den)**2+y*y)*den**(2*j)
                cnt["integer_radial_harmonics"]+=1


def calendar(cnt):
    for k in (8,16,30,50,120,170):
        Q0=2**k
        for P in (1,Q0,Q0**2,Q0**4//(1+k)**5):
            for d in (8,16,32,328,480):
                j=2**(k*d//8)
                d_inv=Q0**d
                def enough(l):
                    B=2**l
                    R=P*(1+l+k)
                    return (Q0*B>=10**60*R and
                            Q0*B**2>=10**60*P*R*d_inv)
                lo,hi=3,4+1000+(d+10)*k
                assert enough(hi)
                while hi>lo+1:
                    t=(hi+lo)//2
                    if enough(t):
                        hi=t
                    else:
                        lo=t
                assert enough(hi) and not enough(hi-1)
                B=2**hi
                assert hi<=500+(d+10)*k
                # Rounded-up dyadic analogue of the first transported energy.
                t=1+hi
                cost=6*200*B*j*j+2*P*t*t*d_inv
                assert cost<=10**90*P*(k+1)**2*(d+10)**2*d_inv
                cnt["dyadic_calendars"]+=1
                if d>=328:
                    # Check that 8*5 is strictly below d/8 at these d.
                    assert j>=Q0**41
                    cnt["upper_half_margins"]+=1
    for a in range(1,721):
        n=40*a
        target=2**a
        if n>=target:
            continue
        while n<target:
            old=n
            n=8*((3*n+15)//16)
            assert 3*old<=2*n<=3*old+16
            cnt["sparse_ratios"]+=1
        assert target<=n<=2*target
        cnt["sparse_final_logs"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    spectral(cnt)
    calendar(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact inequalities and finite calendars only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

