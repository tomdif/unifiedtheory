"""Soft and hard quadratic sym27 estimates and joint Gaussian domination.

Bernstein tests use exact integers. Rate tests use rational supporting lines
at two independent tilt values and Arb enclosures of logarithms and exponentials.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
import json
from math import comb, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from flint import arb, ctx
from wilson_sym27_stiffness import I, R, y, even, scalar, check


def certificates():
    # x_i = cos(p_i) before taking even parts, y_i = x_i^2 after it.
    u, w = [1-x for x in y], [1+x for x in y]
    v = [u[i]*w[i] for i in I]
    h = [prod(w[j] for j in I if j != i) for i in I]

    def b(i, j):
        if i == j:
            return R.zero
        a, d = [u[k] for k in I if k not in (i,j)]
        return 12-3*(a+d)+a*d

    def z(i, j):
        return sum(u[k]*b(k,i)*b(k,j) for k in I)

    def cross(i, j):
        return 3*(h[i]+h[j])*b(i,j)+z(i,j)

    # One representative transverse scalar, all others by permutation.
    f = 9*w[0]*h[0]**2+v[0]*(z(0,0)+cross(1,2)-cross(0,1)-cross(0,2))
    other = prod(4-sum(a*x for a,x in zip(signs,y))
                 for signs in product((1,-1),repeat=4) if signs != (1,)*4)
    l = sum(u)
    full = l*other
    check(all(not any(e % 2 for e in t) for t in full), "denominator even")
    d = 2304*even(full)
    s = 4-sum(y)
    n = 16*s*even(f*other)
    check(9*n(0,0,0,0) == d(0,0,0,0) > 0, "zone corner equality")
    # All B(S^i I), i=1,2,3 in numerator units d.
    m1, m2, m3 = [s*(8 >> i)*even(full)*even(f*l**i) for i in range(3)]
    return {
        "hard_upper": scalar((144-68*s+9*s**2)*d-144*n,13),
        "a18_invariant": scalar((9-2*s)*d-9*n,13),
        "a16_invariant": scalar((144+4*s-4*s**2+s**3-36*s)*d
                                 -144*n-4*m1+4*m2-m3,13),
        "a4_invariant": scalar((200+136*s+7*s**2-200*s)*d-200*n-136*m1-7*m2,13),
        "a4_lower": scalar(n+(s-1)*d,11),
        "contraction": scalar(72-even(f),2),
    }


# The profile need only dominate at integer corners after convexification.
PROFILES = {
    "hard_after_first": [1-F(17,36)*s+F(1,16)*s*s for s in range(5)],
    "a18_after_first": [1-F(1,4)*s+F(1,16)*s*s for s in range(5)],
    "hard_or_a18_all": [F(1)]*5,
    "a16_all": [1+F(s,36) for s in range(5)],
    "a4_all": [1+F(17,25)*s+F(7,200)*s*s for s in range(5)],
}
CASES = [("0.72","0.085"),("0.47","0.058"),("0.001706","0.0002046"),
         ("0.000663","0.00007952")]

WEIGHTS = [F(3*comb(4,i),64) for i in range(5)]
TICKS = 10**12
TARGET = F(228,10000)


def A(x):
    return arb(x.numerator)/x.denominator


def up(x):
    return int((x*TICKS).upper().ceil().unique_fmpz())


def bound(profile, cost):
    """Upper and lower bounds on min_s L(s)-s*cost for the selected profile."""
    def derivative(t):
        return sum(w*g/(1-t*g) for g,w in zip(profile,WEIGHTS))
    if derivative(0) >= cost:
        return 0,arb(0),arb(0)
    stop = 1/max(profile)
    lo,hi = 0,int(stop*TICKS)+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        t = F(mid,TICKS)
        if t < stop and derivative(t) <= cost:
            lo = mid
        else:
            hi = mid
    t = F(lo,TICKS)
    L = sum(-A(w)*A(1-t*g).log() for g,w in zip(profile,WEIGHTS))
    val = L-A(t*cost)
    slope = derivative(t)-cost
    check(slope <= 0, "supporting line slope")
    return lo,val,val+A(slope*(stop-t))


def rates(profile, energy, delta, strength):
    hi,u1,l1 = bound(profile,strength*delta)
    lo,u0,l0 = bound(profile,strength*energy/24)
    return dict(theta1=hi,theta0=lo),6*u1.exp()+(6*u0).exp(),6*l1.exp()+(6*l0).exp()


def search(profile, energy, delta, c):
    e, d = F(energy), F(delta)
    high,low = 1,0
    while rates(profile,e,d,high*c)[1] >= A(TARGET):
        high *= 2
    while high-low > 1:
        b = (high+low)//2
        if rates(profile,e,d,b*c)[1] < A(TARGET):
            high = b
        else:
            low = b
    ans,upper,_ = rates(profile,e,d,high*c)
    _,_,lower = rates(profile,e,d,(high-1)*c)
    check(upper < A(TARGET) and lower > A(TARGET), "consecutive integer check")
    return dict(b=high,q_upper=up(upper),previous_min_lower=-up(-lower),**ans)


def run(bits):
    ctx.prec = bits
    cert = certificates()
    check(PROFILES["a4_all"][-1] == F(107,25), "soft profile")
    for a in (4,18):
        g = -F(1,12)
        lim = F(1,6)-F(4,3*a)
        for j in range(20):
            check(g == lim+(-F(1,12)-lim)/4**j, "soft pin recurrence")
            g = g/4+F(1,8)-F(1,a)
    return dict(scale=TICKS,certificates=cert,profiles={k:list(map(str,g)) for k,g in PROFILES.items()},
                tests=[dict(energy=e,delta=d,c=str(c),
                            bounds={name:search(g,e,d,c) for name,g in PROFILES.items()})
                       for e,d in CASES for c in (F(1),F(1,2))])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--bits",type=int,choices=(160,256),default=160)
    args = parser.parse_args()
    record = json.dumps(run(args.bits),indent=2,sort_keys=True)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data/wilson_sym27_soft.json").write_text(record)
    print(record,end="")
