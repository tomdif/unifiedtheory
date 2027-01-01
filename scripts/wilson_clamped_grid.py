"""Arb checks for sparse identity links in WILSON_CLAMPED_GRID.md."""
from argparse import ArgumentParser
from flint import arb, ctx
import json
from math import prod

SCALE = 10**12


def up(x):
    z = int((x*SCALE).upper().ceil().unique_fmpz())
    return f"{z//SCALE}.{z%SCALE:012d}"


def budget(n,t):
    v = arb(n)/t
    u = (-arb("6.785")/v).exp()
    return v*(1+u).log()-(1+u**v).log()


def loss(d,n,t):
    p = 2*d/(1+d)
    if not 7*p < 1:
        return None
    a = 6+(t==4)
    l = 5 if t>=6 else 4
    pi = a*p**3+7**(l-1)*p**l/(1-7*p)
    av = a*p**3/4+7**(l-1)*p**l/((l+1)*(1-7*p))
    if not d*pi < 1:
        return None
    return 8*n**4*d*av/(1-d*pi)


def delta(x):
    return (1+x)/(1-x)**3-1


def max_x(n,t,allow):
    lo,hi=0,SCALE
    while hi-lo>1:
        mid=(lo+hi)//2
        result=loss(delta(arb(mid)/SCALE),n,t)
        if result is not None and result < allow:
            lo=mid
        else:
            if result is not None:
                assert result > allow
            hi=mid
    return lo


def entry(n,t):
    cap=budget(n,t)
    chosen=cap/4
    xq=max_x(n,t,chosen)
    x=arb(xq)/SCALE
    c=-x.log()
    d=delta(x)
    l=loss(d,n,t)
    assert 4*l < cap
    hlist=("1","4","14.76","18","180","1800")
    edges={}
    for hs in hlist:
        h=arb(hs)
        rate=(arb(3)/(2*h)).asinh()
        m=int((c/rate).upper().ceil().unique_fmpz())
        assert (-m*rate).exp() < x and (-(m-1)*rate).exp() > x
        edges[hs]=m
    return dict(N=n,t=t,x_ticks=xq,log_cost_upper=up(c),delta_upper=up(d),
                two_period_error_upper=up(l),three_quarter_ceiling_floor_ticks=int(
                    (cap*3*SCALE/4).lower().floor().unique_fmpz()),
                min_length_for_H=edges)


def check_geometry(dims,m):
    # Check that no plaquette contains two interior grid links.
    from itertools import product,combinations
    size=tuple(m*k for k in dims)
    def inside(x,i):
        return 1<=x[i]%m<m-1 and all(x[j]%m==0 for j in range(4) if i!=j)
    def move(x,i):
        return x[:i]+((x[i]+1)%size[i],)+x[i+1:]
    count=0
    for x in product(*(range(k) for k in size)):
        count+=sum(inside(x,i) for i in range(4))
        if sum(n%m!=0 for n in x)>2:
            continue
        for i,j in combinations(range(4),2):
            assert sum((inside(x,i),inside(x,j),inside(move(x,i),j),
                        inside(move(x,j),i)))<=1
    assert count==4*prod(dims)*(m-2)
    return count


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--bits",default=160,type=int)
    ctx.prec=parser.parse_args().bits
    print(json.dumps(dict(cases=[entry(n,t) for n,t in (
        (8,4),(16,8),(40,16),(80,16),(160,20),(400,54))],
        geometry=[check_geometry((3,3,3,4),m) for m in (3,4)]),
        sort_keys=True,indent=2))

