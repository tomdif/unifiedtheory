"""Geometry and integer thresholds for WILSON_OVERLAP_RAMP.md."""
from argparse import ArgumentParser
from itertools import product,combinations
import json
from flint import arb,ctx


def shift(x,d,k=1):
    return x[:d]+(x[d]+k,)+x[d+1:]


def geometry(L):
    t=0
    def box(x):
        return min(x)>=0 and max(x)<L
    def oddfree(x):
        return min(x)>0 and max(x)<L-1
    def pair(a,b):
        return tuple(sorted((a,b)))
    def edge(x,i,s):
        return pair(x,shift(x,i,s))
    def face(a,b,c,d):
        return frozenset((pair(a,b),pair(b,c),pair(c,d),pair(d,a)))
    vs=[v for v in product(range(L),repeat=4) if sum(v)%2==0]
    full=set()
    boundary=set()
    squares=set()
    spokes=set()
    known=set()
    for v in vs:
        for i in range(4):
            for s in (-1,1):
                spokes.add(edge(v,i,s))
        # Fix one time edge per even and one per interior odd vertex.
        known.add(edge(v,t,1 if v[0]==L-1 else -1))
        if oddfree(shift(v,t)):
            known.add(edge(v,t,1))
        for i,j in combinations(range(4),2):
            for a,c in product((-1,1),repeat=2):
                x=shift(v,i,a)
                y=shift(v,j,c)
                u=shift(x,j,c)
                f=(v,pair(x,y))
                full.add(f)
                squares.add(face(v,x,u,y))
                if not box(u):
                    boundary.add(f)
    assert len(spokes)==4*L**4
    assert len(known)==(L**4+(L-2)**4)//2
    def phi(x):
        return min(L-1,max(0,x[0]))
    def active(f):
        _,(x,y)=f
        return abs(phi(x)-phi(y))
    full0=set(filter(active,full))
    cut0=set(filter(active,boundary))
    assert len(full0)==6*L**3*(L-1)
    assert len(cut0)==6*L**2*(L-1)
    cover=set()
    connectors=set()
    for y in product(range(L),repeat=3):
        for j,s in product(range(1,4),(-1,1)):
            previous=None
            for a in range(L-1):
                x=(a,)+y
                z=shift(x,t)
                v,o=(x,z) if sum(x)%2==0 else (z,x)
                u=shift(v,j,s)
                lo,hi=sorted((u,o))
                if previous is not None:
                    assert previous==lo
                previous=hi
                p=(v,pair(u,o))
                assert p in full0 and p not in cover
                cover.add(p)
            v=(0 if sum(y)%2==0 else L-1,)+y
            a=shift(v,j,s)
            c=shift(v,t,-1 if v[0]==0 else 1)
            d=shift(c,j,s)
            sq=face(v,a,d,c)
            assert sq in squares and sq not in connectors
            assert not (spokes & {pair(a,d),pair(d,c)})
            connectors.add(sq)
    assert cover==full0
    fixed=len(known)
    pivots=set()
    def close(sq,e):
        assert sq in squares and sq not in pivots
        assert (sq & spokes)-known=={e}
        pivots.add(sq)
        known.add(e)
    # Advance from the bottom through L-2, then from the top plane.
    for v in vs:
        a=v[0]
        u=shift(v,t,1 if a==L-1 else -1)
        for j,s in product(range(1,4),(-1,1)):
            x=shift(v,j,s)
            close(face(v,u,shift(u,j,s),x),pair(v,x))
        if a<L-2 and not oddfree(shift(v,t)):
            j=next(i for i in range(1,4) if v[i] in (0,L-1))
            s=1 if v[j] else -1
            z=shift(v,t)
            close(face(v,z,shift(z,j,s),shift(v,j,s)),pair(v,z))
    for y in product(range(L),repeat=3):
        v=(L-2,)+y
        u=shift(v,t)
        close(face(v,u,shift(u,1,-1),shift(v,1,-1)),pair(v,u))
    assert known==spokes
    return dict(L=L,active_full=len(cover),active_cut=len(cut0),
                pivot_count=len(pivots),gauge_links=fixed,connectors=len(connectors))


def constants(l):
    L=arb(l)
    d=(7*L**4-(L-2)**4)/2
    gap=12*(arb.pi()/(2*(L+1))).sin()**2
    cost=(((L+1)/gap).sqrt()+1/arb(6).sqrt())**2
    a=cost*d*arb(24).log()/L**3
    theta=(2-1/L).sqrt()
    th=a/(1-1/theta)
    b=int(th.upper().ceil().unique_fmpz())
    assert theta*(1-a/b)>1 and theta*(1-a/(b-1))<1
    return dict(L=l,n_free=int(d.unique_fmpz()),sufficient_b=b,
                loss_upper_nano=int((10**9*a).upper().ceil().unique_fmpz()),
                limiting_lower_nano=int((10**9*theta).lower().floor().unique_fmpz()))


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--bits",type=int,default=160)
    ctx.prec=parser.parse_args().bits
    print(json.dumps(dict(geometry=[geometry(L) for L in (2,4,6,8)],
                     constants=[constants(L) for L in (2,4,6,8,10,12,16,32,64,128)]),
                     sort_keys=True,indent=2))
