#!/usr/bin/env python3
"""Wall subcomplex checks by finite cell enumeration and exact GF(2) ranks."""
from itertools import product,combinations
from pathlib import Path
from bisect import bisect_left
import json
import argparse


if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_wall_cell_checks.json'
axes=range(4)


def shift(x,i,amount=1):
    return x[:i]+(x[i]+amount,)+x[i+1:]


def rank(values):
    pivots={}
    for v in values:
        while v:
            k=v.bit_length()-1
            if k not in pivots:
                pivots[k]=v
                break
            v^=pivots[k]
    return len(pivots)


def complex_counts(n,t):
    # The abstract wall complex has macro-vertices 0..2n-1 in each direction.
    # Box interior in axis k runs from plane number lo through plane number hi,
    # with the endpoints excluded.
    N=2*n
    planes=sorted([4*i+j for i in range(n) for j in (-3,3)])
    assert len(set(planes))==N
    vertex=list(product(range(N),repeat=4))
    if isinstance(t,tuple):
        bounds=[(planes.index(4*i-3),planes.index(4*i+3)) for i in t]
    def keep(x,I):
        if any(x[i]>=N-1 for i in I):
            return False
        if t=='all':
            return True
        if t=='outer':
            return any(x[j] in (0,N-1) for j in axes if j not in I)
        return any(not 2*a<2*v+(i in I)<2*b
                   for i,(v,(a,b)) in enumerate(zip(x,bounds)))
    verts={x for x in vertex if keep(x,())}
    edges={(x,i):0 for x in verts for i in axes if keep(x,(i,))}
    edges={e:j for j,e in enumerate(edges)}
    forest={v:v for v in verts}
    def root(x):
        while forest[x]!=x:
            forest[x]=forest[forest[x]]
            x=forest[x]
        return x
    for x,i in edges:
        forest[root(x)]=root(shift(x,i))
    assert len({root(x) for x in verts})==1
    walls=set()
    for x in verts:
        for I in combinations(axes,3):
            if not keep(x,I):
                continue
            for choose in product((0,1),repeat=3):
                z=x
                for i,t0 in zip(I,choose):
                    z=shift(z,i,t0)
                walls.add(z)
    assert walls==verts
    def boundaries():
        for x in verts:
            for i,j in combinations(axes,2):
                if keep(x,(i,j)):
                    loop=[(x,i),(x,j),(shift(x,i),j),(shift(x,j),i)]
                    yield sum(1<<edges[e] for e in loop)
    r=rank(boundaries())
    assert r==len(edges)-len(verts)+1
    return (len(verts),len(edges),r)


def ticks(n,d,r):
    planes=sorted({i*d+j for i in range(n) for j in (-r,r)})
    N=planes[-1]+r
    planes=[p+r for p in planes]
    positions=[2*x for x in planes]
    low=[i*d for i in range(n)]
    all_cells=set()
    for c in product(range(2*n-1),repeat=4):
        all_cells.add(c)
    members={}
    def membership(mid):
        opts=[tuple(i for i in low if 2*i<v<2*i+4*r) for v in mid]
        return frozenset(product(*opts))
    def status(mid):
        return 'wall' if any(v in positions for v in mid) else tuple(
            bisect_left(positions,v)-1 for v in mid)
    E={}
    W=0
    interior=0
    for x in product(range(N+1),repeat=4):
        for i in axes:
            if x[i]>=N:
                continue
            mid=tuple(2*y+(k==i) for k,y in enumerate(x))
            cell=status(mid)
            S=membership(mid)
            assert bool(S)==all(0<v<2*N for v in mid)
            if cell=='wall':
                W+=1
            else:
                assert cell in all_cells
                if cell in members:
                    assert members[cell]==S
                members[cell]=S
                interior+=1
            E[x,i]=(cell,S)
    # A unit-width cell can have no off-wall links when at least two
    # directions are of width one. Such a cell has a trivial interior law.
    nonempty={c for c in all_cells if sum(planes[i+1]-planes[i]==1 for i in c)<=1}
    assert set(members)==nonempty
    P=0
    for x in product(range(N+1),repeat=4):
        for i,j in combinations(axes,2):
            if max(x[i],x[j])>=N:
                continue
            L=[E[x,i],E[x,j],E[shift(x,i),j],E[shift(x,j),i]]
            cells={y for y,_ in L if y!='wall'}
            assert len(cells)<=1
            if cells:
                c=next(iter(cells))
                assert all(S<=members[c] for _,S in L)
            P+=1
    V=0
    for x in product(range(1,N),repeat=4):
        S=membership(tuple(2*y for y in x))
        assert S
        for i in axes:
            assert S<=E[x,i][1] and S<=E[shift(x,i,-1),i][1]
        V+=1
    return dict(planes=planes,cells=len(all_cells),nonempty=len(members),interior_edges=interior,wall_edges=W,
                faces=P,active_vertices=V)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    records={}
    # Check all placements for n=2, and all positions modulo permutations
    # and coordinate reflections for n=3,4.
    for n in (2,3,4):
        b=product(range(n),repeat=4)
        if n>2:
            b=sorted(set(tuple(sorted(min(i,n-1-i) for i in box)) for box in b))
        for t in ['outer','all']+list(b):
            records[str((n,t))]=complex_counts(n,t)
    trials={(2,3,2),(2,4,3),(3,3,2)}
    out={str(t):ticks(*t) for t in sorted(trials)}
    body=json.dumps(dict(homology=records,ticks=out),sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(len(records),'complexes',sum(r['faces'] for r in out.values()),'plaquettes')
    print(out)


if __name__=='__main__':
    main()
