#!/usr/bin/env python3
"""Integer checks at a single APE2 flip, with the path test of WILSON_APE2_FLIP.md.
Replay requires only the standard library. New proposals require NumPy and SciPy.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import gzip
import json
from pathlib import Path
from wilson_sym27_flip_local import add, step, clean, boundary, fill, face, O, E

if not __debug__:
    raise RuntimeError("Assertions required")

DATA = Path(__file__).resolve().parents[1]/"data"
REC = DATA/"wilson_ape2_flip.json"
WIT = DATA/"wilson_ape2_flip_witness.json.gz"
N = 10**10


def offset(mu):
    return [(j,s) for j in range(4) if j != mu for s in (-1,1)]


def advance(x, ds):
    for j,s in ds:
        x = step(x,j,0,s)
    return x


def reverse(ds):
    return [(i,-s) for i,s in reversed(ds)]


def spine(ds,mu=0):
    return ds+[(mu,1)]*2+reverse(ds)


def path(x, ds):
    r = Counter()
    for j,s in ds:
        y = step(x,j,0,s)
        r[min(x,y),j] += s
        x = y
    return r


def strip(x, l, m):
    i,j = l[0],m[0]
    assert i != j
    z = advance(x,[q for q in (l,m) if q[1] < 0])
    return z,min(i,j),max(i,j)


def bridge(ds,dt,tiles):
    # Check the oriented fine-chain boundary of the supplied ribbon.
    d = path(O,spine(ds))
    d.subtract(path(O,spine(dt)))
    d = clean(d)
    # A small independent group-word check by replacing paths is given in the note.
    a = Counter()
    for p in tiles:
        f = dict(face(*p,0))
        common = [(e,d[e]*f[e]) for e in d if e in f]
        assert common and len({v for _,v in common}) == 1
        sign = common[0][1]
        assert sign in (-1,1)
        a[p] += sign
        for e,v in f.items():
            d[e] = d.get(e,0)-sign*v
        d = clean(d)
    assert not d and len(a) == len(tiles)
    return tiles


def extension(ds,l):
    return [strip(advance(O,ds+[(0,1)]*h),(0,1),l) for h in (0,1)]


def polar_support():
    inner,outer = [],[]
    for l in offset(0):
        inner.extend(bridge([], [l], extension([],l)))
    for l,m in combinations(offset(0),2):
        if l[0] == m[0]:
            continue
        a = bridge([l],[l,m],extension([l],m))
        b = bridge([l,m],[m,l],[strip(step(O,0,0,i),l,m) for i in [0,2]])
        c = bridge([m,l],[m],extension([m],l))
        outer.extend(a+b+c)
    tiles = inner+outer
    assert len(inner)==12 and len(outer)==72
    assert len(set(tiles)) == 84
    assert len({(tuple(t%4 for t in x),i,j) for x,i,j in tiles}) == 84
    widths = [max(x[i] for x,*_ in tiles)-min(x[i] for x,*_ in tiles)
              for i in range(4)]
    assert max(widths) < 4
    return dict(central=len(inner),detours=len(outer),diameters=widths)


def pin(z,i):
    x = tuple(2*t for t in z)
    r = Counter({e:4*v for e,v in path(x,spine([],i)).items()})
    for l in offset(i):
        r.update(path(x,spine([l],i)))
    return clean(r)


def box():
    dom = [range(-2,5)]+[range(-3,4)]*3
    ed,fa,co = {},[],[]
    for x in product(*dom):
        for i in range(4):
            if x[i]+1 in dom[i]:
                ed[x,i] = len(ed)
        for i,j in combinations(range(4),2):
            if x[i]+1 in dom[i] and x[j]+1 in dom[j]:
                fa.append((x,i,j))
    for x in product(range(-1,3),*([range(-1,2)]*3)):
        for i in range(4):
            if all(e in ed for e in pin(x,i)):
                co.append((x,i))
    return ed,fa,co


def propose():
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import cg, LinearOperator
    ed,fa,co = box()

    def mat(rows):
        a,b,c = [],[],[0]
        for row in rows:
            for e,t in row:
                a.append(float(t))
                b.append(ed[e])
            c.append(len(a))
        return csr_matrix((a,b,c),shape=(len(c)-1,len(ed)))

    d = mat(face(*p,0) for p in fa)
    p = mat(pin(*e).items() for e in co)/10
    alpha = 5.
    H = LinearOperator((len(ed),len(ed)),matvec=lambda v:d.T@(d@v)+alpha*(p.T@(p@v)),
                       dtype=float)
    x,info = cg(H,p[co.index(E)].toarray().ravel(),rtol=1e-11,atol=0,maxiter=800)
    assert info == 0
    c = Counter(dict(zip(fa,np.rint(10*N*(d@x)).astype("int64").tolist())))
    Y = dict(zip(co,np.rint(N*alpha*(p@x)).astype("int64").tolist()))
    r = Counter({E:N})
    r.subtract(Y)
    r = clean(boundary(fill(r,0),0))
    y = Counter({E:N})
    y.subtract(r)
    d0 = Counter()
    for e,t in r.items():
        for f,v in pin(*e).items():
            d0[f] += t*v
    d0.subtract(boundary(c,0))
    c.update(fill(clean(d0),0))
    return [[[list(x),*t,a] for (x,*t),a in sorted(z.items()) if a] for z in (c,y)]


def verify(w):
    assert len(w)==2
    for entries,n in zip(w,[4,3]):
        for row in entries:
            assert len(row)==n and len(row[0])==4
            assert all(type(i)==int for i in row[0]+row[1:])
    c = {(tuple(x),i,j):v for x,i,j,v in w[0]}
    y = {(tuple(x),i):v for x,i,v in w[1]}
    assert all(0<=i<j<4 for _,i,j in c) and all(0<=i<4 for _,i in y)
    lhs = boundary(c,0)
    for e,t in y.items():
        for f,v in pin(*e).items():
            lhs[f] += t*v
    assert clean(lhs) == {e:N*v for e,v in pin(*E).items()}
    for a,wid in [(c,6),(y,3)]:
        for i in range(4):
            vals = [x[i] for x,*_ in a]
            assert max(vals)-min(vals)<=wid

    def fold(z,L):
        r = Counter()
        for (x,*t),v in z.items():
            r[(tuple(a%p for a,p in zip(x,L)),*t)] += v
        return sum(a*a for a in r.values())

    def up(x):
        return (x.numerator*10**10 + x.denominator-1)//x.denominator

    bounds = {}
    for L in product([2,3,4],repeat=4):
        sc = fold(c,[2*t for t in L])
        sy = fold(y,L)
        loss = lambda a: 2*(a*F(sc,100*N*N)+F(sy,N*N))
        assert loss(4) < F(956,1000) and loss(F(122,25)) < 1
        bounds["".join(str(t) for t in L)] = [up(loss(a)) for a in [4,F(122,25)]]
    return dict(faces=len(c),links=len(y),N=N,loss_upper_in_1e10=bounds,
                max_loss_in_1e10=[max(v) for v in zip(*bounds.values())])


def main():
    ap=ArgumentParser()
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    w = propose() if a.generate else json.loads(gzip.decompress(WIT.read_bytes()))
    out = dict(hessian=verify(w),polar=polar_support())
    if a.write:
        if a.generate:
            WIT.write_bytes(gzip.compress(json.dumps(w,separators=(',',':')).encode(),mtime=0))
        REC.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    else:
        assert json.loads(REC.read_text()) == out
    print(out['polar'],out['hessian']['max_loss_in_1e10'])


if __name__=='__main__':
    main()
