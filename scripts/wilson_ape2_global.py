#!/usr/bin/env python3
"""Check the APE2 global flip witness with the Python standard library.

See WILSON_APE2_GLOBAL.md for the inequalities. Neither discovery optimization
nor its path indexing is trusted. All coefficients in the replay are rational.
"""
import gzip
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

DATA = Path(__file__).resolve().parents[1] / "data"
WITNESS = DATA / "wilson_ape2_global_witness.json.gz"
RECORD = DATA / "wilson_ape2_global.json"
ALPHA = F(161, 40)
EXCESS = F(1, 1000)
DEN = 10**8
MULT = 10**16
O = (0, 0, 0, 0)
AXES = (1, 2, 3, 4)
DIRECTIONS = AXES + (-1, -2, -3, -4)
GROUP = [tuple(i*j for i,j in zip((1,)+p, signs))
         for p in permutations((2,3,4)) for signs in product((1,-1),repeat=4)]
assert len(set(GROUP)) == 96


def go(x, steps):
    y = list(x)
    for i in steps:
        assert i in DIRECTIONS
        y[abs(i)-1] += 1 if i > 0 else -1
    return tuple(y)


def act(x, g):
    y = [0]*4
    for i, a in enumerate(g):
        y[abs(a)-1] = x[i] if a > 0 else -x[i]
    return tuple(y)


def centered(x):
    return (x[0]-1,)+x[1:]


def node(x, steps):
    assert all(a % 2 == 0 for a in x+go(x,steps))
    path = []
    for a in steps:
        if path and path[-1] == -a:
            path.pop()
        else:
            path.append(a)
    if not path:
        return None
    assert len(path) <= 10
    return canonical_path(centered(x), tuple(path))


@lru_cache(None)
def canonical_path(x, path):
    y = go(x, path)
    def image(g):
        p = tuple(g[i-1] if i > 0 else -g[-i-1] for i in path)
        if g[0] < 0:
            return (act(y,g),tuple(-i for i in reversed(p)))
        return (act(x,g),p)
    return min(map(image, GROUP))


@lru_cache(None)
def orbit(index):
    # Unoriented face or pin. Coordinates are twice the displacement of the
    # center from (1,0,0,0). The directions alone determine its shape.
    x, axes = index
    return frozenset((act(x,g),tuple(sorted(abs(g[i-1]) for i in axes)))
                     for g in GROUP)


def cell(x, a, b=None):
    assert b is None or abs(a) != abs(b)
    dirs = (a,a) if b is None else (a,b)
    mid = tuple(i+j for i,j in zip(centered(x), centered(go(x,dirs))))
    return min(orbit((mid, tuple(sorted(set(map(abs,dirs)))))))


def transverse(a):
    return tuple(i for i in DIRECTIONS if abs(i) != abs(a))


def squares(x, a, b):
    return [cell(y,a,b) for y in (x, go(x,(a,)))]


def strips(x, a):
    return Counter(face for b in transverse(a) for face in squares(x,a,b))


def path_move(entry, ribbons):
    x, path, kind, k = entry[:4]
    x, path = tuple(x), tuple(path)
    assert len(x) == 4 and all(v % 2 == 0 for v in x)
    assert kind in (1,2,3,4) and 0 <= k <= len(path)
    start = go(x,path[:k])
    before = Counter()
    missing = Counter()
    if kind == 1:
        # The given point is the starting point after insertion. In case of
        # prepending, undo the shift to recover the parent path.
        assert k in (0,len(path)) and len(entry) == 6
        a, omit = entry[4:]
        assert all(v % 2 == 0 for v in start)
        assert len(omit) == len(set(omit)) and set(omit) <= set(transverse(a))
        price = cell(start,a)
        assert price != cell(O,1)
        parent = node(go(x,(a,a)) if k == 0 else x,path)
        ribbon = strips(start,a)
        assert ribbon == ribbons.setdefault(price, ribbon)
        def child(q):
            return node(x,path[:k]+q+path[k:])
        before[child((a,a))] += 4+len(omit)
        for b in transverse(a):
            if b in omit:
                missing.update(squares(start,a,b))
            else:
                before[child((b,a,a,-b))] += 1
    else:
        assert k+kind <= len(path) and len(entry) == 4
        parent = node(x,path)
        a,b = path[k:k+2]
        price = cell(start,a,b)
        cycle = (a,b,-a,-b)
        assert path[k:k+kind] == cycle[:kind]
        replacement = tuple(-i for i in reversed(cycle[kind:]))
        before[node(x,path[:k]+replacement+path[k+kind:])] += 10
    assert sum(before.values()) == 10
    return parent, before, price, missing


def multiplicities(cells, minima=(2,3,3,3)):
    # Test all possible identifications. For larger periods every coordinate
    # lies in a shorter interval than the period, so period four suffices.
    lifts = {v: h for h in cells for v in orbit(h)}
    assert sum(len(orbit(h)) for h in cells) == len(lifts)
    assert all(max(abs(w) for w in x) <= 6 for x, axes in lifts)
    assert cell(O,1) not in cells
    def fold(v, periods):
        x, axes = v
        return tuple(a % (4*L) for a,L in zip(x,periods)), axes
    max_count = Counter()
    for periods in product(*(range(L,5) for L in minima)):
        counts = Counter(fold(v,periods) for v in lifts)
        assert not counts[fold(cell(O,1),periods)]
        for v,h in lifts.items():
            max_count[h] = max(max_count[h],counts[fold(v,periods)])
    return max_count


class Graph:
    def __init__(self, moves):
        self.ribbons = {cell(O,1):strips(O,1)}
        self.edges = [path_move(e,self.ribbons) for e in moves]
        self.S = node(O,(1,1))
        self.V = node(O,(2,1,1,-2))
        self.J = node(O,(2,3,1,1,-3,-2))
        self.side = cell(go(O,(2,)),1,3)
        self.end = cell(O,2,3)
        nodes = {self.S,self.V,self.J}
        costs = {self.side,self.end}
        for parent, kids, h, omitted in self.edges:
            nodes.add(parent)
            nodes.update(kids)
            costs.add(h)
            costs.update(omitted)
        for ribbon in self.ribbons.values():
            costs.update(ribbon)
        self.nodes = sorted(nodes-{None})
        self.cells = sorted(costs)
        self.counts = multiplicities(self.cells)
        self.budget = {h:F(len(orbit(h)),self.counts[h]) /
                       (1 if len(h[1]) == 1 else ALPHA) for h in self.cells}
        self.q = {n:Form({("Q",n):F(1)}) for n in self.nodes}
        self.q[None] = Form({None:-F(1,2)})
        self.g = {h:Form({("G",h):F(1)}) for h in self.cells}
        # Each individual face changes the scaled projection by <3.
        # A genuine pin followed by a chosen path costs <16, using its entire
        # strip. This bounds Q also when the d interval touches zero.
        dist = {None:0}
        while True:
            old = dist.copy()
            for a,kids,h,_ in self.edges:
                step = 16 if len(h[1]) == 1 else 3
                for b in kids:
                    for src,dst in ((a,b),(b,a)):
                        if src in dist and dist[src]+step < dist.get(dst,10**9):
                            dist[dst] = dist[src]+step
            if old == dist:
                break
        assert set(dist) == set(self.q)
        self.reach = max(dist.values())
        assert self.reach+1 <= 200



class Form(dict):
    """Affine forms, with None for the constant term."""
    def __add__(self, other):
        out = Form(self)
        if not isinstance(other,Form):
            other = {None:other}
        for k,z in other.items():
            out[k] = out.get(k,0)+z
        return out

    __radd__ = __add__

    def __mul__(self, scalar):
        return Form({k:u*scalar for k,u in self.items()})

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __truediv__(self, scalar):
        return self*(F(1)/scalar)


def tangent(y, u):
    return 2*u*y-u*u


def combination(weights, values):
    return sum((v*values[i] for i,v in weights.items()),Form())


def parameters(rec):
    low, high, r0, r1 = (F(i,10000) for i in rec["box"])
    assert 0 <= low < high <= 2 and 0 <= r0 < r1 <= 1
    if rec["alt"]:
        return F(2), F(2), r0, r1, low**2/4, high**2/4
    return low, high, r0, r1, F(1), F(1)


def bounds(db, rec):
    L,H,r0,r1,x0,x1 = parameters(rec)
    out = {"r":(r0,r1),"x":(x0,x1)}
    for h in db.cells:
        out["G",h] = (F(0),(1+EXCESS)/db.budget[h])
    limit = 1/L if L else F(200)
    for n in db.nodes:
        out["Q",n] = (-limit,limit)
    return out


def objective(db):
    return combination(db.budget,db.g)-Form({"x":1+EXCESS})


def rows(db, rec):
    """All returned forms must be nonpositive. See the note for derivations."""
    L,H,r0,r1,x0,x1 = parameters(rec)
    r, x = Form({"r":F(1)}), Form({"x":F(1)})
    G, Q = db.g, db.q
    assert len(rec["roots"]) == len(db.cells)
    u = {h:F(i,DEN) for h,i in zip(db.cells,rec["roots"])}
    assert min(u.values()) > 0
    g0 = {h:y*y for h,y in u.items()}
    chords = {h:(G[h]+g0[h])/(2*y) for h,y in u.items()}
    radial = {}
    for h, strip in db.ribbons.items():
        y = combination(strip,G)
        z = sum(c*g0[k] for k,c in strip.items())
        radial[h] = H*(y/10-L**2*tangent(y,z)/480)
    Z = H*radial[cell(O,1)]
    assert len(rec["angles"]) == len(db.edges)
    for (parent,kids,h,omitted),(ia,ib) in zip(db.edges,rec["angles"]):
        a,b = F(ia,DEN), F(ib,DEN)
        assert L or not b
        f,g = a+b,b-a
        cost = F(1,2)+(2*b*b/L**2 if L else 0)+(a*a-b*b)*G[h]/2
        if len(h[1]) == 1:
            cost += abs(f)*(radial[h]+combination(omitted,chords)/10)
        yield f*combination(kids,Q)/10+g*Q[parent]-cost
    yield r-Z
    S,V,J = Q[db.S],Q[db.V],Q[db.J]
    root = (2*S+3*V)/5
    if rec["alt"]:
        for rr,xx in ((r1,x0),(r0,x1)):
            yield (1-r)*(xx-F(1,2))+(x-xx)*(1-rr)-root
        for k in map(F,(1,2,4,8,16)):
            yield (1-r1)*(1-2*S-2*(1+k)*(1-x))-(1+1/k)*(Z-r)
    else:
        yield (1-r)/2-root
    w = ((50-25*(r0+r1))*r+25*r0*r1-20*Z)/(18*H**2)
    side,end = db.side,db.end
    y1,y2 = G[side],G[end]
    w1 = y2-L**2*tangent(y2,g0[end])/4
    kappa = F(rec["kappa"],DEN)
    v,j = (F(i,DEN) for i in rec["heights"])
    assert kappa > 0
    for raw in rec["lambda"]:
        lam = F(raw,DEN)
        assert lam >= kappa and (L or lam == 1)
        shift = (lam-1)**2/(lam*L**2) if L else 0
        yield ((lam-kappa)*w+(1/lam-1/kappa)*w1
               + tangent(lam*V-J,lam*v-j)/lam
               - 4*y1 + L**2*tangent(y1,g0[side])-shift)


def replay(db, rec):
    b = bounds(db,rec)
    inequalities = list(rows(db,rec))
    assert len(rec["dual"]) == len(inequalities)
    total = objective(db)
    for raw, row in zip(rec["dual"],inequalities):
        assert type(raw) is int and raw >= 0
        weight = F(raw,MULT)
        if weight:
            for key, value in row.items():
                total[key] = total.get(key,0)+weight*value
    lower = total.pop(None,F(0))
    for key, coefficient in total.items():
        lo,hi = b[key]
        lower += coefficient*(lo if coefficient >= 0 else hi)
    assert isinstance(lower,F) and lower > 0, (rec["box"],float(lower))
    return lower


def coverage(records):
    limits = {0,20000}
    for item in records:
        parameters(item)
        limits.update(item["box"][:2])
    xx = sorted(limits)
    for u,v in zip(xx,xx[1:]):
        cols = sorted((a,b) for lo,hi,a,b in (item["box"] for item in records)
                      if lo <= u and v <= hi)
        last = 0
        for a,b in cols:
            assert a == last, (u,v,cols)
            last = b
        assert last == 10000


def check(witness):
    db = Graph(witness["moves"])
    certs = witness["boxes"]
    coverage(certs)
    results = [replay(db,s) for s in certs]
    return {"alpha":str(ALPHA),"strict_excess":str(EXCESS),
            "min_coarse_periods":[2,3,3,3],
            "path_orbits":len(db.nodes),"projection_radius":db.reach,
            "elementary_moves":sum(1 for m in witness["moves"] if m[2] != 1),
            "pin_insertions":sum(1 for m in witness["moves"] if m[2] == 1),
            "pin_orbits":sum(1 for h in db.cells if len(h[1]) == 1),
            "plaquette_orbits":sum(1 for h in db.cells if len(h[1]) == 2),
            "lift_multiplicity_histogram":{str(t):sum(db.counts[h] == t for h in db.cells)
                                           for t in sorted(set(db.counts.values()))},
            "boxes":len(certs),
            "floor_1e9_residual":[int(v*10**9) for v in results],
            "minimum_floor_1e9_residual":int(min(results)*10**9)}


if __name__ == "__main__":
    with gzip.open(WITNESS,"rt") as stream:
        answer = check(json.load(stream))
    assert answer == json.loads(RECORD.read_text())
    print(json.dumps(answer,indent=2))

