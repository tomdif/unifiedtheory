#!/usr/bin/env python3
"""Integer dual certificates for the Hessian at one flipped sym27 target.

No eigensolver or floating point is used in verification. --generate needs
NumPy and SciPy and proposes new integers, which are then checked.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Assertions required")

ROOT = Path(__file__).resolve().parents[1] / "data"
WITNESS = ROOT / "wilson_sym27_flip_witness.json.gz"
RECORD = ROOT / "wilson_sym27_flip_local.json"
SCALE = 10**10
O = (0, 0, 0, 0)
E = (O, 0)
# domain, squared linear bound tested at alpha
TESTS = [("box3x3", "18.3"), ("torus2", "22.35"), ("torus3", "18.5")]


def add(x, y, N):
    return tuple((a+b) % N if N else a+b for a, b in zip(x, y))


def step(x, i, N, n=1):
    return x[:i] + (((x[i]+n) % N) if N else x[i]+n,) + x[i+1:]


def at(x, i, v):
    return x[:i]+(v,)+x[i+1:]


def stencil(mu):
    """384 times the oriented 79-path average."""
    tr = [j for j in range(4) if j != mu]
    row, total, count = Counter(), 0, 0
    for delta in product((-1, 0, 1), repeat=3):
        legs = [(j, s) for j, s in zip(tr, delta) if s]
        weight = (6 // factorial(len(legs))) * 2**(3-len(legs))
        for p in permutations(legs):
            total += weight
            count += 1
            x = O
            for i, sign in p+((mu, 1),)*2+tuple((j, -s) for j, s in p[::-1]):
                y = step(x, i, 0, sign)
                row[min(x, y), i] += sign*weight
                x = y
            assert x == step(O, mu, 0, 2)
    assert count == 79 and total == 384
    return {e: a for e, a in row.items() if a}


ST = [stencil(i) for i in range(4)]


def clean(c):
    return {k: v for k, v in c.items() if v}


def prow(x, mu, N):
    row = Counter()
    z = tuple(2*t for t in x)
    for (y, j), a in ST[mu].items():
        row[add(z, y, N), j] += a
    return clean(row)


def face(x, i, j, N):
    return (((x, i), 1), ((step(x, i, N), j), 1),
            ((step(x, j, N), i), -1), ((x, j), -1))


def boundary(c, N):
    r = Counter()
    for (x, i, j), a in c.items():
        for e, v in face(x, i, j, N):
            r[e] += a*v
    return r


def fill(c, N):
    """Integer proposal only. The eventual boundary is verified separately."""
    h = Counter()
    for i in range(4):
        r = Counter()
        for (x, j), a in c.items():
            if not a:
                continue
            if i != j:
                r[at(x, i, 0), j] += a
                for t in range(min(0, x[i]), max(0, x[i])):
                    h[at(x, i, t), min(i,j), max(i,j)] += (
                        a * (1 if i < j else -1) * (1 if x[i] >= 0 else -1))
            elif N and x[i] == N-1:
                for t in range(N):
                    r[at(x, i, t), i] += a
        c = r
    return h


def cells(label):
    if label.startswith("torus"):
        N = 2*int(label[5:])
        dom = [range(N)]*4
    else:
        N = 0
        u, v = map(int, label[3:].split("x"))
        dom = [range(1-u, 2+u)]+[range(-v, v+1)]*3
    ed, fa, co = {}, [], []
    for x in product(*dom):
        for i in range(4):
            if N or x[i]+1 in dom[i]:
                ed[x,i] = len(ed)
        for i, j in combinations(range(4), 2):
            if N or (x[i]+1 in dom[i] and x[j]+1 in dom[j]):
                fa.append((x, i, j))
    for x in product(*[[a//2 for a in d if a%2 == 0] for d in dom]):
        for i in range(4):
            if N or all(e in ed for e in prow(x, i, N)):
                co.append((x, i))
    assert E in co
    return N, ed, fa, co


def propose(info, alpha):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import LinearOperator, cg
    N, ed, fa, co = info
    def matrix(rows, n):
        a, col, ptr = [], [], [0]
        for row in rows:
            for e, wt in row:
                col.append(ed[e])
                a.append(float(wt))
            ptr.append(len(a))
        return csr_matrix((a,col,ptr), shape=(n,len(ed)))
    d = matrix((face(*p,N) for p in fa),len(fa))
    P = matrix((prow(*e,N).items() for e in co),len(co)) / 384
    def mv(x):
        return d.T@(d@x) + P.T@(float(alpha)*(P@x))
    sol, flag = cg(LinearOperator((len(ed),len(ed)),matvec=mv,dtype=float),
                   P[co.index(E),:].toarray().ravel(),rtol=2e-11,atol=0,maxiter=800)
    assert flag == 0
    return [np.rint(SCALE*384*(d@sol)).astype("int64").tolist(),
            np.rint(SCALE*float(alpha)*(P@sol)).astype("int64").tolist()]


def upper(v, n=10**10):
    return (v.numerator*n + v.denominator-1)//v.denominator


def folded_costs(c, y):
    # A diameter of six on the fine lattice and at most three on
    # the coarse lattice makes 4 stand for every period at least 4.
    for chain, limit in [(c,6), (y,3)]:
        for i in range(4):
            coords = [k[0][i] for k in chain]
            assert max(coords)-min(coords) <= limit
    def norm(chain, periods):
        r = Counter()
        for (x,*typ),v in chain.items():
            r[(tuple(t%p for t,p in zip(x,periods)), *typ)] += v
        return sum(a*a for a in r.values())
    costs = {}
    for L in product((2,3,4),repeat=4):
        sc = norm(c,[2*l for l in L])
        sy = norm(y,L)
        def loss(a):
            return 2*(a*F(sc,(384*SCALE)**2) + F(sy,SCALE**2))
        assert loss(F(183,10)) < 1
        costs[''.join(map(str,L))] = (upper(loss(18)),upper(loss(F(183,10))))
    return costs


def verify(label, alpha, info, vec):
    N, ed, fa, co = info
    C, Y = vec
    assert len(C) == len(fa) and len(Y) == len(co)
    assert all(type(t) == int for row in vec for t in row)
    # Replace e-y by a coarse boundary, then repair the fine residual.
    r = Counter({E:SCALE})
    r.subtract(dict(zip(co,Y)))
    r = clean(boundary(fill(r,N//2),N//2))
    y = Counter({E:SCALE})
    y.subtract(r)
    y = clean(y)
    fine = Counter()
    for e, a in r.items():
        for f, t in prow(*e,N).items():
            fine[f] += a*t
    c = Counter(dict(zip(fa,C)))
    rem = fine.copy()
    rem.subtract(boundary(c,N))
    c.update(fill(clean(rem),N))
    c = clean(c)
    # These are the only identities used beyond the cost and support.
    assert clean(boundary(c,N)) == clean(fine)
    assert set(y) <= set(co) and set(c) <= set(fa)
    assert all(f in ed for e in y for f in prow(*e,N))
    sc = sum(t*t for t in c.values())
    sy = sum(t*t for t in y.values())
    assert sc > 0
    def loss(a):
        return 2*(a*F(sc,(384*SCALE)**2) + F(sy,SCALE**2))
    assert loss(alpha) < 1
    record = dict(geometry=label, faces=len(c), links=len(y),
                alpha_num=alpha.numerator, alpha_den=alpha.denominator,
                face_norm_numerator=sc, pin_norm_numerator=sy,
                loss_upper_in_1e10=upper(loss(alpha)),
                loss_at_18_upper_in_1e10=upper(loss(18)))
    if label == 'box3x3':
        record['all_folds_upper_in_1e10'] = folded_costs(c,y)
    return record


def main():
    ap = ArgumentParser()
    ap.add_argument("--generate",action="store_true")
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    witness = {} if args.generate else json.loads(gzip.decompress(WITNESS.read_bytes()))
    results = []
    for label, a in TESTS:
        info = cells(label)
        if args.generate:
            witness[label] = propose(info,F(a))
        results.append(verify(label,F(a),info,witness[label]))
    if args.generate and args.write:
        s = json.dumps(witness,sort_keys=True,separators=(",",":"))
        WITNESS.write_bytes(gzip.compress(s.encode(),mtime=0))
    out = json.dumps(dict(scale=SCALE,certificates=results),indent=2,sort_keys=True)+"\n"
    if args.write:
        RECORD.write_text(out)
    print(out,end="")


if __name__ == "__main__":
    main()
