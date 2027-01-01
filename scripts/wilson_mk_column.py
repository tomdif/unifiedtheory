#!/usr/bin/env python3
"""Integer certificates for the open Wilson time-column comparison.

The sparse and dense solvers propose weights only. Every accepted comparison
is checked as an integer inequality, including on the deleted leg graph.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from flint import arb as A, ctx
import numpy as np
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import splu

from wilson_star_gap import PLANE, qvector, tube, check

UNIT = 10**10
SCALE = 10**26
SITE = 81920


def constants(beta):
    b = Q(beta)
    g = b/4
    t = 10*b*b/(8+26*b*b)
    check(25*b*b < 8 and 0 < t < Q(3,20), 'field and tangent range')
    d = 25*b**4/(12*(8+26*b*b)) * (1 + t/(3*(1-t)))
    check(4*d < 1 and 6*g < 1, 'variance and inversion')
    C = int(UNIT*(g*g-d/4))
    check(0 < C and UNIT*g == int(UNIT*g), 'integer constants')
    for q in range(1,5):
        center = ((6-q)*g + 5*q*g*g)/(1-q*d/4)
        check(max(center, 5*g+g*center, 6*g) < 1, 'joint star iteration')
    return int(g*UNIT), C


def solve_column(neighbors, base, a, l, stars, g, cost):
    # A supersolution for one exterior perturbation at a, with leg l deleted.
    q = qvector(neighbors, a, l, stars)
    n = len(neighbors)
    d = [UNIT+cost*int(t) for t in q]
    matrix = base.copy()
    matrix.data[matrix.indptr[l]:matrix.indptr[l+1]] = 0
    matrix.setdiag(np.array(d, dtype=float))
    lu = splu(matrix)
    rows = [tuple(map(int, line)) for line in neighbors]

    def deficits(v):
        out = [g*sum(v[j] for j in row) - di*y
               for row, di, y in zip(rows, d, v)]
        out[a] += SCALE*g
        out[l] = 0
        return out

    rhs = np.zeros(n)
    rhs[a] = float(SCALE*g)
    x = list(map(round, lu.solve(rhs)))
    x[l] = 0
    correction = lu.solve(np.array(deficits(x), dtype=float))
    x = [max(0, v+round(c)) for v,c in zip(x,correction)]
    x[l] = 0
    margin = UNIT-6*g
    shift = (max(deficits(x))+margin-1)//margin
    x = [v+shift for v in x]
    x[l] = 0
    check(min(x) >= 0 and max(deficits(x)) == 0, 'deleted column supersolution')
    # Sum over the six legs at a level. Divide by three spatial axes.
    return [3*x[-2]]+[sum(x[i:i+6]) for i in range(0,n-2,6)]+[3*x[-1]]

def comparison(L, pins, g, cost):
    k = L-1
    _, _, adj, faces = tube(k)
    n = len(adj)
    check(len(faces) == 24*k+6*(k-1)+24, 'tube incidence')
    base = csc_matrix((np.full(6*n, -float(g)),
                       (np.repeat(np.arange(n), 6), np.ravel(adj))), shape=(n,n))

    def column(a, l, pattern, count):
        check(l in adj[a], 'deletion')
        x = solve_column(adj,base,a,l,pattern,g,cost)
        return [count*v for v in x]

    cols = [column(0,n-2,(),6)]
    for j in range(k):
        pattern = PLANE if 6 <= j < k-6 else ()
        cols.append(column(6*j,6*j+2,pattern,24))
    cols.append(column(6*(k-1),n-1,(),6))
    # Unknowns at the two outward time links and each interior spatial layer.
    # A boundary face contributes once from each of its two exterior links.
    H = [[-x for x in row] for row in zip(*cols)]
    for i,row in enumerate(H):
        row[i] += (3 if i in (0,L) else 6)*SCALE
    rhs = [SCALE*(u*pins[0]+v*pins[1]) for u,v in zip(cols[0],cols[-1])]
    def residual(w):
        return [r-sum(v*y for v,y in zip(row,w)) for r,row in zip(rhs,H)]
    M = np.array(H,dtype=float)
    goal = [v+SCALE*10**5 for v in rhs]
    w = list(map(round, np.linalg.solve(M, np.array(goal,dtype=float))))
    for _ in range(2):
        err = [v+SCALE*10**5 for v in residual(w)]
        delta = np.linalg.solve(M,np.array(err,dtype=float))
        w = [v+round(d) for v,d in zip(w,delta)]
    check(min(w)>0 and max(residual(w))<0, 'strict slab supersolution')
    return w


def row(beta, w, left, middle, gap, target):
    g,cost = constants(beta)
    x = comparison(w, (0,1), g, cost)
    y = comparison(2*w, (1,1), g, cost)
    check(Q(2*x[0]+x[1],SCALE) <= Q(left), 'staple bound')
    check(Q(y[w],SCALE) <= Q(middle), 'midpoint bound')
    check(A(middle)*(w*A(gap)).cosh() < 1, 'exponential rate')
    # On the retained time lattice, sum the two geometric envelopes from the pin.
    m = 40960 // w
    check(m >= 4 and m*w == 40960, 'ring period')
    p = Q(middle)
    r = Q(501,1000)*p
    check(0 < r < 1 and p*(r+1/r) < 2 and r+r**(m-1) < Q(502,1000)*p,
          'conditional comparison on the decimated ring')
    V = SITE**3
    check(2*(1-Q(V-1,3*V)) < Q(1334,1000), 'random spanning tree')
    price = 3*A('1.334')*A('0.502')*A(beta)*V*A(left)*A(middle)
    check(price < A(target) and A(target)+A('0.012') <
          A({64:'0.600',128:'0.540',256:'0.500'}[w]), 'window budget')
    return dict(beta=beta, ticks=w, g_numerator=g, correction_numerator=cost,
                boundary_weight=left, midpoint_weight=middle,
                gap=gap, signed_log_upper=target,
                signed_log_upper_1e9=int((price*10**9).upper().ceil().unique_fmpz()),
                deleted_systems=3*w+2)


def run(bits):
    ctx.prec=bits
    plans = [('0.431',64,'5.90e-8','1.70e-8','0.290','0.48'),
             ('0.4348',128,'5.24e-8','9.90e-9','0.149','0.26'),
             ('0.4358',256,'2.08e-7','2.91e-9','0.079','0.30')]
    return dict(rows=[row(*p) for p in plans], unit=UNIT, scale=SCALE,
                spatial_side=SITE, path_inputs=False)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,choices=(160,256),default=160)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    body=json.dumps(run(args.bits),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1]/'data/wilson_mk_column.json').write_text(body)
    print(body,end='')
