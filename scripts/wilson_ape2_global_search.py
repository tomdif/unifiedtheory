#!/usr/bin/env python3
"""Optional discovery tool for wilson_ape2_global.py.

Start with the discrete moves in the shipped witness. Solve the small
relaxation anew on each box, then optimize multipliers for rational supports.
All output goes through the independent standard-library replay.
"""
import argparse
import gzip
import json
import math
import warnings
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

import wilson_ape2_global as ag

PARTITION = [
    (0,5000,[0,10000]),(5000,8750,[0,3000,10000]),
    (8750,11250,[0,3000,10000]),(11250,13125,[0,3000,10000]),
    (13125,14400,[0,5000,10000]),(14400,15750,[0,5000,10000]),
    (15750,16500,[0,5000,10000]),(16500,17500,[0,3750,6250,10000]),
    (17500,18000,[0,5000,10000]),
    (18000,20000,[0,5000,6250,7500,8125,8750,10000])]
LAM = (.6,.7,.8,.85,.9,.95,1.,1.05,1.1,1.2,1.3,1.4,1.5,1.6,1.8,2.,2.25,2.5)


def conic(x,y,z):
    return cp.SOC(x+y, cp.vstack([x-y,2*z]),axis=0)


def arrays(db):
    keys = db.nodes+[None]
    nn = {n:i for i,n in enumerate(keys)}
    cells = {h:i for i,h in enumerate(db.cells)}
    pricing = np.array([float(db.budget[h]) for h in cells])
    p = [h for h in db.ribbons if h != ag.cell(ag.O,1)]
    C = np.array([[db.ribbons[k][h] for h in cells] for k in p+[ag.cell(ag.O,1)]])
    R = np.zeros((len(db.edges),len(cells)))
    P = np.zeros((len(db.edges),len(keys)))
    B = np.zeros((len(db.edges),len(p)))
    a,c = [],[]
    for i,(parent,kids,h,omitted) in enumerate(db.edges):
        a.append(nn[parent])
        c.append(cells[h])
        for n,t in kids.items():
            P[i,nn[n]] = t/10
        for face,t in omitted.items():
            R[i,cells[face]] = t/10
        if h in p:
            B[i,p.index(h)] = 1
    ind = np.flatnonzero(B.sum(axis=1))
    E = sparse.csr_matrix((np.ones(len(ind)),(ind,np.arange(len(ind)))),
                          shape=(len(a),len(ind)))
    return (nn,cells,pricing,C,sparse.csr_matrix(P),R,B,np.array(a),
            np.array(c),ind,E)


def encode(t):
    return int(round(ag.DEN*t))


def supporting_planes(db, arrays, rec):
    L,H,r0,r1,x0,x1 = map(float,ag.parameters(rec))
    nn,cells,pricing,C,P,R,B,a,c,ind,E = arrays
    G = cp.Variable(len(cells),nonneg=True)
    A = cp.Variable(len(cells),nonneg=True)
    Q = cp.Variable(len(nn))
    U = cp.Variable(B.shape[1],nonneg=True)
    r = cp.Variable()
    Z = cp.Variable()
    eta = cp.Variable(len(ind))
    x = cp.Variable()
    S,V,J = (Q[nn[i]] for i in (db.S,db.V,db.J))
    Y = P@Q+E@eta
    F = C@G
    cons = [Q[-1] == -.5, cp.abs(eta) <= B[ind]@U+R[ind]@A,
            r >= r0, r <= r1, x >= x0, x <= x1, cp.square(A) <= G,
            U <= H*(.1*F[:-1] - L**2/480*cp.square(F[:-1])),
            Z <= H**2*(.1*F[-1] - L**2/480*cp.square(F[-1])), Z >= r]
    root = .4*S+.6*V
    if rec["alt"]:
        for rr,xx in ((r1,x0),(r0,x1)):
            cons.append(root >= (1-r)*(xx-.5)+(x-xx)*(1-rr))
        for k in (1,2,4,8,16):
            cons.append((1+1/k)*(Z-r) >= (1-r1)*(1-2*S-2*(1+k)*(1-x)))
    else:
        cons.append(root >= .5*(1-r))
    if L:
        t = cp.Variable(len(a))
        cons += [cp.abs(Q) <= 1/L,conic(G[c],t,Y-Q[a]),
                 conic(4-L*L*G[c],1-t,L*(Y+Q[a]))]
    else:
        cons += [cp.square(Y-Q[a]) <= G[c]]
    v0,v1 = cp.Variable(nonneg=True),cp.Variable(nonneg=True)
    dot = cp.Variable()
    side,end = (G[cells[i]] for i in (db.side,db.end))
    cons += [18*H**2*v0 >= (50-25*(r0+r1))*r+25*r0*r1-20*Z,
             v1 <= end-.25*L**2*cp.square(end), conic(v0,v1,dot)]
    lams = LAM if L else (1.,)
    for lam in lams:
        shift = (lam-1)**2/(lam*L**2) if L else 0.
        cons += [4*side-L**2*cp.square(side)+shift >=
                 lam*v0+v1/lam-2*dot+cp.square(lam*V-J)/lam]
    prob = cp.Problem(cp.Minimize(pricing@G-float(1+ag.EXCESS)*x),cons)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore",message="Solution may be inaccurate.*")
        value = prob.solve(solver="CLARABEL",max_threads=1,tol_gap_abs=1e-8,
                           tol_gap_rel=1e-8,tol_feas=1e-8,verbose=False)
    assert math.isfinite(value)
    aa = np.clip((Y.value-Q.value[a])/np.maximum(G.value[c],1.e-11),-1.e5,1.e5)
    bb = (Y.value+Q.value[a])/(4/L**2-G.value[c]) if L else np.zeros_like(aa)
    kap = min(1., math.sqrt(max(1.e-12,v1.value)/max(1.e-12,v0.value)))
    rec["kappa"] = max(1,encode(kap))
    rec["lambda"] = [encode(l) for l in lams if encode(l) >= rec["kappa"]]
    rec["angles"] = [[encode(f),encode(g)] for f,g in zip(aa,bb)]
    rec["heights"] = [encode(V.value),encode(J.value)]
    rec["roots"] = [max(1,encode(math.sqrt(u))) for u in G.value]
    return value


def multipliers(db, rec):
    bds = ag.bounds(db,rec)
    ids = {v:i for i,v in enumerate(bds)}
    forms = list(ag.rows(db,rec))
    F = ag.objective(db)
    rhs = [-float(r.get(None,0)) for r in forms]
    I,J,V = [],[],[]
    for i,r in enumerate(forms):
        for k,v in r.items():
            if k is not None:
                I.append(i)
                J.append(ids[k])
                V.append(float(v))
    mat = sparse.csr_matrix((V,(I,J)),shape=(len(forms),len(ids)))
    result = linprog([float(F.get(k,0)) for k in ids],
                     A_ub=mat,b_ub=rhs,bounds=[(float(l),float(u)) for l,u in bds.values()],
                     method="highs-ds",options={"primal_feasibility_tolerance":1.e-9,
                                                "dual_feasibility_tolerance":1.e-9})
    assert result.success, result.message
    rec["dual"] = [max(0,int(round(-v*ag.MULT))) for v in result.ineqlin.marginals]
    return result.fun


def generate(moves):
    db = ag.Graph(moves)
    arr = arrays(db)
    boxes = []
    for lo,hi,t in PARTITION:
        for a,b in zip(t,t[1:]):
            rec = {"box":[lo,hi,a,b],"alt":lo >= 18000}
            value = supporting_planes(db,arr,rec)
            lp = multipliers(db,rec)
            print(rec["box"],"conic %.9f supports %.9f"%(value,lp),flush=True)
            exact = ag.replay(db,rec)
            print("exact bound > %.9f"%float(exact-1.e-9),flush=True)
            boxes.append(rec)
    return {"moves":moves,"boxes":boxes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--moves",type=Path)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    if args.moves:
        moves = json.loads(args.moves.read_text())
    else:
        with gzip.open(ag.WITNESS,"rt") as f:
            moves = json.load(f)["moves"]
    witness = generate(moves)
    result = ag.check(witness)
    print(json.dumps(result,indent=2))
    if args.write:
        text = json.dumps(witness,separators=(",",":")).encode()
        ag.WITNESS.write_bytes(gzip.compress(text,compresslevel=9,mtime=0))
        ag.RECORD.write_text(json.dumps(result,indent=2)+"\n")

