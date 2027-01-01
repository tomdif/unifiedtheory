#!/usr/bin/env python3
"""Exact two-star test for 79 and 343 paths, plus an optional live kernel check."""
import argparse
import ast
from fractions import Fraction as F
from itertools import product, permutations
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/"data/wilson_sym27_kernel_audit.json"
W28 = ROOT/"mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_sym27_0649_and_square_tube.py"


def test(c):
    h = 1-c*c
    sums = []
    for independent in (False,True):
        re = im = mass = F(0)
        n = 0
        for delta in product((-1,0,1),repeat=3):
            legs = tuple((j,v) for j,v in enumerate(delta) if v)
            orders = list(permutations(legs))
            for p in orders:
                for q in orders if independent else (p,):
                    w = F(1,2**(3+len(legs))*len(orders)**(1+int(independent)))
                    n += 1
                    mass += w
                    if not p:
                        re += w
                    else:
                        s,t = p[0][1],q[0][1]
                        re += w*(c*c-s*t*h)
                        im += w*(s+t)*c
        assert mass == 1 and im == 0
        assert n == (343 if independent else 79)
        assert re == ((71*c*c-23)/48 if independent else (7*c*c-3)/4)
        sums.append(re)
    p = (14+34*c)/48
    # Both rules have the same one-end marginal. Check E+18P < 30
    # for both when the flipped polarization is negative.
    action = 24*(2-c-c*c)
    if sums[1] < 0:
        assert (1-(30-action)/216)**2*(p*p+h/64) < p*p
    return dict(c=str(c),mean79=str(sums[0]),mean343=str(sums[1]),
                polar79=1 if sums[0]>0 else -1, polar343=1 if sums[1]>0 else -1,
                energy=str(action))


def live():
    import numpy as np
    # Isolate pure path functions. Do not execute the simulation driver.
    names = {"qmul","shift_coord","get_u_su2","get_ang_u1",
             "transport_27_su2_fast","compute_B_sym27_su2_fast",
             "transport_27_u1_fast","compute_B_sym27_u1_fast"}
    tree = ast.parse(W28.read_text())
    tree.body = [v for v in tree.body if isinstance(v,ast.FunctionDef) and v.name in names]
    assert len(tree.body) == len(names)
    for v in tree.body:
        v.decorator_list = []
    lib = {"math":math}
    exec(compile(tree,str(W28),"exec"),lib)
    assert lib["qmul"](0,1,0,0,0,1,0,0) == (-1,0,0,0)
    print("second component squared =",lib["qmul"](0,1,0,0,0,1,0,0))
    dims = (8,8,8,8,4)
    for c in (F(13,20), F(14,25)):
        angle = np.zeros(dims)
        for x,sign in [(0,1),(2,-1)]:
            for mu in (1,2,3):
                for shift in (0,7):
                    pos = [x,0,0,0,mu]
                    pos[mu] = shift
                    angle[tuple(pos)] = sign*math.acos(float(c))
        field = np.zeros(dims+(4,))
        field[...,0] = np.cos(angle)
        field[...,3] = np.sin(angle)
        B = lib["compute_B_sym27_su2_fast"](field,0,0,0,0,0,
                   np.zeros((3,3,3,4)),np.zeros((3,3,3,4)),False)
        U = lib["compute_B_sym27_u1_fast"](angle,0,0,0,0,0,
                    *(np.zeros((3,3,3)) for j in range(4)))
        assert np.linalg.norm(np.array(B)-[test(c)["polar343"],0,0,0]) < 1.e-12
        assert np.linalg.norm(np.array(U)-[test(c)["polar343"],0]) < 1.e-12
        print("c",c,"expected paired",test(c)["polar79"],"actual SU2",B,"actual U1",U)
    rng = np.random.default_rng(19104)
    field = rng.normal(size=dims+(4,))
    field /= np.linalg.norm(field,axis=-1,keepdims=True)
    def direct(x,mu,independent):
        axes = [j for j in range(4) if j != mu]
        sm = np.zeros(4)
        for delta in product((-1,0,1),repeat=3):
            legs = tuple((j,a) for j,a in zip(axes,delta) if a)
            orders = list(permutations(legs))
            for p in orders:
                for q in orders if independent else (p,):
                    w = 1./(2**(3+len(legs))*len(orders)**(1+int(independent)))
                    v = [1.,0.,0.,0.]
                    z = list(x)
                    for j,t in p+((mu,1),)*2+tuple((j,-a) for j,a in reversed(q)):
                        if t < 0:
                            z[j] = (z[j]-1)%8
                        h = field[tuple(z)+(j,)]
                        v = lib["qmul"](*v,h[0],*(h[1:]*t))
                        if t > 0:
                            z[j] = (z[j]+1)%8
                    sm += w*np.array(v)
        return sm/np.linalg.norm(sm)
    errs = []
    for i in range(12):
        pos = tuple(int(a) for a in rng.integers(4,size=4))
        mu = i%4
        b = lib["compute_B_sym27_su2_fast"](field,*pos,mu,
                   np.zeros((3,3,3,4)),np.zeros((3,3,3,4)),False)
        errs.append([float(np.linalg.norm(direct([2*a for a in pos],mu,ii)-b))
                     for ii in (False,True)])
    print("12 noncommuting samples, maximum error for 79 and 343",np.max(errs,axis=0))
    assert max(a[1] for a in errs) < 1.e-12 and min(a[0] for a in errs) > 1.e-3


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--live",action="store_true")
    parser.add_argument("--write",action="store_true")
    a = parser.parse_args()
    result = [test(F(13,20)),test(F(14,25))]
    if a.write:
        OUT.write_text(json.dumps(result,indent=2)+"\n")
    assert json.loads(OUT.read_text()) == result
    print(result)
    if a.live:
        live()

