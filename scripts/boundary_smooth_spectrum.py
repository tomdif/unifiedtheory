#!/usr/bin/env python3
"""Ordinary, smooth round-collar controls for the negative boundary mode.

All metrics in this computation live on the STANDARD cylinder. No mesh of
an exotic manifold enters. See BOUNDARY_SMOOTH_DISCRIMINATION.md.
"""
import json
import math
import os
from pathlib import Path
for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
from scipy.special import expit

L = 29
V = L * 2*math.pi**2
A = 8*math.sqrt(2)*math.pi
TARGET = -1.25*A/math.sqrt(V)
DATA = Path(__file__).resolve().parents[1]/"data"


def step(z):
    """Smooth ramp and second derivative with respect to z."""
    h = (z >= 1).astype(float)
    dd = np.zeros_like(z)
    ix = (z > 0) & (z < 1)
    t = z[ix]
    a, b = 1/t, 1/(1-t)
    y = expit(b-a)
    h[ix] = y
    dd[ix] = y*(1-y)*((1-2*y)*(b*b+a*a)**2 + 2*(b**3-a**3))
    return h, dd


def profile(t, B):
    assert B >= 1
    u = 1. if B <= 4 else 3/(B-1)
    down = min((B-1)/4, .75)
    r, rr = step((t-1)/u)
    f, ff = step((t-1-5*u)/u)
    l, ll = step(t-7)
    h, hh = step(t-27)
    b = 1 + (B-1)*(r-f) - down*(l-h)
    dd = (B-1)*(rr-ff)/u**2 - down*(ll-hh)
    assert np.all(b >= .25-1.e-12)
    return b, dd


def solve(B, cells, method="weighted", reverse=False):
    """Cell-centered zero-flux scheme and an independent conjugated scheme."""
    n = L*cells
    dx = 1/cells
    t = (np.arange(n)+.5)*dx
    if reverse:
        t = L-t
    b, dd = profile(t, B)
    R = 8-2*b*b-2*dd/b
    if method == "weighted":
        face = np.arange(1,n)*dx
        mid = profile(L-face if reverse else face,B)[0]
        D = R+6*(np.r_[0,mid]+np.r_[mid,0])/(dx*dx*b)
        E = -6*mid/(dx*dx*np.sqrt(b[:-1]*b[1:]))
    elif method == "conjugated":
        # On psi = sqrt(b) f, the extra potential is 3 b''/b - 1.5 (b'/b)^2.
        db = np.gradient(b, dx, edge_order=2)
        D = R+3*dd/b-1.5*(db/b)**2+12/dx**2
        D[[0,-1]] -= 6/dx**2
        E = np.full(n-1,-6/dx**2)
    else:
        raise ValueError(method)
    ev, vectors = eigh_tridiagonal(D, E, select="i", select_range=(0,0),
                                   lapack_driver="stebz", check_finite=True)
    x = vectors[:,0]
    eig = float(ev[0])
    error = D*x-eig*x
    error[:-1] += E*x[1:]
    error[1:] += E*x[:-1]
    # In unit collars b is 1. The cell-centered constant boundary channel
    # has squared coefficient approaching psi(boundary)^2.
    return dict(B=float(B), cells_per_unit=cells, eigenvalue=eig,
                scaled=eig*math.sqrt(V), volume=float(b.sum()*dx*2*math.pi**2),
                min_scalar=float(R.min()), solver_residual=float(np.linalg.norm(error)),
                left_weight=float(x[0]**2/dx), right_weight=float(x[-1]**2/dx))


def main():
    rows = []
    for B in (1.,2.,3.,4.,6.,10.):
        for k in (45,90,180,360,720):  # endpoints also aligned for widths 3/5 and 1/3
            m = solve(B,k)
            z = solve(B,k,"conjugated")
            m["conjugated_eigenvalue"] = z["eigenvalue"]
            assert abs(m["volume"]-V) < 1.e-5
            assert m["solver_residual"] < 1.e-6
            if B == 1:
                assert abs(m["eigenvalue"]-6) < 2.e-8
                assert abs(m["left_weight"]-1/L) < 1.e-8
            if B >= 4:
                u = 3/(B-1)
                bound = 8-2*B**2+6*math.pi**2/(4*u)**2
                m["analytic_upper"] = bound
                if k >= 128:
                    assert m["eigenvalue"] < bound
            rows.append(m)
    # Target uses a dimensionless value inside the forbidden range for
    # a round product. This is not an observed eigenvalue on an exotic core.
    tuned = []
    for k in (64,128,256,512):
        B = brentq(lambda b: solve(b,k)["eigenvalue"]-TARGET,1.,4., xtol=1.e-10)
        m = solve(B,k)
        m["fine_test"] = solve(B,2*k)["eigenvalue"]
        m["cross_test"] = solve(B,2*k,"conjugated")["eigenvalue"]
        tuned.append(m)
    assert abs(tuned[-1]["cross_test"]-TARGET) < 2.e-4
    left, right = solve(4.,256), solve(4.,256,reverse=True)
    assert abs(left["eigenvalue"]-right["eigenvalue"]) < 1.e-7
    assert abs(left["left_weight"]-right["right_weight"]) < 1.e-6
    return dict(geometry="ordinary Berger cylinder", length=L, volume=V,
                conditional_exotic_ceiling=-A/math.sqrt(V), target=TARGET,
                grid=rows, tuned=tuned, reflection=dict(original=left, reflected=right))


if __name__ == "__main__":
    obj = main()
    (DATA/"boundary_smooth_spectrum.json").write_text(json.dumps(obj,indent=2,allow_nan=False)+"\n")
    for row in obj["grid"][4::5]:
        print(row["B"],row["eigenvalue"],row["conjugated_eigenvalue"])
    print(obj["tuned"][-1])
