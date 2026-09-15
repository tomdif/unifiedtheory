#!/usr/bin/env python3
"""EXACT root-level quantization condition for the SMEARED 4D
bi-normalized theory.

Root = single point; children = 2-chain (mu=1, gap g1 = 1-eps) and
2-antichain (mu=1, gap g2 = 1).  Double conservation gives THREE real
equations in TWO unknowns (rho1, rho2 >= 0):

    rho1 cos(g1 phi) + rho2 cos(g2 phi) = 1      (Re)
    rho1 sin(g1 phi) + rho2 sin(g2 phi) = 0      (Im)
    rho1^2 + rho2^2 = 1                          (Born)

The 2x2 linear part has determinant sin((g2-g1) phi) = sin(eps phi),
so for sin(eps phi) != 0 it has the UNIQUE solution

    rho1 =  sin(phi) / sin(eps phi)
    rho2 = -sin((1-eps) phi) / sin(eps phi)

and the Born equation becomes a scalar transcendental CONDITION on phi:

    R(phi, eps) = sin^2(phi) + sin^2((1-eps) phi) - sin^2(eps phi) = 0

SHARP LIMIT eps = 1: R = sin^2(phi) + 0 - sin^2(phi) = 0 identically —
the condition degenerates, which is exactly why the sharp 4D root does
NOT quantize the phase (FOUR_D_ACTION_NORMALIZATION.md: "the 2D
root-quantization mechanism has NO 4D analogue").  For eps < 1 the
condition is nontrivial and its solution set is DISCRETE.  This is why
the grid scan returned EXISTS = 0 everywhere: a measure-zero solution
set is invisible to grid membership.

Known degenerate branch: eps*phi = pi/2 + k pi makes sin^2(eps phi) = 1
and (1-eps) phi = phi - pi/2 - k pi, so sin^2((1-eps)phi) = cos^2(phi)
and R == 0 by sin^2 + cos^2 = 1, for EVERY phi.  This branch is an
identity, not a prediction, and is reported separately; positivity
usually kills it.

Reported: all roots in (0, PHIMAX], which satisfy positivity
(rho1, rho2 >= 0), and their behaviour as eps -> 0.
"""
import math, sys
import numpy as np

PHI_GRAV = 4.0 / math.sqrt(6.0)
PHIMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 40.0

def R(phi, eps):
    return (math.sin(phi) ** 2 + math.sin((1 - eps) * phi) ** 2
            - math.sin(eps * phi) ** 2)

def rhos(phi, eps):
    d = math.sin(eps * phi)
    if abs(d) < 1e-13: return None
    return math.sin(phi) / d, -math.sin((1 - eps) * phi) / d

def roots(eps, phimax=PHIMAX, n=400000):
    xs = np.linspace(1e-6, phimax, n)
    vs = np.array([R(x, eps) for x in xs])
    out = []
    for i in range(n - 1):
        a, b = vs[i], vs[i + 1]
        if a == 0.0:
            out.append(xs[i]); continue
        if a * b < 0:
            lo, hi = xs[i], xs[i + 1]
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                if R(lo, eps) * R(mid, eps) <= 0: hi = mid
                else: lo = mid
            out.append(0.5 * (lo + hi))
    return out

def degenerate(phi, eps, tol=1e-7):
    """is eps*phi = pi/2 + k pi (the identity branch)?"""
    t = eps * phi / math.pi - 0.5
    return abs(t - round(t)) < tol

print(f"phi4 = 4/sqrt6 = {PHI_GRAV:.9f}   scan phi in (0,{PHIMAX}]")
print(f"{'eps':>10} {'#roots':>7} {'#positive':>10}   positive-admissible phi "
      f"(non-degenerate branch)")
for eps in [0.045, 0.05, 0.0625, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8,
            0.9, 0.95, 0.99]:
    rs = roots(eps)
    pos, posdeg = [], []
    for r in rs:
        rr = rhos(r, eps)
        if rr is None: continue
        r1, r2 = rr
        if r1 >= -1e-9 and r2 >= -1e-9:
            (posdeg if degenerate(r, eps) else pos).append(r)
    show = "  ".join(f"{p:.5f}" for p in pos[:9]) + (" ..." if len(pos) > 9 else "")
    print(f"{eps:>10.4g} {len(rs):>7} {len(pos):>10}   {show if pos else '(none)'}"
          + (f"   [+{len(posdeg)} degenerate]" if posdeg else ""))

print()
print("=== INVERSE QUESTION: for which eps is phi4 = 4/sqrt6 a root? ===")
f = lambda e: R(PHI_GRAV, e)
sols = []
es = np.linspace(1e-6, 0.999999, 200000)
vs = np.array([f(e) for e in es])
for i in range(len(es) - 1):
    if vs[i] * vs[i + 1] < 0:
        lo, hi = es[i], es[i + 1]
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if f(lo) * f(mid) <= 0: hi = mid
            else: lo = mid
        sols.append(0.5 * (lo + hi))
if not sols:
    print("  no eps in (0,1) makes phi4 a root of the Born condition.")
for e in sols:
    r1, r2 = rhos(PHI_GRAV, e)
    deg = degenerate(PHI_GRAV, e)
    print(f"  eps* = {e:.9f}   rho1 = {r1:+.6f}  rho2 = {r2:+.6f}   "
          f"positive={r1>=-1e-9 and r2>=-1e-9}   degenerate_branch={deg}")
    print(f"      (pi/(2*phi4) = {math.pi/(2*PHI_GRAV):.9f}  "
          f"-> identity branch value)")
