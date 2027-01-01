#!/usr/bin/env python3
"""Arithmetic and two-state transfer tests for WILSON_CLOCK_CURVATURE.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import factorial
from pathlib import Path

from flint import arb as A, ctx

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_clock_curvature.json"
DEN = 10**8
PANELS = 256


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def arithmetic():
    check(sum(Q(8, 3)**i/factorial(i) for i in range(9)) > Q(784, 55), "log cap")
    check(Q(8, 3)*Q(1, 12) == Q(2, 9), "covariance threshold")
    check(Q(2, 9)/(1-Q(14, 28)) == Q(4, 9), "absorption threshold")
    check(13*Q(2, 117)/(1-Q(7, 14)) == Q(4, 9), "energy threshold")
    check(1+Q(1, 55)-Q(2, 28) == Q(729, 770), "bulk coefficient")
    # Test coefficients individually. At each j check every possible contributing
    # earlier side, including exactly the level m where the enlargement starts.
    count = 0
    for ratio in (15, 16, 28, 64):
        for j in range(12, 81):
            aspect = Q(1, j**3)
            for i in range(5, j):
                t = ratio * aspect * 2**(j-i)
                check(t >= Q(1, i**3), "time domain")
                direct = Q(45) if t >= 2 else (3 if t >= 1 else 0) + 7*(2*t+1/t)
                bound = 45*aspect + Q(7, ratio*2**(j-i))
                check(direct*aspect <= bound, "history coefficient")
                count += 1
    histories = []
    for j in (64, 128, 256, 512):
        near = sum(Q(j, i*2**(j-i)) for i in range(1, j))
        far = Q(90, j*j)*sum(Q(1, i) for i in range(1, j))
        check(near/2 + far < Q(2, 3), "contraction")
        histories.append(dict(j=j, row_sum=round(float(near/2 + far), 8)))
    return dict(histories=histories, coefficient_checks=count, threshold="2/9",
                energy_threshold="2/117", bulk_coefficient="729/770")


def upper(a):
    return int((a*DEN).upper().ceil().unique_fmpz())


def longer_box():
    # Scale g(s)=1. Saturate the interpolation at 3s/2 and vary the
    # nonnegative last value and the slack at the middle time.
    trials = 0
    for m in (1, 55, 56, 64, 128):
        for i in range(61):
            last = Q(i, 180)
            for j in range(33):
                middle = (Q(4, 9)+last/3)*j/32
                lhs = m-2*(m-1)*middle + m*last
                bound = Q(m+8, 9) + Q(m+2, 3)*last
                check(lhs >= bound, "long-box interpolation")
                if j == 32:
                    check(lhs == bound, "sharp algebra")
                trials += 1
        if m > 55:
            check(Q(4*(m-55), 81)/(Q(m+8, 9)-7) == Q(4, 9), "long absorption")
    check(sum(Q(8, 27)**i/factorial(i) for i in range(5)) > Q(4, 3),
          "log cap at factor two")
    return dict(interpolation_trials=trials, threshold_at_64="4/9")


def local_clock():
    check((Q(121, 64)+Q(19, 8)+1+Q(121, 128))/4 == Q(795, 512),
          "mixed-box cost")
    check(Q(795, 512)*Q(128, 265) == Q(3, 4), "growth cost")
    check(Q(45, 32)*Q(128, 265) == Q(36, 53), "one-step energy")
    checks = 0
    thresholds = []
    for r in (2, 3, 4, 7, 8, 28):
        a = 1-Q(2, r**3)+Q(1, (2*r-1)**3)
        gain = Q(2*r-3, 2*r-1)**2
        check(gain == 1-2*Q(2*r-2, 2*r-1)*Q(2, 2*r-1), "chord")
        control = 1-Q(2, r)+Q(1, 2*r-1)
        for lead, linear, lower in ((2, Q(1), gain), (4, Q(1, 2), 3*gain/2)):
            values = [Q(lead, u)+u*linear for u in (1, r, 2*r-1)]
            diff = values[0]-2*values[1]+values[2]
            check(diff == lead*control and lower <= diff <= lead, "modular controls")
        cap = gain*Q(36, 53)
        target = 6*cap/a
        if r == 2:
            check(cap == Q(4, 53) and target == Q(2592, 4505), "three clocks")
        if r == 4:
            check(cap > Q(1, 3), "fourfold")
        if r == 8:
            check(cap > Q(1, 2), "eightfold")
        thresholds.append(dict(r=r, curvature=str(cap), covariance=str(target),
                               area_control=str(2*control), residual_control=str(4*control)))
        for s in (4, 8, 16, 32):
            h = (r-1)*s//2
            weight = Q(0)
            total = Q(0)
            for k in range(2*h-1):
                q = s+2*k
                w = min(k+1, 2*h-1-k)
                d = Q(1, q**3)-Q(2, (q+2)**3)+Q(1, (q+4)**3)
                check(Q(48, (q+2)**5) <= d <= Q(48, q**5), "Jensen")
                total += w*d
                weight += Q(w, q**5)
                checks += 1
            check(total == a/s**3, "inverse cube")
            check(a/6 <= (2*s)**3*weight <= (1+Q(2, s))**5*a/6, "average")
    return dict(step_checks=checks, thresholds=thresholds)


def ordinary_ring():
    # Sum over the actual q+4 spins and reweight two disjoint segments.
    # Each deletion factor uses K(x,y)/4 for the two unused uniform spins.
    trials = 0
    for lam in (Q(1, 3), Q(3, 4)):
        step = ((1+lam)/2, (1-lam)/2)
        scale = 4*step[1]**3/step[0]
        for q in (4, 6, 8):
            n = q+4
            z = x = y = xy = Q(0)
            for spin in product((0, 1), repeat=n):
                k = [step[spin[i] ^ spin[(i+1) % n]] for i in range(n)]
                mass = Q(1)
                for f in k:
                    mass *= f
                a, b = [scale*step[spin[i] ^ spin[i+3]]/(4*k[i]*k[i+1]*k[i+2])
                        for i in (0, n//2)]
                check(0 < a <= 1 and 0 < b <= 1, "coin")
                z += mass
                x += mass*a
                y += mass*b
                xy += mass*a*b
                trials += 1
            check(z == 1+lam**n and x == y == scale*(1+lam**(q+2)), "one deletion")
            check(xy == scale**2*(1+lam**q) and
                  z*xy/(x*y) == (1+lam**q)*(1+lam**n)/(1+lam**(q+2))**2,
                  "two deletions")
    return trials


def close(x, y):
    delta = x-y
    check(delta.contains(0) and abs(delta) < A(1)/10**26, "transfer identity")


def seam(lam, v):
    # Two counting-measure spins are proposed uniformly at v=0. At v=1
    # their integration produces K^3. The eigenspaces are the two signs.
    p = (1+lam)/2
    kernel = ((p, 1-p), (1-p, p))
    b, db = [], []
    for y in (0, 1):
        old = kernel[0][y]/4
        val, deriv = A(0), A(0)
        for z in (0, 1):
            for w in (0, 1):
                new = kernel[0][z]*kernel[z][w]*kernel[w][y]
                score = (new/old).log()
                x = old*(v*score).exp()
                val += x
                deriv += score*x
        b.append(val)
        db.append(deriv)
    return b[0]+b[1], b[0]-b[1], db[0]+db[1], db[0]-db[1]


def experiment(lam):
    s, ratio = 4, 28
    h = (ratio-1)*s//2
    z = lambda q: 1+lam**q
    theta = (z(s)*z((2*ratio-1)*s)/z(ratio*s)**2).log()
    overlap = z(ratio*s)/(z(s)*z((2*ratio-1)*s)).sqrt()
    close(-2*overlap.log(), theta)
    # q_t has entries (1 ± lam^(t/2))^2/(4 z(t)).
    pairs = lambda t: [(1+sign*lam**(t//2))**2/(4*z(t)) for sign in (1, -1)]
    close(2*sum((x*y).sqrt() for x, y in zip(pairs(s), pairs(55*s))), overlap)
    for end in (0, 1):
        top, small, _, _ = seam(lam, A(end))
        close(top, A(1))
        close(small, lam**(1+2*end))
    half = A(1)/(2*PANELS)
    intervals = [seam(lam, A((2*i+1)*half, half)) for i in range(PANELS)]
    direct, summed, sum_cap, worst = A(0), A(0), A(0), A(0)
    for k in range(2*h-1):
        q = s+2*k
        weight = min(k+1, 2*h-1-k)
        d = (z(q)*z(q+4)/z(q+2)**2).log()
        direct += weight*d
        sum_cap += A(weight)/(q*q)
        # Squared derivative of the normalized two-component amplitude.
        damp = lam**(q//2-1)
        score = sum((damp*(x*dy-y*dx)/(x*x+(damp*y)**2))**2
                    for x, y, dx, dy in intervals)/PANELS
        j = score.upper()
        check(2*(1-(-d/2).exp()) <= j and j < 2, "energy length cap")
        if q*q*j > worst:
            worst = q*q*j
        summed -= 2*weight*(1-j/2).log()
    close(direct, theta)
    check(theta > 0 and summed >= theta, "combined bound")
    check(sum_cap <= (1+A(2)/s)**2*(A(784)/55).log()/4, "triangular weight")
    return dict(second_eigenvalue=str(round(float(lam), 5)), differences=2*h-1,
                theta_upper=upper(theta), seam_upper=upper(summed), q2_cost_upper=upper(worst))


def results():
    ctx.prec = 192
    return dict(scope="Rational history and synthetic positive transfers only",
                rational=arithmetic(), longer_box=longer_box(), local=local_clock(),
                ordinary_spin_configurations=ordinary_ring(), interval_panels=PANELS, denominator=DEN,
                examples=[experiment(A(i)/8) for i in (5, 6, 7)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = json.dumps(results(), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        OUTPUT.write_text(out)
    print(out, end="")
