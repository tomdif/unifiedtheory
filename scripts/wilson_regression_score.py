#!/usr/bin/env python3
"""Finite controls for WILSON_REGRESSION_SCORE.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import log
from pathlib import Path

from flint import arb as Real, ctx
import numpy as np


OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_regression_score.json"


def check(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def endpoints():
    ctx.prec = 192
    v, x = Real(5001)/5000, Real(53)/5
    z = (-x/2).exp()
    r = (-(1/v-Real(1)/2)*x).exp()
    check((1+x)*r < Real(".06"), "entropy at the worst endpoint")
    check(1/(1+z)-r > Real(".98"), "slope at the worst endpoint")
    check(3*v**2*Real("2.06") < Real(".98")*8/v**2, "integer enlargement")
    check((1+z*z)/(1+z)**2 > Real(".99"), "amplification threshold")
    check(z*(1+z) < Real(".5"), "excited weight")
    return dict(start=10000, x_min="10.6", entropy_factor="0.06",
                slope_factor="0.98", precision_bits=ctx.prec)


def transfers():
    # Three states with uniform vacuum at coupling zero. The squares of the
    # two excited eigenfunctions are nonconstant, and K' need not commute.
    vec = np.array([[1., 1., 1.], [1., -1., 0.], [1., 1., -2.]])
    vec /= np.linalg.norm(vec, axis=1)[:, None]
    fs = vec*np.sqrt(3)
    scores = [
        [[1, 2, -1], [2, 0, 1], [-1, 1, 3]],
        [[0, 1, 1], [1, 2, 0], [1, 0, -1]],
        [[-2, 2, 0], [2, 1, 0], [0, 0, 1]],
    ]
    count = pos = neg = repeated = 0
    for a, b, values, sign in product((.32, .48, .65), (.48, .65, .78),
                                      scores, (-1, 1)):
        lam = np.array([1., a, b])
        k = vec.T @ np.diag(lam) @ vec
        check(k.min() > 0, "positive kernel")
        score = sign*np.asarray(values)
        pair = k/3
        mu = np.sum(pair*score)
        g = np.sum(k*score, axis=1)-mu
        h = np.linalg.solve(np.eye(3)-k+np.ones((3, 3))/3, g)
        check(abs(h.mean()) < 1e-12, "centered Perron score")
        direct = np.diag(vec @ (k*score) @ vec.T)/lam-mu
        pair_score = score-mu+h[:, None]+h[None, :]
        square = (fs[:, :, None]-fs[:, None, :])**2
        for i in (1, 2):
            rhs = (2*(1-lam[i])*np.mean(h*fs[i]**2)
                   -.5*np.sum(pair*pair_score*square[i]))
            check(abs(lam[i]*direct[i]-rhs) < 1e-12, "pair identity")
        s = -6.25/log(max(a, b))
        p = lam**s/np.sum(lam**s)
        pp = p*p/np.sum(p*p)
        gap_weight = p-pp
        den = np.dot(-np.log(lam), gap_weight)
        w = gap_weight/lam
        w[0] = 0
        scale = np.dot(w, 1-lam)
        nu = np.dot(w*(1-lam), fs**2)/(3*scale)
        omega = pair*np.einsum("i,ijk->jk", w, square)/(2*scale)
        check(abs(nu.sum()-1)+abs(omega.sum()-1) < 1e-12, "probability laws")
        check(den > 0 and scale >= den, "conversion factor")

        def contrast(q):
            return scale*(2*np.dot(nu, q)-np.sum(
                omega*(score-mu+q[:, None]+q[None, :])))/den

        ratio = contrast(h)
        check(abs(ratio-np.dot(gap_weight, direct)/den) < 1e-12, "contrast")
        trial = g+k@g
        remainder = np.dot(w@(fs**2), k@k@g)/(3*den)
        check(abs(ratio-contrast(trial)-remainder) < 1e-12, "trial identity")

        def clock(delta):
            e = np.linalg.eigvalsh(k*np.exp(delta*score))
            check(e.min() > 0, "positive spectrum on perturbation")
            e /= e[-1]
            lo, hi = s/2, 2*s
            for _ in range(60):
                t = (lo+hi)/2
                u = e**t
                if np.dot(u, u)/u.sum()**2 < np.dot(p, p):
                    lo = t
                else:
                    hi = t
            return log((lo+hi)/2)

        step = 1e-5
        slope = (clock(step)-clock(-step))/(2*step)
        check(abs(ratio-slope) < 1e-5, "implicit clock derivative")
        count += 1
        pos += int(ratio > 1e-8)
        neg += int(ratio < -1e-8)
        repeated += int(a == b)
    check(pos > 0 and neg > 0 and repeated > 0, "signs and degeneracy")
    return dict(models=count, repeated_levels=repeated, positive=pos,
                negative=neg, derivative_tolerance="1e-5")


def windows():
    # Exact polyline in the cumulative sum of the clipped clocks. The
    # slopes d log(s)/d beta on active pieces can have either sign.
    widths = [Q(2, 11+i) for i in range(12)]
    k = Q(5, 2)
    increments = [w/k*(1-Q(i%3, 10)) for i, w in enumerate(widths)]
    paths = 0
    for count in range(4, len(widths)+1):
        total = sum(widths[:count])
        elapsed = sum(increments[:count])/3
        for dip in (Q(1, 4), Q(1, 2), Q(2, 3)):
            path = [0, total*dip, 0, total*(1-dip), total/5, total]
            clip = offset = excess = Q(0)
            for pos, end in zip(path, path[1:]):
                low, high = sorted((pos, end))
                step = elapsed/(len(path)-1)
                left = Q(0)
                for w, change in zip(widths[:count], increments):
                    overlap = max(0, min(high, left+w)-max(low, left))
                    if overlap:
                        rate = (end-pos)/step
                        duration = overlap/abs(rate)
                        slope = change*rate/w-1
                        check(max(0, slope) <= max(0, rate-k)/k, "offset bound")
                        excess += duration*max(0, rate-k)
                        offset += duration*slope
                        clip += duration
                    left += w
            check(clip == elapsed and offset == 2*elapsed, "offset telescope")
            check(excess >= k*offset, "required excess")
            paths += 1
    return dict(exact_paths=paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = dict(enlargement=endpoints(), numerical_transfer=transfers(), windows=windows(),
               scope="Finite controls and endpoint enclosures. No Wilson trajectory estimates.")
    raw = json.dumps(out, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
