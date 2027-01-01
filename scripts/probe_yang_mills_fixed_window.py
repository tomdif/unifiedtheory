"""Independent finite checks for the fixed-width Wilson heat statistic."""

from itertools import combinations
from math import comb, log

import mpmath as mp
import numpy as np
from scipy.special import gammaln, logsumexp


def cauchy_log_minor(indices, times, lag, mass):
    """A principal minor for exp(-mass*t)/(1+t), before the tilt."""
    if not indices:
        return mp.mpf(0)
    offsets = [times[i] for i in indices]
    k = len(offsets)
    numerator = 2 * sum(mp.log(b-a) for a, b in combinations(offsets, 2))
    denominator = sum(mp.log(1+lag+a+b) for a in offsets for b in offsets)
    return (numerator - denominator - k*mp.log(len(times))
            - mass*(k*lag+2*sum(offsets)))


def check_principal_expansion():
    mp.mp.dps = 85
    n = 8
    times = [mp.mpf(1)/4 + mp.mpf(i)/(n-1) for i in range(n)]
    for lag, mass, rate in [(12, mp.mpf("0.3"), 1), (36, 0, 1), (21, 2, 1)]:
        def entry(i, j):
            t = lag + times[i] + times[j]
            return mp.exp(-mass*t) / ((1+t)*n)
        K = mp.matrix([[entry(i, j) for j in range(n)] for i in range(n)])
        direct = mp.log(mp.det(mp.eye(n)+mp.exp(rate*lag)*K))
        log_minors = [cauchy_log_minor(subset, times, lag, mass) + k*rate*lag
                      for k in range(n+1) for subset in combinations(range(n), k)]
        expansion = mp.log(mp.fsum(mp.exp(x) for x in log_minors))
        assert abs(direct-expansion) < mp.mpf("1e-60")
    print("All principal minors reproduce the three high-precision determinants.")


def asymptotic_bracket(t, rate, mass, alpha):
    """Cauchy minors bracket the full determinant without ill-conditioned arrays."""
    n = max(2, round(alpha*t/log(t)))
    a = max(0, rate-mass)
    k = min(n, max(0, round(a*t/(2*log(t)))))
    lower = 0.0
    if k:
        delta = 1/(n-1)
        diffs = np.arange(1, k, dtype=float)
        numer = 2*np.dot(k-diffs, np.log(delta*diffs))
        diagonals = np.arange(2*k-1)
        counts = k-np.abs(diagonals-(k-1))
        denom = np.dot(counts, np.log(1+t+delta*diagonals))
        lower = max(0.0, k*((rate-mass)*t-log(n)) -
                    mass*delta*k*(k-1)+numer-denom)
    ranks = np.arange(n+1, dtype=float)
    log_counts = gammaln(n+1)-gammaln(ranks+1)-gammaln(n-ranks+1)
    # Every Vandermonde factor on [0,1] is at most one, and every
    # Cauchy denominator factor is at least t.
    upper = logsumexp(log_counts+ranks*((rate-mass)*t-log(n))-ranks**2*log(t))
    scale = log(t)/t**2
    return scale*lower, scale*upper


def check_resolution():
    for rate, mass, alpha in [(1.0, 0.0, 0.5), (1.1, 0.4, 0.6),
                              (1.0, 0.1, 0.18), (0.7, 1.0, 0.4)]:
        a = max(0, rate-mass)
        b = min(alpha, a/2)
        coefficient = a*b-b*b
        small = asymptotic_bracket(1000, rate, mass, alpha)
        large = asymptotic_bracket(1_000_000, rate, mass, alpha)
        assert 0 <= large[0] <= large[1]+1e-14
        assert abs(large[1]-coefficient) < 2e-5
        if coefficient:
            assert abs(large[0]-coefficient) < abs(small[0]-coefficient)
            assert large[0] >= 0.85*coefficient
        print(f"m={mass:g}, rate={rate:g}, resolution={alpha:g}: "
              f"finite bracket [{large[0]:.5f}, {large[1]:.5f}], limit {coefficient:.5f}")


def check_exact_finite_heat_ambiguity():
    # At integer lags x=exp(-E). The gapless law 2(1-x) dx on [0,1]
    # has an inverse-square heat bound. Replace the interval [b,1]
    # by a small reweighting of the gapped part that preserves eight
    # consecutive heat readings exactly (rational identities).
    from fractions import Fraction as F

    n, b = 8, F(9999, 10000)

    def interval_moment(k, stop):
        return 2*(stop**(k+1)/(k+1)-stop**(k+2)/(k+2))

    matrix = [[interval_moment(i+j, b) for j in range(n)] +
              [interval_moment(i, F(1))-interval_moment(i, b)] for i in range(n)]
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot
        matrix[i] = [x/pivot for x in matrix[i]]
        for j in range(n):
            if i != j:
                factor = matrix[j][i]
                matrix[j] = [x-factor*y for x, y in zip(matrix[j], matrix[i])]
    correction = [row[-1] for row in matrix]
    # Bernstein coefficients bound the entire polynomial on [0,b].
    bernstein = [sum(correction[j]*b**j*F(comb(k, j), comb(n-1, j))
                     for j in range(k+1)) for k in range(n)]
    assert min(bernstein) > -1
    for i in range(n):
        repaired = interval_moment(i, b) + sum(c*interval_moment(i+j, b)
                                               for j, c in enumerate(correction))
        assert repaired == interval_moment(i, F(1))
    print("Exact rational gapped and gapless probabilities agree at all eight heat readings.")


if __name__ == "__main__":
    check_principal_expansion()
    check_resolution()
    check_exact_finite_heat_ambiguity()
