#!/usr/bin/env python3
"""Exact finite spectral checks for WILSON_SLAB_PERIODS.md.

The matrices test algebra, including contact and degeneracy cases. They
are not numerical samples of the Wilson measure.
"""
from fractions import Fraction as Q
import json

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")


def compare(lam, L, w, q, mark):
    # q = exp(-mu), so the open band excludes equality.
    I = range(len(lam))
    J = [i for i in I if lam[i]]
    z = lambda t: sum(lam[j]**t for j in J)
    x = [mark[j][j]/lam[j]**w for j in J]

    def mean(t):
        return sum(lam[j]**t*x[j] for j in J)/z(t)

    def cost(i, j, t, m):
        a = mark[i][j] - (m*lam[j]**w if i == j else 0)
        return a*a*lam[j]**(t-2*w)/z(t)

    def full(t):
        m = mean(t)
        return sum(cost(i, j, t, m) for i in I for j in J)

    m = mean(L)
    c = {(i, j): cost(i, j, L, m) for i in I for j in J}
    band = [(i, j) for i in J for j in J if lam[i] > q*lam[j]]
    mass = sum(c[k] for k in band)
    assert 0 <= mass <= full(L)
    specs = 0
    for t in sorted({2, L//2, L}):
        prob = [a**t/z(t) for a in lam]
        purity = z(L+t)/(z(L)*z(t))
        debit = full(L)-purity*(full(L+t)+(mean(L+t)-m)**2)
        assert debit == sum((1-prob[j])*v for (i, j), v in c.items())
        weighted = sum(c[i, j]*lam[i]**t/(lam[i]**t+lam[j]**t)
                       for i in J for j in J)
        assert q**t/(1+q**t)*mass <= weighted <= debit
        cap = prob[0]
        tight = debit-(1-cap)*full(L)
        assert max(0, cap-1/(1+q**t))*mass <= tight
        specs += 1

    windows = 0
    for T in sorted({max(1, 2*w), max(2*w, (L+1)//2), L-1}):
        short = sum(cost(i, j, T, mean(T)) for i, j in band)
        for cutoff in sorted(set(lam) | {Q(1, 3)}):
            keep = [j for j in J if lam[j] > cutoff]
            M = sum(lam[j]**L for j in keep)/z(L)
            low = Q(0)
            if keep:
                center = sum(lam[j]**L*x[j] for j in keep)/(M*z(L))
                low = sum(cost(i, j, L, center) for i, j in band if j in keep)
            r = cutoff**(L-T)
            assert 0 <= mass-low <= (r*M + 1-M)*z(T)/z(L)*short
            assert r*M + 1-M <= r*z(T)/z(L)
            if cutoff and M:
                a = cutoff**L/z(L)
                debit = sum((1-lam[j]**L/z(L))*v for (i, j), v in c.items())
                assert (1-a)*M*(mass-low) <= debit
            windows += 1
    return specs, windows


def main():
    cases = specs = windows = 0
    for spectrum in [(1, '1/2', 0), (1, '7/8', '7/8', '1/3', 0),
                     (1, 1, '1/2', '1/4'), (1, '1/1000', '1/1001')]:
        lam = tuple(map(Q, spectrum))
        size = len(lam)
        for index in range(3):
            mark = [[Q(((7*i+3*j+index*i*j+index**2) % 11)-5, 13)
                     for j in range(size)] for i in range(size)]
            for L in [4, 7, 10]:
                for w in sorted({0, L//4, (L-1)//2}):
                    for q in map(Q, ('1/2', '3/5', '7/8')):
                        a, b = compare(lam, L, w, q, mark)
                        specs += a
                        windows += b
                        cases += 1
    # A rare cut indicator on the strictly positive two-state transfer
    # with Perron squared coordinates (1-epsilon, epsilon).
    L = 40
    epsilon = Q(1, 2**(2*L))
    lam = Q(1, 2)
    z = 1+lam**L
    m = (epsilon+lam**L*(1-epsilon))/z
    var = m*(1-m)
    fraction = 1-epsilon*(1-epsilon)/(z*var)
    assert 1-Q(1, 2**39) < fraction < 1
    print(json.dumps(dict(spectra=4, marks_per_spectrum=3, cases=cases,
                          spectator_checks=specs, window_checks=windows,
                          rare_indicator_fraction=str(fraction)),
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
