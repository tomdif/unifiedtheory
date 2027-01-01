#!/usr/bin/env python3
"""Finite checks for WILSON_TWO_CUT_SCALES.md. No Wilson integral evaluation."""

import argparse
from fractions import Fraction as Q
import json
from math import exp, log, log1p, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def basis(dimension):
    for i in range(dimension):
        yield [Q(i == j) for j in range(dimension)]


def secants():
    """Check the identities by which nonnegative secant slacks enter."""
    count = 0
    for k in range(1, 65):
        # The infinite-side chord is the limit with factor one.
        for sides, ratio in ((3, 1-Q(1, 2**k)), (3, Q(1)), (4, Q(1))):
            factor = 1+ratio
            if sides == 3:
                assert 0 < 2*(factor**3-1) <= 14
            else:
                assert factor**4 == 16
            for values in basis(2*sides+2):
                upper = values[0]
                pressures = values[1:sides+2]
                slack = Q(0)
                for step, half in enumerate(values[sides+2:]):
                    current, later = pressures[step:step+2]
                    chord = ratio*half+later-factor*current
                    error = chord+ratio*(upper-half)
                    assert upper-later == factor*(upper-current)-error
                    slack = factor*slack+error
                assert pressures[0]-pressures[-1]+slack == (factor**sides-1)*(upper-pressures[0])
                count += 1
    for m in range(2, 130):
        for bm, c, p1, pm, cost in basis(5):
            # Here p1 and pm are n^4 times the one-period excesses.
            spatial = 14*cost-m*(bm-pm)
            free = p1-m*pm
            assert 14*cost-(m-1)*bm == spatial+free+(c-p1)+(bm-c)
            count += 1
    return dict(linear_basis_checks=count, spatial_constant=14, four_side_constant=16,
                finite_chord_max_doublings=64, free_period_max_aspect=129)


def telescoping():
    """Check (2), the endpoint estimate and the extraction on exact data."""
    for initial, previous, half, current, late in basis(5):
        y = 2*half-current
        theta = half+late-2*current
        loss = previous-current
        assert loss-theta == (previous-half)+(current-late)
        assert loss-(y-initial) == 2*(previous-half)+(initial-previous)
    cases = 0
    for k in range(1, 65):
        m = 2**k+3
        scale = 2*((2-Q(1, 2**k))**3-1)
        for seed in range(6):
            start = Q(seed, 3)
            drops = [Q((seed*(i+3)+1) % 7, i+1) for i in range(1, k+1)]
            last = start-sum(drops)
            short_cost = (start+Q(seed, 11))/2
            long_cost = max(0, -last)*m/(scale*16**k)
            eta = (2*short_cost+14*16**k*long_cost/m)/k
            assert -last <= 16**k*scale*long_cost/m
            assert min(drops) <= sum(drops)/k <= eta
            previous = start
            selected = 0
            for i, loss in enumerate(drops):
                current = previous-loss
                half = current+loss*Q((i+seed) % 5, 4)
                late = current-(half-current)*Q((2*i+seed) % 5, 4)
                y, theta = 2*half-current, half+late-2*current
                assert 0 <= theta <= loss and y-start <= loss
                if loss <= eta:
                    assert y <= 2*short_cost+eta and theta <= eta
                    selected += 1
                previous = current
            assert selected and previous == last
            cases += 1
    return dict(rational_selections=cases, max_doublings=64)


def spectra():
    """Symmetric products of finite two-state lines and a volume-only factor.

    For a variable side t, each parallel line contributes 1+exp(-rate*t).
    Every transverse and volume exponential has exponent linear in t.
    All spectra therefore have integer multiplicities on integer sides.
    """
    tolerance = 1e-10

    def le(x, y):
        assert x <= y+tolerance*max(1., abs(x), abs(y)), (x, y)

    count = free_cases = flat = 0
    for n in (8, 12, 16):
        for decay in (None, .1, 1., 8.):
            for copies in (1, 5, 23):
                for energy in (0., .0001, .3):
                    def line(t):
                        return 0. if decay is None else log1p(exp(-decay*t/n))

                    def volume(v):
                        return log1p((copies-1)*exp(-energy*v/n**4))

                    def value(*sides):
                        v = prod(sides)
                        return volume(v)+sum((v//t)*line(t) for t in sides)

                    def cost(l, m):
                        # Contributions from all transverse lines cancel.
                        return (m*l**3*(line(l//2)-line(l)/2)
                                +volume(m*l**4//2)-volume(m*l**4)/2)

                    def vac(l):
                        return 3*l**3*line(l)

                    x = value(n, n, n, n)
                    c = vac(n)
                    le(x, 2*cost(n, 1)+c)
                    for m in (2, 3, 4, 8, 17, 64):
                        bm = value(m*n, n, n, n)/m
                        cm = cost(n, m)
                        brute = value(n//2, n, n, m*n)-value(n, n, n, m*n)/2
                        le(brute, cm)
                        le(cm, brute)
                        one_m = n**3*line(m*n)/m
                        one = n**3*line(n)
                        le(m*one_m, one)
                        le(one, c)
                        le(c, bm)
                        le(bm, c+(x-c)/m)
                        le(m*(bm-one_m), 14*cm)
                        le((m-1)*bm, 14*cm)
                        le(cost(2*n, m)/m, 8*bm)
                        le(value(m*n, m*n, m*n, m*n), m*bm+(m**4-m)*c)
                        le(vac(m*n), m**4*c)
                        delta = bm-value(2*m*n, 2*n, 2*n, 2*n)/(16*m)
                        le(bm, 16*delta)
                        le(delta, bm)
                        free_cases += 1
                        if decay is None and energy == 0:
                            le(abs(2*cm-log(copies)), 0)
                            flat += 1
                        initial = x-bm
                        le(0, initial)
                        le(initial, 2*cost(n, 1))
                        previous = initial
                        smallest = float("inf")
                        for k in range(1, m.bit_length()):
                            r = 2**k
                            l = n*r
                            current = value(l, l, l, l)-r**4*bm
                            half = value(l//2, l, l, l)-r**4*bm/2
                            late = value(3*l//2, l, l, l)-1.5*r**4*bm
                            le(late, current)
                            le(current, half)
                            le(half, previous)
                            # Subtract the extensive part analytically.
                            y = 2*cost(l, 1)
                            theta = (l**3*(line(l//2)+line(3*l//2)-2*line(l))
                                     +volume(l**4//2)+volume(3*l**4//2)-2*volume(l**4))
                            le(0, theta)
                            le(max(theta, y-initial), previous-current)
                            le(-current, r**4*2*((2-1/r)**3-1)*cm/m)
                            smallest = min(smallest, max(theta, y-2*cost(n, 1)))
                            le(smallest, (2*cost(n, 1)+14*16**k*cm/m)/k)
                            previous = current
                            count += 1
    return dict(finite_prefixes=count, free_period_examples=free_cases,
                constant_multiplicity_examples=flat, scaled_tolerance="1e-10")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Algebraic identities and symmetric synthetic transfers only.",
                  secants=secants(), telescoping=telescoping(), spectra=spectra())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_two_cut_scales.json").write_text(result)
    print(result, end="")
