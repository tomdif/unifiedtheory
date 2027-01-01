#!/usr/bin/env python3
"""Finite checks for the collective plaquette momentum estimate."""

import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_plaquette_collective.json"


def multiplier_test():
    # u=exp(-E) can exceed 1. Cosines suffice after pairing p and -p.
    cases = 0
    for u in (Q(1, 3), Q(3, 4), Q(1), Q(5, 3)):
        for cosine in (Q(-1), Q(-3, 5), Q(0), Q(3, 5), Q(1)):
            angles = [Q(1), cosine]
            for _ in range(8):
                angles.append(2*cosine*angles[-1]-angles[-2])
            for m in range(1, 9):
                value = sum((-1)**(i+j)*comb(m, i)*comb(m, j)
                            * u**(i+j)*angles[abs(i-j)]
                            for i in range(m+1) for j in range(m+1))
                assert value == (1+u*u-2*u*cosine)**m
                assert value >= (2*u*(1-cosine))**m
                if cosine == -1:
                    assert value == (1+u)**(2*m)
                cases += 1
    return cases


def forward(a, axis, order):
    n = len(a)
    for _ in range(order):
        a = [[a[(i+1-axis) % n][(j+axis) % n]-a[i][j]
              for j in range(n)] for i in range(n)]
    return a


def square_norm(a):
    return sum(x*x for row in a for x in row)


def array_test():
    cases = 0
    for n in (9, 12, 17):
        arrays = [
            [[(3*i*i+7*i*j+5*j) % 19-9 for j in range(n)] for i in range(n)],
            [[int((i+j) % n == 0) for j in range(n)] for i in range(n)],
        ]
        for a in arrays:
            for m in range(1, 5):
                x, y = [forward(a, axis, 2*m) for axis in (0, 1)]
                mixed = forward(forward(a, 0, m), 1, m)
                assert 2*square_norm(mixed) <= square_norm(x)+square_norm(y)
                assert abs(mixed[0][0]) <= n*max(abs(v) for z in (x, y) for row in z for v in row)
                cases += 1
    return cases


def check_cutoff(n, m):
    # Integer numerator of the successive uniform convolutions.
    assert 1 <= m <= n//2048
    radius, h = n//64, n//(512*m)
    length = 2*h+1
    values = [1]*(2*radius+1)
    for _ in range(2*m):
        sums = [0]
        for v in values:
            sums.append(sums[-1]+v)
        values = [sums[min(i+1, len(values))]-sums[max(0, i+1-length)]
                  for i in range(len(values)+length-1)]
    denominator = length**(2*m)
    end = len(values)//2
    assert all(v == denominator for v in values[end-m:end+m+1])
    assert end <= Q(5*n, 256) and end+2*m < Q(n, 16)
    for degree in range(2*m+1):
        assert max(map(abs, values))*length**degree <= denominator*2**degree
        assert Q(2, length) <= Q(1024*m, n)
        values = [b-a for a, b in zip([0]+values, values+[0])]
    return {"n": n, "m": m, "box_radius": h, "support_radius": end}


def geometry():
    cases = 0
    for n in (64, 68, 128, 2048, 4096, 8192):
        assert 2*(n//4)*(2*n)*n*n == n**4
        assert n//2-8 >= n//4
        for i in range(-n//16, n//16+1):
            for drift in (-n//16, n//16):
                gaps = [Q(n, 4)-4+i+drift, Q(n, 4)-4-i-drift]
                assert min(gaps) > 0 and sum(gaps) == n//2-8
                cases += 1
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Exact finite algebra and geometry. No partition bound or spectral data assumed.",
        "signed_energy_and_phase_cases": multiplier_test(),
        "finite_array_cases": array_test(),
        "gap_geometry_cases": geometry(),
        "cutoff_cases": [check_cutoff(n, m) for n, m in
                         ((2048, 1), (8192, 2), (8192, 4), (16512, 5))],
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
