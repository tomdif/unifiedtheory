#!/usr/bin/env python3
"""Exact finite checks for the same-cut Wilson comparison."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_same_cut.json"


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def margins():
    p = F(267, 100)
    lam = F(1, 1000)
    q = p - 1
    ratio = (p + 1) / q
    a, b, c = F(19, 10), F(21, 10), F(18, 10)
    lower = 1 - 2 * lam
    base = F(3, 2) + a / 12
    values = {
        "tilt_derivative": F(8, 6) - 4 * ratio / (4 * ratio - 2),
        "large_resultant": lower * (F(3, 2) + b / 12) - q,
        "small_resultant": lower * base * (6 - a) - q * (a + 2),
        "middle_small_temporal": lower * base - q * (2 * c) / (6 - b),
        "middle_large_temporal": lower * (base + (c*c - b*b/3) / (8 * (6-a))) - q,
        "tail_gain_over_inverse_n": F(3, 2) * (p - 2) - 1,
    }
    check(all(x > 0 for x in values.values()), "nonpositive margin")
    check(lower * (-1) - q < 0, "small-resultant derivative at zero")
    return dict(moment=str(p), reduction=str(lam),
                margins={k: str(x) for k, x in values.items()})


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def square(z, x, y):
    return frozenset((z, add(z, x), add(z, y), add(add(z, x), y)))


def boundary(faces):
    edges = set()
    for face in faces:
        for x, y in combinations(face, 2):
            if sum(abs(a-b) for a, b in zip(x, y)) == 1:
                edges.symmetric_difference_update([frozenset((x, y))])
    return edges


def geometry():
    count = 0
    zero = (0, 0, 0, 0)
    axes = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for edge in axes:
        transverse = [tuple(s*a for a in v) for v in axes if v != edge for s in (-1, 1)]
        star = {square(zero, edge, i) for i in transverse}
        outer = set()
        for i, j in combinations(transverse, 2):
            if add(i, j) == zero:
                continue
            disk = {square(zero, i, j), square(edge, i, j),
                    square(i, edge, j), square(j, edge, i)}
            loop = boundary([square(zero, edge, i), square(zero, edge, j)])
            check(len(loop) == 6 and boundary(disk) == loop, "staple disk boundary")
            check(len(disk) == 4 and disk.isdisjoint(star | outer), "repeated faces")
            outer.update(disk)
            count += 1
        check(len(star) == 6 and len(outer) == 48, "exterior count")
    return dict(axes=4, disks=count, exterior_faces_per_link=48, incident_faces_per_link=6)


def bit_mass(p, x):
    return p if x else 1-p


def masks():
    boxes = [(0, 1), (2, 3, 4)]
    choices = list(product(*boxes))
    fill = [F(v, 11) for v in (3, 10, 1, 9, 5)]
    sample = [F(v, 13) for v in (1, 5, 12, 2, 7)]
    checks = 0
    for state in range(2):
        mu = [x if state else 1-x for x in sample]
        rows = []
        for x in product((0, 1), repeat=5):
            base = [bit_mass(p, i) for p, i in zip(mu, x)]
            new = [bit_mass(p, i) for p, i in zip(fill, x)]
            ratios = [v / w for v, w in zip(new, base)]
            mass = prod(base)
            mixture = sum(prod(new[i] if i in mask else base[i] for i in range(5))
                          for mask in choices) / len(choices)
            likelihood = prod(sum(ratios[i] for i in box) / len(box) for box in boxes)
            check(mass * likelihood == mixture, "mask-averaged density")
            rows.append((mass, likelihood, ratios))
            checks += 1
        check(sum(m*r for m, r, _ in rows) == 1, "normalization")
        second = [v*v/w + (1-v)**2/(1-w) for v, w in zip(fill, mu)]
        target = prod(1 + sum(second[i]-1 for i in box)/len(box)**2 for box in boxes)
        check(sum(m*r*r for m, r, _ in rows) == target, "second moment identity")
        for p in (3, 4, 5):
            for box in boxes:
                size = len(box)
                cap = F(size, p)
                factors = [(m, sum(min(r[i], cap) for i in box)/size) for m, _, r in rows]
                moment = sum(m*r**p for m, r in factors)
                bound = prod(1 + second[i]*F(p, size)**2 for i in box)
                check(moment <= bound, "clipped higher moment")
                missing = 1 - sum(m*r for m, r in factors)
                check(0 <= missing <= sum(second[i] for i in box)/(size*cap),
                      "clipped loss with moment two")
                checks += 1
    return dict(masks=len(choices), latent_states=2, density_and_clipping_checks=checks)


def run():
    return dict(coefficients=margins(), geometry=geometry(), binary_examples=masks(),
                scope="Exact incidence, scalar and finite mask checks only. Earlier trace control remains an input.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    payload = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(payload)
    else:
        print(payload, end="")
