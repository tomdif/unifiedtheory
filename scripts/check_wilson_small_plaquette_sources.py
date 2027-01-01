"""Finite checks for WILSON_SMALL_PLAQUETTE_SOURCES.md."""
import argparse
from fractions import Fraction as F
import json
import os
from random import Random

from flint import arb, ctx
from check_wilson_transverse_face_bound import dot, norm2, faces, sphere, val


def retract(x):
    return tuple(2*u/(1+norm2(x)) for u in x)


def derivative(x, h):
    a = 1+norm2(x)
    return tuple(2*v/a-4*u*dot(x, h)/a**2 for u, v in zip(x, h))


def projection_checks():
    rng = Random(303121)
    axis = [tuple(F(i == j) for j in range(4)) for i in range(4)]
    words = retracts = 0
    for _ in range(100):
        cut = sphere(rng, 7)
        for x in cut:
            assert retract(x) == x
            for h in axis:
                dx = derivative(x, h)
                assert dot(dx, x) == 0
                assert tuple(u-dot(x, h)*v for u, v in zip(h, x)) == dx
            z = tuple(u+F(rng.randint(-20, 20), 13) for u in x)
            assert norm2(retract(z)) <= 1
            for h in axis:
                assert norm2(derivative(z, h)) <= 4
                dif = [u-v for u, v in zip(derivative(z, h), derivative(x, h))]
                assert norm2(dif) <= 20**2*norm2([u-v for u, v in zip(z, x)])
            retracts += 1
        for face, slots in enumerate(((0, 1, 2, 3), (4, 5, 6, 1))):
            w = faces(cut)[face]
            for i in slots:
                def at(y):
                    return faces(cut[:i]+[y]+cut[i+1:])[face]
                grad = [at(u) for u in axis]
                tangent = [at(derivative(cut[i], u)) for u in axis]
                assert norm2(grad) == 1 and dot(grad, cut[i]) == w
                assert norm2(tangent) == 1-w*w <= 2*(1-w)
                words += 1
    return dict(slot_projections=words, radial_maps=retracts)


def costs():
    n = 0
    for b in (1, 2, 4, 7, 20, 512, 2**12):
        for j in range(1, 81):
            q = F(b*j, 320)
            x = val(q/b)
            assert -2*(1-2*x).log() < 8*x
            assert -arb(3)/4*(1-2*x).log() < 3*x
            assert (1-2*x)**-2 < (8*x).exp()
            n += 1
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    print(json.dumps({
        "scope": "finite differentials and scalar costs only",
        "rational": projection_checks(), "price_comparisons": costs()
    }, sort_keys=True, indent=2), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
