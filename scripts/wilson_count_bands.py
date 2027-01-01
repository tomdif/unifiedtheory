"""Finite checks for WILSON_COUNT_BANDS.md, with no asymptotic inputs."""
import json
import math
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to check identities")


def interpolation():
    nodes = [F(i * i, 128) for i in (2, 3, 4)]
    x4 = F(25, 128)

    def interp(f, x):
        return sum(f(u) * math.prod((v-x)/(v-u) for v in nodes if v != u)
                   for u in nodes)

    poles = [F(0), F(1, 10**6), F(1, 32), F(1), F(10**6)]

    def mixture(x):
        return 4 - 2*x + sum(F(j+1, 3)/(a+x) for j, a in enumerate(poles))

    right = interp(mixture, x4) - mixture(x4)
    assert right > 0
    maxima = []
    for k in (1, 2, 4, 8, 16, 32):
        s = F(1, 2**k * 128)
        scale = math.prod((u-s)/(x4-u) for u in nodes)
        for a in poles:
            def kernel(x):
                return 1/(a+x)
            for x in (s, x4):
                assert kernel(x) - interp(kernel, x) == (
                    math.prod((u-x)/(a+u) for u in nodes)/(a+x))
        left = mixture(s) - interp(mixture, s)
        assert 0 < left <= scale * x4 / s * right
        maxima.append(left*s/(x4*right))
    return {"poles": list(map(str, poles)), "max_scaled_ratio": str(max(maxima)),
            "tested_angles_in_s": list(map(str, nodes + [x4]))}


def thin_grid(n, codim):
    """An explicit union of two transverse translates with nonconstant signs."""
    extent = n**codim
    sites = [(0,)*codim, tuple(range(1, codim+1))]
    beta, cap = 0.03, 8.0
    weight = cost = avg = 0
    for q in product(range(n), repeat=codim):
        angle = 2*math.pi*sum(a*b for a, b in zip(q, sites[1]))/n
        w = (1 + math.cos(angle))/extent
        assert -1e-15 <= w <= len(sites)/extent
        sigma = max(math.sin(math.pi*j/n) for j in q)
        g = min(cap, beta/sigma**2) if any(q) else cap
        weight += w
        cost += w*g
        avg += g/extent
    assert abs(weight-1) < 2e-11 and cost <= len(sites)*avg + 1e-12
    return {"codimension": codim, "n": n, "cost": round(cost, 11),
            "majorant": round(len(sites)*avg, 11)}


def heat():
    # Exact one-tick factors less than, equal to, and greater than one.
    atoms = [(F(11, 13), 7), (F(1), 103), (F(7, 6), 2), (F(1, 8), 1)]
    l, q = 3, 5

    def pair(j, static):
        return static + sum(w*a**j for a, w in atoms)

    integral = sum(w*a**l*(1-a**q)**2 for a, w in atoms)
    for static in (0, 10**18):
        assert pair(l, static)-2*pair(l+q, static)+pair(l+2*q, static) == integral
    band = [(a, w) for a, w in atoms if a >= F(4, 5) and abs(1-a**q) >= F(1, 2)]
    assert len(band) == 2 and sum(w for a, w in band)*F(4, 5)**l/4 <= integral
    return {"second_difference": str(integral), "signed_band_weight": sum(w for a, w in band),
            "invisible_static_atom": 103}


if __name__ == "__main__":
    assert F(4, 8) - 80*(F(1, 8)-F(1, 9)) == -F(11, 18)
    assert F(6, 9)/29 == F(2, 87)
    print(json.dumps({
        "resolvent": interpolation(), "heat": heat(),
        "grids": [thin_grid(n, d) for d in (1, 2, 3) for n in (12, 24, 36)],
        "scope": "Finite inequalities only. No Wilson susceptibility estimate."
    }, indent=2, sort_keys=True))
