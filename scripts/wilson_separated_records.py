"""Check the probability calculations of WILSON_SEPARATED_RECORDS.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json

if not __debug__:
    raise RuntimeError('Run without -O to check the inequalities')


def binary():
    # A noisy hidden sign. Correlations need not be pairwise independent.
    p = [F(1, 4), F(2, 3), F(1, 2), F(4, 5), F(3, 7), F(1, 5)]
    m = len(p)
    r = F(1, 23)
    a = [r*r/(u*(1-u)) for u in p]
    z = [r/min(u, 1-u) for u in p]
    second = prod(1+x for x in a)-1-sum(a)
    uniform = prod(1+x for x in z)-1-sum(z)
    size = [tuple(s) for k in range(m+1) for s in combinations(range(m), k)]
    d1 = d2 = dmax = F(0)
    for bits in product((0, 1), repeat=m):
        def mass(sign):
            return prod((u+sign*r if bit else 1-u-sign*r) for u, bit in zip(p, bits))

        base = mass(0)
        ratio = (mass(1)+mass(-1))/(2*base)
        basis = [(bit-u)*r/(u*(1-u)) for bit, u in zip(bits, p)]
        assert ratio == sum(prod(basis[i] for i in s) for s in size if len(s) % 2 == 0)
        d1 += base*abs(ratio-1)
        d2 += base*(ratio-1)**2
        dmax = max(dmax, abs(ratio-1))
    assert d2 == sum(prod(a[i] for i in s) for s in size if s and len(s) % 2 == 0)
    assert d2 <= second and dmax <= uniform
    # Haar on this toy space is uniform on two symbols, so the density cost is 2r.
    assert d1 <= (1+2*r)**m-1-m*2*r
    return {"tv": str(d1), "chi_square": str(d2), "chi_square_bound": str(second),
            "max_density_error": str(dmax), "uniform_bound": str(uniform)}


def spacing(dimension, power):
    gamma = dimension/(dimension + power)
    assert dimension*(1-gamma) == power*gamma
    return [str(gamma), str(power*gamma)]


def walls():
    side, margin = 73, 3
    bases = [tuple((17*i*i+13*t*i+3*t) % side for t in range(4)) for i in range(128)]
    # Minimize the union bound on the number of bad points one coordinate at a time.
    losses = [[sum(min((x[t]-a) % side, (a-x[t]) % side) < margin for x in bases)
               for a in range(side)] for t in range(4)]
    assert all(sum(lst) == (2*margin-1)*len(bases) for lst in losses)
    shift = [lst.index(min(lst)) for lst in losses]
    bad = sum(any(min((v-a) % side, (a-v) % side) < margin
                  for v, a in zip(x, shift)) for x in bases)
    assert bad <= sum(min(lst) for lst in losses) <= 4*(2*margin-1)*len(bases)/side
    return {"points": len(bases), "bad": bad, "shift": shift}


if __name__ == "__main__":
    grid = {str(d): [spacing(d, F(25, k)) for k in (8, 4)] for d in (3, 4)}
    assert grid["4"] == [["32/57", "100/57"], ["16/41", "100/41"]]
    assert grid["3"][0][0] == "24/49" and grid["3"][1][0] == "12/37"
    print(json.dumps({"binary": binary(), "walls": walls(), "spacing_and_count_powers": grid,
                      "scope": "Finite tests only. No Wilson root estimate."}, indent=2,
                     sort_keys=True))
