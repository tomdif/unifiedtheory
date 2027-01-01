"""Exact finite checks for WILSON_LOCAL_PRESSURE and WILSON_REFLECTED_INCREMENT."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O for the finite checks")


def difference(values, order):
    return sum((-1)**j * comb(order, j) * values[j] for j in range(order+1))


def filters():
    checked = 0
    for k in range(1, 17):
        for seed in range(1, 17):
            f = [(seed*i*i + 2*i + 7) % 23 - 11 for i in range(k+1)]
            g = [(3*seed*i + i**3) % 31 - 15 for i in range(k+1)]
            split = sum(comb(k, j)*difference(f, j)*difference(g[j:], k-j)
                        for j in range(k+1))
            assert split == difference([x*y for x, y in zip(f, g)], k)
            z = F(seed, 9)
            assert difference([z**(2*j) for j in range(k+1)], k) == (1-z*z)**k
            checked += 1
    return checked


def dyadic():
    cases = 0
    for j in range(6, 17):
        r = 1 << j
        good = sum(32*min(2*i+1, 2*r-2*i-1) >= r for i in range(r))
        assert F(good, r) == F(31, 32)
    for dim in (3, 4):
        assert 4*F(31, 32)**dim > 3
    # Check nested isolated blocks for all subsets of an irregular layer.
    sites = [(0, 1, 1), (1, 1, 1), (3, 1, 2), (6, 4, 1), (7, 2, 7), (2, 3, 5)]
    for k in range(1, len(sites)+1):
        for layer in combinations(sites, k):
            radii = []
            for v in layer:
                d = min([8] + [max(abs(x-y) for x, y in zip(v, w))
                               for w in layer if w != v])
                radii.append(1 << (d.bit_length()-1))
            for origin in product(range(8), repeat=3):
                blocks = [tuple(((x-z)//r)*r+z for x, z in zip(v, origin))
                          for v, r in zip(layer, radii)]
                for i, j in combinations(range(k), 2):
                    assert any(x+radii[i] <= y or y+radii[j] <= x
                               for x, y in zip(blocks[i], blocks[j]))
                cases += 1
    return cases


def graphs():
    # Test the exact expansion into components before bounding the exponential.
    points = [0, 1, 3, 5, 7, 9]
    n = len(points)
    kernel = [[F(1, (abs(x-y) if x != y else 16)**4) for x in points] for y in points]
    row = max(1, max(sum(v)-v[i] for i, v in enumerate(kernel)))
    connected = {}
    expanded = {0: F(1)}
    tested = 0
    for k in range(1, n+1):
        total = 0
        for inds in combinations(range(n), k):
            mask = sum(1 << i for i in inds)
            # A self-target denotes a dummy. Closure treats the other edges as undirected.
            full = part = 0
            for targets in product(inds, repeat=k):
                links = list(zip(inds, targets))
                weight = prod(kernel[i][j] for i, j in links)
                full += weight
                seen = {inds[0]}
                for _ in range(k):
                    for i, j in links:
                        if i in seen or j in seen:
                            seen.update((i, j))
                if len(seen) == k:
                    part += weight
                tested += 1
            assert full == prod(sum(kernel[i][j] for j in inds) for i in inds)
            connected[mask] = part
            total += part
            # Choose the component containing the lowest-index site.
            expanded[mask] = sum(v * expanded[mask ^ a] for a, v in connected.items()
                                 if a & (mask & -mask) and (a & mask) == a)
            assert expanded[mask] == full
        if k == 1:
            assert total == n*F(1, 16**4)
        else:
            assert factorial(k)*total <= n*k**k*row**(k-1)
    return tested


def bridge():
    # Two-state positive symmetric transfer [[3,1],[1,3]]. Half-cuts at -8 and 8.
    # F is a reading of two adjacent times, with its denominator 4 omitted.
    half, q, k = 16, 1, 4

    def mark(u, v):
        return u+2*v+u*v

    def paths(x, y):
        for middle in product((-1, 1), repeat=half-1):
            z = (x,) + middle + (y,)
            yield z, 3**sum(a == b for a, b in zip(z, z[1:]))

    mass = joint = reflected = 0
    for x, y in product((-1, 1), repeat=2):
        left, right, reverse = Counter(), Counter(), Counter()
        score = 0
        for z, weight in paths(x, y):
            a = tuple(mark(z[7-i], z[6-i]) for i in range(k+1))
            b = tuple(mark(z[9+q+i], z[10+q+i]) for i in range(k+1))
            left[a] += weight
            right[b] += weight
            score += weight*difference([f*g for f, g in zip(a, b)], k)
        for z, weight in paths(y, x):
            # Reflection at 8 sends q+i+1,q+i+2 to offsets 7-q-i,6-q-i.
            reverse[tuple(mark(z[7-q-i], z[6-q-i]) for i in range(k+1))] += weight
        assert reverse == right
        total = sum(left.values())
        mass += total**2
        joint += total*score
        reflected += sum(wa*wb*difference([f*g for f, g in zip(a, b)], k)
                         for a, wa in left.items() for b, wb in reverse.items())
    assert mass == 4**32 + 2**32 and reflected == 0 and joint > 0

    # Independent signed-energy computation in the orthonormal transfer basis.
    levels = (4, 2)
    expected = 0
    for i, j in product(range(2), repeat=2):
        insertion = F(sum(u**i*v**j*mark(u, v)*(3 if u == v else 1)
                          for u, v in product((-1, 1), repeat=2)), 2)
        a, b = levels[i], levels[j]
        expected += insertion**2*a**(q+2)*b**(32-q-4)*(1-F(a, b)**2)**k
    assert joint == expected
    return {"half_paths": 8*2**15, "joint_mean": str(F(joint, mass*16*2**k)),
            "comparison_mean": reflected}


def likelihood():
    # A symmetric, non-stochastic positive transfer. Compare the inverse
    # conditional likelihood from cut marginals with the kernel formula.
    checked = 0
    for m in (((3, 1), (1, 3)), ((5, 2), (2, 4)), ((1, 1), (1, 1)),
              ((5, 1, 2), (1, 4, 1), (2, 1, 6))):
        sites = range(len(m))
        pairs = list(product(sites, repeat=2))
        triplets = list(product(sites, repeat=3))
        powers = [{(i, j): int(i == j) for i, j in pairs}]
        for _ in range(128):
            powers.append({(i, j): sum(powers[-1][i, k]*m[k][j] for k in sites)
                           for i, j in pairs})
        for s in (32, 64, 96, 128):
            for v in range(1, s//32+1):
                total = sum(powers[s][i, i] for i in sites)
                p = {(i, j, k): F(powers[v][i, j]*powers[v][j, k]*powers[s-2*v][k, i], total)
                     for i, j, k in triplets}
                assert sum(p.values()) == 1
                inv = {}
                for i, j, k in triplets:
                    xz = sum(p[i, y, k] for y in sites)
                    yz = sum(p[x, j, k] for x in sites)
                    z = sum(p[x, y, k] for x, y in pairs)
                    inv[i, j, k] = F(powers[2*v][i, k]*powers[s-v][j, k],
                                     powers[v][i, j]*powers[s][k, k])
                    assert inv[i, j, k] == xz*yz/(z*p[i, j, k])
                    checked += 1
                assert sum(p[a]*inv[a] for a in triplets) == 1
    return checked


if __name__ == "__main__":
    print(json.dumps({"filter_checks": filters(), "dyadic_placements": dyadic(),
                      "arrow_assignments": graphs(), "two_state_bridge": bridge(),
                      "three_cut_likelihoods": likelihood(),
                      "scope": "Finite identities and a transfer example only. No Wilson decay bound."},
                     sort_keys=True, indent=2))
