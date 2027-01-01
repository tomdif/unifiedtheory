#!/usr/bin/env python3
"""Finite checks for WILSON_ADJOINT_PRESSURE.md. JSON on stdout."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json


def popcount(mask):
    return bin(mask).count("1")


def basis(words):
    pivots = {}
    for a in words:
        while a:
            pivot = a.bit_length()
            if pivot in pivots:
                a ^= pivots[pivot]
            else:
                pivots[pivot] = a
                break
    return list(pivots.values())


def span(rows):
    values = [0]
    for row in rows:
        values += [x ^ row for x in values]
    return values


def check_complex(dim):
    """Each periodic length is two, keeping both positive link origins."""
    sites = 2**dim
    planes = list(combinations(range(dim), 2))
    faces = len(planes)*sites
    boundaries = [0]*(dim*sites)
    stacks = [0]*len(planes)
    readings = [0]*len(planes)
    for x in range(sites):
        for p, (i, j) in enumerate(planes):
            bit = 1 << (len(planes)*x+p)
            for k, other in [(i, j), (j, i)]:
                boundaries[dim*x+k] ^= bit
                boundaries[dim*(x ^ (1 << other))+k] ^= bit
            mask = (1 << i) + (1 << j)
            if x & mask == mask:
                stacks[p] ^= bit
            if x & mask == x:
                readings[p] ^= bit
    cube_rows = []
    for x in range(sites):
        for axes in combinations(range(dim), 3):
            mask = 0
            for i in axes:
                p = planes.index(tuple(k for k in axes if k != i))
                for y in [x, x ^ (1 << i)]:
                    mask ^= 1 << (len(planes)*y+p)
            cube_rows.append(mask)
    cob = basis(boundaries)
    assert len(cob) == (dim-1)*sites+1-dim
    assert len(basis(cob+stacks)) == faces-len(basis(cube_rows))
    assert all(popcount(a & c) % 2 == 0 for a in cob+stacks for c in cube_rows)

    def period(a):
        return sum((popcount(a & row) % 2) << j for j, row in enumerate(readings))

    assert all(period(a) == 0 for a in cob)
    assert all(period(a) == j for j, a in enumerate(span(stacks)))
    if dim == 4:
        assert len(cob) + 3 == 3*sites and len(stacks) == 6
        return {"sites": sites, "faces": faces, "exact_rank": len(cob),
                "closed_rank": faces-len(basis(cube_rows)),
                "flux_classes": len(span(stacks))}
    # Exhaust a smaller torus. The formal local fugacity of a negative bit is 1/2.
    q = sum(1 << i for i in range(faces) if (i*i + 2*i + 7) % 11 < 3)
    by_class = [0]*(1 << len(stacks))
    all_signs = span(basis(cob+stacks))
    for z in all_signs:
        s = q ^ z
        assert all(popcount((s ^ q) & row) % 2 == 0 for row in cube_rows)
        by_class[period(s ^ q)] += 1 << (faces-popcount(s))
    exacts = span(cob)
    for w, twist in enumerate(span(stacks)):
        direct = sum(1 << (faces-popcount(q ^ twist ^ a)) for a in exacts)
        assert by_class[w] == direct
    return {"sites": sites, "valid_sign_patterns": len(all_signs),
            "flux_classes": len(by_class), "all_class_sums_match": True}


def check_local_factorization():
    """Exhaust a path with pair constraints, two rough groups and a free middle."""
    n, k = 26, 4
    full = (1 << n)-1
    left, right = 1, 1 << (n-1)
    rough = left | right
    assert n-1 > 4*k+4
    pairs = [3 << i for i in range(0, n, 2)]

    def neighbors(a):
        return (a | (a << 1) | (a >> 1)) & full

    def defect(a):
        return sum((popcount(a & pair) % 2) << i for i, pair in enumerate(pairs))

    def components(a):
        while a:
            c = a & -a
            while neighbors(c) & a != c:
                c = neighbors(c) & a
            yield c
            a ^= c

    @lru_cache(None)
    def weight(a):
        if not a:
            return F(1)
        bit = a & -a
        return weight(a ^ bit) / (2 + bit.bit_length() % 5)

    good = []
    for s in span(pairs):
        s ^= rough
        assert defect(s) == defect(rough)
        if all(popcount(c) <= k for c in components(s)):
            good.append(s)

    def local_list(mark):
        area = mark
        for _ in range(k):
            area = neighbors(area)
        result = []
        sub = area
        while sub:
            if defect(sub) == defect(mark) and all(
                    popcount(c) <= k and c & neighbors(mark) for c in components(sub)):
                result.append(sub)
            sub = (sub-1) & area
        return result

    gas = [((1 << size)-1) << i for size in range(1, k+1)
           for i in range(n-size+1) if not defect(((1 << size)-1) << i)]

    @lru_cache(None)
    def polymer(region):
        if not region:
            return (F(1),) + (F(0),)*n
        f = region & -region
        result = list(polymer(region ^ f))
        for c in gas:
            if not c & f or c & region != c:
                continue
            degree = popcount(c)
            smaller = polymer(region & ~neighbors(c))
            for i in range(n+1-degree):
                result[degree+i] += weight(c)*smaller[i]
        return tuple(result)

    @lru_cache(None)
    def log_trunc(region):
        poly = polymer(region)
        assert poly[0] == 1
        # P' = P (log P)' determines every coefficient over the rationals.
        coeff = [F(0)]
        for i in range(1, k+1):
            coeff.append(poly[i] - sum(
                (j*coeff[j]*poly[i-j] for j in range(1, i)), F(0))/i)
        return sum(coeff)

    u0 = full & ~neighbors(rough)
    connected_terms = {}
    for size in range(1, k+1):
        for i in range(n-size+1):
            area = ((1 << size)-1) << i
            if area & u0 != area:
                continue
            sub, total = area, F(0)
            while sub:
                total += (-1)**(size - popcount(sub)) * log_trunc(sub)
                sub = (sub-1) & area
            connected_terms[area] = total
    assert sum(connected_terms.values()) == log_trunc(u0)
    la, ra = local_list(left), local_list(right)
    result = F(0)
    for a in la:
        for b in ra:
            ua, ub = neighbors(a), neighbors(b)
            u = u0 & ~(ua | ub)
            assert all(not (y & ua and y & ub) for y in connected_terms)
            ca = sum(c for y, c in connected_terms.items() if y & ua)
            cb = sum(c for y, c in connected_terms.items() if y & ub)
            assert log_trunc(u) == log_trunc(u0)-ca-cb
            result += weight(a)*weight(b)*sum(polymer(u))
    assert result == sum(weight(s) for s in good)
    return {"model": "path with binary pair constraints",
            "vertices": n, "K": k, "good_patterns": len(good),
            "anchor_tuples": len(la)*len(ra), "weighted_sum": str(result),
            "log_at_base_region_through_order_K": str(log_trunc(u0))}


def check_constants():
    # e > 8/3, so exp(3) > 16 and the recurrence majorant is small.
    assert F(8, 3)**3 > 16
    assert 48 + 4*3 + 3*3 < 80
    assert F(8, 3)**12 > 81920 and 6*12 < F(81920, 1024)
    g = F(2**21)*(F(3, 8)**25)
    assert 400*g < 1 and g/(1-400*g) < F(1, 2)
    assert 6**2*F(2, 32) < 4
    assert 42 < 8**2 and 768*F(1, 2048) < F(1, 2)
    assert 12 == 2*6 and 36 == 2*12+12
    assert 768 == 2*64*6 and 1548 == 2*768+12 and 1584 == 1548+36
    for k in range(1, 128):
        radius = 4*k + 4
        assert 2*k*radius <= 8*(k+1)**2
        assert radius-2*(k+1) > k
        assert k*radius+2*k+2 <= 16*(k+1)**2
    for j in range(1, 257):
        assert j*(F(1, j) + F(1, 16*(j+1))) < F(17, 16)
        for m, nxt in [(j, j+1), ((j+1)**2, (j+2)**2)]:
            for one, two in [(1548, 3096), (36, 72)]:
                assert F(one*m, m)+F(one*16*nxt, 16*nxt) == two
    return {"polymer_ratio_upper": str(g/(1-400*g)),
            "exception_prefactor": 768, "log_error_prefactor": 1548,
            "ordinary_exception_prefactor": 12, "ordinary_log_error_prefactor": 36,
            "two_box_volume_prefactor": 3096, "two_box_ordinary_volume_prefactor": 72,
            "short_clock_log8_factor_bound": "17/16"}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps({
        "scope": "Finite algebra and combinatorics. No Wilson large-volume estimate.",
        "four_dimensional_fluxes": check_complex(4),
        "three_dimensional_enumeration": check_complex(3),
        "local_factorization": check_local_factorization(),
        "constants": check_constants(),
    }, indent=2, sort_keys=True))
