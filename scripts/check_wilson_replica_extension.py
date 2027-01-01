"""Exact finite checks for WILSON_REPLICA_EXTENSION.md. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import json


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def schedule(values, refined):
    beta, a, d, v, r, c, dc, vc, rc, ell, theta = map(Q, values.split())
    half, three_halves = Q(1, 2), Q(3, 2)
    h, hc = a + d, r + c + dc
    separations = []
    for order, height, move, radius in [(a, h, v, r), (c, hc, vc, rc)]:
        assert 0 < order < move < radius < 1
        assert order + height < 1
        margins = [move - height, radius - order - move]
        assert margins == [Q(".00225")]*2
        assert 200000 * min(margins) > 20 + 2 + 1
        separations.append(dict(support=height, node_spacing=move-order,
                                time_filter_gain=margins[0], diagonal_gain=margins[1]))

    assert 0 < 2*beta < a < ell and Q("1.02")*ell < c
    assert 0 < d and 0 < dc and max(c, ell) < 3*r < 2
    assert beta + d/2 < Q(".1")
    assert c + 3*rc < 3
    cost = (three_halves if refined else 2)*c
    motion = half + r - three_halves*rc - cost
    assert motion > theta > 2*beta
    assert 3*r + beta < three_halves
    assert three_halves + beta < 4  # ordered tuple count after S^(-j/2)
    gains = dict(restore=d/2 - 2*beta, quadratic=theta - 2*beta,
                 cycle_cross=3 - 2*beta)
    crude = three_halves - 6*r - 3*beta
    if refined:
        assert crude < 0  # the deterministic cubic estimate alone is insufficient
        gains.update(cubic=three_halves - Q(9, 2)*r - 3*beta - ell/2,
                     quartic_tail=3 - 9*r - 4*beta)
    else:
        gains.update(cubic_tail=crude)
    assert min(gains.values()) == Q(".00075")
    g_power = (three_halves-beta)/4
    assert g_power == Q(".367" if refined else ".367875")
    assert 8 < 64**2
    return dict(beta=beta, g_decay=g_power, separations=separations,
                parameters=dict(a=a, d=d, v=v, r=r, c=c, dc=dc, vc=vc,
                                rc=rc, ell=ell, theta=theta),
                layer_motion_gain=motion,
                layer_slack=motion-theta, s1_slack=c-Q("1.02")*ell,
                truncation_slack=a-2*beta, exceptional_slack=ell-a,
                holder_argument=beta+d/2, gains=gains,
                trace_decay=min(gains.values()), operator_decay=min(gains.values())/4)


def positive_moves():
    """All inclusion patterns and node choices in a three-move example."""
    V, period = 13, 512
    checked = 0
    for s in product(range(V, 2*V+1), repeat=3):
        for member in product([0, 1], repeat=3):
            if all(member):
                continue
            target = sum(s)
            other = sum(si*bi for si, bi in zip(s, member))
            delta = (target-other) % period
            assert V <= min(delta, period-delta) <= 6*V
            checked += 1
    return checked


def reflection():
    """Pointwise inequality, including strict threshold endpoints, and odd tests."""
    def g(x, t):
        return int(x > t) - int(x < -t)

    pointwise = moments = 0
    for x, y in product(range(-12, 13), repeat=2):
        for t in range(13):
            assert int(abs(x) > 3*t) <= 2*int(abs(x-y) > 2*t) + g(x, t)*g(y, t)
            pointwise += 1
    for n in range(1, 9):
        pairs = [(x, y, n*n-x*y) for x, y in product(range(-n, n+1), repeat=2)]
        assert all(w >= 0 for x, y, w in pairs)
        for t in range(n+1):
            assert sum(w*g(x, t)*g(y, t) for x, y, w in pairs) <= 0
        for p in (1, 2, 4, 8, 16, 32):
            left = sum(w*abs(2*x)**p for x, y, w in pairs)
            right = 2*sum(w*abs(3*(x-y))**p for x, y, w in pairs)
            assert left <= right
            moments += 1
    return dict(pointwise=pointwise, weighted_moments=moments)


def forests():
    """Count all placements on small circles, allowing repeated sites."""
    tested = sparse = 0
    for M in (5, 7, 13):
        for radius in (0, 1):
            d = 2*radius + 1
            for p in (2, 4, 6):
                if M == 13 and p == 6:
                    continue
                near = [{(x+i) % M for i in range(-radius, radius+1)}
                        for x in range(M)]
                # Rotating the first position to zero preserves all neighborhoods.
                count = 0
                for rest in product(range(M), repeat=p-1):
                    loc = (0,) + rest
                    if all(any(j != k and loc[k] in near[x] for k in range(p))
                           for j, x in enumerate(loc)):
                        count += M
                assert count <= p**p * (M*d)**(p//2)
                upper = sum(comb(p, j)*M**j*(p*d)**(p-j) for j in range(1, p//2+1))
                assert count <= upper
                if p*d < M:
                    assert upper <= 2**p * (M*p*d)**(p//2)
                    sparse += 1
                tested += 1
    return dict(rings=tested, sparse_rings=sparse)


def triples():
    """Exact cubic coefficient on every undirected graph of order at most five."""
    graphs = ordered = 0
    for n in range(1, 6):
        vertices = range(n)
        edges = list(combinations(vertices, 2))
        for mask in range(1 << len(edges)):
            nb = [{i} for i in vertices]
            for bit, (i, j) in enumerate(edges):
                if mask & (1 << bit):
                    nb[i].add(j)
                    nb[j].add(i)
            d = max(map(len, nb))
            w = [(-1)**i*(i+2) for i in vertices]
            direct = grouped = 0
            for i, j in product(vertices, repeat=2):
                L = nb[i] | nb[j] if j in nb[i] else nb[i] & nb[j]
                assert len(L) <= 2*d
                assert not L or any(j in nb[k] for k in nb[i])
                grouped += w[i]*w[j]*sum(w[k] for k in L)
                for k in vertices:
                    ij, jk, ki = j in nb[i], k in nb[j], i in nb[k]
                    retained = (ij or ki) and (ij or jk) and (jk or ki)
                    assert retained == (k in L)
                    if retained:
                        direct += w[i]*w[j]*w[k]
                    ordered += 1
            assert Q(direct, 6) == Q(grouped, 6)
            graphs += 1
    return dict(graphs=graphs, ordered_triples=ordered)


def main():
    rows = [schedule(".0285 .05725 .1155 .175 .2345 .0588 .001 .29655 .3576 .0575 .060",
                     False),
            schedule(".032 .0641 .1295 .19585 .2622 .0656 .0005 .33055 .3984 .0642 .065",
                     True)]
    report = dict(rows=rows, positive_moves=positive_moves(), reflection=reflection(),
                  forests=forests(), triples=triples(),
                  scope="Exact exponents and finite counting identities only")
    print(json.dumps(report, default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
