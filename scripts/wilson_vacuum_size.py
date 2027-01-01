"""Geometry, transfer and exact scalar checks for WILSON_VACUUM_SIZE.md."""
import argparse
import cmath
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, log, sqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def interfaces(shape, k, length):
    """Pack independently inside each k-tick slab, allowing leftover strips."""
    assert shape[0] % (2*k) == 0
    starts = [range(0, n-length+1, length) for n in shape]
    starts[0] = [s+i for s in range(0, shape[0], k)
                 for i in range(0, k-length+1, length)]
    owners = {}
    for base in product(*starts):
        for mu in range(4):
            ranges = [range(x+1, x+length) for x in base]
            ranges[mu] = range(base[mu], base[mu]+length)
            for point in product(*ranges):
                edge = point, mu
                assert edge not in owners
                owners[edge] = base
    boxes = len(set(owners.values()))
    assert len(owners) == boxes*4*length*(length-1)**3
    assert len(owners) - boxes*(length-1)**4 == boxes*(3*length+1)*(length-1)**3

    def step(x, mu):
        return x[:mu] + ((x[mu]+1) % shape[mu],) + x[mu+1:]

    active = seams = 0
    for x in product(*(range(n) for n in shape)):
        slab = x[0]//k
        for mu, nu in combinations(range(4), 2):
            edges = [(x, mu), (x, nu), (step(x, mu), nu), (step(x, nu), mu)]
            hit = {owners[e] for e in edges if e in owners}
            assert len(hit) <= 1
            if mu != 0 and x[0] % k == 0:
                assert not hit
                seams += 1
            if hit:
                assert next(iter(hit))[0]//k == slab
                active += 1
    assert active and seams
    return dict(boxes=boxes, faces_with_free_links=active, fixed_switch_faces=seams)


def multiply(a, b):
    return tuple(tuple(sum(a[i][l]*b[l][j] for l in range(2)) for j in range(2))
                 for i in range(2))


def power(a, n):
    out = ((1, 0), (0, 1))
    for _ in range(n):
        out = multiply(out, a)
    return out


def trace(a):
    return a[0][0]+a[1][1]


def transfer(z):
    # Two unit quaternions 1,i. Crossing price 1 for a change, static price x.
    # With half the static price on each end the kernel is complex symmetric.
    w = cmath.exp(-1.5*z)
    return ((1, w), (w, cmath.exp(-z)))


def alternating_trace(k, r, z):
    """Compute (8) independently by enumerating every closed two-state path."""
    n = k*r
    signs = [(-1)**(i//k) for i in range(n)]
    normalizer = phase = 0
    for x in product((0, 1), repeat=n):
        a = alt = 0
        for i, state in enumerate(x):
            crossing = state != x[(i+1) % n]
            a += state+crossing
            alt += signs[i]*crossing + (signs[i-1]+signs[i])*state//2
        weight = exp(-z.real*a)
        normalizer += weight
        phase += weight*cmath.exp(-1j*z.imag*alt)
    block = multiply(power(transfer(z.conjugate()), k), power(transfer(z), k))
    value = trace(power(block, r//2))
    assert abs(value-phase) <= 2e-11*normalizer
    assert abs(normalizer-trace(power(transfer(z.real), n))) <= 2e-11*normalizer
    assert value.real >= -1e-12 and abs(value) <= normalizer*(1+1e-11)
    return abs(value)/normalizer


def transfer_checks():
    ratios = [alternating_trace(k, r, t+1j*y)
              for (k, r), t, y in product(((2, 2), (3, 2), (2, 4), (3, 4)),
                                           (.3, 1.2), (.17, .9, 1.8))]
    assert min(ratios) < .8

    def log_norm(t, k, q):
        s = exp(-t)
        root = sqrt((1-s)**2+4*s**3)
        eigenvalues = ((1+s+root)/2, (1+s-root)/2)
        assert min(eigenvalues) > 0
        return k/q*log(sum(x**q for x in eigenvalues))

    checks = fractional = 0
    for k, m in product((2, 3, 5), (2, 3, 6)):
        for q in range(2*k+1, 2*m*k):
            theta = (Q(1, 2)-Q(k, q))/(Q(1, 2)-Q(1, 2*m))
            assert 0 < theta < 1
            assert Q(k, q) == (1-theta)/2+theta/(2*m)
            s_dual = Q(q, q-k)
            assert s_dual*(1-(1-theta)/2-theta/(2*m)) == 1
            for a, b in ((.25, 1.5), (1.5, .25), (.9, .9)):
                avg = (1-theta)*a+theta*b
                # Before quadratic subtraction one can bound both vertical
                # lines by the real endpoints using the triangle inequality.
                cap = (1-theta)*log_norm(a, k, 2*k)+theta*log_norm(b, k, 2*m*k)
                assert log_norm(avg, k, q) <= cap+1e-12
                checks += 1
                fractional += int(q % k != 0)
    return dict(alternating_paths_cases=len(ratios), interpolation_cases=checks,
                nonintegral_schatten_cases=fractional, min_trace_ratio=round(min(ratios), 8))


def scalar_checks():
    assert Q(5, 2)+11-Q(29, 2) == -1
    assert Q(49, 256) > Q(1, 29)
    assert Q(1, 116)-Q(1, 58) == -Q(1, 116)
    cancellations = 0
    for L, v, r in product((8, 12, 22), (Q(1, 2), 1, 4, 9, 25, 36), (2, 4, 12)):
        # k V_perp / D^4 = 1, and y = hv. Quartic factor at Re(aw)=1.
        cost = Q(9, 4)*L*v**2
        if v <= L:
            damping = (Q(9, 4)-Q(1, L))*r*L*v**2
            cost -= damping/r
            assert cost == v**2
        assert cost-v**4+6*v**2-1 <= Q(49, 4)
        cancellations += 1
    dyadic = 0
    for alpha, beta, center, width in product((0, Q(1, 10)), (1, 3),
                                               (Q(-1, 4), 0, Q(1, 8)), (Q(1, 16), Q(1, 4))):
        # A nonnegative pressure difference with a common volume polynomial.
        def score(x):
            bulk = 7-13*x+Q(9, 4)*x*x
            d = alpha+beta*(x-center)**2
            n, m, m_next = 12, 4, 9
            left = m*(n**4*bulk+d)
            right = m_next*(2*n)**4*bulk
            assert left/m-right/(16*m_next) == d
            return d

        assert (-2*beta*center)**2 <= 4*beta*score(0)
        average = (score(-width)+4*score(0)+score(width))/6
        assert average-score(0) == beta*width**2/3
        dyadic += 1
    return dict(damping_cases=cancellations, dyadic_cases=dyadic)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Finite geometry, two-state transfer identities and scalar arithmetic only.",
                interiors=[interfaces((8, 6, 6, 6), 4, 2), interfaces((14, 7, 6, 8), 7, 3)],
                transfer=transfer_checks(), scalar=scalar_checks())
    record = json.dumps(data, sort_keys=True, indent=2, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_vacuum_size.json").write_text(record)
    print(record, end="")
