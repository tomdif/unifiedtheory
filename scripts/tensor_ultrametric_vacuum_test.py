"""Independent tree and singlet-cut checks for §§200–201. Run with python3."""

from fractions import Fraction
from itertools import combinations
from math import cos, cosh, dist, pi, sin, sinh, sqrt, tan, tanh
from random import Random

from scipy.integrate import quad
from scipy.optimize import brentq


def tree_checks():
    # Random positive integer edges, with paths represented by their edge sets.
    rng = Random(324)
    weights = [rng.randrange(1, 13) for _ in range(40)]
    paths = [set()]
    for i in range(1, len(weights)):
        paths.append(paths[rng.randrange(i)] | {i})

    def distance(i, j):
        return sum(weights[e] for e in paths[i] ^ paths[j])

    def pairing_sums(d, i, j, k, l):
        return sorted((d(i, j) + d(k, l), d(i, k) + d(j, l),
                       d(i, l) + d(j, k)))

    for points in combinations(range(len(weights)), 4):
        low, mid, high = pairing_sums(distance, *points)
        assert low <= mid == high
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    sums = pairing_sums(lambda i, j: dist(square[i], square[j]), 0, 1, 2, 3)
    assert abs(sums[2] / sums[1] - sqrt(2)) < 1e-14

    # Exact inverse of the radial Dirichlet graph Laplacian, boundary depth D.
    # Direct tridiagonal elimination uses no ansatz for the radial profile.
    for p in [2, 3, 5]:
        depth = 10
        diag = [Fraction(p + 1)] * depth
        upper = [Fraction(-(p + 1))] + [Fraction(-p)] * (depth - 2)
        rhs = [Fraction(1)] + [Fraction(0)] * (depth - 1)
        for i in range(1, depth):
            factor = -1 / diag[i - 1]
            diag[i] -= factor * upper[i - 1]
            rhs[i] -= factor * rhs[i - 1]
        value = Fraction(0)
        for i in reversed(range(depth)):
            value = (rhs[i] - (upper[i] * value if i < depth - 1 else 0)) / diag[i]
            expected = Fraction(p, p*p - 1) * (Fraction(1, p**i) - Fraction(1, p**depth))
            assert value == expected
        # Actual edge counting on the explicit rooted regular tree through depth 5.
        edges, current, last = [], [0], 0
        for level in range(5):
            children = []
            for parent in current:
                for _ in range(p + (level == 0)):
                    last += 1
                    edges.append((parent, last))
                    children.append(last)
            current = children
        interior = sorted(set(range(last + 1)) - set(current))
        for chance in (.2, .55, 1):
            region = {i for i in interior if rng.random() < chance}
            inside = sum(i in region and j in region for i, j in edges)
            boundary = sum((i in region) != (j in region) for i, j in edges)
            assert boundary == (p - 1) * len(region) + 2 * (len(region) - inside)
    print(f"Tree quartets, cut counts and Dirichlet inverses passed. Square distortion {sqrt(2):.8f}")


def space_form(k):
    if k > 0:
        u = sqrt(k)
        return lambda t: sin(u*t)/u, lambda t: cos(u*t), lambda t: tan(u*t)/u
    if k < 0:
        u = sqrt(-k)
        return lambda t: sinh(u*t)/u, lambda t: cosh(u*t), lambda t: tanh(u*t)/u
    return lambda t: t, lambda t: 1., lambda t: t


def cut_area(k, radius, length):
    """Two independent evaluations using start sites and crossing chords."""
    s, c, t = space_form(k)
    assert 0 < length < radius
    assert k <= 0 or radius + length < pi / (2 * sqrt(k))

    def crossing_density(r):
        if k:
            cos_limit = (c(r)*c(length) - c(radius)) / (k*s(r)*s(length))
        else:
            cos_limit = (radius**2 - r**2 - length**2) / (2*r*length)
        probability = (1 - max(-1., min(1., cos_limit))) / 2
        return 4*pi*s(r)**2 * probability

    integral = quad(crossing_density, radius-length, radius, epsabs=1e-12)[0]
    b = quad(lambda z: t(z / 2)**2, 0, length)[0] / length
    area = 4*pi*s(radius)**2
    return 4*integral/length, area - (4*pi-k*area)*b


def singlet_cut_checks():
    base_radius, length = .8, .13
    volume = 4*pi*base_radius**3/3

    def fixed_volume_cut(k):
        s, _, _ = space_form(k)
        radius = brentq(lambda r: 4*pi*quad(lambda x: s(x)**2, 0, r)[0]-volume,
                        base_radius/2, 1.5*base_radius, xtol=1e-14)
        observed, expected = cut_area(k, radius, length)
        assert abs(observed-expected) < 3e-8
        return observed

    for k in (-.6, 0., .6):
        fixed_volume_cut(k)
    # A symmetric finite difference in curvature at constant physical volume.
    step = .001
    slope = (fixed_volume_cut(step)-fixed_volume_cut(-step))/(2*step)
    ideal = -4*pi*base_radius**4 / 5
    finite = ideal + 4*pi*base_radius**2 * length**2/12 - 4*pi*length**4/120
    assert abs(slope-finite) < 4e-7
    print(f"Fixed-volume curvature slope {slope:.8f}, finite-bond prediction {finite:.8f}, "
          f"zero-length limit {ideal:.8f}")


def density_corrected_wave():
    """Projection of the 3D inverse-length ball onto its first coordinate."""
    x = .8
    rho = lambda z: 1 + .45*cos(z)
    probe = lambda z: sin(2*z)
    laplace = -4*probe(x)
    drifted = laplace + 2*(-.45*sin(x))/rho(x)*(2*cos(2*x))
    for eps in [.42, .21, .105, .0525]:
        multiplier = (sin(eps/2)/(eps/2))**2
        degree = lambda z: 1 + .45*multiplier*cos(z)

        def mean(f):
            return quad(lambda s: (1-abs(s))*f(x+eps*s), -1, 1, points=[0])[0]

        def generator(weight):
            return (12/eps**2)*mean(lambda z: weight(z)*(probe(z)-probe(x)))/mean(weight)

        raw = generator(rho)
        corrected = generator(lambda z: rho(z)/degree(z))
        assert abs(raw-drifted) < 1.2*eps**2
        assert abs(corrected-laplace) < 1.2*eps**2
    assert abs(corrected-laplace) < abs(raw-laplace)/6
    print(f"Nonuniform sites: raw wave generator {raw:.8f}, corrected {corrected:.8f}, "
          f"Laplace-Beltrami {laplace:.8f}")


if __name__ == "__main__":
    tree_checks()
    singlet_cut_checks()
    density_corrected_wave()
