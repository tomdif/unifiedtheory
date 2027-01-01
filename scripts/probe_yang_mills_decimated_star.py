"""Check star integration and its signed weak-field projections on explicit data."""

from itertools import product
from math import cos, exp, isclose, log, pi, sin, sqrt


def central_haar_statistics(t):
    # Integrate exp(-t (1-Re q)) against Haar, resolving its peak at large t.
    scale = sqrt(max(t, 1.0))
    limit = min(pi * scale, 14.0)
    steps = 5000
    total = first = second = 0.0
    for j in range(steps):
        angle = ((j + 0.5) * limit / steps) / scale
        price = 2 * sin(angle / 2) ** 2
        w = sin(angle) ** 2 * exp(-t * price)
        total += w
        first += w * price
        second += w * price**2
    z_scaled = total * (2 / pi) * limit / (steps * scale)
    return log(z_scaled), 1 - first / total, second / total - (first / total) ** 2


def star_potential(beta, q):
    r = sqrt(36 - 2 * q)
    full, _, _ = central_haar_statistics(6 * beta)
    local, _, _ = central_haar_statistics(r * beta)
    return 2 * beta * q / (6 + r) + full - local


def check_haar_integrals():
    beta = 17.0
    q = 3.2
    r = sqrt(36 - 2 * q)
    _, m, _ = central_haar_statistics(beta * r)
    delta = 1e-4
    slope = 3 * (star_potential(beta, q + delta) - star_potential(beta, q - delta)) / delta
    assert isclose(slope, 6 * beta * m / r, rel_tol=1e-8)
    # One-star limits at a preset deficit, independent of the Maxwell model.
    beta, deficit = 500, 4.0
    r = 6 - deficit / beta
    q = 6 * deficit / beta - deficit**2 / (2 * beta**2)
    _, m, variance = central_haar_statistics(beta * r)
    assert abs((6 * beta * m / r - beta) - (deficit / 6 - 0.25)) < 0.001
    assert abs(beta**2 * variance - 1 / 24) < 0.0003
    residual = beta * (star_potential(beta, q) - beta * q / 6)
    assert abs(residual - (deficit**2 / 12 - deficit / 4)) < 0.002
    k1, k2 = 6 * beta - 1, 6 * beta - 4
    f1, _, _ = central_haar_statistics(k1)
    f2, _, _ = central_haar_statistics(k2)
    fm, _, _ = central_haar_statistics((k1 + k2) / 2)
    assert abs(beta**2 * (f1 + f2 - 2 * fm) - 9 / 96) < 0.0003
    print("Haar quadrature passed for the local slope, action correction and swap affinity.")


def lattice_star(side):
    # Integrate the lattice curl symbol for all six signed squares that share a link.
    phases = [complex(cos(2*pi*(j+0.5)/side), sin(2*pi*(j+0.5)/side)) for j in range(side)]
    matrix = [[0.0] * 6 for _ in range(6)]
    cross_integral = 0.0
    for k in product(phases, repeat=4):
        w = sum(2 * (1 - z.real) for z in k)
        cross_integral += (1-k[1].real) * (1-k[2].real) / w
        rows = []
        for nu in range(1, 4):
            for factor in (1, -k[nu].conjugate()):
                rows.append((nu, factor * (1-k[nu]), factor * (k[0]-1)))
        for i, (nu, a, b) in enumerate(rows):
            for j, (other, c, d) in enumerate(rows):
                val = (a * c.conjugate()).real
                if nu == other:
                    val += (b * d.conjugate()).real
                matrix[i][j] += val / w
    return [[entry/side**4 for entry in row] for row in matrix], cross_integral / side**4


def check_maxwell_star():
    matrix, c = lattice_star(9)
    odd, even = 4*c, 1-6*c
    for i, row in enumerate(matrix):
        for j, actual in enumerate(row):
            expected = c
            if i == j:
                expected = 0.5
            elif i//2 == j//2:
                expected = 0.5 - 4*c
            assert isclose(actual, expected, abs_tol=1e-12)
        assert isclose(sum(row), 1, abs_tol=1e-12)
    assert min(odd, even) >= 3/16
    variance = (9*odd**2 + 6*even**2)/2
    assert variance >= 1.2
    # Check the separated response by changing one odd-mode Gaussian variance.
    # Differentiating its expectation implements the connected quadratic insertion.
    def mean_energy(shift):
        eigenvalues = [odd + shift] + [odd]*8 + [even]*6
        mean = sum(eigenvalues)/2
        var = sum(v*v for v in eigenvalues)/2
        return mean, var + mean**2
    plus, minus = mean_energy(1e-4), mean_energy(-1e-4)
    ratio = (plus[1]-minus[1]) / (plus[0]-minus[0])
    assert isclose(ratio, 6 + 2*odd, rel_tol=1e-10)
    # Directional leading Wick Gram, counting shared coordinate two-planes.
    for i in range(4):
        planes = {frozenset((i, j)) for j in range(4) if j != i}
        for k in range(4):
            others = {frozenset((k, j)) for j in range(4) if j != k}
            assert 6 * len(planes & others) == 6 + 12*(i == k)
    # Independent gamma moments for the odd/even fluctuations.
    def moment(shape, scale, power):
        value = 1.0
        for j in range(power):
            value *= (shape + j) * scale
        return value

    def mean_monomial(i, j):
        return moment(4.5, odd, i) * moment(3.0, even, j)

    terms = [(2, 0, 1), (1, 1, 2), (0, 2, 1),
             (1, 0, -6-2*odd), (0, 1, -6-2*even)]
    def shifted_mean(x, y):
        return sum(weight * mean_monomial(x+i, y+j) for i, j, weight in terms)

    for x, y in ((1, 0), (0, 1)):
        assert abs(shifted_mean(x, y) - shifted_mean(0, 0) * mean_monomial(x, y)) < 1e-12
    # For the nine cross-correlated odd modes, orthogonal polynomials
    # of the gamma radial variable give this quartic Wick variance.
    def radial_poly_sq():
        shape = 4.5
        poly = (shape * (shape + 1), -2 * (shape + 1), 1)
        return sum(a*b*moment(shape, 1, i+j)
                   for i, a in enumerate(poly) for j, b in enumerate(poly))
    assert isclose(2**4 * radial_poly_sq(), 792, abs_tol=1e-10)
    print(f"Fourier grid {9}^4: odd eigenvalue {odd:.6f}, even {even:.6f}.")
    print(f"Signed potential and score shifts on this quadrature: {ratio/12-0.25:.6f}, {ratio/12:.6f}.")
    print("Independent gamma moments confirm quadratic cancellation and quartic coefficient 792.")


if __name__ == "__main__":
    check_haar_integrals()
    check_maxwell_star()
