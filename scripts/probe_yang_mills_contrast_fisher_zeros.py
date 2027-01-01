"""Finite comparisons for WilsonContrastFisherZerosAndThermalCurvature.txt."""

from fractions import Fraction
from math import exp, expm1, log1p

import mpmath as mp


def check_pinching_zeros():
    mass_period = mp.mpf("1.3")
    strong, weak = mp.mpf("0.9"), mp.mpf("0.1")
    sigma = mp.log(strong / weak)
    block_mean = (1 + 2 * strong * weak) / 3
    quadratic = strong * weak * sigma**2 / (1 + 2 * strong * weak)
    limit = 1j * mp.sqrt(mass_period**2 + (mp.pi / 3)**2) / quadratic
    errors = []
    for n in (12, 48, 192, 768):
        mixing = -mp.expm1(-mass_period / n)
        theta = mp.pi / (3 * n)
        phase = mp.acos(mp.sech(mass_period / (2*n)) * mp.cos(theta/2))
        ratio = mp.exp(2j * phase)
        zero = mp.acosh((3 * block_mean * ratio - 1) / (2 * strong * weak)) / sigma
        amplitudes = [
            1, mp.sqrt(strong*weak) * mp.exp(zero*sigma/2),
            mp.sqrt(strong*weak) * mp.exp(-zero*sigma/2),
            *([mp.sqrt(block_mean)] * 3),
        ]
        # Build the original six-state transfer, including the two endpoint
        # factors. Complex continuation uses a transpose, not an adjoint.
        transfer = mp.matrix(6)
        for i in range(6):
            for j in range(6):
                kinetic = mixing/6 + ((1-mixing)/3 if i//3 == j//3 else 0)
                transfer[i, j] = amplitudes[i] * kinetic * amplitudes[j]
        normalization = block_mean * mp.sqrt((1-mixing)*ratio)
        traces = []
        for h in (1, 2, 3):
            power = (transfer / normalization)**(h*n)
            traces.append(mp.fsum(power[i, i] for i in range(6)))
        for h, trace in enumerate(traces, 1):
            assert abs(trace - 2*mp.cos(h*n*theta/2)) < mp.mpf("1e-70")
        assert abs(traces[0]) > 1 and abs(traces[1]) > mp.mpf("0.9")
        assert abs(traces[2]) < mp.mpf("1e-70")
        assert mp.almosteq(-n*mp.log1p(-mixing), mass_period)
        errors.append(float(abs(n*zero**2 / limit - 1)))
    assert all(y < x/3 for x, y in zip(errors, errors[1:]))
    print("Six-state positive transfer: 3n-only complex zeros at an exactly "
          f"massive endpoint. Relative scaling errors {errors}.")


def check_signed_recovery():
    # Two positive eigenvalues on the real path. An even base length gives
    # finite roots at all listed angles. Exact rational angles handle
    # shared roots before the complex arithmetic.
    n = 96
    crossing, slope = mp.mpf("0.8"), mp.mpf("0.8")
    target, width = crossing - 1/mp.mpf(n), mp.mpf("0.14")
    orders = {}
    for h, sign in ((1, 1), (2, -2), (3, 1)):
        length = h*n
        for j in range(length):
            angle = Fraction(2*j + 1, 2*length)
            orders[angle] = orders.get(angle, 0) + sign
    roots = []
    for angle, order in orders.items():
        if order:
            phi = mp.pi * angle.numerator / angle.denominator
            roots.append((crossing - 1j * mp.tan(phi) / slope, order))
    inner = [(root, order) for root, order in roots if abs(root) < 1]
    assert {order for _, order in inner} == {-2, 1, 2}

    def log_partition(h, x):
        delta = slope*(crossing-x)
        return mp.log((1+delta)**(h*n) + (1-delta)**(h*n))

    def curvature(x):
        return log_partition(1, x) + log_partition(3, x) - 2*log_partition(2, x)

    def divisor(x, root):
        return mp.log(abs((1-x/root)/(1-mp.conj(root)*x)))

    actual = curvature(target)
    full_product = mp.fsum(order * mp.log(abs(1-target/root))
                           for root, order in roots)
    assert abs(actual - curvature(0) - full_product) < mp.mpf("1e-75")
    def signed(x):
        return mp.fsum(order*divisor(x, root) for root, order in inner)

    target_sum = signed(target)
    errors = []
    for degree in (16, 24, 32):
        nodes = [width*j/degree for j in range(degree + 1)]
        weights = [mp.fprod((target-x)/(node-x) for i, x in enumerate(nodes)
                            if i != j) for j, node in enumerate(nodes)]
        assert abs(mp.fsum(weights) - 1) < mp.mpf("1e-45")
        recovered = target_sum - mp.fsum(w*signed(x) for w, x in zip(weights, nodes))
        errors.append(float(abs(recovered - actual)))
    assert errors[2] < errors[1] < errors[0]
    assert errors[-1] < float(abs(actual))/100
    print(f"Signed roots recover three-cover curvature {float(actual):.8f}. "
          f"Interpolation errors {errors}.")


def check_accumulating_energies():
    def mp_bend(x):
        u = mp.exp(-x)
        return mp.log1p(u * (mp.expm1(-x)/(1+u*u))**2)

    coefficient = (3*mp.log(3) - 4*mp.log(2))/2
    integral = mp.quad(lambda x: mp_bend(x)/x**2, [0, 1, mp.inf])
    assert abs(integral - coefficient) < mp.mpf("1e-70")
    observed = []
    for period in (4, 16, 64):
        size = 1000 * period
        total = 0.0
        for j in range(1, size + 1):
            x = period / j
            u = exp(-x)
            total += log1p(u * (expm1(-x)/(1+u*u))**2)
        observed.append(total / period)
    # The omitted tail is at most P/J after dividing by P.
    assert abs(observed[-1] - float(coefficient)) < 1/1000
    print("Gapless tensor product: three-cover curvature grows linearly with "
          f"period. Ratios {observed}, limiting coefficient {float(coefficient):.9f}.")


def check_haar_contact():
    beta = mp.mpf(16)
    first_zero = mp.besseljzero(1, 1)

    def log_p(x):
        return mp.log(2 * mp.besseli(1, x) / x) if x else mp.mpf(0)

    def log_scalar(s):
        return log_p(beta * (1 + 7*s)) + 7*log_p(beta * (1-s))

    def radial_haar(x):
        return (2/mp.pi)*mp.quad(lambda t: mp.exp(x*t)*mp.sqrt(1-t*t), [-1, 0, 1])

    assert abs(radial_haar(-1j * first_zero)) < mp.mpf("1e-80")
    assert abs(radial_haar(beta) / mp.exp(log_p(beta)) - 1) < mp.mpf("1e-80")
    assert abs(mp.diff(log_scalar, 0)) < mp.mpf("1e-80")
    for s in (mp.mpf(0), mp.mpf("0.5"), mp.mpf("0.95")):
        assert mp.diff(log_scalar, s, 2) > 1
        additions = [h * 16 * (3*16**3//8) * log_scalar(s) for h in (1, 2, 3)]
        assert abs(additions[0] + additions[2] - 2*additions[1]) < mp.mpf("1e-75")
    assert abs(128**2 * mp.diff(log_p, 128, 2) - mp.mpf("1.5")) < mp.mpf("0.01")
    print("Independent SU(2) Haar plaquettes have extensive contrast variance "
          "and complex zeros. Their three-cover contribution cancels exactly in the model.")


if __name__ == "__main__":
    mp.mp.dps = 105
    check_pinching_zeros()
    check_signed_recovery()
    check_accumulating_energies()
    check_haar_contact()
