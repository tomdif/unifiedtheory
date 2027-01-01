"""Exact tests distinguishing determinant factorization, clock flatness and entanglement."""

from sympy import I, Matrix, Rational, diag, eye, expand, symbols, trace, zeros


def factorized_determinant_without_a_parallel_state():
    x, y = symbols("x y", positive=True)
    b = diag(1, 2, 3)
    c = 2*eye(3) + Matrix([[0, 1, 0], [1, 0, 1], [0, 1, 0]])/4
    d = 2*b + Matrix([[0, 1, 0], [1, 0, 3], [0, 3, 0]])/4
    assert all(m.is_positive_definite for m in (eye(3), b, c, d))
    z_symbol = eye(3) + x*b + y*c + x*y*d
    product = (eye(3) + x*b).det() * (eye(3) + y*c).det()
    assert expand(z_symbol.det() - product) == 0
    half = Rational(1, 2)
    z = z_symbol.subs({x: half, y: half})
    m, n = (half * z_symbol.diff(parameter).subs({x: half, y: half})
            for parameter in (x, y))
    cross = m * z.inv() * n
    skew, symmetric = cross - cross.T, d/2 - cross - cross.T
    # The two matrices are written in the unnormalized reference frame:
    # S0 S1-S1 S0 = Z^(-1/2) skew Z^(-1/2), and likewise for L.
    assert trace(z.inv() * symmetric) == 0
    reference = Matrix([1, 0, 1])
    assert skew.rank() == 2 and skew*reference == zeros(3, 1)
    assert skew[0, 1] == -Rational(1, 64)

    # In the real positive square-root frame the uniform-time derivative
    # of the real null line is real. A parallel complex phase cannot absorb
    # an orthogonal imaginary Schrödinger velocity from the sum of clocks.
    velocity_residual = skew * z.inv() * (m+n) * reference
    expected = Matrix([-Rational(1, 1016), -Rational(1, 240), Rational(1, 1016)])
    assert velocity_residual == expected
    print("determinant factorizes identically; rank", skew.rank(),
          "null-line compatibility residual", list(velocity_residual))


def interacting_geometry_with_exactly_flat_clocks():
    # Two independently observable rod qubits. The first readout can entangle them.
    zz = diag(1, -1, -1, 1)
    zi = diag(1, 1, -1, -1)
    ident = eye(4)
    a, b = ident/2 + zz/4, ident/2 + zi/6
    x, y = symbols("x y", positive=True)
    e00, e10 = (ident-a)*(ident-b), a*(ident-b)
    e01, e11 = (ident-a)*b, a*b
    assert all(m.is_positive_definite for m in (e00, e01, e10, e11))
    z = e00+x*e10+y*e01+x*y*e11
    assert (z-(ident-a+x*a)*(ident-b+y*b)).applyfunc(expand) == zeros(4)
    assert (z.diff(x, y) - z.diff(x)*z.inv()*z.diff(y)).applyfunc(
        lambda entry: entry.cancel()) == zeros(4)
    assert a*b == b*a
    # At unbiased registration, the compressed first counter is a. A duration
    # pi at this fixed reading gives exp(-i pi ZZ / 4) up to global phase.
    # Restore squared amplitudes rather than normalizing away their phases.
    phase = (1-I)/2**Rational(1, 2)
    even, odd = phase/2, phase.conjugate()/2
    concurrence_squared = (4*(even**2 - odd**2)*(even.conjugate()**2
                                                    - odd.conjugate()**2)).simplify()
    assert concurrence_squared == 1
    # Along a changing first clock x=exp(-T²) the Berry connection is zero.
    # For 0<=T<=1 the even-minus-odd rate is 8x/((1+3x)(3+x)),
    # positive and at most 1/2, so the actual accumulated phase also entangles.
    even_rate, odd_rate = 3*x/(1+3*x), x/(3+x)
    assert ((even_rate-odd_rate) - 8*x/((1+3*x)*(3+x))).cancel() == 0
    assert (1-2*(even_rate-odd_rate) - 3*(x-1)**2/((1+3*x)*(3+x))).cancel() == 0
    print("flat physical geometry clocks; unbiased fixed-clock concurrence squared",
          concurrence_squared, "and changing-clock entangling phase strictly between 0 and 1/2")


if __name__ == "__main__":
    factorized_determinant_without_a_parallel_state()
    interacting_geometry_with_exactly_flat_clocks()
