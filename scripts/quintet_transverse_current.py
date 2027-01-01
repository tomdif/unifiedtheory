"""Exact conserved-source probes of a spatial quadrupole exchange.

Use real matrix elements and suppress the common squared coupling. The
static exchange denominator is k². Its numerator has signature (3,3).
"""

import sympy as sp


metric = sp.diag(-1, 1, 1, 1)


def residue(left, right):
    return sp.expand(sp.trace(metric * left * metric * right)
                     - sp.trace(metric * left) * sp.trace(metric * right) / 2)


def scalar_pair_experiments():
    a, b, k, c, s = sp.symbols("a b k c s", real=True)
    rest = sp.diag(a, b, b, 0)
    # In a massive scalar Breit transition a=2m², b=k²/2.
    boost = sp.Matrix([[c, s, 0, 0], [s, c, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    plus = boost * rest * boost.T
    minus = plus.subs(s, -s)
    covector = sp.Matrix([0, 0, 0, k])
    assert plus * covector == minus * covector == sp.zeros(4, 1)
    assert plus[1:, 1:] == minus[1:, 1:] and plus[0, 0] == minus[0, 0]
    current = sp.factor((plus - minus)[0, 1] / 2)
    delta = sp.factor((residue(plus, plus) - residue(plus, minus)) / k**2)
    assert sp.expand(delta + 4 * current**2 / k**2) == 0
    # Rational boost and mass. The sources have strictly positive energies.
    example = {a: 2, b: sp.Rational(1, 8), k: sp.Rational(1, 2),
               c: sp.Rational(5, 4), s: sp.Rational(3, 4)}
    assert (c**2 - s**2).subs(example) == 1
    assert delta.subs(example) == -sp.Rational(65025, 1024)
    print(f"Same/opposite transverse boosts, exchange difference: {delta}; example {delta.subs(example)}")

    # Fixed positive beam momentum P with real, on-shell incoming/outgoing
    # scalar particles at every nonzero k. The two source labels are actual
    # field-theory transitions; the zero self amplitudes hold at finite k.
    p, energy = sp.symbols("P E", positive=True)
    shell = {energy**2: p**2 + k**2 / 4}
    transitions = []
    for sign in [1, -1]:
        incoming = sp.Matrix([energy, sign * p, 0, -k/2])
        outgoing = sp.Matrix([energy, sign * p, 0, k/2])
        dot = (incoming.T * metric * outgoing)[0].subs(shell).expand()
        stress = outgoing * incoming.T + incoming * outgoing.T - metric * dot
        stress = stress.applyfunc(lambda t: t.expand().subs(shell).expand())
        assert stress * covector == sp.zeros(4, 1)
        assert residue(stress, stress).subs(shell).expand() == 0
        transitions.append(stress)
    mutual = residue(*transitions).subs(shell).expand()
    assert (mutual - 16 * energy**2 * p**2).subs(shell).expand() == 0
    print("Two massless scalar transitions at finite k: self 0, mutual 16 E²P²")


def static_signature():
    rho, x, y, xx, yy, xy = sp.symbols("rho j_x j_y S_xx S_yy S_xy", real=True)
    stress = sp.Matrix([[rho, x, y, 0], [x, xx, xy, 0], [y, xy, yy, 0], [0, 0, 0, 0]])
    sigma = xx + yy
    diagonal = ((rho + sigma)**2 / 2 - sigma**2 / 2
                + (xx - yy)**2 / 2 + 2 * xy**2 - 2 * x**2 - 2 * y**2)
    assert sp.expand(residue(stress, stress) - diagonal) == 0
    form = sp.hessian(diagonal, (rho, x, y, xx, yy, xy)) / 2
    spectrum = form.eigenvals()
    assert sum(d for value, d in spectrum.items() if value.is_positive) == 3
    assert sum(d for value, d in spectrum.items() if value.is_negative) == 3
    print("Static conserved-source signature: three positive, three negative")


def helicity_zero_null_test():
    pressure = sp.diag(0, 1, 1, 0)
    control = sp.diag(0, 1, -1, 0) / sp.sqrt(2)
    null = sp.Matrix([-1, 0, 0, 1])
    for stress, einstein, quintet in [(pressure, 0, sp.Rational(2, 3)), (control, 1, 1)]:
        assert stress * null == sp.zeros(4, 1)
        assert residue(stress, stress) == einstein
        spatial = stress[1:, 1:]
        traceless = spatial - sp.trace(spatial) * sp.eye(3) / 3
        assert sp.trace(traceless**2) == quintet
    print("Null pressure and TT control, Einstein (0,1), isotropic quintet (2/3,1)")


def positive_null_beams():
    # All these positive light beams are conserved at the same spatial transfer
    # k along z. Their source loads scale under actual boosts fixing k.
    directions = [(1, 0), (-1, 0), (0, 1), (0, -1), (sp.Rational(3, 5), sp.Rational(4, 5))]
    dyads = []
    c, s = sp.Rational(5, 4), sp.Rational(3, 4)
    for nx, ny in directions:
        n = sp.Matrix([nx, ny, 0])
        v = sp.Matrix([1, nx, ny, 0])
        beam = v * v.T
        boost = sp.Matrix.vstack(sp.Matrix.hstack(sp.Matrix([[c]]), s * n.T),
                                 sp.Matrix.hstack(s * n, sp.eye(3) + (c - 1) * n * n.T))
        assert boost.T * metric * boost == metric
        assert boost * sp.Matrix([0, 0, 0, 1]) == sp.Matrix([0, 0, 0, 1])
        assert boost * beam * boost.T == 4 * beam
        assert sp.trace(metric * beam) == 0 and residue(beam, beam) == 0
        dyads.append(beam)
    coordinates = [[t[i, j] for i in range(3) for j in range(i, 3)] for t in dyads]
    assert sp.Matrix(coordinates).rank() == 5
    gram = sp.Matrix(2, 2, lambda i, j: residue(dyads[i], dyads[j]))
    assert gram == sp.Matrix([[0, 4], [4, 0]])
    print("Two counterpropagating positive light beams:", gram.tolist(),
          "; boosted null dyads span the full five-dimensional traceless load space")


if __name__ == "__main__":
    scalar_pair_experiments()
    static_signature()
    helicity_zero_null_test()
    positive_null_beams()
