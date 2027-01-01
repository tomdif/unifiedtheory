"""Polarize the reduced fourth-order energy on four on-shell tensor modes."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm, prod

import numpy as np
import sympy as sp

from tensor_cubic_and_source_reduction import contract, twice_connection


EYE = np.eye(3, dtype=object)
IMAGINARY_NODES = (0, 1, -1, 2, -2)


def external_legs(cosine, sine, gamma, drift, helicities):
    """Boost the null vectors and regauge their polarizations to temporal gauge."""
    drift = np.array(drift, dtype=object)
    assert cosine**2+sine**2 == 1 and gamma**2-drift @ drift == 1
    x, y, z = EYE
    out = sine*x+cosine*z
    directions = (z, -z, out, -out)
    legs = []
    for i, (direction, helicity) in enumerate(zip(directions, helicities)):
        sign = 1 if i < 2 else -1
        energy = gamma + drift @ direction
        p = direction + drift*(1 + (drift @ direction)/(gamma+1))
        n = p/energy
        side = np.array([direction[2], 0, -direction[0]], dtype=object)
        correction = drift/(gamma+1) - n
        tilted = y + correction*(drift @ y)
        side = side + correction*(drift @ side)
        assert side @ side == tilted @ tilted == 1 and p @ p == energy**2
        assert side @ tilted == 0 and side @ p == tilted @ p == 0
        real = (np.outer(side, side)-np.outer(tilted, tilted))*F(1, 2)
        imag = sign*helicity*(np.outer(side, tilted)+np.outer(tilted, side))*F(1, 2)
        assert np.all(real @ n == 0) and np.all(imag @ n == 0)
        assert np.sum(real*real+imag*imag) == 1
        legs.append((sign*p, sign*energy, real, imag))
    assert np.all(sum(k for k, _, _, _ in legs) == 0)
    return legs


def curvature_blocks(h, d):
    """Four independent metric contractions; the coefficients clear G1,G2,G3 denominators."""
    h2 = h @ h
    d2 = d @ h + h @ d
    d3 = d @ h2 + h @ d @ h + h2 @ d
    g1 = twice_connection(d)
    c2 = twice_connection(d2)
    g2 = c2 - 2*np.tensordot(h, g1, axes=1)
    g3 = (twice_connection(d3) - 3*np.tensordot(h, c2, axes=1)
          + 3*np.tensordot(h2, g1, axes=1))
    return np.array([contract(EYE, g1, g3), contract(EYE, g2, g2),
                     contract(h, g1, g2), contract(h2, g1, g1)], dtype=object)


def curvature_energy(momenta, tensors):
    # Polarization by inclusion-exclusion on the four independently labelled
    # legs. H4 contains -8 R4(Q); i² from spatial derivatives reverses the sign.
    jets = [k[:, None, None]*e for k, e in zip(momenta, tensors)]
    result = np.zeros(4, dtype=object)
    for count in range(1, 5):
        for subset in combinations(range(4), count):
            result += (-1)**count * curvature_blocks(
                sum(tensors[i] for i in subset), sum(jets[i] for i in subset))
    return [F(result[0], 3), F(result[1], 2), F(result[2]), 2*F(result[3])]


def cubic_source_twice(k, l, a, b):
    source = np.zeros((3, 3), dtype=object)
    for i in range(3):
        for j in range(i, 3):
            soft = np.outer(EYE[i], EYE[j]) + np.outer(EYE[j], EYE[i])
            value = 0
            for (_, e), (p, f), (q, g) in permutations(((-k-l, soft), (k, a), (l, b))):
                value += (p @ e @ q)*np.trace(f @ g) - 2*(p @ e @ g @ f @ q)
            source[i, j] = source[j, i] = value
    return source


def hard_pair(k, l, w, u, a, b):
    overlap = np.sum(a*b)
    comm = (u-w)*(a @ b-b @ a)
    q = k+l
    force = (w*l+u*k)*overlap
    improvement = -comm @ q
    # Polarized K_m of the original positive square; strip the derivative i.
    factors = []
    for m in range(3):
        factor = np.zeros((3, 3), dtype=object)
        for h, e, momentum in ((a, b, l), (b, a, k)):
            v = h @ momentum
            factor += -v[m]*e + np.outer(v, e[m])+np.outer(e[m], v)
        factors.append(factor)
    kinetic = -2*w*u*overlap
    gradient = -2*(k @ l)*overlap
    return cubic_source_twice(k, l, a, b), force, improvement, comm, kinetic, gradient, factors, overlap


def four_field_terms(momenta, frequencies, tensors):
    terms = dict(exchange=F(0), logarithmic=F(0),
                 current=F(0), mixed_current=F(0), improvement=F(0),
                 kinetic_pair=F(0), mixed_density=F(0), gradient_pair=F(0), square=F(0),
                 trace_product=F(0), mixed_trace_square=F(0), longitudinal=F(0))
    for index, value in enumerate(curvature_energy(momenta, tensors), start=1):
        terms[f"curvature{index}"] = value

    def pair(i, j):
        return hard_pair(momenta[i], momenta[j], frequencies[i], frequencies[j],
                         tensors[i], tensors[j])

    for i in (1, 2, 3):
        j, l = [m for m in (1, 2, 3) if m != i]
        va, fa, ia, ca, ta, ga, ka, oa = pair(0, i)
        vb, fb, ib, cb, tb, gb, kb, ob = pair(j, l)
        q = momenta[0]+momenta[i]
        k2 = q @ q
        wave = k2-(frequencies[0]+frequencies[i])**2
        assert k2 > 0 and wave != 0
        plane = k2*EYE - np.outer(q, q)
        tensor = 2*np.trace(plane @ va @ plane @ vb)-np.trace(plane @ va)*np.trace(plane @ vb)
        terms["exchange"] -= F(tensor, 8*k2**2*wave)
        def vector_energy(left, right):
            return F(4*k2*(left @ right)-(left @ q)*(right @ q), 2*k2**2)
        terms["current"] += vector_energy(fa, fb)
        terms["mixed_current"] += vector_energy(fa, ib) + vector_energy(ia, fb)
        terms["improvement"] += vector_energy(ia, ib)
        terms["kinetic_pair"] += F(ta*tb, k2)
        terms["mixed_density"] += F(ta*gb+ga*tb, k2)
        terms["gradient_pair"] += F(ga*gb, k2)
        terms["logarithmic"] += F(np.sum(ca*cb), 3)
        terms["square"] -= sum(np.sum(a*b) for a, b in zip(ka, kb))
        terms["trace_product"] += 2*(oa*tb+ob*ta)
        terms["mixed_trace_square"] -= 2*oa*ob*(frequencies[0]+frequencies[i])*(frequencies[j]+frequencies[l])
        terms["longitudinal"] += F((fa @ q)*(fb @ q), k2**2)
    return terms


def amplitude(cosine, sine, gamma, drift, helicities):
    legs = external_legs(cosine, sine, gamma, drift, helicities)
    # All contractions are multilinear in the four polarization tensors and
    # homogeneous of degree two in the four-momenta. Clear their denominators
    # once, so the tensor contractions only use arbitrary-precision integers.
    scale = lcm(*(F(x).denominator for k, w, _, _ in legs for x in (*k, w)))
    p = [np.array([int(x*scale) for x in k], dtype=object) for k, _, _, _ in legs]
    w = [int(x*scale) for _, x, _, _ in legs]
    pol_scales = [lcm(*(F(x).denominator for x in (*re.flat, *im.flat))) for _, _, re, im in legs]
    factors = [(np.vectorize(int, otypes=[object])(re*d),
                np.vectorize(int, otypes=[object])(im*d))
               for (_, _, re, im), d in zip(legs, pol_scales)]
    values = [four_field_terms(p, w, [re+t*im for re, im in factors]) for t in IMAGINARY_NODES]
    # Interpolate each degree-four real polynomial at t=i. Keep real and
    # imaginary parts independently and exactly, including any helicity phase.
    result = {}
    for key in values[0]:
        f0, fp, fm, gp, gm = (v[key] for v in values)
        even1, even2 = (fp+fm)/2, (gp+gm)/2
        odd1, odd2 = (fp-fm)/2, (gp-gm)/4
        real = (15*f0-10*even1+even2)/6
        imag = (5*odd1-2*odd2)/3
        norm = scale**2 * prod(pol_scales)
        result[key] = (real/norm, imag/norm)
    return result


COEFFICIENTS = dict(curvature1=2, curvature2=1, curvature3=-2, curvature4=F(1, 2),
                    logarithmic=1, current=1, mixed_current=1, improvement=1,
                    kinetic_pair=F(-7, 8), mixed_density=F(-3, 8), gradient_pair=F(1, 8),
                    square=0, trace_product=0, mixed_trace_square=0, longitudinal=0)


def physical_amplitude(terms):
    return tuple(terms["exchange"][i] + sum(c*terms[key][i] for key, c in COEFFICIENTS.items())
                 for i in (0, 1))


def einstein_benchmark(cosine, helicities):
    # The transported helicity frame fixes the common sign of the reduced
    # Hamiltonian kernel. The published amplitude fixes the magnitude.
    outgoing = [-h for h in helicities[:2]] + list(helicities[2:])
    if outgoing.count(1) != 2:
        return F(0)
    s, t, u = F(4), -2*(1-cosine), -2*(1+cosine)
    plus = tuple(i for i, h in enumerate(outgoing) if h == 1)
    if plus in ((0, 1), (2, 3)):
        return -abs(s**3/(t*u))
    if plus in ((0, 2), (1, 3)):
        return -abs(t**3/(s*u))
    return -abs(u**3/(s*t))


CALIBRATION = [
    (F(0), F(1), F(5, 4), (0, F(3, 4), 0)),
    (F(3, 5), F(4, 5), F(13, 12), (0, F(5, 12), 0)),
    (F(-5, 13), F(12, 13), F(5, 4), (F(1, 4), F(1, 2), F(1, 2))),
]
HOLDOUT = [
    (F(7, 25), F(24, 25), F(17, 15), (F(8, 45), F(-16, 45), F(16, 45))),
    (F(119, 169), F(120, 169), F(25, 24), (F(7, 36), F(7, 36), F(7, 72))),
    (F(-7, 25), F(24, 25), F(5, 3), (F(8, 9), F(-4, 9), F(8, 9))),
]
REDUNDANT = dict(curvature1=-3, curvature3=3, curvature4=F(-3, 2),
                 trace_product=F(1, 2), mixed_trace_square=1)


def infer_coefficients():
    rows, rhs = [], []
    for case in CALIBRATION:
        for signs in product((1, -1), repeat=3):
            helicities = (1, *signs)
            if einstein_benchmark(case[0], helicities) != 0:
                continue
            parts = amplitude(*case, helicities)
            for i in (0, 1):
                rows.append([parts[key][i] for key in COEFFICIENTS])
                rhs.append(-parts["exchange"][i])
    matrix = sp.Matrix(rows)
    rhs = sp.Matrix(rhs)
    null = sp.Matrix([REDUNDANT.get(key, 0) for key in COEFFICIENTS])
    assert matrix*null == sp.zeros(len(rows), 1)
    assert matrix*sp.Matrix(list(COEFFICIENTS.values())) == rhs
    _, pivots = matrix.T.rref()
    assert len(pivots) == len(COEFFICIENTS)-1
    # Fix the redundant coordinate to zero, and solve from independent
    # forbidden-helicity equations. The expected coefficients are only
    # used to check the independently solved vector.
    gauge = sp.zeros(1, len(COEFFICIENTS))
    gauge[0, tuple(COEFFICIENTS).index("mixed_trace_square")] = 1
    full = matrix[list(pivots), :].col_join(gauge)
    inferred = full.inv()*rhs[list(pivots), :].col_join(sp.zeros(1, 1))
    assert list(inferred) == list(COEFFICIENTS.values())
    print(f"Forbidden-helicity system: rank {len(pivots)} of {len(COEFFICIENTS)};"
          f" inferred coefficients {tuple(inferred)}")


def check_scattering():
    target = amplitude(*CALIBRATION[0], (1, 1, -1, -1))
    groups = [("exchange",), tuple(f"curvature{i}" for i in range(1, 5)),
              ("logarithmic",), ("current", "mixed_current", "improvement"),
              ("kinetic_pair", "mixed_density", "gradient_pair")]
    numerators = [390625*sum(COEFFICIENTS.get(k, 1)*target[k][0] for k in group)
                  for group in groups]
    assert numerators == [-23584, -4096, 102400, 156800, -231520]
    assert physical_amplitude(target) == (0, 0)
    print(f"Original flip: numerators {list(map(int, numerators))} sum to zero over 390625")
    for case in HOLDOUT:
        for helicities in product((1, -1), repeat=4):
            parts = amplitude(*case, helicities)
            expected = einstein_benchmark(case[0], helicities)
            assert physical_amplitude(parts) == (expected, 0), (case, helicities)
            for i in (0, 1):
                assert sum(c*parts[k][i] for k, c in REDUNDANT.items()) == 0
    print("48 held-out helicity and momentum combinations agree exactly, including 18 nonzero amplitudes")
    for size in (7, 31, 127):
        t = F(1, size)
        cosine, sine = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        parts = amplitude(cosine, sine, *CALIBRATION[0][2:], (1, 1, 1, 1))
        real, imag = physical_amplitude(parts)
        normalized = abs(real)*2*(1-cosine)/16
        assert imag == 0 and normalized == 1+t*t
    print("Forward residue: |t M|/s² tends to 1; three exact near-forward checks")


def check_long_range_sources():
    # Strip the common λ²/k² and polarize the eliminated scalar energy.
    # On a hard null ray the kinetic and gradient squares both equal rho.
    ma, mb, ra, rb, c = sp.symbols("ma mb ra rb c")

    def scalar(mass, ray):
        potential = (mass+ray)/2
        return -(6*ray/4 + mass/2)*potential

    cross = sp.expand(scalar(ma+mb, ra+rb) - scalar(ma, ra) - scalar(mb, rb))
    assert cross.coeff(ma).coeff(mb) == -sp.Rational(1, 2)
    assert cross.coeff(ma).coeff(rb) == -1
    scalar_ray = cross.coeff(ra).coeff(rb)
    momentum_ray = 2*c
    tensor_ray = -(c**2-sp.Rational(1, 2))
    assert sp.expand(scalar_ray+momentum_ray+tensor_ray+(1-c)**2) == 0
    print("Long-range kernels: Newtonian attraction, twice the mass coupling for light,"
          " and the full crossed-ray residue")


if __name__ == "__main__":
    infer_coefficients()
    check_scattering()
    check_long_range_sources()
