"""Bare polarized null clock with fluctuating corner area densities.

Chandrasekaran (arXiv:2611.34924v1), (3.42), (4.21)–(4.27), (A.14).
Take z¹=h, z²=0 on a fixed geodesic in the conformal metric target and
hold the polarized radial endpoint data fixed (zero perturbations there).
The target metric along this path is dh² at every amplitude. The pullback
gives α=(1/2)∫v²h′δh. With x=vh this equals (1/2)∫x′δx−(1/4)δ∫x²/v.
The exact term and −2δJ shift the corner rapidity. In each angular cell
κ=μK/2=μρ²/(16πG); ∫(√κ x)′δ(√κ x)=κ∫x′δx by the endpoint condition.

Represent the positive fixed-area shape and optional angular-frame labels
as commuting coordinates. On each fiber keep d real angular shapes, with
row Y_a in cell a and W_a=μ_aρ_a²>0, Σ W_a=A. The radial symplectic
matrix is κ=Yᵀ W Y/(16πG). Local smeared shears then have commutators
proportional to l_a=Y_a κ⁻¹Y_aᵀ; this follows by normalizing the d chiral
coordinates by √κ. Base-dependent changes of basis shift the momenta
conjugate to the base coordinates. They do not affect fiber brackets.
A different unit-speed target geodesic per angle or fiber gives the
same pullback, since its induced line element is exactly dh².

The polynomial pair checked below gives Ξ_a(v)≥ℏ l_a C_N whenever
v≥v₀>ε and the sum of squares includes the indicated N pairs on [ε,v₀].
The inequalities can be read for angular and radial regulators retaining
those probes, or as necessary bounds on the extended continuum forms.
Exactly Σ W_a l_a=16πGd. In a fiber, apply scalar Jensen, first to the
individual spectral measures and then to their weights W_a/A. With
a=Σμ_aρ_a≤√(4πA), the bare clock satisfies

 u ≥ (1−v₀)√(A/(4π)) exp[(16πGℏ/A)d C_N] I.

This bound is uniform over all area shapes and all full-rank Y, including
those depending on commuting shape/frame coordinates, so it remains true
for entangled states in their direct integral. Ordinary angular integrals
obey the same Gram trace identity for any finite captured shape space.
Finite form domain is {0} when arbitrarily many unrenormalized regular
radial probes are retained. This is a quantization of the polarized
pullback, not an invariant quantum subspace of the full two-field theory.
The central fiber hypothesis for fully dressed nonlinear fields is open.

One weaker sufficient nonlinear criterion is statewise. Finite bare shear
form bounds each bounded-amplitude local probe norm by O(√length) on
that vector. The weak commutator of any two such probes on an interval
of vanishing length must then vanish. The classical sign-kernel in (A.36)
instead has a nonzero diagonal jump, since P(v,v)=I and g¹¹=1. If the
quantized weak commutator keeps that jump on a candidate vector, up to
uniformly continuous endpoint terms, that vector cannot have finite form.
The associated field smearings −f′−f/t have uniformly bounded L¹ norm
and zero mean, so a continuous correction drops out as the interval shrinks.
This last hypothesis concerns the quantum commutator and remains unproved.
"""

import numpy as np
import sympy as sp


def radial_pairs():
    s, lower, length = sp.symbols('s lower length', real=True)
    t = lower+length*s
    poly = s**4*(1-s)**4
    u = poly.diff(s)
    v = u.diff(s)

    def integral(expression):
        return sp.integrate(expression.expand(), (s, 0, 1))

    for shape in (u, v):
        assert integral(shape) == 0
        for end in [0, 1]:
            assert shape.subs(s, end) == shape.diff(s).subs(s, end) == 0
    first_norm, second_norm = integral(u*u), integral(v*v)
    assert second_norm/first_norm == 54
    bracket = integral((length*u+t*v)*t*v + length**2*u*u)
    assert sp.simplify(bracket-integral(t*t*v*v)-length**2*first_norm/2) == 0
    # √det Gram ≤ length * t_max³ * √(first_norm * second_norm).
    # The positive square per pair is |ħ bracket|/(8κ√det Gram).
    # Summing interval lower bounds with t ∈ [ε,v₀] gives the expression below.
    eps, v0, count = sp.symbols('epsilon v0 N', positive=True)
    bound = sp.sqrt(second_norm/first_norm)*eps**2*count**2/(8*v0**3*(v0-eps))
    print('Exact common geometric lower bound C_N =', bound)


def corner_blocks():
    # Configuration base coordinates can include (m−1) area fractions plus
    # angular frame coordinates with unconstrained conjugate momenta.
    # Test arbitrary mixed terms from changing the frame or basis.
    rng = np.random.default_rng(384)
    n, d = 4, 3
    base = rng.normal(size=(n, n))
    mixed = rng.normal(size=(n, 2*d))
    z = np.zeros((n, 2*d))
    raw = rng.normal(size=(d, d))
    stiffness = np.eye(d) + raw.T @ raw
    radial = np.kron(stiffness, [[0., 1.], [-1., 0.]])
    omega = np.block([[base-base.T, -np.eye(n), mixed],
                      [np.eye(n), np.zeros((n, n)), z],
                      [-mixed.T, z.T, radial]])
    inv = np.linalg.inv(omega)
    np.testing.assert_allclose(inv[:n, 2*n:], 0., atol=1e-13)
    np.testing.assert_allclose(inv[2*n:, 2*n:], np.linalg.inv(radial), atol=1e-13)


def angular_capture():
    # Set 16πG=1 for this test. Equal corner densities are not assumed.
    rng = np.random.default_rng(4027)
    cells, d = 19, 4
    angle = np.linspace(-1, 1, cells)
    mu = rng.uniform(.3, 1.4, cells)
    mu *= 4*np.pi/mu.sum()
    area = 13.
    error = 0.
    for slope in (0., 2., 6., 12.):
        density = np.exp(slope*angle)
        weights = area*mu*density/(mu@density)
        rho = np.sqrt(weights/mu)
        shift = .4*np.cos(angle+slope)
        y = np.column_stack((np.ones(cells), np.sin(angle+shift),
                             np.cos(2*angle-shift), angle*angle+shift))
        # The QR projection gives W_a l_a as its diagonal. This remains
        # stable on concentrated area distributions and overlapping columns.
        weighted = np.sqrt(weights)[:, None]*y
        projection, _ = np.linalg.qr(weighted, mode='reduced')
        leverages = np.sum(projection**2, axis=1)/weights
        direct = np.linalg.solve(weighted.T@weighted, y.T).T
        error = max(error, abs(weights@np.sum(y*direct, axis=1)-d))
        np.testing.assert_allclose(weights@leverages, d, atol=2e-14)
        assert mu@rho <= np.sqrt(4*np.pi*area)*(1+1e-15)
        # Test exponential Jensen in log space even for concentrated fibers.
        log_lhs = np.logaddexp.reduce(np.log(weights/area)+leverages)
        assert log_lhs >= d/area - 1e-13
    assert error < 1e-8
    print(f'Four overlapping angular shapes, changing frames and nonuniform areas: '
          f'largest Gram trace error {error:.2g}')


def boost_adapted_corner():
    # Two interacting local coordinates in each cell, with an arbitrary
    # exact shift of the primitive as in a curved radiative Darboux chart.
    x, g1, g2 = sp.symbols('x g1 g2', real=True)
    k = sp.symbols('k', positive=True)
    q = sp.symbols('q0:4')
    p = sp.symbols('p0:4')
    coords = (x, g1, g2, *q, *p)
    k1 = k/(1+sp.exp(-x))
    charges = [k1, k-k1]
    shifts = [q[0]*p[1]**2+q[1]**2*p[0], q[2]**2*p[3]+q[3]*p[2]**2]
    angles = [g1+shifts[0], g2+shifts[1]]
    px = -k1.diff(x)*(angles[0]-angles[1])
    # Compare the old and new potentials on each coordinate vector.
    exact = sum(a*b for a, b in zip(charges, angles))
    for t in coords:
        original = sum(a*b.diff(t) for a, b in zip(charges, angles))
        radiation = sum(charges[i//2]*p[i]*q[i].diff(t) for i in range(4))
        original += radiation
        canonical = px*x.diff(t) + radiation
        assert sp.simplify(original-canonical-exact.diff(t)) == 0
    # The numerical example is a uniform patch-charge distribution on
    # [0,1], hbar=1, and an acceptance space of Fourier modes -8,...,8.
    frequencies = 2*np.pi*np.arange(-8, 9)
    rapidity = np.linspace(-80*np.pi, 80*np.pi, 24001)
    prob = np.sum(np.sinc((rapidity[:, None]-frequencies)/(2*np.pi))**2, axis=1)
    integral = np.sum((prob[1:]+prob[:-1])*np.diff(rapidity)/2)
    limit = 2*np.pi*len(frequencies)
    assert .99*limit < integral < limit
    near = abs(rapidity) <= 14*np.pi
    assert len(frequencies) >= 14*prob[near].min()
    for n in (0, 8, 9, 40):
        sample = np.sum(np.sinc(n-frequencies/(2*np.pi))**2)
        np.testing.assert_allclose(sample, float(n <= 8), atol=1e-12)
    print(f'Corner canonical-potential identity exact; finite-boost retained '
          f'probability integral {integral:.6f}, trace bound {limit:.6f}')


if __name__ == '__main__':
    radial_pairs()
    corner_blocks()
    angular_capture()
    boost_adapted_corner()
