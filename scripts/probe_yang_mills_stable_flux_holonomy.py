#!/usr/bin/env python3
"""Exact interval certificate for a stationary Wilson local minimum at N=4.

The Hessian certificate uses integer interval arithmetic throughout.
Floating-point action/jet checks are independent diagnostics. Neither
part proves a quantum or auxiliary diffusion spectral gap.
"""
import json
import math
from dataclasses import dataclass

import numpy as np
import sympy as sym

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_flux_instability import background
from probe_yang_mills_linearized_blocking import qexp


SCALE = 10**40


def ceil_div(a, b):
    return -((-a)//b)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def integer(a):
        return Interval(a*SCALE, a*SCALE)

    def __add__(self, other):
        return Interval(self.lo+other.lo, self.hi+other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self+-other

    def __mul__(self, other):
        values = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(values)//SCALE, ceil_div(max(values), SCALE))

    def __truediv__(self, other):
        assert other.lo > 0
        values = [(a*SCALE, b) for a in (self.lo, self.hi)
                  for b in (other.lo, other.hi)]
        return Interval(min(a//b for a, b in values),
                        max(ceil_div(a, b) for a, b in values))

    def sqrt(self):
        assert self.lo >= 0
        lo = math.isqrt(self.lo*SCALE)
        hi = math.isqrt(self.hi*SCALE)
        if hi*hi < self.hi*SCALE:
            hi += 1
        return Interval(lo, hi)

    def midpoint(self):
        return (self.lo+self.hi)/(2*SCALE)


ZERO, ONE, TWO = [Interval.integer(i) for i in (0, 1, 2)]


@dataclass(frozen=True)
class ComplexInterval:
    re: Interval
    im: Interval = ZERO

    def __add__(self, other):
        return ComplexInterval(self.re+other.re, self.im+other.im)

    def __neg__(self):
        return ComplexInterval(-self.re, -self.im)

    def __sub__(self, other):
        return self+-other

    def __mul__(self, other):
        return ComplexInterval(self.re*other.re-self.im*other.im,
                               self.re*other.im+self.im*other.re)

    def conj(self):
        return ComplexInterval(self.re, -self.im)

    def midpoint(self):
        return complex(self.re.midpoint(), self.im.midpoint())


CZ, CO = ComplexInterval(ZERO), ComplexInterval(ONE)


def certified_matrix():
    n, size = 4, 16
    root2 = TWO.sqrt()
    c = (TWO+root2).sqrt()/TWO
    s = (TWO-root2).sqrt()/TWO
    r = ComplexInterval(root2/TWO, root2/TWO)
    powers = [CO]
    for _ in range(7):
        powers.append(powers[-1]*r)
    hess = [[CZ for _ in range(2*size)] for _ in range(2*size)]
    gauge = [[CZ for _ in range(size)] for _ in range(2*size)]
    for x in range(n):
        for y in range(n):
            xy = x*n+y
            next0, next1 = ((x+1)%n)*n+y, x*n+(y+1)%n
            phase0 = ComplexInterval(Interval.integer(-1 if x == 3 and y % 2 else 1))
            phase1 = powers[x]
            # The four transported charged insertions in a 01 plaquette.
            entries = [(xy, CO), (size+next0, phase0),
                       (next1, -(r*phase1)), (size+xy, -r)]
            for i, (row, a) in enumerate(entries):
                for j, (col, b) in enumerate(entries):
                    cij = ComplexInterval(c, -s if i < j else s if i > j else ZERO)
                    hess[row][col] = hess[row][col]+a.conj()*cij*b
            gauge[xy][xy] = gauge[xy][xy]+CO
            gauge[xy][next0] = gauge[xy][next0]-phase0
            gauge[size+xy][xy] = gauge[size+xy][xy]+CO
            gauge[size+xy][next1] = gauge[size+xy][next1]-phase1
    k = [[hess[i][j] for j in range(2*size)] for i in range(2*size)]
    for i in range(2*size):
        for j in range(2*size):
            for z in range(size):
                k[i][j] = k[i][j]+gauge[i][z]*gauge[j][z].conj()
    shift = Interval.integer(4)-TWO*root2
    quarter = ONE/Interval.integer(4)
    for i in range(2*size):
        k[i][i] = k[i][i]+ComplexInterval(shift-quarter)
    # Realification is symmetric exactly. One triangular interval is
    # used for both copies of the same exact entry, reducing dependency.
    real = [[ZERO for _ in range(4*size)] for _ in range(4*size)]
    for i in range(2*size):
        for j in range(2*size):
            real[i][j] = k[i][j].re
            real[i][j+2*size] = -k[i][j].im
            real[i+2*size][j] = k[i][j].im
            real[i+2*size][j+2*size] = k[i][j].re
    for i in range(4*size):
        for j in range(i):
            real[j][i] = real[i][j]

    lower = [[ZERO for _ in real] for _ in real]
    pivots = []
    for j in range(len(real)):
        pivot = real[j][j]
        for l in range(j):
            pivot = pivot-lower[j][l]*lower[j][l]*pivots[l]
        assert pivot.lo > 0, (j, pivot)
        pivots.append(pivot)
        lower[j][j] = ONE
        for i in range(j+1, len(real)):
            value = real[i][j]
            for l in range(j):
                value = value-lower[i][l]*lower[j][l]*pivots[l]
            lower[i][j] = value/pivot
    hn = np.array([[v.midpoint() for v in row] for row in hess])
    dn = np.array([[v.midpoint() for v in row] for row in gauge])
    kn = hn+dn@dn.conj().T
    assert np.linalg.norm(hn@dn) < 2e-12
    return dict(
        exact_interval_scale=str(SCALE), real_matrix_dimension=len(real),
        interval_LDL_all_pivots_strictly_positive=True,
        pivot_lower_numerators=[str(v.lo) for v in pivots],
        smallest_pivot_lower_float=min(v.lo for v in pivots)/SCALE,
        maximum_pivot_interval_width_float=max(v.hi-v.lo for v in pivots)/SCALE,
        certified_operator_bound='K_01+(4-2sqrt(2))I > (1/4)I',
        diagnostic_unshifted_minimum=float(np.linalg.eigvalsh(kn)[0]),
        diagnostic_shifted_minimum=float(np.linalg.eigvalsh(kn)[0]+shift.midpoint()),
        gauge_null_residual=float(np.linalg.norm(hn@dn))), kn


def full_field(angle):
    sites, edges, faces, _ = geometry(4)
    flux, _ = background(4)
    field = np.zeros((len(edges), 4))
    for x in sites:
        for axis in range(4):
            field[edges[x, axis]] = flux[x[0], x[1], axis] if axis < 2 else qexp(np.array([0., 0., angle]))
    return sites, edges, faces, field


def full_lattice_checks(kn):
    rng = np.random.default_rng(2026111455)
    sites, edges, faces, field = full_field(math.pi/8)
    hol, _, force = gradients(field, faces)
    assert np.max(np.abs(force)) < 2e-14
    angles = np.arctan2(field[:, 3], field[:, 0])
    phases = np.exp(2j*angles)
    next_site = np.zeros((256, 4), dtype=int)
    loc = {x: i for i, x in enumerate(sites)}
    ix = np.array([[edges[x, a] for a in range(4)] for x in sites])
    for j, x in enumerate(sites):
        for a in range(4):
            y = list(x)
            y[a] = (y[a]+1) % 4
            next_site[j, a] = loc[tuple(y)]
    phase = phases[ix]
    def d(a, v):
        return v-phase[:, a]*v[next_site[:, a]]
    rows = []
    for trial in range(6):
        h = rng.normal(size=(256, 4))+1j*rng.normal(size=(256, 4))
        h /= np.linalg.norm(h)
        tangent = np.zeros((len(edges), 3))
        tangent[ix, 0], tangent[ix, 1] = h.real, h.imag
        actual_hess = action_data(field, faces, tangent)['second_variation']
        div = h.sum(axis=1).copy()
        for a in range(4):
            np.add.at(div, next_site[:, a], -phase[:, a].conj()*h[:, a])
        actual_k = actual_hess+float(np.vdot(div, div).real)
        expected = 0.
        for x2 in range(4):
            for x3 in range(4):
                indices = [loc[(x0, x1, x2, x3)] for x0 in range(4) for x1 in range(4)]
                value = np.concatenate([h[indices, 0], h[indices, 1]])
                expected += float(np.vdot(value, kn@value).real)
        for a in (0, 1):
            for b in (2, 3):
                expected += float(np.linalg.norm(d(b, h[:, a]))**2)
        for a in (2, 3):
            for b in range(4):
                expected += float(np.linalg.norm(d(b, h[:, a]))**2)
        error = abs(expected-actual_k)
        assert error < 3e-12
        rows.append(dict(trial=trial, actual_four_dimensional_hessian=actual_hess,
                         gauge_fixed_form=actual_k, block_decomposition_error=error))
    path = []
    original_action = float(np.sum(1-hol[:, 0]))
    for angle in np.linspace(math.pi/8, 0., 9):
        _, _, fs, f = full_field(float(angle))
        hh, _, ff = gradients(f, fs)
        action = float(np.sum(1-hh[:, 0]))
        assert abs(action-original_action) < 3e-12
        assert np.max(np.abs(ff)) < 2e-14
        path.append(dict(spectator_link_angle=float(angle), action=action,
                         maximum_force=float(np.max(np.abs(ff)))))
    theta = math.pi/8
    drop = 64*(math.sqrt(4*math.cos(theta)**2+math.sin(theta)**2)-2*math.cos(theta))
    assert drop > 0
    return dict(full_4d_block_checks=rows, constant_action_critical_path=path,
                initial_maximum_force=float(np.max(np.abs(force))),
                finite_descent_after_removing_holonomies=drop)


def holonomy_density_checks(kn):
    # Exact Chebyshev factorization for N=4, before any numerical eigenvalues.
    a, z = sym.symbols('a z', real=True)
    direct = (a+2)**4-4*(a+2)**2+4*z
    chebyshev = 2*(sym.chebyshevt(4, 1+a/2)-(1-2*z))
    assert sym.expand(direct-chebyshev) == 0
    eigen = np.linalg.eigvalsh(kn)
    momenta = np.arange(4)*2*math.pi
    phi3 = math.pi/2
    delta3 = 4*np.sin((momenta+2*phi3)/8)**2
    def log_density(phi):
        delta2 = 4*np.sin((momenta+2*phi)/8)**2
        values = eigen[:, None, None]+delta2[None, :, None]+delta3[None, None, :]
        assert values.min() > 0
        return -float(np.log(values).sum()), float(values.min())
    base, _ = log_density(math.pi/2)
    rows = []
    for fraction in (1., .75, .5, .25):
        phi = math.pi/2-fraction/8
        value, minimum = log_density(phi)
        x = 1+(eigen[:, None]+delta3[None, :])/2
        denominator = 8*x**4-8*x*x+1-math.cos(2*phi)
        assert np.min(denominator) > 0
        derivative = float(np.sum(-2*math.sin(2*phi)/denominator))
        eps = 1e-5
        independent = (log_density(phi+eps)[0]-log_density(phi-eps)[0])/(2*eps)
        assert derivative < 0 and value > base
        assert abs(derivative-independent) < 3e-7
        rows.append(dict(phi2=phi, phi3=phi3, relative_log_density=value-base,
                         exact_formula_log_derivative=derivative,
                         finite_difference_error=abs(derivative-independent),
                         diagnostic_minimum_normal_eigenvalue=minimum))
    return dict(exact_chebyshev_identity=True, local_gaussian_coefficient_checks=rows,
                finite_beta_density_computed=False, volume_uniform_remainder_proved=False)


def main():
    certificate, matrix = certified_matrix()
    print(json.dumps(dict(status='passed', exact_hessian_certificate=certificate,
                         **full_lattice_checks(matrix),
                         holonomy_density=holonomy_density_checks(matrix),
                         stationary_nonflat_local_minimum_certified=True,
                         positive_action_barrier_claimed=False,
                         physical_mass_gap_proved=False, low_state_excluded=False,
                         lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
