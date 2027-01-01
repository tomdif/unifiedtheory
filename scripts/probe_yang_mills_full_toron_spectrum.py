#!/usr/bin/env python3
"""Uniform, exact finite-grid certificate for all in-plane toron angles.

Magnetic translation identities reduce the32-dimensional plane matrix to
two identical16-dimensional blocks. Exact point inertias plus an analytical
operator Lipschitz bound cover the continuous toron torus. Floating-point
checks are separate structural diagnostics, not the spectral certificate.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from probe_yang_mills_soft_holonomy_confinement import plane_matrix
from probe_yang_mills_stable_flux_holonomy import ComplexInterval, Interval, SCALE

ROOT = Path(__file__).resolve().parents[1]
GRID = 16
ZERO, ONE, TWO = [Interval.integer(i) for i in (0, 1, 2)]
CZ, CO = ComplexInterval(ZERO), ComplexInterval(ONE)


def signed_div(value, pivot):
    if pivot.lo > 0:
        return ComplexInterval(value.re/pivot, value.im/pivot)
    assert pivot.hi < 0
    return ComplexInterval(-(value.re/(-pivot)), -(value.im/(-pivot)))


def phases():
    root2 = TWO.sqrt()
    c, s = (TWO+root2).sqrt()/TWO, (TWO-root2).sqrt()/TWO
    angle = root2/TWO
    for _ in range(4):  # pi/4 -> pi/64, using only exact interval square roots.
        previous = angle
        angle = ((ONE+previous)/TWO).sqrt()
        sine = ((ONE-previous)/TWO).sqrt()
    root = ComplexInterval(angle, sine)
    values = [CO]
    for _ in range(GRID-1):
        values.append(values[-1]*root)
    return c, s, ComplexInterval(root2/TWO, root2/TWO), values


def adjoint_monomial(matrix):
    result = [None]*len(matrix)
    for row, (col, coefficient) in enumerate(matrix):
        result[col] = (row, coefficient.conj())
    return result


def reduced_interval_matrix(p0, p1, c, s, r):
    roots = [CO, ComplexInterval(ZERO, -ONE), -CO, ComplexInterval(ZERO, ONE)]
    u, v = [], []
    for x in range(2):
        for y in range(4):
            u.append((4*(1-x)+y, p0*(CO if x == 0 else roots[y])))
            v.append((4*x+(y+1) % 4, p1*(CO if x == 0 else r)))
    ua, va = adjoint_monomial(u), adjoint_monomial(v)
    uv = [(va[col][0], coefficient*va[col][1]) for col, coefficient in u]
    ep, em = ComplexInterval(c, s), ComplexInterval(c, -s)
    a, b = em-CO, CO-ep
    result = [[CZ for _ in range(16)] for _ in range(16)]
    def add(row, col, value):
        result[row][col] = result[row][col]+value
    diagonal = ComplexInterval(TWO*(ONE+c))
    for row in range(8):
        add(row, row, diagonal); add(row+8, row+8, diagonal)
        for mono, factor in ((u, -CO), (ua, -CO), (v, -ep), (va, -em)):
            col, coefficient = mono[row]; add(row, col, factor*coefficient)
        for mono, factor in ((u, -em), (ua, -ep), (v, -CO), (va, -CO)):
            col, coefficient = mono[row]; add(row+8, col+8, factor*coefficient)
        add(row, row+8, b)
        for mono, factor in ((u, a), (va, a), (uv, b)):
            col, coefficient = mono[row]; add(row, col+8, factor*coefficient)
    for i in range(8):
        for j in range(8):
            result[j+8][i] = result[i][j+8].conj()
    return result


def interval_inertia(matrix, shift):
    work = [row.copy() for row in matrix]
    adjustment = Interval.integer(shift.numerator)/Interval.integer(shift.denominator)
    for i in range(16):
        work[i][i] = work[i][i]+ComplexInterval(adjustment)
    permutation, pivots = list(range(16)), []
    for k in range(16):
        def separation(index):
            value = work[index][index].re
            if value.lo > 0:
                return value.lo
            if value.hi < 0:
                return -value.hi
            return -1
        chosen = max(range(k, 16), key=separation)
        assert separation(chosen) > 0, 'No certified one-dimensional pivot'
        if chosen != k:
            work[k], work[chosen] = work[chosen], work[k]
            for row in work:
                row[k], row[chosen] = row[chosen], row[k]
            permutation[k], permutation[chosen] = permutation[chosen], permutation[k]
        pivot = work[k][k].re
        assert work[k][k].im.lo <= 0 <= work[k][k].im.hi
        pivots.append(pivot)
        columns = [work[i][k] for i in range(k+1, 16)]
        factors = [signed_div(value, pivot) for value in columns]
        for ii, i in enumerate(range(k+1, 16)):
            for jj, j in enumerate(range(k+1, i+1)):
                value = work[i][j]-factors[ii]*columns[jj].conj()
                if i == j:
                    assert value.im.lo <= 0 <= value.im.hi
                    value = ComplexInterval(value.re)  # Exact Hermitian diagonal is real.
                work[i][j] = value
                work[j][i] = value.conj()
    negative = sum(p.hi < 0 for p in pivots)
    return dict(shift=str(shift), negative=negative, positive=16-negative,
                permutation=permutation,
                pivot_intervals=[[str(p.lo), str(p.hi)] for p in pivots])


def grid_certificate():
    c, s, r, phase = phases()
    records = []
    for i in range(GRID):
        for j in range(GRID):
            matrix = reduced_interval_matrix(phase[i], phase[j], c, s, r)
            certificates = []
            for shift, expected in ((Fraction(55, 64), 0), (Fraction(13, 16), 1),
                                    (Fraction(-1, 4), 1)):
                certificate = interval_inertia(matrix, shift)
                assert certificate['negative'] == expected, (i, j, shift, certificate['negative'])
                certificates.append(certificate)
            records.append(dict(grid_index=[i, j], certificates=certificates))
        print(f'Certified exact row {i+1}/{GRID}', flush=True)
    # The analytical covering radius and Lipschitz proof use only these
    # conservative rational bounds, not computed floating trigonometry.
    assert Fraction(22, 7)/16 < Fraction(1, 5)
    assert Fraction(28, 5)*2*Fraction(22, 7)/256 == Fraction(11, 80)
    assert Fraction(55, 64)+Fraction(11, 80) == Fraction(319, 320)
    assert Fraction(13, 16)-Fraction(11, 80) == Fraction(27, 40)
    assert Fraction(1, 4)-Fraction(11, 80) == Fraction(9, 80)
    assert Fraction(27, 40)-2+Fraction(7, 5) == Fraction(3, 40)
    assert 16*(Fraction(3, 40)-Fraction(9, 6400)) > 1
    endpoint = Fraction(17, 10)-32*Fraction(1, 1024)**2-480*Fraction(1, 1024)
    assert endpoint > 1
    return dict(interval_scale=str(SCALE), grid_size=GRID,
                fundamental_period='pi/8', grid_angles='(i*pi/128,j*pi/128)',
                continuous_operator_perturbation_bound='11/80',
                full_plane_negative_magnitudes=['27/40', '319/320'],
                full_plane_positive_lower='9/80',
                exact_grid_records=records, endpoint_local_coefficient=str(endpoint))


def magnetic_structure_checks():
    u, v = np.zeros((8, 8), complex), np.zeros((8, 8), complex)
    projection, involution, exchange = np.zeros((16, 8), complex), np.zeros((16, 16), complex), np.zeros((16, 16), complex)
    r, theta = np.exp(1j*math.pi/4), math.pi/8
    for x in range(2):
        for y in range(4):
            i=4*x+y
            u[i, 4*(1-x)+y] = 1 if x == 0 else (-1j)**y
            v[i, 4*x+(y+1) % 4] = r**x
            projection[4*x+y, i] = 1/math.sqrt(2)
            projection[4*(x+2)+y, i] = (-1j)**y/math.sqrt(2)
    for x, y in np.ndindex(4, 4):
        involution[4*x+y, 4*((x+2) % 4)+y] = 1j**y*((-1)**y if x >= 2 else 1)
        exchange[4*x+y, 4*x+(y+2) % 4] = 1
    assert np.linalg.norm(involution@involution-np.eye(16)) < 2e-14
    assert np.linalg.norm(involution@exchange+exchange@involution) < 2e-14
    assert np.linalg.norm(projection.conj().T@projection-np.eye(8)) < 2e-14
    assert np.linalg.norm(involution@projection-projection) < 2e-14
    assert np.linalg.norm(u@v-r*v@u) < 2e-14
    p=np.kron(np.eye(2), projection); ex=np.kron(np.eye(2), exchange)
    rng=np.random.default_rng(2026111603)
    rows=[]
    for u0,u1 in [(0.,0.), (.1,.2)]+list(rng.uniform(-4,4,size=(10,2))):
        matrix,_=plane_matrix(u0,u1)
        U,V=np.exp(2j*u0)*u,np.exp(2j*u1)*v
        c=math.cos(theta); ep=np.exp(1j*theta); em=ep.conjugate()
        k00=2*(1+c)*np.eye(8)-U-U.conj().T-ep*V-em*V.conj().T
        k11=2*(1+c)*np.eye(8)-em*U-ep*U.conj().T-V-V.conj().T
        k01=(em-1)*(U+V.conj().T)+(1-ep)*(np.eye(8)+U@V.conj().T)
        reduced=np.block([[k00,k01],[k01.conj().T,k11]])
        reduction_error=float(np.linalg.norm(reduced-p.conj().T@matrix@p))
        duplicate_error=float(np.linalg.norm(ex@matrix-matrix@ex))
        spectrum_error=float(np.max(abs(np.sort(np.repeat(np.linalg.eigvalsh(reduced),2))-np.linalg.eigvalsh(matrix))))
        periodic_error=max(float(np.max(abs(np.linalg.eigvalsh(plane_matrix(u0+math.pi/8,u1)[0])-np.linalg.eigvalsh(matrix)))),
                           float(np.max(abs(np.linalg.eigvalsh(plane_matrix(u0,u1+math.pi/8)[0])-np.linalg.eigvalsh(matrix)))))
        assert max(reduction_error,duplicate_error,spectrum_error,periodic_error)<5e-13
        rows.append(dict(reduction_error=reduction_error, commuting_exchange_error=duplicate_error,
                         duplicated_spectrum_error=spectrum_error, spectral_period_error=periodic_error))
    return rows


def main():
    structure=magnetic_structure_checks()
    certificate=grid_certificate()
    data=dict(status='PASS', magnetic_structure=structure, exact_uniform_certificate=certificate,
              geometric_constants_numerically_bounded=False, tangential_coercivity_proved=False,
              actual_wilson_eigenstate_computed=False, physical_mass_gap_proved=False,
              volume_uniformity_proved=False, lean_verified=False)
    destination=ROOT/'tmp/ym-full-toron-spectrum-diagnostic.json'
    destination.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_grid_points=GRID**2,
                          exact_inertia_certificates=3*GRID**2, magnetic_structure_cases=len(structure),
                          negative_magnitude_interval=['27/40','319/320'],
                          positive_plane_lower='9/80',output=str(destination)),indent=2),flush=True)


if __name__=='__main__':
    main()
