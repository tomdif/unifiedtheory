#!/usr/bin/env python3
"""A sharper continuous lower bound for the negative plane magnitude.

This uses the proved magnetic reduction and derivative bound from
FullToronConfinement.txt. It does not certify a Yang--Mills mass gap.
"""
import json
from fractions import Fraction
from pathlib import Path

from probe_yang_mills_full_toron_spectrum import (
    ComplexInterval, Interval, ONE, TWO, CO, SCALE,
    interval_inertia, reduced_interval_matrix,
)

ROOT = Path(__file__).resolve().parents[1]


def main():
    root2 = TWO.sqrt()
    c, s = (TWO+root2).sqrt()/TWO, (TWO-root2).sqrt()/TWO
    r = ComplexInterval(root2/TWO, root2/TWO)
    cosine = root2/TWO
    for _ in range(5):
        old = cosine
        cosine = ((ONE+old)/TWO).sqrt()
        sine = ((ONE-old)/TWO).sqrt()
    root = ComplexInterval(cosine, sine)
    phases = [CO]
    for _ in range(31):
        phases.append(phases[-1]*root)
    records = []
    for i in range(32):
        for j in range(32):
            matrix = reduced_interval_matrix(phases[i], phases[j], c, s, r)
            certificate = interval_inertia(matrix, Fraction(27, 32))
            assert certificate['negative'] == 1 and certificate['positive'] == 15
            records.append(dict(grid_index=[i, j], certificate=certificate))
        print(f'Certified sharper row {i+1}/32', flush=True)
    covering = Fraction(28, 5)*2*Fraction(22, 7)/512
    assert covering == Fraction(11, 160)
    assert Fraction(27, 32)-covering == Fraction(31, 40)
    # Rational ingredients for the stable-angle and gradient-cone bounds.
    assert Fraction(141, 100)**2 < 2
    assert Fraction(46, 25)**2 < 2+Fraction(141, 100)
    assert 4-Fraction(141, 100)-Fraction(46, 25) == Fraction(3, 4)
    assert Fraction(3, 4) < Fraction(31, 40)
    assert Fraction(113, 80)**2 < 2
    assert Fraction(31, 40)-2+Fraction(113, 80) == Fraction(3, 16)
    assert 16*Fraction(3, 16)-4*Fraction(3, 16)**2 == Fraction(183, 64)
    assert Fraction(183, 64) > Fraction(8, 3)
    assert Fraction(1, 2)+Fraction(22, 7)/16 < Fraction(7, 10)
    data = dict(status='PASS', exact_grid_size=32, interval_scale=str(SCALE),
                spectral_period='pi/8', grid_angles='(i*pi/256,j*pi/256)',
                covering_operator_error='11/160', continuous_rho_lower='31/40',
                certificates=records, physical_mass_gap_proved=False,
                global_dilation_proved=False, lean_verified=False)
    path = ROOT/'tmp/ym-toron-rho-margin-diagnostic.json'
    path.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_inertias=len(records),
                         continuous_rho_lower='31/40', output=str(path)), indent=2), flush=True)


if __name__ == '__main__':
    main()
