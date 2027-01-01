#!/usr/bin/env python3
"""Check the closed-current obstruction in an exactly separable torus model.

This is a diagnostic of the analytic mechanism, not a Wilson eigenstate
calculation. The Wilson geometry has its separate exact certificate.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from scipy.special import i0e

ROOT = Path(__file__).resolve().parents[1]


def main():
    n = 2048
    x = -np.pi+2*np.pi*np.arange(n)/n
    dx, b = 2*np.pi/n, 1.7
    rows = []
    # S=cos(x)+b(1-cos(y)). The maximum in x and minimum in y
    # give one nonseparating index-one saddle at (0,0).
    for beta in (8, 16, 32, 64, 128, 256):
        kx = np.exp(beta*(np.cos(x)-1)/2)/np.sqrt(2*np.pi*i0e(beta))
        ky = np.exp(-beta*b*(1-np.cos(x))/2)/np.sqrt(2*np.pi*i0e(beta*b))
        px = (beta/(2*np.pi))**.25*np.exp(-beta*x*x/4)
        py = (beta*b/(2*np.pi))**.25*np.exp(-beta*b*x*x/4)
        norm = float(dx*np.sum(kx*kx)*dx*np.sum(ky*ky))
        cross = float(dx*np.sum(kx*px)*dx*np.sum(ky*py))
        pnorm = float(dx*np.sum(px*px)*dx*np.sum(py*py))
        difference = max(0., norm+pnorm-2*cross)**.5
        assert abs(norm-1) < 2e-13
        assert difference < 1/beta
        # The current density is J=exp[-beta*b*(1-cos(y))] d/dx.
        # Its divergence vanishes exactly. Periodicity kills its pairing
        # with every Fourier gradient; quadrature checks several modes.
        periods = []
        for m, ell in ((1, 0), (2, 1), (3, -2), (7, 3)):
            xp = dx*np.sum(1j*m*np.exp(1j*m*x))
            yp = dx*np.sum(np.exp(1j*ell*x-beta*b*(1-np.cos(x))))
            periods.append(float(abs(xp*yp)))
        assert max(periods) < 2e-14
        # The local Gaussian x-profile itself has positive period. It
        # cannot be the derivative of a globally single-valued function.
        gaussian_period = float(dx*np.sum(np.exp(-beta*x*x/2)))
        assert gaussian_period > 0
        rows.append(dict(beta=beta, normalized_dual_norm_squared=norm,
            local_gaussian_L2_error=difference, maximum_fourier_period_error=max(periods),
            positive_local_mode_period=gaussian_period))
    power = F(2, 5)
    assert 1-3*power == 2*power-1 == -F(1, 5)
    assert 1-2*power == F(1, 5)
    data = dict(status='PASS', model='cos(x)+1.7*(1-cos(y)) on the two-torus',
        current_cases=rows, shrinking_radius_exponent=str(power),
        oscillator_error_over_beta_exponent='-1/5', force_tail_power='1/5',
        actual_wilson_low_eigenstate_computed=False, physical_mass_gap_proved=False,
        global_auxiliary_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-bypass-current-diagnostic.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', cases=len(rows),
        maximum_gaussian_error=max(r['local_gaussian_L2_error'] for r in rows),
        physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
