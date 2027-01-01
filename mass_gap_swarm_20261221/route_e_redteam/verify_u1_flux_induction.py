#!/usr/bin/env python3
"""Exact verification of the 4D compact U(1) Maxwell Acid Test on the Twisted-Flux Induction
(GAP_BAND_STATEMENT.md §§10-14):
  - Magnetic twist (beta > beta_c): base case y(L) fails (y ~ 1), while log(K_0/K_e) = O(1) on cubes!
  - Dual electric twist / small-u regime (where base case y(L) << 1 holds!):
    in-plane doubling squares y (y -> y^2/2), while transverse doubling pays
    log(K_0/K_e) ~ (1/2) log(1/y) ~ AREA (violating TwistedSubArea & transverse_mult)!
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80


def theta0_and_diff(u):
    """Return (theta0(u), theta_half(u), Z0=(th0+th_h)/2, Ze=(th0-th_h)/2) cancellation-free!"""
    u = mp.mpf(u)
    if u < mp.pi:
        # Poisson form:
        #   th0  = sqrt(pi/u) * [1 + 2 sum_{k>=1} e^{-pi^2 k^2 / u}]
        #   th_h = sqrt(pi/u) * [1 + 2 sum_{k>=1} (-1)^k e^{-pi^2 k^2 / u}]
        # Therefore:
        #   Z0 = sqrt(pi/u) * [1 + 2 sum_{even k>=2} e^{-pi^2 k^2 / u}]
        #   Ze = sqrt(pi/u) * [2 sum_{odd k>=1} e^{-pi^2 k^2 / u}]
        pref = mp.sqrt(mp.pi / u)
        b = int(mp.ceil(mp.sqrt(250 * u) / mp.pi)) + 4
        s_even = 1 + 2 * mp.fsum(mp.exp(-mp.pi**2 * (2 * m) ** 2 / u) for m in range(1, b + 1))
        s_odd = 2 * mp.fsum(mp.exp(-mp.pi**2 * (2 * m - 1) ** 2 / u) for m in range(1, b + 1))
        Z0 = pref * s_even
        Ze = pref * s_odd
        return Z0 + Ze, Z0 - Ze, Z0, Ze
    else:
        b = int(mp.ceil(mp.sqrt(250 / u))) + 4
        th0 = 1 + 2 * mp.fsum(mp.exp(-u * k * k) for k in range(1, b + 1))
        th_h = 2 * mp.fsum(mp.exp(-u * (k + mp.mpf("0.5")) ** 2) for k in range(b + 1))
        return th0, th_h, (th0 + th_h) / 2, (th0 - th_h) / 2


def analyze_u1_chain(u_cube):
    """Run one full isotropic doubling chain (L,L,L,L) -> (2L,2L,2L,2L) in 4D compact U(1) Maxwell!"""
    u_cube = mp.mpf(u_cube)
    us = [u_cube, u_cube / 2, u_cube / 4, u_cube / 2, u_cube]
    data = [theta0_and_diff(u) for u in us]
    zs = [d[1] / d[0] for d in data]
    ys = [d[3] / d[2] for d in data]
    transverse = []
    for step_idx, (i_prev, i_next) in enumerate([(2, 3), (3, 4)], start=1):
        u_p, u_n = us[i_prev], us[i_next]
        Z0_p, Ze_p = data[i_prev][2], data[i_prev][3]
        Z0_n, Ze_n = data[i_next][2], data[i_next][3]
        Z0_split = Z0_p**2 + Ze_p**2
        Ze_split = 2 * Z0_p * Ze_p
        ratio_direct = (Z0_split / Z0_n) / (Ze_split / Ze_n)
        ratio_identity = ys[i_next] * (1 + ys[i_prev] ** 2) / (2 * ys[i_prev])
        assert abs(ratio_direct - ratio_identity) / ratio_direct < mp.mpf("1e-60")
        F_p = 2 * mp.atanh(ys[i_prev])
        F_n = 2 * mp.atanh(ys[i_next])
        transverse.append({
            "transverse_step": step_idx,
            "u_before": float(u_p),
            "u_after": float(u_n),
            "y_before": mp.nstr(ys[i_prev], 10),
            "y_after": mp.nstr(ys[i_next], 10),
            "log_K0_minus_log_Ke": float(mp.log(ratio_direct)),
            "half_log_1_over_y_before": float(mp.mpf("0.5") * mp.log(1 / ys[i_prev])),
            "R_F2t_over_Ft": mp.nstr(F_n / F_p, 10),
        })
    return {
        "u_cube": float(u_cube),
        "z_chain": [mp.nstr(z, 10) for z in zs],
        "y_chain": [mp.nstr(y, 10) for y in ys],
        "y_after_full_doubling_equals_y0_err": mp.nstr(abs(ys[4] - ys[0]), 6),
        "transverse_steps": transverse,
    }


def main():
    # Case 1: Magnetic twist in Coulomb phase beta = 2.0 -> u_cube = 2 pi^2 beta = 39.48 (large u)
    # Case 2: Dual electric twist at beta = 2.0 -> u_cube = 1/(2 beta) = 0.25 (small u, tiny y0!)
    # Case 3: Dual electric twist at beta = 5.0 -> u_cube = 0.10 (very small u, y0 ~ 10^-43!)
    out = {
        "magnetic_twist_beta_2": analyze_u1_chain(2 * mp.pi**2 * 2),
        "electric_twist_beta_2": analyze_u1_chain(mp.mpf("0.25")),
        "electric_twist_beta_5": analyze_u1_chain(mp.mpf("0.1")),
    }
    p = Path(
        "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/u1_flux_induction.json"
    )
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
