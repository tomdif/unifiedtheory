#!/usr/bin/env python3
"""PR3 (Omega_b/Omega_DM = 4/21) with the omega_b-omega_c correlation taken from published numbers.

GAUGE_AND_ALPHA_GATES_2026-10-25.md quoted Planck 2018 as 0.1864(22). That uncertainty
is first-order error propagation with ZERO correlation between omega_b = Omega_b h^2
and omega_c = Omega_c h^2.

The correlation can be recovered without the chains. In base LCDM the neutrino density
is fixed, so omega_m = omega_b + omega_c + const and

    sigma_m^2 = sigma_b^2 + sigma_c^2 + 2 rho sigma_b sigma_c.

Planck 2018 VI (arXiv:1807.06209) Table 2 lists omega_b, omega_c and omega_m for each
data combination, which determines rho. The published sigmas are rounded, so rho is
reported with the interval obtained by moving each sigma by half a unit in its last
digit. The ratio and its error use first-order propagation. This is an estimate from
rounded marginals, not a chain analysis.
"""
import itertools
import json
import math
import sys

PRED = 4.0 / 21.0
# (omega_b, sigma_b, omega_c, sigma_c, sigma_m, last-digit unit of sigma_b, sigma_c, sigma_m)
TABLE2 = {
    "TT+lowE": (0.02212, 0.00022, 0.1206, 0.0021, 0.0020, 1e-5, 1e-4, 1e-4),
    "TT,TE,EE+lowE": (0.02236, 0.00015, 0.1202, 0.0014, 0.0013, 1e-5, 1e-4, 1e-4),
    "TT,TE,EE+lowE+lensing": (0.02237, 0.00015, 0.1200, 0.0012, 0.0011, 1e-5, 1e-4, 1e-4),
    "TT,TE,EE+lowE+lensing+BAO": (0.02242, 0.00014, 0.11933, 0.00091, 0.00087, 1e-5, 1e-5, 1e-5),
}


def rho_of(sb, sc, sm):
    return (sm * sm - sb * sb - sc * sc) / (2 * sb * sc)


def pull(wb, sb, wc, sc, rho):
    r = wb / wc
    rel2 = (sb / wb) ** 2 + (sc / wc) ** 2 - 2 * rho * (sb / wb) * (sc / wc)
    s = r * math.sqrt(rel2)
    return r, s, (PRED - r) / s


def main():
    out = {"prediction": PRED, "source": "Planck 2018 VI, arXiv:1807.06209, Table 2 (68% limits)",
           "method": "rho from sigma(omega_m); first-order propagation for the ratio", "columns": {}}
    for name, (wb, sb, wc, sc, sm, ub, uc, um) in TABLE2.items():
        rho = rho_of(sb, sc, sm)
        rhos = [rho_of(sb + a * ub / 2, sc + b * uc / 2, sm + c * um / 2)
                for a, b, c in itertools.product((-1, 1), repeat=3)]
        lo, hi = max(-1.0, min(rhos)), min(1.0, max(rhos))
        r, s, p = pull(wb, sb, wc, sc, rho)
        _, s0, p0 = pull(wb, sb, wc, sc, 0.0)
        out["columns"][name] = {
            "rho_central": round(rho, 3), "rho_interval_from_rounding": [round(lo, 3), round(hi, 3)],
            "ratio": round(r, 5), "sigma_uncorrelated": round(s0, 5), "pull_uncorrelated": round(p0, 2),
            "sigma_with_rho": round(s, 5), "pull_with_rho": round(p, 2),
            "pull_interval_from_rounding": sorted(round(pull(wb, sb, wc, sc, x)[2], 2) for x in (lo, hi)),
        }
    path = sys.argv[1] if len(sys.argv) > 1 else "data/pr3_baryon_dm_ratio_covariance.json"
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    for k, v in out["columns"].items():
        print(k, v)


if __name__ == "__main__":
    main()
