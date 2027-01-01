#!/usr/bin/env python3
"""What boundary values at the discreteness scale would the measured couplings require?

unification_running_test.py runs the framework's claimed boundary conditions down and
finds a Landau pole. This script runs the other way: measured couplings at M_Z up to
M_P and reduced M_P with the same 2-loop SM equations. The output is the target any
replacement boundary principle must hit, with SM matter content and a desert assumed.
Nothing is fitted.
"""
import json
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import unification_running_test as u  # noqa: E402


def at(M, shift3=0.0):
    inv = u.measured_inv()
    inv[2] = 1 / (u.ALPHA_S + shift3)
    sol = u.run(np.concatenate([inv, [u.YT_MZ]]), math.log(u.MZ), math.log(M))
    return sol.y[:3, -1]


def main():
    out = {"assumptions": "2-loop SM gauge RGEs, SM matter only, no thresholds between M_Z and M",
           "framework_claims": {"g2_equals_1": {"inv_alpha": 4 * math.pi},
                                "alpha_U_3_over_32pi": {"inv_alpha": 32 * math.pi / 3},
                                "sin2_thetaW": 3 / 8},
           "scales": {}}
    for name, M in (("M_P", u.MP), ("reduced_M_P", u.MP_RED)):
        i1, i2, i3 = at(M)
        lo, hi = at(M, -u.ALPHA_S_ERR)[2], at(M, u.ALPHA_S_ERR)[2]
        out["scales"][name] = {
            "M_GeV": M,
            "inv_alpha_1_GUTnorm": i1, "inv_alpha_2": i2, "inv_alpha_3": i3,
            "inv_alpha_3_range_from_alpha_s": [min(lo, hi), max(lo, hi)],
            "g1_sq_GUTnorm": 4 * math.pi / i1, "g2_sq": 4 * math.pi / i2, "g3_sq": 4 * math.pi / i3,
            "sin2_thetaW": i2 / (i2 + 5 / 3 * i1),
            "inv_alpha_3_minus_inv_alpha_2": i3 - i2,
            "inv_alpha_2_minus_inv_alpha_1": i2 - i1,
        }
    # where alpha_2 and alpha_3 meet
    inv = u.measured_inv()
    sol = u.run(np.concatenate([inv, [u.YT_MZ]]), math.log(u.MZ), math.log(1e22))
    ts = np.linspace(math.log(u.MZ), sol.t[-1], 40000)
    Y = sol.sol(ts)
    d = Y[2] - Y[1]
    k = int(np.argmax(d > 0)) if np.any(d > 0) else None
    out["alpha2_alpha3_crossing"] = None if k is None else {
        "M_GeV": math.exp(ts[k]), "inv_alpha": float(Y[1, k]), "inv_alpha_1_there": float(Y[0, k])}
    path = sys.argv[1] if len(sys.argv) > 1 else "data/required_planck_boundary.json"
    with open(path, "w") as f:
        json.dump(out, f, indent=1, default=float)
        f.write("\n")
    for k2, v in out["scales"].items():
        print(k2, {a: round(float(b), 4) for a, b in v.items() if not isinstance(b, list)})
    print("crossing", out["alpha2_alpha3_crossing"])


if __name__ == "__main__":
    main()
