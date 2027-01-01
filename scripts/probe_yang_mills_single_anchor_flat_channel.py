#!/usr/bin/env python3
"""Finite algebra checks for the fixed-L single-anchor limitation."""
import itertools
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve


def case(side):
    points = list(itertools.product(range(side), repeat=3))
    links = [(x, mu) for x in points for mu in range(3)]
    index = {e: k for k, e in enumerate(links)}

    def shift(x, mu, step=1):
        out = list(x)
        out[mu] += step
        return tuple(out)

    rows, cols, vals = [], [], []
    nfaces = 0
    for x in itertools.product(range(-1, side), repeat=3):
        for mu in range(3):
            for nu in range(mu + 1, 3):
                word = [((x, mu), 1), ((shift(x, mu), nu), 1),
                        ((shift(x, nu), mu), -1), ((x, nu), -1)]
                inside = [(index[e], sign) for e, sign in word if e in index]
                if inside:
                    for col, sign in inside:
                        rows.append(nfaces)
                        cols.append(col)
                        vals.append(sign)
                    nfaces += 1
    curl = sparse.csr_matrix((vals, (rows, cols)), shape=(nfaces, len(links)))
    h_sp = curl.T @ curl
    assert np.max(np.abs(h_sp.diagonal() - 4)) == 0
    vertex = (1, 1, 1)
    gradient = np.array([float(shift(x, mu) == vertex) - float(x == vertex)
                         for x, mu in links])
    assert np.linalg.norm(curl @ gradient) == 0
    time = sparse.diags([-np.ones(side - 1), 2 * np.ones(side),
                         -np.ones(side - 1)], [-1, 0, 1], format="csr")
    h = sparse.kron(h_sp, sparse.eye(side)) + sparse.kron(sparse.eye(len(links)), time)
    lam = 4 * np.sin(np.pi / (2 * (side + 1))) ** 2
    v = np.kron(gradient, np.sin(np.pi * (np.arange(side) + 1) / (side + 1)))
    residual = float(np.linalg.norm(h @ v - lam * v))
    assert residual < 1e-11
    cov_v = spsolve(h.tocsr(), v)
    variance = float(v @ cov_v)
    conditional_form = float(v @ v / 6)
    quotient = conditional_form / variance
    assert abs(quotient - lam / 6) < 1e-12
    # j=(-e_1, orientation2, t=0) crosses one original spatial face.
    # Its quadratic coupling to the free edge at the origin is -eta*xi_e.
    anchor_source = np.zeros(h.shape[0])
    anchor_source[index[((0, 0, 0), 1)] * side] = 1
    shifts = []
    for eta in [-3.0, 0.0, 2.0]:
        mean = spsolve(h.tocsr(), eta * anchor_source)
        mean_residual = float(np.linalg.norm(h @ mean - eta * anchor_source))
        assert mean_residual < 1e-11
        # An exact Gaussian heatbath refresh has old/new covariance H^-1-E_ee/6.
        # Centering removes the mean, leaving the same summed Dirichlet form.
        shifted_form = sum(float(coef * coef / 6) for coef in v)
        shifted_quotient = shifted_form / variance
        assert abs(shifted_quotient - quotient) < 1e-12
        shifts.append({"anchor_tangent": eta, "mean_residual": mean_residual,
                       "centered_quotient": shifted_quotient})
    boundary_loss = 14 / side - 2 / side ** 2
    assert quotient < boundary_loss
    return {"side": side, "scalar_coordinates": h.shape[0],
            "touching_spatial_faces": nfaces, "mode_residual": residual,
            "linear_test_quotient": quotient, "exact_lambda1_over6": lam / 6,
            "unweighted_boundary_loss": boundary_loss,
            "necessary_deficit_floor_at_target_boundary": 1 - quotient / boundary_loss,
            "shifted_original_anchor": shifts}


def main():
    cases = [case(side) for side in [2, 3, 4, 5, 7]]
    result = {"status": "PASS", "high_level_checks": len(cases),
              "actual_patch_hessian_cases": cases,
              "scope": "Gaussian algebra supporting the fixed-L actual-law Laplace argument.",
              "physical_continuum_mass_gap_proved": False}
    path = Path(__file__).resolve().parents[1] / "tmp/ym-single-anchor-flat-channel-diagnostic.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "high_level_checks": len(cases), "path": str(path)}))


if __name__ == "__main__":
    main()
