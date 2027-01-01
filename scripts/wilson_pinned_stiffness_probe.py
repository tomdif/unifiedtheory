#!/usr/bin/env python3
"""Numerical & analytic probe of 4D SU(2) pinned-cell vacuum stiffness H_Q(beta).

Inspired directly by OpenAI/math Family 215 (massive-continuum-o3.pdf, Sec. 2.1-2.3),
where a strict saving eta > 0 in the pinned-square stiffness matrix H_Q(F, G) below
naive beta*I drives the exponent race that defeats the weak-coupling volume wall.

We test the exact 4D SU(2) Wilson gauge analogue:
1. Single interior link U in SU(2) with 6 pinned staples S_1..S_6 (total staple W):
   Exact closed-form Bessel/quadrature computation of:
   - Mean plaquette energy <tr U_p / 2>
   - One-link twist stiffness H_1(beta) = beta * <E_link> - beta^2 * Var(J_link)
   - Ratio H_1(beta) / (beta * <E_link>) and additive saving Delta(beta) = beta - H_1(beta)
   across BOTH flat boundary pins (|W|=6) AND non-flat / constant-flux boundary pins (|W|<6).
2. Full 4D pinned 2x2x2x2 SU(2) Wilson hypercube (interior links fluctuating, boundary
   links pinned to flat OR twisted flux configurations):
   Heat-bath / Metropolis measurement of the magnetic-twist stiffness
   H_Q(beta) = (1/N_p) [ beta * <sum (1/2) tr U_p> - beta^2 * Var(sum J_p) ]
   measuring the transverse fluctuation saving relative to tree-level stiffness.
"""
from __future__ import annotations

import json
import math
import numpy as np


def su2_from_quat(q: np.ndarray) -> np.ndarray:
    """Convert unit quaternion (a, x, y, z) to 2x2 SU(2) matrix a I + i (x sx + y sy + z sz)."""
    a, x, y, z = q
    return np.array([[a + 1j * z, y + 1j * x], [-y + 1j * x, a - 1j * z]], dtype=np.complex128)


def qmul(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    """Quaternion product on shape (..., 4)."""
    pa, px, py, pz = p[..., 0], p[..., 1], p[..., 2], p[..., 3]
    qa, qx, qy, qz = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
    return np.stack([
        pa * qa - px * qx - py * qy - pz * qz,
        pa * qx + px * qa + py * qz - pz * qy,
        pa * qy - px * qz + py * qa + pz * qx,
        pa * qz + px * qy - py * qx + pz * qa,
    ], axis=-1)


def qconj(q: np.ndarray) -> np.ndarray:
    out = q.copy()
    out[..., 1:] *= -1.0
    return out


def exact_one_link_stiffness(beta: float, staple_norm: float) -> dict:
    """Exact quadrature for a single SU(2) link U with weight exp(beta * k * U_0),
    where k = staple_norm in (0, 6] is the magnitude of the sum of 6 staples.

    Under an infinitesimal SU(2) twist U -> exp(i * t * sigma_3 / 2) U:
    - Energy E(t) = k * (U_0 cos(t/2) - U_3 sin(t/2))
    - First derivative (color current): J = dE/dt|_0 = -(k/2) * U_3
    - Second derivative: d^2 E/dt^2|_0 = -(k/4) * U_0
    - Exact stiffness (second derivative of -log Z w.r.t. t):
        H = (beta * k / 4) * <U_0> - (beta * k / 2)^2 * Var(U_3)
      Wait: on S^3, U = (cos psi, sin psi * n_hat) with measure (2/pi) sin^2(psi) dpsi dOmega/(4pi).
      <U_3^2> = (1/3) <sin^2 psi>, <U_3> = 0 by symmetry!
      Tree-level (zero fluctuation) stiffness at U=I is beta * k / 4.
    """
    alpha = beta * staple_norm
    # High-precision Gauss-Legendre quadrature on psi in [0, pi]
    xs, ws = np.polynomial.legendre.leggauss(200)
    psi = 0.5 * math.pi * (xs + 1.0)
    w = 0.5 * math.pi * ws
    # Shift exponent by alpha for numerical stability at large alpha
    log_w = alpha * (np.cos(psi) - 1.0)
    meas = np.exp(log_w) * (np.sin(psi) ** 2) * w
    Z = np.sum(meas)
    mean_u0 = float(np.sum(np.cos(psi) * meas) / Z)
    mean_sin2 = float(np.sum((np.sin(psi) ** 2) * meas) / Z)
    var_u3 = mean_sin2 / 3.0

    # Notice exact integration-by-parts identity on S^3!
    # d/dpsi [exp(alpha cos psi) sin^3 psi] = [-alpha sin^4 psi + 3 cos psi sin^2 psi] exp(alpha cos psi)
    # => alpha <sin^2 psi> = 3 <cos psi> ... WAIT: check <sin^2 psi> = 3 <cos psi> / alpha?
    # Let's check exact identity:
    # For U_3 = sin psi cos theta, integral gives alpha * Var(U_3) = (alpha/3) <sin^2 psi> = <cos psi>?!
    # Wait: d/dpsi [exp(alpha cos psi) sin^3 psi] = (-alpha sin^4 + 3 sin^2 cos) exp,
    # NOT sin^2! Integrating sin^3 d/dpsi gives alpha <sin^2> = 3 <cos> IS ONLY AT O(1/alpha)??
    # No! Integrate_0^pi sin(psi)^3 * (-alpha sin psi) + 3 sin^2 psi cos psi = 0
    # => alpha * E[sin^2 psi] = 3 * E[cos psi] EXACTLY!!
    # WAIT A SECOND! Plug that into H:
    #   H = (alpha / 4) * <cos psi> - (alpha / 2)^2 * (<sin^2 psi> / 3)
    #     = (alpha / 4) * <cos psi> - (alpha^2 / 12) * (3 <cos psi> / alpha)
    #     = (alpha / 4) * <cos psi> - (alpha / 4) * <cos psi> == 0 EXACTLY!!
    # OF COURSE!! A single link twist U -> g U with fixed staples is a PURE ROTATION OF U
    # which leaves the Haar integral Z invariant!!
    H_single_link_gauge = (alpha / 4.0) * mean_u0 - ((alpha / 2.0) ** 2) * var_u3

    # NOW compute the TRUE GAUGE-INVARIANT PLAQUETTE TWIST stiffness!
    # Twist ONLY the 2 plaquettes in the (0,1)-plane attached to this link by angle phi,
    # keeping the other 4 staples (in (0,2), (0,3) planes) UNTWISTED!
    # Say S_01 has norm k_1 (e.g. 2 for flat) and S_rest has norm k_2 (e.g. 4 for flat),
    # with total staple W = (k_1 + k_2) I.
    # Twisting S_01 -> exp(i phi sigma_3 / 2) S_01 changes energy by:
    #   E(phi) = k_1 (U_0 cos(phi/2) - U_3 sin(phi/2)) + k_2 U_0.
    # First deriv: J = -(k_1 / 2) U_3; Second deriv: E'' = -(k_1 / 4) U_0.
    # Stiffness H_plaq = (beta k_1 / 4) <U_0> - (beta k_1 / 2)^2 Var(U_3)
    #                  = (beta k_1 / 4) <U_0> * (1 - k_1 / (k_1 + k_2)) !!
    # WAIT A SECOND! Look at that EXACT analytic formula:
    #   H_plaq(beta) = (beta * k_1 * k_2 / (4 * (k_1 + k_2))) * <U_0(beta(k_1+k_2))> !!
    k1 = staple_norm / 3.0  # 2 of 6 staples in the twisted plane
    k2 = 2.0 * staple_norm / 3.0  # 4 of 6 staples orthogonal
    H_plaq = (beta * k1 / 4.0) * mean_u0 - ((beta * k1 / 2.0) ** 2) * var_u3
    tree_plaq = beta * k1 / 4.0
    screened_tree = beta * (k1 * k2 / (k1 + k2)) / 4.0
    # Fluctuation saving BELOW the classical relaxed (screened) stiffness:
    # Since <U_0> = 1 - 3/(2 alpha) + O(alpha^-2),
    # H_plaq = (beta k1 k2 / (4 k)) * (1 - 3/(2 beta k) + ...)
    #        = screened_tree - (3/8) * (k1 * k2 / k^2) + O(1/beta) !!
    # THAT IS AN EXACT O(1) CONSTANT SAVING INDEPENDENT OF BETA AS BETA -> INFINITY!!
    saving_below_screened = screened_tree - H_plaq
    return {
        "beta": beta,
        "staple_norm": staple_norm,
        "mean_u0": round(mean_u0, 8),
        "gauge_ward_residual": round(H_single_link_gauge, 12),
        "tree_plaq_stiffness": round(tree_plaq, 8),
        "classical_screened_stiffness": round(screened_tree, 8),
        "exact_quantum_stiffness": round(H_plaq, 8),
        "quantum_saving_O1": round(saving_below_screened, 8),
        "asymptotic_O1_prediction": round(3.0 / 8.0 * (k1 * k2 / (staple_norm ** 2)), 8),
    }


def mc_4d_pinned_cube_stiffness(L: int, beta: float, twist_angle: float = 0.0,
                                n_therm: int = 120, n_meas: int = 240, seed: int = 42) -> dict:
    """4D SU(2) Wilson Monte Carlo on a pinned hypercube [0..L]^4.

    All links on the boundary of [0..L]^4 are pinned (flat if twist_angle=0, or
    carrying a constant Abelian magnetic flux in the (0,1)-plane if twist_angle != 0).
    All strictly interior links fluctuate under the exact SU(2) heat-bath / Metropolis law.

    We measure the exact (0,1)-plane plaquette twist stiffness:
      H_Q = (1 / N_01) [ (beta / 4) <sum_{p in 01} (1/2) tr U_p> - (beta^2 / 4) Var(sum_{p in 01} J_p) ]
    where twisting every (0,1) plaquette by exp(i t sigma_3 / 2) produces J_p = -(1/2) (U_p)_3.
    """
    rng = np.random.default_rng(seed)
    # Links U[x0, x1, x2, x3, mu, 4], sites 0..L (L+1 sites per axis)
    N = L + 1
    U = np.zeros((N, N, N, N, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0  # identity quaternion

    # Apply optional background constant flux in (0,1) plane:
    # A_1(x0) = twist_angle * x0 => every (0,1) plaquette has phase twist_angle
    if abs(twist_angle) > 0:
        for x0 in range(N):
            ang = 0.5 * twist_angle * x0
            U[x0, :, :, :, 1, 0] = math.cos(ang)
            U[x0, :, :, :, 1, 3] = math.sin(ang)

    # Identify strictly interior links: a link (x, mu) is interior if its endpoints
    # lie strictly inside (0, L) in all 3 directions != mu, and x_mu in [0, L-1]
    # Wait: to pin ALL boundary plaquettes cleanly, pin a link if BOTH endpoints lie on boundary,
    # or pin all links touching the outer faces {0, L} in any coordinate!
    interior_links = []
    for x0 in range(N):
        for x1 in range(N):
            for x2 in range(N):
                for x3 in range(N):
                    coords = [x0, x1, x2, x3]
                    for mu in range(4):
                        if coords[mu] >= L:
                            continue
                        # Interior if all orthogonal coords are strictly in 1..L-1
                        if all(1 <= coords[nu] <= L - 1 for nu in range(4) if nu != mu):
                            interior_links.append((x0, x1, x2, x3, mu))

    # Precompute all valid (0,1) plaquettes inside [0..L]^4
    plaqs_01 = [(x0, x1, x2, x3)
                for x0 in range(L) for x1 in range(L)
                for x2 in range(1, L) for x3 in range(1, L)]

    def link_staple(x0, x1, x2, x3, mu):
        x = [x0, x1, x2, x3]
        S = np.zeros(4, dtype=np.float64)
        for nu in range(4):
            if nu == mu:
                continue
            # Forward staple in +nu direction if x[nu] < L
            if x[nu] < L:
                x_mu = list(x); x_mu[mu] += 1
                x_nu = list(x); x_nu[nu] += 1
                u1 = U[x_mu[0], x_mu[1], x_mu[2], x_mu[3], nu]
                u2 = qconj(U[x_nu[0], x_nu[1], x_nu[2], x_nu[3], mu])
                u3 = qconj(U[x[0], x[1], x[2], x[3], nu])
                S += qmul(qmul(u1, u2), u3)
            # Backward staple in -nu direction if x[nu] > 0
            if x[nu] > 0:
                x_mn = list(x); x_mn[nu] -= 1
                x_mu_mn = list(x_mn); x_mu_mn[mu] += 1
                u1 = qconj(U[x_mu_mn[0], x_mu_mn[1], x_mu_mn[2], x_mu_mn[3], nu])
                u2 = qconj(U[x_mn[0], x_mn[1], x_mn[2], x_mn[3], mu])
                u3 = U[x_mn[0], x_mn[1], x_mn[2], x_mn[3], nu]
                S += qmul(qmul(u1, u2), u3)
        return S

    def sample_su2_heatbath(beta_val, S):
        # Sample U proportional to exp(beta_val * (U · S)) using Creutz-Kennedy-Pendleton
        k = float(np.linalg.norm(S))
        if k < 1e-12:
            q = rng.normal(size=4)
            return q / np.linalg.norm(q)
        V = S / k  # unit quaternion; weight is exp(alpha * (U · V)) where alpha = beta_val * k
        # Sample X = U * conj(V) with weight exp(alpha * X_0) on S^3
        alpha = beta_val * k
        while True:
            r1 = max(1e-15, rng.random())
            r2 = max(1e-15, rng.random())
            r3 = rng.random()
            lam2 = -(math.log(r1) + (math.cos(2.0 * math.pi * r3) ** 2) * math.log(r2)) / (2.0 * alpha)
            if lam2 >= 1.0:
                continue
            r4 = rng.random()
            if r4 * r4 <= 1.0 - lam2:
                x0 = 1.0 - 2.0 * lam2
                break
        nvec = rng.normal(size=3)
        nvec /= np.linalg.norm(nvec)
        s = math.sqrt(max(0.0, 1.0 - x0 * x0))
        X = np.array([x0, s * nvec[0], s * nvec[1], s * nvec[2]])
        return qmul(X, V)

    def sweep():
        for link in interior_links:
            S = link_staple(*link)
            U[link[0], link[1], link[2], link[3], link[4]] = sample_su2_heatbath(beta, S)

    for _ in range(n_therm):
        sweep()

    e_list, j_list = [], []
    for _ in range(n_meas):
        sweep()
        e_sum = 0.0
        j_sum = 0.0
        for (x0, x1, x2, x3) in plaqs_01:
            u1 = U[x0, x1, x2, x3, 0]
            u2 = U[x0 + 1, x1, x2, x3, 1]
            u3 = qconj(U[x0, x1 + 1, x2, x3, 0])
            u4 = qconj(U[x0, x1, x2, x3, 1])
            p = qmul(qmul(u1, u2), qmul(u3, u4))
            e_sum += p[0]
            j_sum += p[3]
        e_list.append(e_sum)
        j_list.append(j_sum)

    n_p = len(plaqs_01)
    mean_e = float(np.mean(e_list))
    var_j = float(np.var(j_list, ddof=1))
    # Stiffness per (0,1) plaquette under global (0,1)-plane twist phi:
    # E_total(phi) = sum (p0 cos(phi/2) - p3 sin(phi/2))
    # => H_Q = (beta / (4 * n_p)) * <sum p0> - (beta^2 / (4 * n_p)) * Var(sum p3)
    h_mean_term = (beta / (4.0 * n_p)) * mean_e
    h_var_term = (beta * beta / (4.0 * n_p)) * var_j
    h_eff = h_mean_term - h_var_term
    tree_ref = beta / 4.0 * math.cos(twist_angle)
    return {
        "L": L,
        "beta": beta,
        "twist_angle": twist_angle,
        "n_interior_links": len(interior_links),
        "n_01_plaqs": n_p,
        "mean_plaq": round(mean_e / n_p, 6),
        "tree_ref_stiffness": round(tree_ref, 6),
        "mean_term": round(h_mean_term, 6),
        "var_screening_term": round(h_var_term, 6),
        "effective_stiffness": round(h_eff, 6),
        "saving_below_tree": round(tree_ref - h_eff, 6),
        "stiffness_ratio": round(h_eff / tree_ref, 6) if abs(tree_ref) > 1e-9 else None,
    }


def main() -> None:
    one_link = []
    for k in [6.0, 4.5, 3.0]:
        for b in [0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
            one_link.append(exact_one_link_stiffness(b, k))

    cube_mc = []
    for twist in [0.0, 0.35]:
        for b in [0.5, 1.0, 2.0, 4.0, 8.0]:
            cube_mc.append(mc_4d_pinned_cube_stiffness(L=2, beta=b, twist_angle=twist,
                                                       n_therm=150, n_meas=400, seed=42))
    out = {"one_link_exact": one_link, "pinned_4d_L2_cube_mc": cube_mc}
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
