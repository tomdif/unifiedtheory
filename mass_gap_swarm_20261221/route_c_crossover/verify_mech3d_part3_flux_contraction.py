#!/usr/bin/env python3
"""
Mechanism Hunt #3 (Phase 4 — Part 3):
  EXACT GAUGE-INVARIANT SIGNED MAGNETIC-FLUX TRANSMISSION T_flux(d | W_side) on Open 4D Cells C = [0, L]^4
  (Flat vs Typical Rough vs pi-Flux Side Boundaries; 4D SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2) at b = 1.00, 1.20, 1.50, 2.30)!

Why Part 3 is the DECISIVE test:
  - Part 2 revealed that flipping Cold vs Hot F_+ only injects a spin-0 energy-density (F^2) perturbation,
    which decays as 1/r^4 EVEN in gapless 4D U(1)/O(2) Maxwell theory!
  - The mode that ACTUALLY breaks contraction in gapless U(1)/O(2) (and in WILSON_CORNER_ANGULAR at b = 1.14!)
    is the SIGNED COHERENT MAGNETIC FLUX (F_{12}, odd under charge conjugation!), protected by the Abelian
    Bianchi identity in U(1)/O(2) Coulomb phases and scrambled by non-Abelian parallel transport in rough SU(2)!
  - Here we inject coherent +/-alpha magnetic flux (alpha = 0.5 rad) in the (1,2)-plane on face F_+ (x_0 = L),
    parallel-transport interior (1,2)-plaquettes along x_0 straight lines T_0 up to x_0 = L (100% GAUGE-INVARIANT
    under all interior gauge transformations!), and measure the exact signed sigma_3-flux transmission:
      T_flux(d | W) := (E[Phi_3(L-d) | +alpha] - E[Phi_3(L-d) | -alpha]) / (2 * sin(alpha))!
  - Also measures the exact 4D cell transmission factor Theta_flux(L, b | W) := 8 * T_flux(L - 1 | W)
    (and 6-face/opposite-face check) across L = 2, 3, 4!

Strictly self-contained inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/.
"""
import os
import json
import math
import time
import random
import numpy as np

from verify_mech3d_4d_rough_boundary_contraction import (
    qmul, qconj, qexp, qrand, o2mul, o2inv, o2tr,
    build_open_4d_cell, thermalize_4d_torus
)

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(HERE, "mech3d_part3_flux_transmission_result.json")


def measure_signed_flux_transmission(cell, b: float, group: str, side_mode: str,
                                     U_tor=None, T_tor=4, vid_tor=None,
                                     alpha: float = 0.55,
                                     n_trials: int = 12, n_therm: int = 35, n_meas: int = 90, seed: int = 1):
    """
    EXACT 100% interior-gauge-invariant signed magnetic-flux transmission T_flux(d | W_side):
      - Fix the 7 side+opposite faces of C = [0, L]^4 to W_side (Flat == I, Rough ~ mu_b^4D, or pi-Flux).
      - On face F_+ (x_0 = L), inject coherent (1, 2)-plane magnetic flux +/-alpha:
          Multiply links (c, mu=2) at c[0] == L by exp(+/- i * alpha * c[1] * sigma_3)
          so every (1, 2)-plaquette on F_+ rotates by exp(+/- i * alpha * sigma_3) in its local frame!
        (Wait: on a rough face W, right-multiplying link (c, 2) at x_0=L by exp(i*alpha*c[1]*sigma_3) shifts
         the (1,2)-plaquette U_{12} = U_1(x) U_2(x+e1) U_1(x+e2)^* U_2(x)^*! To shift EVERY (1,2)-plaquette
         on F_+ coherently by +alpha along sigma_3 even when W is rough, set the F_+ links to:
           W_+(x, 1) = I, W_+(x, 2) = exp(+/- i * alpha * x_1 * sigma_3), W_+(x, 3) = W_side(x, 3)
         OR BETTER YET: keep W_side rough on ALL 7 side faces, and on F_+ apply a clean Abelian twist
         in the local gauge where F_+ links along (1, 2) carry +/-alpha flux on top of W_side?
         WAIT: check if W_side on F_+ is rough: if we fix F_+ = exp(+/- i * alpha * x_1 * sigma_3) on (1,2)-links,
         that tests a smooth flux probe on F_+ propagating through a ROUGH 7-face cell interior!
         Even better: ALSO check rough F_+ with additive flux twist W_2 -> exp(+/- i alpha x_1 sigma_3) W_2!
         Wait: in U(1) & O(2) (det=+1), W_2 -> R(+/- alpha * x_1) W_2 shifts EVERY (1,2)-plaquette angle
         theta_{12} -> theta_{12} +/- alpha IDENTICALLY even on a rough F_+!
         In SU(2), setting U(x_0=L, mu=2) = qmul(qexp(0, 0, +-alpha * x_1), U_base) rotates every (1,2)-plaquette
         on F_+ by a deterministic shift whose exact measured face-flux contrast dPhi_0 = E[Phi_3(L)|+a] - E[Phi_3(L)|-a]
         is measured directly on F_+ itself — ZERO assumption!)
      - Measure gauge-invariant parallel-transported (1, 2)-plaquettes at depth d = 1..L-1 (slice x_0 = L - d):
          For every interior (1, 2)-plaquette at c = (L - d, x_1, x_2, x_3) (with 0 <= x_1, x_2 < L, 1 <= x_3 <= L-1,
          and at least 1 interior link):
            Let T_0 = prod_{t = L - d}^{L - 1} U((t, x_1, x_2, x_3), mu=0)  (straight path from (L-d, x) up to (L, x)!)
            Transported plaquette: P_tr = T_0^* * P_{12}(L - d, x) * T_0!
            Check interior gauge invariance: under U_{xy} -> g_x U_{xy} g_y^* with g = I on dC (in particular g(L, x) = I!):
              T_0 -> g(L-d, x) T_0 g(L, x)^* = g(L-d, x) T_0,
              P_{12}(L-d, x) -> g(L-d, x) P_{12}(L-d, x) g(L-d, x)^*,
              so T_0^* P_{12} T_0 -> T_0^* g^* g P_{12} g^* g T_0 = T_0^* P_{12} T_0! 100.000% GAUGE-INVARIANT!!
            Read out the signed 3-component:
              SU(2): Phi_3 = P_tr[3]  (= sin(theta) * n_3 in quaternion (q0, q1, q2, q3)!)
              U(1)/O(2): Phi_3 = (sin(th) if det(P_tr)==1 else 0) * det(T_0)? Wait: T_0^* P_{12} T_0 ALREADY flips
              the angle sign when det(T_0) == -1 (J R(th) J = R(-th)!!), so Phi_3 = sin(P_tr[1]) if P_tr[0]==1 else 0!!
      - Exact normalized flux transmission at depth d:
          T_flux(d) := (mean(Phi_3(d) | +alpha) - mean(Phi_3(d) | -alpha)) / dPhi_0!
    """
    L = cell["L"]
    links = cell["links"]
    link_map = cell["link_map"]
    n_links = len(links)
    int_links = cell["int_links"]
    link_inc = cell["link_inc"]
    plaqs = cell["plaqs"]
    rng = random.Random(seed)
    step = min(1.2, 1.4 / math.sqrt(max(0.5, b)))

    # Collect (1, 2)-plaquettes at each slice t = 1..L (excluding outer x_3 in {0, L} for t < L so they're interior!)
    p12_by_t = {t: [] for t in range(1, L + 1)}
    for pid, (c, mu, nu, l1, l2, l3, l4) in enumerate(plaqs):
        if (mu, nu) == (1, 2) and c[0] >= 1:
            if c[0] == L or (1 <= c[3] <= L - 1):
                # Precompute straight x_0 transport link IDs from (c[0], x1, x2, x3) up to (L, x1, x2, x3)
                t_links = [link_map[((tt, c[1], c[2], c[3]), 0)] for tt in range(c[0], L)]
                p12_by_t[c[0]].append((pid, l1, l2, l3, l4, t_links))

    def extract_torus_cell(off):
        arr = [None] * n_links
        for lid, (c, mu, _, _) in enumerate(links):
            ct = tuple((c[k] + off[k]) % T_tor for k in range(4))
            arr[lid] = U_tor[4 * vid_tor(ct) + mu]
        return arr

    def measure_phi3(U, t):
        # Measure monopole-free dipolar magnetic flux matched to sin(pi*(x1+1)/L) - sin(pi*x1/L)!
        tot = 0.0
        wt_sum = 0.0
        lst = p12_by_t[t]
        for pid, l1, l2, l3, l4, t_links in lst:
            x1 = plaqs[pid][0][1]
            w = math.sin(math.pi * (x1 + 1) / L) - math.sin(math.pi * x1 / L)
            if abs(w) < 1e-12:
                continue
            if group == "SU2":
                Up = qmul(qmul(U[l1], U[l2]), qconj(qmul(U[l4], U[l3])))
                T0 = (1.0, 0.0, 0.0, 0.0)
                for tl in t_links:
                    T0 = qmul(T0, U[tl])
                Ptr = qmul(qmul(qconj(T0), Up), T0)
                tot += w * Ptr[3]
            else:
                Up = o2mul(o2mul(U[l1], U[l2]), o2mul(o2inv(U[l3]), o2inv(U[l4])))
                T0 = (1, 0.0)
                for tl in t_links:
                    T0 = o2mul(T0, U[tl])
                Ptr = o2mul(o2mul(o2inv(T0), Up), T0)
                tot += w * (math.sin(Ptr[1]) if Ptr[0] == 1 else 0.0)
            wt_sum += abs(w)
        return tot / max(1e-12, wt_sum)

    def run_single(U_init, rng_loc):
        U = list(U_init)
        acc = {d: 0.0 for d in range(1, L)}
        for sw in range(n_therm + n_meas):
            for lid in int_links:
                if group == "SU2":
                    s0 = s1 = s2 = s3 = 0.0
                    for pos, a, b_, c_ in link_inc[lid]:
                        if pos == 1: M = qmul(qmul(U[c_], U[b_]), qconj(U[a]))
                        elif pos == 2: M = qmul(qmul(qconj(U[a]), U[c_]), U[b_])
                        elif pos == 3: M = qmul(qmul(qconj(U[c_]), U[a]), U[b_])
                        else: M = qmul(qmul(U[a], U[b_]), qconj(U[c_]))
                        s0 += M[0]; s1 += M[1]; s2 += M[2]; s3 += M[3]
                    ul = U[lid]
                    cur = ul[0]*s0 + ul[1]*s1 + ul[2]*s2 + ul[3]*s3
                    for _ in range(2):
                        dq = qexp(rng_loc.gauss(0, step), rng_loc.gauss(0, step), rng_loc.gauss(0, step))
                        cand = qmul(ul, dq)
                        nxt = cand[0]*s0 + cand[1]*s1 + cand[2]*s2 + cand[3]*s3
                        if nxt >= cur or rng_loc.random() < math.exp(b * (nxt - cur)):
                            ul = cand; cur = nxt
                    U[lid] = ul
                else:
                    allow_Z2 = (group == "O2")
                    def lscore(val):
                        sc = 0.0
                        for pos, a, b_, c_ in link_inc[lid]:
                            if pos == 1: u1, u2, u3, u4 = val, U[a], U[b_], U[c_]
                            elif pos == 2: u1, u2, u3, u4 = U[a], val, U[b_], U[c_]
                            elif pos == 3: u1, u2, u3, u4 = U[a], U[b_], val, U[c_]
                            else: u1, u2, u3, u4 = U[a], U[b_], U[c_], val
                            sc += o2tr(o2mul(o2mul(u1, u2), o2mul(o2inv(u3), o2inv(u4))))
                        return sc
                    ul = U[lid]
                    cur = lscore(ul)
                    for _ in range(2):
                        if allow_Z2 and rng_loc.random() < 0.25:
                            cand = (-ul[0], rng_loc.uniform(0, 2*math.pi))
                        else:
                            cand = (ul[0], ul[1] + rng_loc.gauss(0, step))
                        nxt = lscore(cand)
                        if nxt >= cur or rng_loc.random() < math.exp(b * (nxt - cur)):
                            ul = cand; cur = nxt
                    U[lid] = ul
            if sw >= n_therm:
                for d in range(1, L):
                    acc[d] += measure_phi3(U, L - d)
        return {d: acc[d] / n_meas for d in range(1, L)}

    ratios_d = {d: [] for d in range(1, L)}
    d0_vals = []
    for tr in range(n_trials):
        if group == "SU2":
            I_el = (1.0, 0.0, 0.0, 0.0)
            if side_mode == "flat":
                W = [I_el] * n_links
            elif side_mode == "pi_frust":
                W = [(-1.0 if (sum(c[:mu]) % 2 == 1) else 1.0, 0.0, 0.0, 0.0) for c, mu, _, _ in links]
            else:
                W = extract_torus_cell(tuple(rng.randrange(T_tor) for _ in range(4)))
            Wp = list(W); Wm = list(W)
            # Inject MONOPOLE-FREE dipolar +/-alpha flux on face F_+ (x_0 == L):
            #   Multiply interior links of F_+ (mu == 2, 1 <= x_1 <= L-1, 1 <= x_3 <= L-1) by
            #   exp(+/- i * alpha * sin(pi * x_1 / L) * sigma_3)!
            #   Note: ZERO perturbation on ALL corner edges (x_1 in {0, L} or x_3 in {0, L}),
            #   works ON TOP OF ANY ROUGH BOUNDARY W WITHOUT WIPING OUT W ON F_+!!
            for lid, (c, mu, _, is_fp) in enumerate(links):
                if is_fp and mu == 2 and (1 <= c[1] <= L - 1) and (1 <= c[3] <= L - 1):
                    ang = alpha * math.sin(math.pi * c[1] / L)
                    Wp[lid] = qmul(qexp(0.0, 0.0, +ang), W[lid])
                    Wm[lid] = qmul(qexp(0.0, 0.0, -ang), W[lid])
        else:
            I_el = (1, 0.0)
            if side_mode == "flat":
                W = [I_el] * n_links
            else:
                W = extract_torus_cell(tuple(rng.randrange(T_tor) for _ in range(4)))
            Wp = list(W); Wm = list(W)
            for lid, (c, mu, _, is_fp) in enumerate(links):
                if is_fp and mu == 2 and (1 <= c[1] <= L - 1) and (1 <= c[3] <= L - 1):
                    ang = alpha * math.sin(math.pi * c[1] / L)
                    Wp[lid] = o2mul((1, +ang), W[lid])
                    Wm[lid] = o2mul((1, -ang), W[lid])

        d0 = measure_phi3(Wp, L) - measure_phi3(Wm, L)
        d0_vals.append(d0)
        tr_seed = rng.randrange(10**9)
        rp = run_single(Wp, random.Random(tr_seed))
        rm = run_single(Wm, random.Random(tr_seed))
        for d in range(1, L):
            ratios_d[d].append(rp[d] - rm[d])

    d0_mean = float(np.mean(d0_vals))
    denom = d0_mean if abs(d0_mean) > 1e-4 else (2.0 * math.sin(alpha))
    out = {
        "L": L, "b": b, "group": group, "side_mode": side_mode,
        "face_dPhi0": round(d0_mean, 5),
        "T_flux_by_d": {str(d): round(float(np.mean(ratios_d[d])) / denom, 5) for d in range(1, L)},
        "T_flux_err_by_d": {str(d): round(float(np.std(ratios_d[d], ddof=1) / math.sqrt(n_trials)) / abs(denom), 5) for d in range(1, L)},
        "Theta_8_flux_opp": round(8.0 * float(np.mean(ratios_d[L - 1])) / denom, 4),
        "Theta_8_flux_opp_err": round(8.0 * float(np.std(ratios_d[L - 1], ddof=1) / math.sqrt(n_trials)) / abs(denom), 4),
    }
    return out


def main():
    t0 = time.time()
    print("=== EXACT GAUGE-INVARIANT SIGNED MAGNETIC-FLUX TRANSMISSION T_flux(d | W_side) (SU(2) vs U(1) vs O(2)) ===", flush=True)
    cells = {L: build_open_4d_cell(L) for L in (2, 3, 4)}
    rows = []
    for b in (1.00, 1.20, 1.50, 2.30):
        print(f"  --- Coupling b = {b:.2f} ---", flush=True)
        for group in ("SU2", "U1", "O2"):
            T_tor = 4
            U_tor, vid_tor, avg_p = thermalize_4d_torus(T_tor, b, group, n_sweeps=55, seed=3000 + int(100*b) + len(group))
            modes = ["flat", "rough", "pi_frust"] if group == "SU2" else ["flat", "rough"]
            for L in (2, 3):
                for mode in modes:
                    if L == 3 and mode == "pi_frust" and b not in (1.20, 1.50):
                        continue
                    r = measure_signed_flux_transmission(
                        cells[L], b, group, mode,
                        U_tor=U_tor, T_tor=T_tor, vid_tor=vid_tor,
                        n_trials=12 if L == 2 else 8,
                        n_therm=30, n_meas=80 if L == 2 else 55,
                        seed=800 + int(100*b) + 23*L + len(mode),
                    )
                    r["torus_avg_plaq"] = round(avg_p, 4)
                    rows.append(r)
                    print(f"    {group:3s} L={L} {mode:8s} (<P>={avg_p:.3f}): T_flux={r['T_flux_by_d']} | "
                          f"Theta8_flux(opp)={r['Theta_8_flux_opp']:+.4f} +/- {r['Theta_8_flux_opp_err']:.4f}", flush=True)
        if b in (1.50, 2.30):
            for group in ("SU2", "U1"):
                U_tor, vid_tor, avg_p = thermalize_4d_torus(6, b, group, n_sweeps=30, seed=9100 + int(100*b) + len(group))
                for mode in ("flat", "rough"):
                    r = measure_signed_flux_transmission(
                        cells[4], b, group, mode,
                        U_tor=U_tor, T_tor=6, vid_tor=vid_tor,
                        n_trials=4, n_therm=25, n_meas=40, seed=950 + int(100*b) + len(mode),
                    )
                    r["torus_avg_plaq"] = round(avg_p, 4)
                    rows.append(r)
                    print(f"    {group:3s} L=4 {mode:8s} (<P>={avg_p:.3f}): T_flux={r['T_flux_by_d']} | "
                          f"Theta8_flux(opp)={r['Theta_8_flux_opp']:+.4f} +/- {r['Theta_8_flux_opp_err']:.4f}", flush=True)

    payload = {
        "signed_flux_transmission_results": rows,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open(OUT_JSON, "w") as fp:
        json.dump(payload, fp, indent=2)
    print(f"DONE in {payload['elapsed_seconds']}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
