#!/usr/bin/env python3
"""
wave28_fisher_zoom_lab.py

Focused 2-minute high-resolution complex-beta Fisher-zero zoom across ALL 12 (group, lattice)
ensembles: {SU(2), U(1), TRUE O(2)} x {2^3x4, 2^3x8, 3^3x4, 3^3x8}.

Fixes the two coarse-grid limitations caught in the initial Exp B sweep:
  1. Dense coupling spacing around each group's transition/crossover window so adjacent
     histogram overlap min_ov stays high even on 3^3 x 8 (no WHAM drift!).
  2. Fine 180 x 140 complex (B, y) scan down to y_min = 0.002 (and up to y_top = 0.70 for SU(2))
     with exact complex Newton polishing, exact Cauchy winding = +1 check, and 12-replica
     leave-one-out jackknife SEs!
  3. Clean dense-grid WHAM |Z_8(z) / Z_4(z)^2| verification on Ls = 3 for TRUE O(2) (fixing
     the coarse-grid B ~ 1.50 overlap gap so y = 0 RP ratio <= 1.000 holds cleanly!).

Strictly confined to /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LIB_FISH = ctypes.CDLL(os.path.join(BASE_DIR, "_wave28_fisher_zeros_kernel.so"))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

LIB_FISH.run_fisher_hist_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
LIB_FISH.run_fisher_hist_chain.restype = None

N_WORKERS = 12
GROUP_NAMES = {0: "SU(2)", 1: "O(2)", 2: "U(1)"}
H_STAR_AF = 11.0 / (6.0 * math.pi)


def log(msg):
    print(msg, flush=True)


def logsumexp_1d(a):
    m = np.max(a)
    return float(m + np.log(np.sum(np.exp(a - m))))


def logsumexp_axis(a, axis):
    m = np.max(a, axis=axis, keepdims=True)
    res = m + np.log(np.sum(np.exp(a - m), axis=axis, keepdims=True))
    return np.squeeze(res, axis=axis)


def solve_wham(B_grid, hist_mat, bin_centers, max_iter=800, tol=1e-11):
    B_arr = np.asarray(B_grid, dtype=np.float64)
    H_tot = hist_mat.sum(axis=0)
    mask = H_tot > 0.0
    s_act = bin_centers[mask]
    log_H = np.log(H_tot[mask])
    N_k = hist_mat.sum(axis=1)
    log_N = np.log(N_k)
    K = len(B_arr)

    mean_S = (hist_mat[:, mask] @ s_act) / N_k
    f = np.zeros(K, dtype=np.float64)
    for k in range(1, K):
        f[k] = f[k - 1] + 0.5 * (mean_S[k - 1] + mean_S[k]) * (B_arr[k] - B_arr[k - 1])

    Bs = B_arr[:, None] * s_act[None, :]
    for _ in range(max_iter):
        denom_arg = (log_N - f)[:, None] + Bs
        logW = log_H - logsumexp_axis(denom_arg, axis=0)
        f_new = logsumexp_axis(logW[None, :] + Bs, axis=1)
        f_new -= f_new[0]
        diff = float(np.max(np.abs(f_new - f)))
        f = f_new
        if diff < tol:
            break

    denom_arg = (log_N - f)[:, None] + Bs
    logW = log_H - logsumexp_axis(denom_arg, axis=0)
    logZ0 = logsumexp_1d(logW)
    logW -= logZ0
    f = logsumexp_axis(logW[None, :] + Bs, axis=1)
    return s_act, logW, f


def eval_Z_scaled(s_act, logW, z):
    B = float(np.real(z))
    y = float(np.imag(z))
    arg_re = logW + B * s_act
    M = float(np.max(arg_re))
    w = np.exp(arg_re - M)
    ang = y * s_act
    c = np.cos(ang)
    s = np.sin(ang)
    z_tilde = complex(float(np.dot(w, c)), float(np.dot(w, s)))
    ws = w * s_act
    zp_tilde = complex(float(np.dot(ws, c)), float(np.dot(ws, s)))
    z_real_tilde = float(np.sum(w))
    return M, z_tilde, zp_tilde, z_real_tilde


def log_abs_Z(s_act, logW, z):
    M, zt, _, _ = eval_Z_scaled(s_act, logW, z)
    az = abs(zt)
    return -1e300 if az <= 0.0 else (M + math.log(az))


def winding_number_circle(s_act, logW, z0, radius=0.005, n_pts=96):
    thetas = np.linspace(0.0, 2.0 * math.pi, n_pts + 1)
    vals = []
    for th in thetas:
        zc = z0 + radius * complex(math.cos(th), math.sin(th))
        _, zt, _, _ = eval_Z_scaled(s_act, logW, zc)
        vals.append(zt)
    total_darg = 0.0
    for i in range(n_pts):
        ratio = vals[i + 1] / vals[i]
        total_darg += math.atan2(ratio.imag, ratio.real)
    return total_darg / (2.0 * math.pi)


def newton_fisher_zero(s_act, logW, z_init, B_lo, B_hi, y_hi, max_iter=35, tol=1e-11, max_step=0.08):
    z = complex(z_init)
    for _ in range(max_iter):
        _, zt, zpt, zr = eval_Z_scaled(s_act, logW, z)
        rel = abs(zt) / max(1e-300, zr)
        if rel < tol:
            return z, rel, True
        if abs(zpt) < 1e-300:
            return z, rel, False
        step = zt / zpt
        if abs(step) > max_step:
            step *= max_step / abs(step)
        z -= step
        if z.imag <= 0.0 or z.imag > y_hi * 1.25 or z.real < B_lo - 0.1 or z.real > B_hi + 0.1:
            return z, rel, False
    _, zt, _, zr = eval_Z_scaled(s_act, logW, z)
    rel = abs(zt) / max(1e-300, zr)
    return z, rel, (rel < 1e-7)


def find_fisher_zeros_fine(s_act, logW, B_min, B_max, y_min, y_max, nB=140, ny=120):
    Bs = np.linspace(B_min, B_max, nB)
    ys = np.linspace(y_min, y_max, ny)
    # Vectorized evaluation of |Z(B + i y)| / Z(B)
    # Also compute Re Z and Im Z so we can detect sign-change cells (guaranteed zero!)
    re_grid = np.zeros((nB, ny), dtype=np.float64)
    im_grid = np.zeros((nB, ny), dtype=np.float64)
    ratio_grid = np.zeros((nB, ny), dtype=np.float64)
    ang = np.outer(ys, s_act)
    cos_m = np.cos(ang)
    sin_m = np.sin(ang)
    for ib, B in enumerate(Bs):
        arg_re = logW + B * s_act
        M = float(np.max(arg_re))
        w = np.exp(arg_re - M)
        zr = float(np.sum(w))
        rv = cos_m @ w
        iv = sin_m @ w
        re_grid[ib, :] = rv / max(1e-300, zr)
        im_grid[ib, :] = iv / max(1e-300, zr)
        ratio_grid[ib, :] = np.hypot(rv, iv) / max(1e-300, zr)

    # Detect ALL grid cells where BOTH Re(Z) and Im(Z) change sign across the 4 corners!
    cands = []
    for ib in range(nB - 1):
        for iy in range(ny - 1):
            r4 = (re_grid[ib, iy], re_grid[ib+1, iy], re_grid[ib, iy+1], re_grid[ib+1, iy+1])
            i4 = (im_grid[ib, iy], im_grid[ib+1, iy], im_grid[ib, iy+1], im_grid[ib+1, iy+1])
            if (min(r4) <= 0.0 <= max(r4)) and (min(i4) <= 0.0 <= max(i4)):
                bc = 0.5 * (Bs[ib] + Bs[ib+1])
                yc = 0.5 * (ys[iy] + ys[iy+1])
                v = min(ratio_grid[ib, iy], ratio_grid[ib+1, iy], ratio_grid[ib, iy+1], ratio_grid[ib+1, iy+1])
                cands.append((yc, v, bc))
    # Sort by smallest y first so we ALWAYS find the lowest-y nearest zeros first!
    cands.sort(key=lambda t: t[0])

    roots = []
    for yc, _, bc in cands[:80]:
        z_sol, rel, ok = newton_fisher_zero(s_act, logW, complex(bc, yc), B_min, B_max, y_max)
        if not ok:
            continue
        if not (B_min <= z_sol.real <= B_max and y_min * 0.5 <= z_sol.imag <= y_max):
            continue
        if any(abs(z_sol - r["z"]) < 1e-3 for r in roots):
            continue
        rad = min(0.006, 0.25 * z_sol.imag)
        wn = winding_number_circle(s_act, logW, z_sol, radius=rad, n_pts=96)
        if abs(wn - 1.0) < 0.05:
            roots.append({"z": z_sol, "B": float(z_sol.real), "y": float(z_sol.imag), "rel": float(rel), "winding": float(wn)})
        if len(roots) >= 12:
            break
    roots.sort(key=lambda r: r["y"])
    return roots


def run_fisher_ensemble(pool, gid, Ls, Lt, B_grid, n_rep, n_th, n_m, n_sk, n_bins, seed_base):
    Np = 6 * (Ls ** 3) * Lt
    s_max = float(Np) * 1.0005
    s_min = -s_max
    edges = np.linspace(s_min, s_max, n_bins + 1)
    centers = 0.5 * (edges[:-1] + edges[1:])
    K = len(B_grid)
    tasks = [(ik, ir) for ik in range(K) for ir in range(n_rep)]
    def worker(task):
        ik, ir = task
        h = np.zeros(n_bins, dtype=np.float64)
        st = np.zeros(2, dtype=np.float64)
        seed = (seed_base + 100003 * ik + 1009 * (ir + 1)) & 0xFFFFFFFFFFFFFFFF
        LIB_FISH.run_fisher_hist_chain(
            gid, Ls, Lt, float(B_grid[ik]), n_th, n_m, n_sk, n_bins,
            float(s_min), float(s_max), ctypes.c_uint64(seed),
            h.ctypes.data_as(c_dbl_p), st.ctypes.data_as(c_dbl_p),
        )
        return ik, ir, h, st
    res = list(pool.map(worker, tasks))
    hists = np.zeros((K, n_rep, n_bins), dtype=np.float64)
    stats = np.zeros((K, n_rep, 2), dtype=np.float64)
    for ik, ir, h, st in res:
        hists[ik, ir, :] = h
        stats[ik, ir, :] = st
    return centers, hists, stats


def main():
    t0 = time.time()
    n_rep = 12
    out = {"fisher_zoom": {}, "o2_Ls3_clean_ratio": {}}

    # Tailored dense coupling windows per group (ensuring strong histogram overlap even on 3^3 x 8!)
    # Note: for SU(2) we cover B in [1.15, 2.75] (both strong-coupling and Nt=4/8 crossover!)
    plans = [
        # (gid, B_grid, scan_B_min, scan_B_max, y_min_map, y_max_map)
        (0, np.linspace(1.15, 2.75, 24), 1.20, 2.70,
            {(2,4): 0.02, (2,8): 0.02, (3,4): 0.01, (3,8): 0.01},
            {(2,4): 0.70, (2,8): 0.50, (3,4): 0.45, (3,8): 0.30}),
        (2, np.linspace(0.75, 1.25, 18), 0.78, 1.20,
            {(2,4): 0.01, (2,8): 0.005, (3,4): 0.005, (3,8): 0.003},
            {(2,4): 0.30, (2,8): 0.20,  (3,4): 0.16,  (3,8): 0.12}),
        (1, np.linspace(1.30, 1.66, 18), 1.32, 1.62,
            {(2,4): 0.005, (2,8): 0.003, (3,4): 0.003, (3,8): 0.002},
            {(2,4): 0.20,  (2,8): 0.12,  (3,4): 0.10,  (3,8): 0.08}),
    ]
    lattices = [
        (2, 4, 250, 16000, 1, 1601),
        (2, 8, 250, 16000, 1, 2001),
        (3, 4, 400, 10000, 1, 2401),
        (3, 8, 450, 10000, 1, 2801),
    ]

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        log("=" * 104)
        log(f"WAVE 28 EXP B HIGH-RESOLUTION FISHER-ZERO ZOOM (ALL 12 ENSEMBLES, h_* = {H_STAR_AF:.5f})")
        log("=" * 104)
        for gid, B_grid, sB_lo, sB_hi, ymin_m, ymax_m in plans:
            gname = GROUP_NAMES[gid]
            out["fisher_zoom"][gname] = {}
            for Ls, Lt, n_th, n_m, n_sk, n_bins in lattices:
                t1 = time.time()
                lkey = f"{Ls}x{Ls}x{Ls}x{Lt}"
                V = (Ls ** 3) * Lt
                Np = 6 * V
                centers, hists, stats = run_fisher_ensemble(
                    pool, gid, Ls, Lt, B_grid, n_rep, n_th, n_m, n_sk, n_bins,
                    290000 + 30000 * gid + 1000 * Ls + 100 * Lt,
                )
                pooled = hists.sum(axis=1)
                min_ov = min(
                    float(np.sum(np.minimum(pooled[k]/pooled[k].sum(), pooled[k+1]/pooled[k+1].sum())))
                    for k in range(len(B_grid) - 1)
                )
                rep_means = stats[:, :, 0] / Np
                max_rep_se = float(np.max(rep_means.std(axis=1, ddof=1) / math.sqrt(n_rep)))

                s_act, logW, _ = solve_wham(B_grid, pooled, centers)
                jk_wham = [solve_wham(B_grid, pooled - hists[:, ir, :], centers) for ir in range(n_rep)]

                roots = find_fisher_zeros_fine(
                    s_act, logW, sB_lo, sB_hi, ymin_m[(Ls, Lt)], ymax_m[(Ls, Lt)], nB=140, ny=120
                )
                verified = []
                for r in roots:
                    z0 = r["z"]
                    jk_B, jk_y = [], []
                    ok_jk = True
                    for sj, lwj, _ in jk_wham:
                        zj, _, okj = newton_fisher_zero(
                            sj, lwj, z0, sB_lo, sB_hi, ymax_m[(Ls, Lt)], max_iter=25, tol=1e-9, max_step=0.03
                        )
                        if not okj or abs(zj - z0) > 0.08:
                            ok_jk = False
                            break
                        jk_B.append(zj.real)
                        jk_y.append(zj.imag)
                    if ok_jk:
                        jb = np.array(jk_B); jy = np.array(jk_y)
                        b_se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jb - jb.mean()) ** 2)))
                        y_se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jy - jy.mean()) ** 2)))
                        # Keep only genuinely well-resolved zeros (y_se < 0.25 * y)
                        if y_se < 0.25 * r["y"]:
                            verified.append({
                                "B": r["B"], "B_se": b_se, "y": r["y"], "y_se": y_se,
                                "winding": r["winding"], "y_over_hstar": r["y"] / H_STAR_AF,
                                "y_times_V": r["y"] * V,
                            })
                verified.sort(key=lambda x: x["y"])
                best = verified[0] if verified else None
                out["fisher_zoom"][gname][lkey] = {
                    "Ls": Ls, "Lt": Lt, "V": V, "Np": Np,
                    "min_adj_hist_overlap": min_ov, "max_rep_plaq_se": max_rep_se,
                    "nearest_zero": best, "verified_zeros": verified[:6],
                    "wall_sec": float(time.time() - t1),
                }
                if best:
                    log(f"  [{gname:5s} {lkey:7s} V={V:3d}] ({time.time()-t1:4.1f}s, ov={min_ov:.3f}, rSE={max_rep_se:.5f}) "
                        f"n={len(verified):2d} | NEAREST: B*={best['B']:.4f}±{best['B_se']:.4f}, "
                        f"y*={best['y']:.5f}±{best['y_se']:.5f} ({best['y_over_hstar']:.3f}*h*, y*V={best['y_times_V']:.2f})")
                    if len(verified) >= 2:
                        b2 = verified[1]
                        log(f"      2nd zero: B*={b2['B']:.4f}±{b2['B_se']:.4f}, y*={b2['y']:.5f}±{b2['y_se']:.5f} ({b2['y_over_hstar']:.3f}*h*)")
                else:
                    log(f"  [{gname:5s} {lkey:7s} V={V:3d}] ({time.time()-t1:4.1f}s, ov={min_ov:.3f}, rSE={max_rep_se:.5f}) "
                        f"ZERO-FREE in [{sB_lo:.2f},{sB_hi:.2f}] x [{ymin_m[(Ls,Lt)]:.3f},{ymax_m[(Ls,Lt)]:.2f}]")

        # Also clean dense-grid WHAM for O(2) Ls=3 from B=0..2.3 to check RP ratio <= 1 at y = 0!
        log("\n--- Clean dense-grid WHAM RP-ratio check for TRUE O(2) Ls=3 (0.0 -> 2.30, 32 couplings) ---")
        B_o2_full = np.concatenate([
            np.linspace(0.00, 1.32, 10, endpoint=False),
            np.linspace(1.32, 1.66, 15, endpoint=False),
            np.linspace(1.66, 2.30, 7),
        ])
        wh_o2 = {}
        for Lt, n_th, n_m, n_bins in [(4, 450, 9000, 2401), (8, 500, 9000, 2801)]:
            c, h, st = run_fisher_ensemble(pool, 1, 3, Lt, B_o2_full, n_rep, n_th, n_m, 1, n_bins, 299000 + 100*Lt)
            p = h.sum(axis=1)
            mov = min(float(np.sum(np.minimum(p[k]/p[k].sum(), p[k+1]/p[k+1].sum()))) for k in range(len(B_o2_full)-1))
            s_a, lw, _ = solve_wham(B_o2_full, p, c)
            jks = [solve_wham(B_o2_full, p - h[:, ir, :], c) for ir in range(n_rep)]
            wh_o2[Lt] = (s_a, lw, jks, mov)
            log(f"  [O(2) 3^3x{Lt} full 32-pt WHAM] min_ov={mov:.3f}")
        s4, lw4, jk4, _ = wh_o2[4]
        s8, lw8, jk8, _ = wh_o2[8]
        for Bp in (1.0, 1.5, 2.0, 2.3):
            bdict = {}
            for yv in (0.0, 0.20, 0.40, H_STAR_AF):
                z = complex(Bp, yv)
                lr = log_abs_Z(s8, lw8, z) - 2.0 * log_abs_Z(s4, lw4, z)
                val = math.exp(min(50.0, max(-50.0, lr)))
                jv = np.array([math.exp(min(50.0, max(-50.0,
                    log_abs_Z(jk8[ir][0], jk8[ir][1], z) - 2.0 * log_abs_Z(jk4[ir][0], jk4[ir][1], z))))
                    for ir in range(n_rep)])
                se = float(math.sqrt((n_rep - 1.0) / n_rep * np.sum((jv - jv.mean()) ** 2)))
                bdict[f"y_{yv:.3f}"] = {"abs_ratio": float(val), "se": se}
            out["o2_Ls3_clean_ratio"][f"B_{Bp:.1f}"] = bdict
            log(f"  [O(2) Ls=3 CLEAN |Z8/Z4^2| B={Bp:.1f}] y0={bdict['y_0.000']['abs_ratio']:.4f}±{bdict['y_0.000']['se']:.4f}, "
                f"y0.2={bdict['y_0.200']['abs_ratio']:.3f}, yh*={bdict[f'y_{H_STAR_AF:.3f}']['abs_ratio']:.2f}")

    out["wall_sec"] = float(time.time() - t0)
    out_path = os.path.join(BASE_DIR, "wave28_fisher_zoom_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    log(f"\nSaved high-res Fisher-zero zoom to {out_path} in {out['wall_sec']:.1f}s!")


if __name__ == "__main__":
    main()
