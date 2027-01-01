#!/usr/bin/env python3
"""
Wave 11 Joint OpenAI x Swarm 4D Lattice Monte Carlo Laboratory
Strictly inside route_f_formal_comp/

Measures TWO flagship OpenAI continuum mass-gap observables across 4D SU(2), 4D U(1), and 4D O(2):
  (A) WILSON_RESPONSE_WINDOW.md: W_m(beta) = m * sqrt(Cov_{m,beta}(M_0, M_{m/2})) on (m, 2m, 2m, 2m)
      + WILSON_HEAT_RESPONSE.md: 8-color random heat-bath autocorrelation A_m(t) and m*sqrt(A_m(t))
  (B) WILSON_BUFFER_GAP.md & WILSON_SLAB_TRUNCATION.md: open-box parallel-cut maximal correlation
      rho(X, Y) across d = 1, 2, 3, 4 and flat / U^* / equilibrium exteriors!
"""
import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(BASE_DIR, "_wave11_openai_lab_kernel.so")
OUT_JSON = os.path.join(BASE_DIR, "wave11_openai_mc_results.json")
N_CUT_FEATS = 11

GROUP_NAMES = {0: "SU2", 1: "U1", 2: "O2"}
BC_NAMES = {0: "flat", 1: "ustar", 2: "equil"}
FEAT_NAMES = {
    0: ["plaq_re", "plaq_sq", "plaq_stag", "loop2x1", "loop2x2",
        "aniso_23", "aniso_31", "line_a1", "line_re", "line_a2", "line_a3"],
    1: ["plaq_re", "plaq_sq", "plaq_stag", "loop2x1", "loop2x2",
        "flux_23", "flux_31", "flux_12", "line_cos", "line_sin", "line_cos2"],
    2: ["plaq_re", "plaq_sq", "plaq_stag", "loop2x1", "loop2x2",
        "flux_23", "flux_31", "flux_12", "line_re", "line_im", "alice_cut"],
}

def _load_lib():
    lib = ctypes.CDLL(SO_PATH)
    lib.run_response_window.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_response_window.restype = None

    lib.run_buffer_gap_samples.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_buffer_gap_samples.restype = None
    return lib


def worker_response_window(job):
    lib = _load_lib()
    gid = job["group_id"]
    m = job["m"]
    beta = job["beta"]
    n_therm = job["n_therm"]
    n_meas = job["n_meas"]
    n_blocks = job["n_blocks"]
    n_or = job["n_or"]
    do_8c = job["do_8color"]
    n_8c = job["n_8c_starts"]
    max_lag = job["max_lag"]
    seed = job["seed"]

    t0 = time.time()
    out_sum = np.zeros(20, dtype=np.float64)
    out_lags = np.zeros(4 * (max_lag + 1), dtype=np.float64) if do_8c else np.zeros(4, dtype=np.float64)
    lib.run_response_window(
        gid, m, beta, n_therm, n_meas, n_blocks, n_or,
        do_8c, n_8c, max_lag, seed,
        out_sum.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_lags.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0

    res = {
        "group": GROUP_NAMES[gid],
        "m": m,
        "beta": beta,
        "n_meas": n_meas,
        "wp": float(out_sum[0]),
        "wp_err": float(out_sum[1]),
        "chi_p": float(out_sum[2]),
        "chi_p_err": float(out_sum[3]),
        "C0": float(out_sum[4]),
        "C0_err": float(out_sum[5]),
        "C_half": float(out_sum[6]),
        "C_half_err": float(out_sum[7]),
        "W_m": float(out_sum[8]),
        "W_m_err": float(out_sum[9]),
        "W_m_lo": float(out_sum[10]),
        "W_m_hi": float(out_sum[11]),
        "C1": float(out_sum[12]),
        "C1_err": float(out_sum[13]),
        "C2": float(out_sum[14]),
        "C2_err": float(out_sum[15]),
        "mean_M0": float(out_sum[16]),
        "var_meanM": float(out_sum[18]),
        "sec": round(dt, 2),
    }
    if do_8c:
        lags_list = []
        for t in [0, 1, 2, 4, 8, 12, 16, 24, 32]:
            if t <= max_lag:
                am = float(out_lags[4 * t + 0])
                am_e = float(out_lags[4 * t + 1])
                op = float(out_lags[4 * t + 2])
                op_e = float(out_lags[4 * t + 3])
                lags_list.append({
                    "t": t,
                    "A_m": am,
                    "A_m_err": am_e,
                    "W_lag": float(m * math.sqrt(max(0.0, am))),
                    "W_lag_hi": float(m * math.sqrt(max(0.0, am + am_e))),
                    "opp_lag": op,
                    "opp_lag_err": op_e,
                })
        # Integrated 8-color autocorrelation time tau_int = 0.5 + sum_{t=1}^{max_lag} A_m(t)/A_m(0)
        a0 = float(out_lags[0])
        tau_int = 0.5
        if a0 > 1e-12:
            for t in range(1, max_lag + 1):
                r = float(out_lags[4 * t]) / a0
                if r <= 0.0:
                    break
                tau_int += r
        res["lags_8c"] = lags_list
        res["tau_int_8c"] = round(tau_int, 3)
    return res


def _block_jk_corr(u, v, n_blocks=20):
    """Exact leave-one-block-out jackknife for Pearson correlation Corr(u, v)."""
    N = len(u)
    bs = N // n_blocks
    u = u[: bs * n_blocks].reshape(n_blocks, bs)
    v = v[: bs * n_blocks].reshape(n_blocks, bs)
    bu = u.mean(axis=1)
    bv = v.mean(axis=1)
    bu2 = (u * u).mean(axis=1)
    bv2 = (v * v).mean(axis=1)
    buv = (u * v).mean(axis=1)
    su, sv, su2, sv2, suv = bu.mean(), bv.mean(), bu2.mean(), bv2.mean(), buv.mean()
    def _corr(mu, mv, mu2, mv2, muv):
        du = mu2 - mu * mu
        dv = mv2 - mv * mv
        if du <= 1e-18 or dv <= 1e-18:
            return 0.0
        return (muv - mu * mv) / math.sqrt(du * dv)
    c0 = _corr(su, sv, su2, sv2, suv)
    jvals = []
    for b in range(n_blocks):
        ju = (su * n_blocks - bu[b]) / (n_blocks - 1)
        jv = (sv * n_blocks - bv[b]) / (n_blocks - 1)
        ju2 = (su2 * n_blocks - bu2[b]) / (n_blocks - 1)
        jv2 = (sv2 * n_blocks - bv2[b]) / (n_blocks - 1)
        juv = (suv * n_blocks - buv[b]) / (n_blocks - 1)
        jvals.append(_corr(ju, jv, ju2, jv2, juv))
    jarr = np.array(jvals)
    err = math.sqrt(((n_blocks - 1.0) / n_blocks) * float(np.sum((jarr - c0) ** 2)))
    return float(c0), float(err)


def _fit_cca_top(X_tr, Y_tr, ridge=1e-4):
    """Fit top canonical direction (a, b) with ridge regularization on standardized features."""
    Xc = X_tr - X_tr.mean(axis=0, keepdims=True)
    Yc = Y_tr - Y_tr.mean(axis=0, keepdims=True)
    n = Xc.shape[0]
    Sxx = (Xc.T @ Xc) / n + ridge * np.eye(Xc.shape[1])
    Syy = (Yc.T @ Yc) / n + ridge * np.eye(Yc.shape[1])
    Sxy = (Xc.T @ Yc) / n
    ex, Ux = np.linalg.eigh(Sxx)
    ey, Uy = np.linalg.eigh(Syy)
    inv_sx = (Ux / np.sqrt(np.maximum(ex, 1e-12))) @ Ux.T
    inv_sy = (Uy / np.sqrt(np.maximum(ey, 1e-12))) @ Uy.T
    M = inv_sx @ Sxy @ inv_sy
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    a = inv_sx @ U[:, 0]
    b = inv_sy @ Vt[0, :]
    # Ensure positive training correlation
    u_tr = Xc @ a
    v_tr = Yc @ b
    if float(np.dot(u_tr, v_tr)) < 0.0:
        b = -b
    return a, b, float(s[0])


def analyze_buffer_samples(gid, X, Y, n_blocks=20):
    """Zero-overfit 2-fold split-sample CCA + per-channel jackknife correlations."""
    N = X.shape[0]
    # Keep active features (std > 1e-9 in both X and Y)
    sx = X.std(axis=0)
    sy = Y.std(axis=0)
    active = [k for k in range(X.shape[1]) if sx[k] > 1e-9 and sy[k] > 1e-9]
    fnames = FEAT_NAMES[gid]

    # Per-channel correlations (all 11 features)
    chan_corrs = {}
    best_chan_name = "none"
    best_chan_val = 0.0
    best_chan_err = 0.0
    for k in range(X.shape[1]):
        if sx[k] > 1e-9 and sy[k] > 1e-9:
            c, e = _block_jk_corr(X[:, k], Y[:, k], n_blocks=n_blocks)
        else:
            c, e = 0.0, 0.0
        chan_corrs[fnames[k]] = [round(c, 5), round(e, 5)]
        if abs(c) > abs(best_chan_val):
            best_chan_val = c
            best_chan_err = e
            best_chan_name = fnames[k]

    if len(active) == 0:
        return {
            "rho_oos": 0.0, "rho_oos_err": 0.0, "rho_is": 0.0,
            "best_chan": "none", "best_chan_corr": 0.0, "best_chan_err": 0.0,
            "rho_plaq": 0.0, "rho_plaq_err": 0.0,
            "rho_flux_max": 0.0, "rho_line_max": 0.0,
            "channels": chan_corrs,
        }

    Xa = (X[:, active] - X[:, active].mean(axis=0)) / sx[active]
    Ya = (Y[:, active] - Y[:, active].mean(axis=0)) / sy[active]

    # In-sample CCA (for reference)
    _, _, rho_is = _fit_cca_top(Xa, Ya)

    # 2-fold split-sample out-of-sample CCA (blocks 0..B/2-1 vs B/2..B-1)
    mid = N // 2
    a1, b1, _ = _fit_cca_top(Xa[:mid], Ya[:mid])
    c1, e1 = _block_jk_corr(Xa[mid:] @ a1, Ya[mid:] @ b1, n_blocks=n_blocks // 2)

    a2, b2, _ = _fit_cca_top(Xa[mid:], Ya[mid:])
    c2, e2 = _block_jk_corr(Xa[:mid] @ a2, Ya[:mid] @ b2, n_blocks=n_blocks // 2)

    rho_oos = 0.5 * (c1 + c2)
    rho_oos_err = 0.5 * math.sqrt(e1 * e1 + e2 * e2)

    rho_plaq, rho_plaq_err = chan_corrs[fnames[0]]
    # For SU(2) (gid == 0), indices (5, 6) are plaquette anisotropies and (7, 8, 9, 10) are the 4 open-line components!
    flux_idx = (5, 6) if gid == 0 else (5, 6, 7)
    line_idx = (7, 8, 9, 10) if gid == 0 else (8, 9, 10)
    flux_vals = [abs(chan_corrs[fnames[k]][0]) for k in flux_idx]
    line_vals = [abs(chan_corrs[fnames[k]][0]) for k in line_idx]

    return {
        "rho_oos": round(rho_oos, 5),
        "rho_oos_err": round(rho_oos_err, 5),
        "rho_is": round(rho_is, 5),
        "best_chan": best_chan_name,
        "best_chan_corr": round(abs(best_chan_val), 5),
        "best_chan_err": round(best_chan_err, 5),
        "rho_plaq": round(rho_plaq, 5),
        "rho_plaq_err": round(rho_plaq_err, 5),
        "rho_flux_max": round(max(flux_vals), 5),
        "rho_line_max": round(max(line_vals), 5),
        "channels": chan_corrs,
    }


def worker_buffer_gap(job):
    lib = _load_lib()
    gid = job["group_id"]
    d = job["d"]
    L = job["L"]
    beta = job["beta"]
    bc_mode = job["bc_mode"]
    n_therm = job["n_therm"]
    n_meas = job["n_meas"]
    n_skip = job["n_skip"]
    n_or = job["n_or"]
    n_ext = job.get("n_ext", 1)
    base_seed = job["seed"]

    t0 = time.time()
    ext_results = []
    for ei in range(n_ext):
        out_X = np.zeros((n_meas, N_CUT_FEATS), dtype=np.float64)
        out_Y = np.zeros((n_meas, N_CUT_FEATS), dtype=np.float64)
        lib.run_buffer_gap_samples(
            gid, d, L, beta, bc_mode, n_therm, n_meas, n_skip, n_or,
            base_seed + ei * 1000003,
            out_X.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            out_Y.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        ext_results.append(analyze_buffer_samples(gid, out_X, out_Y, n_blocks=20))
    dt = time.time() - t0

    if n_ext == 1:
        r = ext_results[0]
        r.update({
            "group": GROUP_NAMES[gid], "d": d, "L": L, "beta": beta,
            "bc": BC_NAMES[bc_mode], "n_ext": 1, "sec": round(dt, 2),
        })
        return r
    else:
        oos_vals = [e["rho_oos"] for e in ext_results]
        is_vals = [e["rho_is"] for e in ext_results]
        plaq_vals = [e["rho_plaq"] for e in ext_results]
        best_vals = [e["best_chan_corr"] for e in ext_results]
        mean_oos = float(np.mean(oos_vals))
        # Combine cross-exterior spread and within-exterior jackknife err
        se_ext = float(np.std(oos_vals, ddof=1) / math.sqrt(n_ext)) if n_ext > 1 else 0.0
        se_in = math.sqrt(sum(e["rho_oos_err"] ** 2 for e in ext_results)) / n_ext
        return {
            "group": GROUP_NAMES[gid], "d": d, "L": L, "beta": beta,
            "bc": BC_NAMES[bc_mode], "n_ext": n_ext,
            "rho_oos": round(mean_oos, 5),
            "rho_oos_err": round(math.sqrt(se_ext * se_ext + se_in * se_in), 5),
            "rho_oos_max": round(max(oos_vals), 5),
            "rho_oos_all": [round(v, 5) for v in oos_vals],
            "rho_is": round(float(np.mean(is_vals)), 5),
            "rho_plaq": round(float(np.mean(plaq_vals)), 5),
            "best_chan": ext_results[int(np.argmax(best_vals))]["best_chan"],
            "best_chan_corr": round(float(np.mean(best_vals)), 5),
            "rho_flux_max": round(float(np.mean([e["rho_flux_max"] for e in ext_results])), 5),
            "rho_line_max": round(float(np.mean([e["rho_line_max"] for e in ext_results])), 5),
            "sec": round(dt, 2),
        }


def main():
    t_start = time.time()
    max_workers = 12

    # ------------------------------------------------------------------
    # PART A: WILSON_RESPONSE_WINDOW + WILSON_HEAT_RESPONSE
    # ------------------------------------------------------------------
    jobs_A = []
    seed_ctr = 202612220001

    su2_betas_full = [0.5, 0.8, 1.0, 1.2, 1.5, 1.8, 2.0, 2.2, 2.3, 2.4, 2.5, 2.75, 3.0]
    su2_betas_m8   = [0.8, 1.5, 2.0, 2.2, 2.3, 2.4, 2.5, 2.75, 3.0]
    u1_betas_full  = [0.5, 0.8, 0.95, 1.01, 1.05, 1.2, 1.5, 2.0]
    u1_betas_m8    = [0.8, 1.01, 1.05, 1.2, 1.5, 2.0]
    o2_betas_full  = [0.5, 0.8, 0.95, 1.01, 1.05, 1.2, 1.5, 1.55, 2.0]
    o2_betas_m8    = [1.2, 1.5, 1.55, 2.0]

    # m = 4 (4 x 8^3): full beta sweeps + 8-color autocorrelation on all points
    for gid, betas in [(0, su2_betas_full), (1, u1_betas_full), (2, o2_betas_full)]:
        for beta in betas:
            seed_ctr += 17
            jobs_A.append({
                "group_id": gid, "m": 4, "beta": beta,
                "n_therm": 300, "n_meas": 2400, "n_blocks": 20, "n_or": 1,
                "do_8color": 1, "n_8c_starts": 200, "max_lag": 32,
                "seed": seed_ctr,
            })

    # m = 6 (6 x 12^3): full beta sweeps + 8-color on key couplings
    key_8c_m6 = {
        0: {0.8, 1.5, 2.0, 2.2, 2.3, 2.4, 2.5, 3.0},
        1: {0.8, 1.01, 1.2, 1.5, 2.0},
        2: {0.8, 1.2, 1.5, 1.55, 2.0},
    }
    for gid, betas in [(0, su2_betas_full), (1, u1_betas_full), (2, o2_betas_full)]:
        for beta in betas:
            seed_ctr += 17
            do8 = 1 if beta in key_8c_m6[gid] else 0
            jobs_A.append({
                "group_id": gid, "m": 6, "beta": beta,
                "n_therm": 220, "n_meas": 1000, "n_blocks": 20, "n_or": 1,
                "do_8color": do8, "n_8c_starts": 120 if do8 else 0, "max_lag": 24,
                "seed": seed_ctr,
            })

    # m = 8 (8 x 16^3): key beta sweeps + 8-color on crossover/Coulomb landmarks
    key_8c_m8 = {0: {2.2, 2.3, 2.5}, 1: {1.01, 1.5}, 2: {1.5, 2.0}}
    for gid, betas in [(0, su2_betas_m8), (1, u1_betas_m8), (2, o2_betas_m8)]:
        for beta in betas:
            seed_ctr += 17
            do8 = 1 if beta in key_8c_m8[gid] else 0
            jobs_A.append({
                "group_id": gid, "m": 8, "beta": beta,
                "n_therm": 180, "n_meas": 480, "n_blocks": 16, "n_or": 1,
                "do_8color": do8, "n_8c_starts": 80 if do8 else 0, "max_lag": 24,
                "seed": seed_ctr,
            })

    print(f"[PART A] Launching {len(jobs_A)} response-window + 8-color jobs across {max_workers} workers...", flush=True)
    results_A = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(worker_response_window, j) for j in jobs_A]
        done = 0
        for f in as_completed(futs):
            r = f.result()
            results_A.append(r)
            done += 1
            if done % 10 == 0 or done == len(jobs_A):
                print(f"  [PART A] {done}/{len(jobs_A)} done ({time.time()-t_start:.1f}s) last={r['group']} m={r['m']} b={r['beta']} W_m={r['W_m']:.4f} (hi={r['W_m_hi']:.4f})", flush=True)
    results_A.sort(key=lambda r: (r["group"], r["m"], r["beta"]))

    # ------------------------------------------------------------------
    # PART B: WILSON_BUFFER_GAP + WILSON_SLAB_TRUNCATION
    # ------------------------------------------------------------------
    jobs_B = []
    su2_b_buf = [0.42, 0.82, 1.2, 1.6, 2.0, 2.3, 2.6]
    u1_b_buf  = [0.42, 0.82, 1.05, 1.2, 1.6, 2.0]
    o2_b_buf  = [0.42, 0.82, 1.2, 1.6, 2.0]

    # Flat (bc=0) and U^* (bc=1) across d = 1, 2, 3, 4 at L_perp = 6
    for gid, betas in [(0, su2_b_buf), (1, u1_b_buf), (2, o2_b_buf)]:
        for d in [1, 2, 3, 4]:
            for beta in betas:
                for bc in [0, 1]:
                    seed_ctr += 29
                    jobs_B.append({
                        "group_id": gid, "d": d, "L": 6, "beta": beta, "bc_mode": bc,
                        "n_therm": 200, "n_meas": 1200, "n_skip": 2, "n_or": 1,
                        "n_ext": 1, "seed": seed_ctr,
                    })

    # Typical equilibrium exterior (bc=2, averaged over 3 independent exteriors!)
    equil_grid = [
        (0, [1, 2, 3], [0.82, 1.6, 2.0, 2.3, 2.6]),
        (1, [2, 3],    [0.82, 1.2, 1.6, 2.0]),
        (2, [2, 3],    [1.2, 1.6, 2.0]),
    ]
    for gid, ds, betas in equil_grid:
        for d in ds:
            for beta in betas:
                seed_ctr += 29
                jobs_B.append({
                    "group_id": gid, "d": d, "L": 6, "beta": beta, "bc_mode": 2,
                    "n_therm": 160, "n_meas": 1000, "n_skip": 2, "n_or": 1,
                    "n_ext": 3, "seed": seed_ctr,
                })

    # Transverse-width stability check at L_perp = 8 (d = 2, 3; flat & ustar)
    for gid, betas in [(0, [1.6, 2.0, 2.3, 2.6]), (1, [0.82, 1.2, 2.0]), (2, [1.2, 2.0])]:
        for d in [2, 3]:
            for beta in betas:
                for bc in [0, 1]:
                    seed_ctr += 29
                    jobs_B.append({
                        "group_id": gid, "d": d, "L": 8, "beta": beta, "bc_mode": bc,
                        "n_therm": 160, "n_meas": 1000, "n_skip": 2, "n_or": 1,
                        "n_ext": 1, "seed": seed_ctr,
                    })

    print(f"[PART B] Launching {len(jobs_B)} open-box buffer-gap jobs across {max_workers} workers...", flush=True)
    results_B = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(worker_buffer_gap, j) for j in jobs_B]
        done = 0
        for f in as_completed(futs):
            r = f.result()
            results_B.append(r)
            done += 1
            if done % 25 == 0 or done == len(jobs_B):
                print(f"  [PART B] {done}/{len(jobs_B)} done ({time.time()-t_start:.1f}s) last={r['group']} d={r['d']} L={r['L']} bc={r['bc']} b={r['beta']} rho_oos={r['rho_oos']:.4f}+-{r['rho_oos_err']:.4f}", flush=True)
    results_B.sort(key=lambda r: (r["group"], r["L"], r["bc"], r["d"], r["beta"]))

    payload = {
        "meta": {
            "total_wall_sec": round(time.time() - t_start, 2),
            "n_jobs_A": len(jobs_A),
            "n_jobs_B": len(jobs_B),
            "openai_W_threshold_k": 0.40,
            "openai_rho_threshold": 0.125,
        },
        "part_A_response_window": results_A,
        "part_B_buffer_gap": results_B,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"[DONE] Saved {OUT_JSON} in {payload['meta']['total_wall_sec']}s!", flush=True)


if __name__ == "__main__":
    main()
