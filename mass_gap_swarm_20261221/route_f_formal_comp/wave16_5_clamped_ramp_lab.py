#!/usr/bin/env python3
"""
wave16_5_clamped_ramp_lab.py

Wave 16.5 12-Core C-Accelerated Targeted Lab (Strictly inside route_f_formal_comp/):
  1. WILSON_CLAMPED_GRID.md & WILSON_GRID_COERCIVITY.md:
     Direct nonlinear 4D SU(2) vs. 4D U(1) vs. 4D O(2) comparison of sparse-grid
     clamped ensemble G_q (links on 1D wireframe of spacing m fixed to I) vs.
     unrestricted torus Z_q on 8^4 (m=4) and 12^4 (m=4, 6) at b in {1.50, 2.00, 2.30, 2.50}:
       - Bulk & off-grid plaquette shift Delta <W_p>
       - 0++ plaquette & 2x2 Wilson-loop time-slice correlator effective masses
       - Off-grid Polyakov-loop slice correlator screening mass
       - Single-photon p=0 flux C_Phi(dt) & p_min=2pi/L photon C_phot(dt) effective
         masses directly measuring wireframe photon mass m_grid ~ sqrt(6) m^(-3/2)
         in nonlinear 4D U(1) & 4D O(2) vs. genuine SU(2) mass gap!
  2. WILSON_OVERLAP_RAMP.md Eq. (2) & Eq. (6):
     Exact FLAT-boundary B_{L^4} (L = 2, 4, 6) sampling of all 6*L^3 vertical paths
     Y_{x,k} across 4D SU(2), 4D O(2), and 4D U(1), with exact gauge-invariance
     self-test (< 1e-13), jackknife mean bound sqrt(2-1/L)|mean(m_{x,k})|, unbiased
     U-statistic RMS bound sqrt(2-1/L) sqrt(mean(m_{x,k}^2)), and E[S] vs. Eq. (6).
  3. Reflection-Positivity-Preserving Blocking Diagnostic (16^4 -> 8^4 -> 4^4):
     Head-to-head comparison on the EXACT SAME equilibrated 4D SU(2) configurations
     at b_0 in {2.30, 2.50} of 4D isotropic sym27 (breaks site-RP -> <R_1x2> < <P>^2)
     vs. Temporal-RP-Preserving 3D spatial sym9 (in t=2T) + straight-2 temporal links
     (restores exact <R_{2t x 1s}> >= <P_temp>^2 and <P_t(T)P_t(T+1)> >= <P_t>^2 at
     BOTH Level 1 and Level 2 for BOTH alpha = inf and alpha = 18!).
"""

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SO_PATH = os.path.join(HERE, "_wave16_5_clamped_ramp_kernel.so")

GRP_NAMES = {0: "SU2", 1: "O2", 2: "U1"}

_LIB = None

def get_lib():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(SO_PATH)
        c_dp = ctypes.POINTER(ctypes.c_double)
        lib.run_clamped_grid_sim.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        ]
        lib.run_clamped_grid_sim.restype = ctypes.c_int

        lib.test_ramp_gauge_inv_su2.argtypes = [ctypes.c_int, ctypes.c_uint64]
        lib.test_ramp_gauge_inv_su2.restype = ctypes.c_double

        lib.run_overlap_ramp_flat.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dp, c_dp,
        ]
        lib.run_overlap_ramp_flat.restype = ctypes.c_int

        lib.run_rp_blocking_test.argtypes = [
            ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dp,
        ]
        lib.run_rp_blocking_test.restype = ctypes.c_int
        _LIB = lib
    return _LIB


def solve_cosh_mass(r_ratio, t, L):
    """Solve cosh(m*(t - L/2)) / cosh(m*(t+1 - L/2)) = r_ratio for m >= 0."""
    if not np.isfinite(r_ratio) or r_ratio <= 1.0:
        return 0.0 if np.isfinite(r_ratio) and r_ratio > 0.0 else float("nan")
    half = 0.5 * L
    d0 = abs(t - half)
    d1 = abs(t + 1 - half)
    if d0 <= d1:
        return float("nan")
    # f(m) = cosh(m*d0) / cosh(m*d1) is strictly increasing on m >= 0, f(0) = 1
    lo, hi = 0.0, 12.0
    while math.cosh(hi * d0) / math.cosh(hi * d1) < r_ratio and hi < 60.0:
        hi *= 1.5
    if math.cosh(hi * d0) / math.cosh(hi * d1) < r_ratio:
        return hi
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * d0) / math.cosh(mid * d1)
        if val < r_ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_cosh_0_half(r_half, L):
    """Solve 1 / cosh(m * L/2) = r_half = C(L/2) / C(0) for m >= 0."""
    if not np.isfinite(r_half) or r_half <= 0.0:
        return float("nan")
    if r_half >= 1.0:
        return 0.0
    return math.acosh(1.0 / r_half) / (0.5 * L)


def jackknife_stat(vals):
    """Return (full_mean, jk_se) from block means array."""
    arr = np.asarray(vals, dtype=np.float64)
    n = len(arr)
    mean = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(n))
    return mean, se


def jackknife_fn(blocks, fn):
    """Generic delete-1 jackknife for fn(mean_over_included_blocks)."""
    n = len(blocks)
    full = fn(np.mean(blocks, axis=0))
    tot = np.sum(blocks, axis=0)
    jks = []
    for i in range(n):
        v = fn((tot - blocks[i]) / (n - 1))
        jks.append(v)
    jks = np.asarray(jks, dtype=np.float64)
    if not np.isfinite(full) or not np.all(np.isfinite(jks)):
        return float(full) if np.isfinite(full) else None, None
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((n - 1.0) / n * np.sum((jks - jk_mean) ** 2)))
    return float(full), se


def extract_corr_summary(raw_blk, mean_blk, L, subtract_mean=True):
    """Compute connected correlator C(dt) and cosh effective masses with jackknife SEs."""
    n_blocks, H = raw_blk.shape
    # Pack [raw(0..H-1), mean] into one array for clean jackknife
    if subtract_mean:
        pack = np.hstack([raw_blk, mean_blk[:, None]])
        def get_c(v):
            return v[:H] - v[H] * v[H]
    else:
        pack = raw_blk.copy()
        def get_c(v):
            return v[:H]

    c_vals = []
    c_errs = []
    for dt in range(H):
        m, s = jackknife_fn(pack, lambda v, d=dt: float(get_c(v)[d]))
        c_vals.append(m)
        c_errs.append(s)

    # Effective masses: 0->1, 1->2, 2->3, and global 0->L/2
    m01, e01 = jackknife_fn(pack, lambda v: solve_cosh_mass(get_c(v)[0] / get_c(v)[1], 0, L) if get_c(v)[1] > 0 else float("nan"))
    m12, e12 = jackknife_fn(pack, lambda v: solve_cosh_mass(get_c(v)[1] / get_c(v)[2], 1, L) if get_c(v)[2] > 0 else float("nan"))
    m23, e23 = (None, None)
    if H > 3:
        m23, e23 = jackknife_fn(pack, lambda v: solve_cosh_mass(get_c(v)[2] / get_c(v)[3], 2, L) if get_c(v)[3] > 0 else float("nan"))
    m0h, e0h = jackknife_fn(pack, lambda v: solve_cosh_0_half(get_c(v)[H - 1] / get_c(v)[0], L) if get_c(v)[0] > 0 else float("nan"))
    r01, er01 = jackknife_fn(pack, lambda v: float(get_c(v)[1] / get_c(v)[0]) if get_c(v)[0] > 0 else float("nan"))
    r0h, er0h = jackknife_fn(pack, lambda v: float(get_c(v)[H - 1] / get_c(v)[0]) if get_c(v)[0] > 0 else float("nan"))

    return {
        "C": c_vals,
        "C_se": c_errs,
        "r01": [r01, er01],
        "r0h": [r0h, er0h],
        "m_cosh_01": [m01, e01],
        "m_cosh_12": [m12, e12],
        "m_cosh_23": [m23, e23],
        "m_cosh_0h": [m0h, e0h],
    }


def worker_clamped_grid(task):
    group_id, L, m_grid, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks, seed = task
    lib = get_lib()
    H = L // 2 + 1
    blk_sc = np.zeros((n_blocks, 6), dtype=np.float64)
    blk_c0 = np.zeros((n_blocks, H), dtype=np.float64)
    blk_c2 = np.zeros((n_blocks, H), dtype=np.float64)
    blk_cp = np.zeros((n_blocks, H), dtype=np.float64)
    blk_cf = np.zeros((n_blocks, H), dtype=np.float64)
    blk_ch = np.zeros((n_blocks, H), dtype=np.float64)

    t0 = time.time()
    rc = lib.run_clamped_grid_sim(
        group_id, L, m_grid, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks,
        ctypes.c_uint64(seed),
        blk_sc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_c0.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_c2.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_cp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_cf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_ch.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0
    assert rc == 0, f"run_clamped_grid_sim failed: rc={rc}"

    res = {
        "group": GRP_NAMES[group_id],
        "L": L,
        "m_grid": m_grid,
        "beta": beta,
        "cold_start": cold_start,
        "n_meas": n_meas,
        "n_blocks": n_blocks,
        "wall_s": round(dt, 3),
        "bulk_plaq": list(jackknife_stat(blk_sc[:, 0])),
        "offgrid_plaq": list(jackknife_stat(blk_sc[:, 1])),
        "poly_off_mean": list(jackknife_stat(blk_sc[:, 2])),
        "poly_abs_mean": list(jackknife_stat(blk_sc[:, 3])),
        "c0pp": extract_corr_summary(blk_c0, blk_sc[:, 4], L, subtract_mean=True),
        "c2x2": extract_corr_summary(blk_c2, blk_sc[:, 5], L, subtract_mean=True),
        "cpoly": extract_corr_summary(blk_cp, blk_sc[:, 2], L, subtract_mean=True),
        "cflux": extract_corr_summary(blk_cf, np.zeros(n_blocks), L, subtract_mean=False) if group_id != 0 else None,
        "cphot": extract_corr_summary(blk_ch, np.zeros(n_blocks), L, subtract_mean=False) if group_id != 0 else None,
    }
    return res


def worker_overlap_ramp(task):
    group_id, L, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks, seed = task
    lib = get_lib()
    n_paths = 6 * L * L * L
    blk_m = np.zeros((n_blocks, n_paths), dtype=np.float64)
    blk_S = np.zeros(n_blocks, dtype=np.float64)

    t0 = time.time()
    rc = lib.run_overlap_ramp_flat(
        group_id, L, beta, cold_start, n_therm, n_meas, n_skip, n_or, n_blocks,
        ctypes.c_uint64(seed),
        blk_m.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        blk_S.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0
    assert rc == 0, f"run_overlap_ramp_flat failed: rc={rc}"

    mult = math.sqrt(2.0 - 1.0 / L)

    # Exact Eq. (2) mean bound: mult * |mean_{x,k} m_{x,k}|
    blk_path_mean = np.mean(blk_m, axis=1)
    m_bar, m_bar_se = jackknife_stat(blk_path_mean)
    th_mean, th_mean_se = jackknife_fn(blk_path_mean[:, None], lambda v: mult * abs(float(v[0])))

    # Unbiased U-statistic RMS bound: mult * sqrt( (B*||mean||^2 - mean(||blk||^2)) / ((B-1)*N) )
    def u_rms(Bmat):
        B = Bmat.shape[0]
        mvec = np.mean(Bmat, axis=0)
        sq_mean = float(np.mean(mvec * mvec))
        mean_sq = float(np.mean(Bmat * Bmat))
        q_unb = (B * sq_mean - mean_sq) / (B - 1.0)
        return mult * math.sqrt(max(0.0, q_unb))

    th_rms_full = u_rms(blk_m)
    jk_rms = []
    for i in range(n_blocks):
        sub = np.delete(blk_m, i, axis=0)
        jk_rms.append(u_rms(sub))
    jk_rms = np.asarray(jk_rms, dtype=np.float64)
    th_rms_se = float(math.sqrt((n_blocks - 1.0) / n_blocks * np.sum((jk_rms - np.mean(jk_rms)) ** 2)))

    # Eq. (6) analytic upper bound for SU(2): E[S] <= 2 * D * log(24) / b
    D_dim = (7 * L**4 - (L - 2)**4) // 2
    lam_L = 12.0 * math.sin(math.pi / (2.0 * (L + 1))) ** 2
    A_L = (D_dim * math.log(24.0) / (L**3)) * (math.sqrt((L + 1.0) / lam_L) + 1.0 / math.sqrt(6.0)) ** 2
    S_mean, S_se = jackknife_stat(blk_S)
    S_eq6 = 2.0 * D_dim * math.log(24.0) / beta
    th_eq1 = mult * max(0.0, 1.0 - A_L / beta)

    return {
        "group": GRP_NAMES[group_id],
        "L": L,
        "beta": beta,
        "n_meas": n_meas,
        "wall_s": round(dt, 3),
        "mult": mult,
        "m_bar": [m_bar, m_bar_se],
        "theta_ramp_mean": [th_mean, th_mean_se],
        "theta_ramp_rms": [th_rms_full, th_rms_se],
        "E_S": [S_mean, S_se],
        "E_S_eq6_bound": S_eq6,
        "E_S_ratio": S_mean / S_eq6,
        "theta_eq1_analytic": th_eq1,
        "D_dim": D_dim,
        "A_L": A_L,
    }


def worker_rp_blocking(task):
    beta0, n_therm, n_meas, n_skip, n_or, n_blocks, seed = task
    lib = get_lib()
    blk_out = np.zeros((n_blocks, 9, 6), dtype=np.float64)
    t0 = time.time()
    rc = lib.run_rp_blocking_test(
        beta0, n_therm, n_meas, n_skip, n_or, n_blocks,
        ctypes.c_uint64(seed),
        blk_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    dt = time.time() - t0
    assert rc == 0, f"run_rp_blocking_test failed: rc={rc}"

    slot_names = [
        "bare_L16",
        "sym27_hard_L8", "sym27_hard_L4",
        "sym27_soft18_L8", "sym27_soft18_L4",
        "rp_sym9_hard_L8", "rp_sym9_hard_L4",
        "rp_sym9_soft18_L8", "rp_sym9_soft18_L4",
    ]
    slots = {}
    for s_idx, sname in enumerate(slot_names):
        arr = blk_out[:, s_idx, :]  # (n_blocks, 6)
        p_sp = jackknife_stat(arr[:, 0])
        p_t = jackknife_stat(arr[:, 1])
        r_sp = jackknife_stat(arr[:, 2])
        r_2t1s = jackknife_stat(arr[:, 3])
        r_1t2s = jackknife_stat(arr[:, 4])
        pt_pair = jackknife_stat(arr[:, 5])
        # Exact RP margins: R_{2t x 1s} - P_temp^2, R_{1t x 2s} - P_temp^2, R_sp - P_sp^2, P_pair - P_temp^2
        d_2t1s = jackknife_fn(arr, lambda v: float(v[3] - v[1] * v[1]))
        d_1t2s = jackknife_fn(arr, lambda v: float(v[4] - v[1] * v[1]))
        d_rsp = jackknife_fn(arr, lambda v: float(v[2] - v[0] * v[0]))
        d_ptpair = jackknife_fn(arr, lambda v: float(v[5] - v[1] * v[1]))
        slots[sname] = {
            "P_sp": list(p_sp),
            "P_temp": list(p_t),
            "R_sp": list(r_sp),
            "R_2t1s": list(r_2t1s),
            "R_1t2s": list(r_1t2s),
            "P_temp_pair": list(pt_pair),
            "diff_R2t1s_minus_Pt2": list(d_2t1s),
            "diff_R1t2s_minus_Pt2": list(d_1t2s),
            "diff_Rsp_minus_Psp2": list(d_rsp),
            "diff_Ptpair_minus_Pt2": list(d_ptpair),
        }
    return {"beta0": beta0, "n_meas": n_meas, "wall_s": round(dt, 3), "slots": slots}


def interp_crossing(xs, ys, target=1.0):
    for i in range(len(xs) - 1):
        if ys[i] <= target <= ys[i + 1] and ys[i + 1] > ys[i]:
            frac = (target - ys[i]) / (ys[i + 1] - ys[i])
            return xs[i] + frac * (xs[i + 1] - xs[i])
    return None


def main():
    t_start = time.time()
    lib = get_lib()

    print("=" * 84)
    print("WAVE 16.5 TARGETED 12-CORE C-MC LAB")
    print("  1. WILSON_CLAMPED_GRID & WILSON_GRID_COERCIVITY (8^4 m=4, 12^4 m=4,6)")
    print("  2. WILSON_OVERLAP_RAMP Eq. (2) Flat-Boundary Lower Bound (L=2,4,6)")
    print("  3. RP-Preserving 3D sym9 + Straight-t vs. 4D sym27 Blocking (16^4->8^4->4^4)")
    print("=" * 84)

    # 0. Exact Gauge-Invariance Self-Test for WILSON_OVERLAP_RAMP vertical paths Y_{x,k}
    gauge_tests = {}
    print("\n[SELF-TEST] Exact G_even x G_{odd,int} gauge invariance of 6*L^3 vertical paths Y_{x,k}:")
    for L in (2, 4, 6):
        err = float(lib.test_ramp_gauge_inv_su2(L, ctypes.c_uint64(20261223 + 100 * L)))
        gauge_tests[str(L)] = err
        print(f"  L={L} ({6*L**3:4d} paths): max |tau(Y) - tau(Y^g)| = {err:.3e}  [{'PASS' if err < 1e-13 else 'FAIL'}]")
        assert err < 1e-13, f"Gauge invariance test failed at L={L}: {err}"

    # 1. Part 1: WILSON_CLAMPED_GRID tasks
    grid_tasks = []
    seed_ctr = 1650001
    for L, m_list, n_therm, n_meas in [
        (8,  [0, 4],    120, 640),
        (12, [0, 4, 6], 100, 384),
    ]:
        for beta in [1.50, 2.00, 2.30, 2.50]:
            for gid in [0, 1, 2]:
                # Cold start for U(1) (always Coulomb) and O(2) above beta_c=1.5036; hot start for SU(2) & O(2)@1.50
                cold = 1 if (gid == 2 or (gid == 1 and beta >= 1.55)) else 0
                grid_tasks.append((gid, L, m_list[0], beta, cold, n_therm, n_meas, 2, 2, 16, seed_ctr))
                seed_ctr += 1
                for m_grid in m_list[1:]:
                    grid_tasks.append((gid, L, m_grid, beta, cold, n_therm, n_meas, 2, 2, 16, seed_ctr))
                    seed_ctr += 1

    # 2. Part 2: WILSON_OVERLAP_RAMP tasks
    ramp_tasks = []
    ramp_betas = [1.00, 1.40, 1.65, 1.94, 2.30, 3.00, 4.00, 6.00]
    for L, n_meas in [(2, 3200), (4, 1600), (6, 960)]:
        for beta in ramp_betas:
            for gid in [0, 1, 2]:
                cold = 1 if (gid == 2 and beta >= 1.2) or (gid == 1 and beta >= 1.6) else 0
                ramp_tasks.append((gid, L, beta, cold, 200, n_meas, 2, 2, 16, seed_ctr))
                seed_ctr += 1

    # 3. Part 3: Reflection-Positivity-Preserving Blocking tasks (16^4 -> 8^4 -> 4^4)
    rp_tasks = [
        (2.30, 120, 256, 3, 2, 16, 1659001),
        (2.50, 120, 256, 3, 2, 16, 1659002),
    ]

    print(f"\nDispatching {len(grid_tasks)} Clamped-Grid + {len(ramp_tasks)} Overlap-Ramp + {len(rp_tasks)} RP-Blocking tasks across 12 cores...")

    with ProcessPoolExecutor(max_workers=12) as ex:
        f_rp = [ex.submit(worker_rp_blocking, t) for t in rp_tasks]
        f_grid = [ex.submit(worker_clamped_grid, t) for t in grid_tasks]
        f_ramp = [ex.submit(worker_overlap_ramp, t) for t in ramp_tasks]

        grid_results = [f.result() for f in f_grid]
        ramp_results = [f.result() for f in f_ramp]
        rp_results = [f.result() for f in f_rp]

    # ---- Print Part 1 Summary: WILSON_CLAMPED_GRID ----
    print("\n" + "=" * 84)
    print("PART 1: WILSON_CLAMPED_GRID.md & WILSON_GRID_COERCIVITY.md")
    print("  Wireframe photon mass scaling target: sqrt(6)*m^(-3/2) = 0.3062 (m=4), 0.1667 (m=6)")
    print("  Free lattice photon p_min = 2*pi/L: 2*asinh(sin(pi/L)) = 0.7478 (L=8), 0.5119 (L=12)")
    print("=" * 84)
    gmap = {(r["group"], r["L"], r["m_grid"], r["beta"]): r for r in grid_results}

    for L, m_list in [(8, [0, 4]), (12, [0, 4, 6])]:
        print(f"\n--- L = {L}^4 ---")
        hdr = f"{'Grp':3s} {'b':4s} {'m':2s} | {'<Wp>':16s} {'d<Wp>':10s} | {'m_0++(01)':13s} {'m_2x2(01)':13s} {'m_Poly(01)':13s} | {'m_Flux(0h)':13s} {'m_Phot(01)':13s}"
        print(hdr)
        print("-" * len(hdr))
        for beta in [1.50, 2.00, 2.30, 2.50]:
            for grp in ["SU2", "O2", "U1"]:
                r0 = gmap[(grp, L, 0, beta)]
                for m in m_list:
                    r = gmap[(grp, L, m, beta)]
                    wp, wpe = r["bulk_plaq"]
                    dwp = wp - r0["bulk_plaq"][0]
                    def fmt(pair):
                        if pair is None or pair[0] is None:
                            return "     ---     "
                        if pair[1] is None:
                            return f"{pair[0]:6.3f}(  - )"
                        return f"{pair[0]:6.3f}±{pair[1]:5.3f}"
                    mf = fmt(r["cflux"]["m_cosh_0h"]) if r["cflux"] else "     N/A     "
                    mh = fmt(r["cphot"]["m_cosh_01"]) if r["cphot"] else "     N/A     "
                    print(f"{grp:3s} {beta:4.2f} {m:2d} | {wp:7.5f}±{wpe:7.5f} {dwp:+10.6f} | "
                          f"{fmt(r['c0pp']['m_cosh_01'])} {fmt(r['c2x2']['m_cosh_01'])} {fmt(r['cpoly']['m_cosh_01'])} | "
                          f"{mf} {mh}")

    # ---- Print Part 2 Summary: WILSON_OVERLAP_RAMP ----
    print("\n" + "=" * 84)
    print("PART 2: WILSON_OVERLAP_RAMP.md Eq. (2) EXACT FLAT-BOUNDARY LOWER BOUND")
    print("=" * 84)
    rmap = {(r["group"], r["L"], r["beta"]): r for r in ramp_results}
    ramp_crossings = {}
    for grp in ["SU2", "O2", "U1"]:
        print(f"\n--- Group: {grp} ---")
        for L in (2, 4, 6):
            mult = math.sqrt(2.0 - 1.0 / L)
            ys_mean, ys_rms = [], []
            print(f"  L={L} (sqrt(2-1/L) = {mult:.6f}, 6L^3 = {6*L**3} paths):")
            for beta in ramp_betas:
                r = rmap[(grp, L, beta)]
                tm, tme = r["theta_ramp_mean"]
                tr, tre = r["theta_ramp_rms"]
                mb, mbe = r["m_bar"]
                es, ese = r["E_S"]
                ys_mean.append(tm)
                ys_rms.append(tr)
                print(f"    b={beta:4.2f}: m_bar={mb:7.4f}±{mbe:6.4f} | "
                      f"th_mean={tm:7.4f}±{tme:6.4f} | th_rms={tr:7.4f}±{tre:6.4f} | "
                      f"E[S]={es:8.2f} ({100*r['E_S_ratio']:5.2f}% of Eq.6)")
            bc_m = interp_crossing(ramp_betas, ys_mean, 1.0)
            bc_r = interp_crossing(ramp_betas, ys_rms, 1.0)
            ramp_crossings[f"{grp}_L{L}"] = {"b_ramp_mean": bc_m, "b_ramp_rms": bc_r}
            print(f"    --> Crossing b_ramp(theta_mean=1) = {bc_m if bc_m else 'N/A'} | b_ramp(theta_rms=1) = {bc_r if bc_r else 'N/A'}")

    # ---- Print Part 3 Summary: Reflection-Positivity Blocking Diagnostic ----
    print("\n" + "=" * 84)
    print("PART 3: REFLECTION-POSITIVITY BLOCKING DIAGNOSTIC (16^4 -> 8^4 -> 4^4, 4D SU(2))")
    print("  Exact OS site-RP across t=const REQUIRES: R_{2t x 1s} >= P_temp^2 AND <P_t(T)P_t(T+1)> >= P_temp^2!")
    print("=" * 84)
    for rpr in rp_results:
        print(f"\n--- Bare b_0 = {rpr['beta0']:.2f} (n_meas = {rpr['n_meas']}, wall = {rpr['wall_s']}s) ---")
        hdr = f"{'Slot':18s} | {'P_temp':14s} {'R_2t1s':14s} {'R2t1s-Pt^2':16s} | {'P_sp':14s} {'R_sp-Psp^2':16s} | {'R1t2s-Pt^2':16s} | {'PtPair-Pt^2':16s}"
        print(hdr)
        print("-" * len(hdr))
        for sname, s in rpr["slots"].items():
            def fpm(p): return f"{p[0]:+7.5f}±{p[1]:6.5f}"
            def fp0(p): return f"{p[0]:7.5f}±{p[1]:6.5f}"
            print(f"{sname:18s} | {fp0(s['P_temp'])} {fp0(s['R_2t1s'])} {fpm(s['diff_R2t1s_minus_Pt2'])} | "
                  f"{fp0(s['P_sp'])} {fpm(s['diff_Rsp_minus_Psp2'])} | "
                  f"{fpm(s['diff_R1t2s_minus_Pt2'])} | {fpm(s['diff_Ptpair_minus_Pt2'])}")

    total_wall = time.time() - t_start
    out = {
        "meta": {
            "date": "2026-12-23",
            "total_wall_s": round(total_wall, 2),
            "gauge_invariance_self_test": gauge_tests,
        },
        "part1_clamped_grid": grid_results,
        "part2_overlap_ramp": ramp_results,
        "part2_ramp_crossings": ramp_crossings,
        "part3_rp_blocking": rp_results,
    }
    out_path = os.path.join(HERE, "wave16_5_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved full results to {out_path} (total wall time: {total_wall:.1f} s)")


if __name__ == "__main__":
    main()
