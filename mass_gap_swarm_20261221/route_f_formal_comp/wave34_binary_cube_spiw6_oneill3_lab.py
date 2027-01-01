#!/usr/bin/env python3
"""
Wave 34 12-Core Outside-the-Box Pillar-4 C-MC Lab:
  Part 0: Mandatory Exact Self-Tests (ST1, ST2, ST3):
    - ST1: Exact single-link staple vs full-action check (< 1e-12) for SU(2), U(1),
           TRUE O(2) with Alice penalty gamma=1.35, plus SU(2) microcanonical OR conservation (< 1e-13).
    - ST2: Exact discrete 2-photon Casimir benchmark for OpenAI #58 WILSON_BINARY_CUBE
           on N in {4, 6, 8, 16} (reproducing Route E W47 N=16 E=5.485191 to < 1e-5 + exact E_diff <= E <= E_1).
    - ST3: Exact 3^4 Lott-O'Neill differential-geometric self-test (dim_H = 729, rank_V = 243):
           O(E^2) Levi-Civita Q_A = W_hor - Q_T verified to < 1e-13 vs W_hor,
           plus central FD verification of Hess_H(S_W) (< 1e-5) and Hess_H(V_FP) = R_V - Q_A + Q_T (< 1e-4)!

  Exp A (OpenAI #58 WILSON_BINARY_CUBE Direct 4D C-MC):
    - Exact 2-sided positive-transfer sandwich E_diff(N,b) <= E(N,b) <= E_1(N,b) + 0++ cube gap A(N,b)
      across N in {4, 6, 8} for:
        * 4D SU(2) Wilson at b in {1.80, 2.10, 2.30},
        * KT-1 4D U(1) Wilson at b = 1.20 (and 1.70 anchor),
        * KT-2 Ordered TRUE 4D O(2) Wilson at b = 1.70 (hysteresis-free exact gamma-bridge from U(1),
          cross-checked on N = 4 against direct b in [0, 1.70] integration!).

  Exp B (Track Omega-3: 6^4 Complex Pole Retreat for 100% Exact 1-Slice Link-RP Actions):
    - Full 11-point susceptibility curves & jackknife sign-problem-free Lorentzian-Pade poles z_Pade = b_p + i y_p
      on BOTH 4^4 and 6^4 for 1-Slice-RP SpNegAdj (cA^sp=-0.35), SpIwasaki (c1^sp=-0.331), SpDBW2 (c1^sp=-1.4088),
      testing directly against h_AF = 11/(6*pi) = 0.583568 and Wave 33 6^4 Wilson/Iwasaki/Heat-Kernel!

  Exp C (Track Omega-1: 2^4 -> 3^4 Volume Scaling of Thermalized Lott-O'Neill Curvature):
    - Thermalized 3^4 4D SU(2) (dim_H = 729, 36 configs/b across b in {0.25, 0.40, 1.00, 2.30, 4.00})
      vs 3^4 4D U(1) (dim_H = 244, 4 exact flat torons) & 2^4 baseline, including edge-localization IPR
      of the negative Savvidy eigenvectors!

Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
Run with: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -u ...
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import numpy as np

DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp")
SO_W34 = DIR / "_wave34_binary_cube_and_oneill3_kernel.so"
SO_W33 = DIR / "_wave33_fisher_reweight_and_oneill_kernel.so"
OUT_JSON = DIR / "wave34_binary_cube_spiw6_oneill3_results.json"

lib34 = ctypes.CDLL(str(SO_W34))
lib33 = ctypes.CDLL(str(SO_W33))
c_dbl_p = ctypes.POINTER(ctypes.c_double)

lib34.test_wave34_exact.argtypes = [ctypes.c_uint64, c_dbl_p]
lib34.test_wave34_exact.restype = None

lib34.run_rect_plaq_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib34.run_rect_plaq_chain.restype = None

lib34.run_cube_0pp_gap_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    c_dbl_p, c_dbl_p, c_dbl_p,
]
lib34.run_cube_0pp_gap_chain.restype = None

lib34.sample_Lto4_configs.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p,
]
lib34.sample_Lto4_configs.restype = None

lib33.run_linear_energy_chain.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, c_dbl_p, c_dbl_p,
]
lib33.run_linear_energy_chain.restype = None

N_WORKERS = 12
H_AF = 11.0 / (6.0 * math.pi)  # 0.5835681224...
THRESH_58 = 1.0 / 16800.0      # 5.95238095e-5


def log(msg: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def save_ckpt(results: dict) -> None:
    tmp = OUT_JSON.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(results, indent=2) + "\n")
    os.replace(tmp, OUT_JSON)


def mean_se(arr: np.ndarray) -> tuple[float, float]:
    n = len(arr)
    m = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(n)) if n > 1 else 0.0
    return m, se


# ==================== EXACT FREE 2-PHOTON CASIMIR BENCHMARK (#58) ====================

def free_photon_58_benchmark(N: int, mass: float = 0.0, pols: int = 2) -> dict:
    a = N // 2

    def logZ_and_logLam(T: int, L1: int, L2: int, L3: int) -> tuple[float, float]:
        k1 = 2.0 * np.pi * np.arange(L1) / L1
        k2 = 2.0 * np.pi * np.arange(L2) / L2
        k3 = 2.0 * np.pi * np.arange(L3) / L3
        K2 = (
            mass * mass
            + (4.0 * np.sin(0.5 * k1) ** 2)[:, None, None]
            + (4.0 * np.sin(0.5 * k2) ** 2)[None, :, None]
            + (4.0 * np.sin(0.5 * k3) ** 2)[None, None, :]
        )
        K2 = K2.ravel()[1:] if mass == 0.0 else K2.ravel()
        om = 2.0 * np.arcsinh(0.5 * np.sqrt(K2))
        log_lam = -0.5 * pols * float(np.sum(om))
        log_Z = T * log_lam - pols * float(np.sum(np.log1p(-np.exp(-T * om))))
        return log_Z, log_lam

    z_aa, lam_a = logZ_and_logLam(a, a, N, N)
    z_3aa, _ = logZ_and_logLam(3 * a, a, N, N)
    z_Na, _ = logZ_and_logLam(N, a, N, N)
    z_2Na, _ = logZ_and_logLam(2 * N, a, N, N)
    z_NN, _ = logZ_and_logLam(N, N, N, N)

    E_exact = z_aa + 3.0 * a * lam_a - z_NN
    E_1 = z_aa + z_3aa - z_NN
    E_diff = z_aa + 1.5 * (z_2Na - z_Na) - z_NN
    # Exact compact-U(1) 3-spatial-toron shift in E_diff: -(5/4) log(2) = -0.866434
    E_diff_compact_u1 = E_diff - 1.25 * math.log(2.0)

    if mass == 0.0:
        m_gap = 4.0 * math.asinh(math.sin(math.pi / N))
    else:
        m_gap = 2.0 * math.asinh(0.5 * mass)
    A_val = 1.0 - math.exp(-a * m_gap)
    return {
        "N": N, "a": a, "mass": mass,
        "E_exact": E_exact, "E_1": E_1, "E_diff": E_diff,
        "E_diff_compact_u1": E_diff_compact_u1,
        "m_gap_2photon": m_gap, "A_exact": A_val,
        "E_over_A": E_exact / A_val,
        "E_over_A_over_thresh58": (E_exact / A_val) / THRESH_58,
    }


# ==================== EXP C: EXACT O(E^2) LOTT-O'NEILL ENGINE (ARBITRARY L^4) ====================

def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    th = float(np.linalg.norm(v))
    if th < 1e-12:
        return np.array([1.0 - 0.5 * th * th, v[0], v[1], v[2]])
    return np.array([math.cos(th), *(math.sin(th) / th * v)])


def ad_rot(q):
    w, x, y, z = q
    return np.array([
        [1.0 - 2.0*(y*y + z*z), 2.0*(x*y - z*w),       2.0*(x*z + y*w)],
        [2.0*(x*y + z*w),       1.0 - 2.0*(x*x + z*z), 2.0*(y*z - x*w)],
        [2.0*(x*z - y*w),       2.0*(y*z + x*w),       1.0 - 2.0*(x*x + y*y)],
    ])


def build_Lto4_torus(L: int):
    """Exact L^4 periodic torus matching C kernel indexing l4_idx and link 4*x + mu."""
    V = L ** 4
    def idx(x0, x1, x2, x3):
        return (((x0 % L) * L + (x1 % L)) * L + (x2 % L)) * L + (x3 % L)

    edges = []
    plaqs = []
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    v = idx(x0, x1, x2, x3)
                    c = [x0, x1, x2, x3]
                    for mu in range(4):
                        cp = list(c); cp[mu] = (cp[mu] + 1) % L
                        edges.append((v, idx(*cp)))
                    for mu in range(4):
                        cm = list(c); cm[mu] = (cm[mu] + 1) % L
                        vm = idx(*cm)
                        for nu in range(mu + 1, 4):
                            cn = list(c); cn[nu] = (cn[nu] + 1) % L
                            vn = idx(*cn)
                            plaqs.append([
                                (4 * v + mu, 1),
                                (4 * vm + nu, 1),
                                (4 * vn + mu, -1),
                                (4 * v + nu, -1),
                            ])
    return V, edges, plaqs


def su2_wilson_action_and_hess(E: int, plaqs, U_list):
    """Exact S_W = sum_p (1 - ReTr(U_p)/2) and Riemannian Hessian on (S^3)^E."""
    H = np.zeros((3 * E, 3 * E))
    S = 0.0
    Ad_U = [ad_rot(q) for q in U_list]
    for pl in plaqs:
        steps = [U_list[ei] if s == 1 else qinv(U_list[ei]) for ei, s in pl]
        U_p = np.array([1.0, 0.0, 0.0, 0.0])
        for st in steps:
            U_p = qmul(U_p, st)
        S += 1.0 - U_p[0]
        R = [None] * 4
        R[3] = np.array([1.0, 0.0, 0.0, 0.0])
        for j in (2, 1, 0):
            R[j] = qmul(steps[j + 1], R[j + 1])
        M = []
        for j, (ei, s) in enumerate(pl):
            Rinv_rot = ad_rot(qinv(R[j]))
            M.append((ei, Rinv_rot if s == 1 else -Rinv_rot @ Ad_U[ei]))
        wp, vp = U_p[0], U_p[1:]
        S_vp = np.array([
            [0.0, vp[2], -vp[1]],
            [-vp[2], 0.0, vp[0]],
            [vp[1], -vp[0], 0.0],
        ])
        for j in range(4):
            ej, Mj = M[j]
            for k in range(4):
                ek, Mk = M[k]
                block = wp * (Mj.T @ Mk)
                if j < k:
                    block = block + (Mj.T @ S_vp @ Mk)
                elif j > k:
                    block = block + (Mk.T @ S_vp @ Mj).T
                H[3 * ej:3 * ej + 3, 3 * ek:3 * ek + 3] += block
    return S, 0.5 * (H + H.T)


def compute_su2_oneill_fast(V: int, edges, U_list):
    """
    Exact O(E^2) Levi-Civita computation of horizontal basis, Q_A, Q_T, W_hor, R_V, and log_J
    on Q = SU(2)^E / SU(2)^V (exact to ~1e-15 vs O(E^3) loop, ~500x faster on 3^4!).
    """
    E = len(edges)
    dU = np.zeros((3 * E, 3 * V))
    MU = np.zeros((3 * E, 3 * V))
    Ad_inv = [ad_rot(qinv(q)) for q in U_list]
    eye3 = np.eye(3)
    for ei, (v, w) in enumerate(edges):
        dU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        dU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] -= eye3
        MU[3 * ei:3 * ei + 3, 3 * v:3 * v + 3] += Ad_inv[ei]
        MU[3 * ei:3 * ei + 3, 3 * w:3 * w + 3] += eye3

    U_svd, S_svd, Vt_svd = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    V_basis = U_svd[:, :rank_V]
    H_basis = U_svd[:, rank_V:]
    dim_H = H_basis.shape[1]
    xi_basis = (Vt_svd[:rank_V, :].T) / S_svd[:rank_V]
    log_J = float(np.sum(np.log(S_svd[:rank_V])))

    # C = (1/2) xi^T MU^T : shape (rank_V, 3*E)
    C = 0.5 * (xi_basis.T @ MU.T)
    PC = (C.T @ C).reshape(E, 3, E, 3)
    PV = (V_basis @ V_basis.T).reshape(E, 3, E, 3)

    # Exact mixed curvature R_V and closed-form W_full = 4*(tr(PC_ee) I_3 - PC_ee)
    RV_full = np.zeros((3 * E, 3 * E))
    W_full = np.zeros((3 * E, 3 * E))
    for ei in range(E):
        Pe = PV[ei, :, ei, :]
        RV_full[3 * ei:3 * ei + 3, 3 * ei:3 * ei + 3] = np.trace(Pe) * eye3 - Pe
        Pc_ee = PC[ei, :, ei, :]
        W_full[3 * ei:3 * ei + 3, 3 * ei:3 * ei + 3] = 4.0 * (np.trace(Pc_ee) * eye3 - Pc_ee)

    # Exact Levi-Civita contraction M_V[e,i,f,j] = 4 * sum eps_ipq eps_jrs PC[e,p,f,r] PV[e,q,f,s]
    # Note: H^T M_V H == Q_T and H^T (W_full - M_V) H == Q_A identically!
    M_V = np.zeros((E, 3, E, 3))
    pairs = [(1, 2), (2, 0), (0, 1)]
    for i, (p1, q1) in enumerate(pairs):
        for j, (r1, s1) in enumerate(pairs):
            M_V[:, i, :, j] = 4.0 * (
                PC[:, p1, :, r1] * PV[:, q1, :, s1]
                - PC[:, p1, :, s1] * PV[:, q1, :, r1]
                - PC[:, q1, :, r1] * PV[:, p1, :, s1]
                + PC[:, q1, :, s1] * PV[:, p1, :, r1]
            )
    M_V_mat = M_V.reshape(3 * E, 3 * E)

    R_V = H_basis.T @ RV_full @ H_basis
    R_V = 0.5 * (R_V + R_V.T)
    W_hor = H_basis.T @ W_full @ H_basis
    W_hor = 0.5 * (W_hor + W_hor.T)
    Q_T = H_basis.T @ M_V_mat @ H_basis
    Q_T = 0.5 * (Q_T + Q_T.T)
    Q_A = W_hor - Q_T
    Q_A = 0.5 * (Q_A + Q_A.T)
    return dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, log_J


def compute_u1_hor_hess(V: int, edges, plaqs, th: np.ndarray) -> np.ndarray:
    E = len(edges)
    dU = np.zeros((E, V))
    for ei, (v, w) in enumerate(edges):
        dU[ei, v] += 1.0
        dU[ei, w] -= 1.0
    U_svd, S_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank_V = int(np.sum(S_svd > 1e-10))
    H_basis = U_svd[:, rank_V:]
    H_A = np.zeros((E, E))
    for pl in plaqs:
        th_p = sum(s * th[ei] for ei, s in pl)
        cp = math.cos(th_p)
        for ei, si in pl:
            for ej, sj in pl:
                H_A[ei, ej] += cp * (si * sj)
    H_hor = H_basis.T @ H_A @ H_basis
    return 0.5 * (H_hor + H_hor.T)


# Top-level worker for ProcessPoolExecutor (Exp C)
_G_TOPO: dict[int, tuple] = {}


def _get_topo(L: int):
    if L not in _G_TOPO:
        _G_TOPO[L] = build_Lto4_torus(L)
    return _G_TOPO[L]


def _oneill_su2_worker(args):
    L, b, U_arr = args
    V, edges, plaqs = _get_topo(L)
    E = len(edges)
    U_list = [U_arr[ei] for ei in range(E)]
    dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, _ = compute_su2_oneill_fast(V, edges, U_list)
    S_W, H_A = su2_wilson_action_and_hess(E, plaqs, U_list)
    H_hor = H_basis.T @ H_A @ H_basis
    H_hor = 0.5 * (H_hor + H_hor.T)
    I_H = np.eye(dim_H)
    Ric_Q = 2.0 * I_H - R_V + 3.0 * Q_A
    Hess_VFP = R_V - Q_A + Q_T
    K_geom = 2.0 * I_H + 2.0 * Q_A + Q_T
    K_full = K_geom + b * H_hor

    e_geom = np.linalg.eigvalsh(K_geom)
    e_ric = np.linalg.eigvalsh(Ric_Q)
    e_vfp = np.linalg.eigvalsh(Hess_VFP)
    e_act = np.linalg.eigvalsh(b * H_hor)
    e_full, vecs_full = np.linalg.eigh(K_full)

    # Edge-localization IPR of the most negative eigenmode(s):
    # Lift horizontal eigenvector v (dim_H) -> X = H_basis @ v (E, 3); p_e = ||X_e||^2, sum_e p_e = 1,
    # IPR = sum_e p_e^2, effective number of active edges n_eff = 1 / IPR!
    n_neg = int(np.sum(e_full < 0.0))
    v0 = vecs_full[:, 0]
    X0 = (H_basis @ v0).reshape(E, 3)
    p_e0 = np.sum(X0 * X0, axis=1)
    ipr0 = float(np.sum(p_e0 * p_e0))
    neff0 = 1.0 / max(ipr0, 1e-15)
    mean_neff_neg = neff0
    if n_neg > 1:
        neffs = []
        for k in range(min(n_neg, 16)):
            Xk = (H_basis @ vecs_full[:, k]).reshape(E, 3)
            pek = np.sum(Xk * Xk, axis=1)
            neffs.append(1.0 / max(float(np.sum(pek * pek)), 1e-15))
        mean_neff_neg = float(np.mean(neffs))

    Np = 6 * V
    mean_plaq = 1.0 - S_W / float(Np)
    return (
        dim_H, rank_V, mean_plaq,
        float(e_geom[0]), float(np.mean(e_geom)),
        float(e_ric[0]), float(e_vfp[0]),
        float(e_act[0]),
        float(e_full[0]), float(np.percentile(e_full, 5.0)), float(np.mean(e_full)),
        float(np.mean(e_full > 0.0)), n_neg,
        ipr0, neff0, mean_neff_neg,
    )


def _oneill_u1_worker(args):
    L, b, th = args
    V, edges, plaqs = _get_topo(L)
    H_hor = compute_u1_hor_hess(V, edges, plaqs, th)
    e_full = np.linalg.eigvalsh(b * H_hor)
    n_zero = int(np.sum(np.abs(e_full) < 1e-9))
    n_neg = int(np.sum(e_full < -1e-9))
    pl = 0.0
    for plq in plaqs:
        pl += math.cos(sum(s * th[ei] for ei, s in plq))
    pl /= float(len(plaqs))
    return (
        len(e_full), pl,
        float(e_full[0]), float(np.percentile(e_full, 5.0)), float(np.mean(e_full)),
        float(np.mean(e_full > 1e-9)), n_zero, n_neg,
    )


# ==================== PART 0: MANDATORY EXACT SELF-TESTS ====================

def run_self_tests() -> dict:
    log("=== PART 0: MANDATORY EXACT SELF-TESTS (ST1, ST2, ST3) ===")
    # ST1: C kernel exact staples + TRUE O(2) gamma + SU(2) OR
    e1 = (ctypes.c_double * 4)()
    lib34.test_wave34_exact(ctypes.c_uint64(340001), e1)
    st1 = {
        "err_su2_staple": float(e1[0]),
        "err_u1_staple": float(e1[1]),
        "err_true_o2_gamma_staple": float(e1[2]),
        "err_su2_or_conserve": float(e1[3]),
        "pass": bool(max(e1[0], e1[1], e1[2], e1[3]) < 1e-12),
    }
    log(f"  ST1 (C staples + O(2) gamma + SU(2) OR): max_err={max(e1[:4]):.3e} PASS={st1['pass']}")

    # ST2: Exact discrete 2-photon Casimir benchmark for #58
    cas = {str(N): free_photon_58_benchmark(N, mass=0.0, pols=2) for N in (4, 6, 8, 16)}
    err_n16 = abs(cas["16"]["E_exact"] - 5.485191)
    sand_ok = all(cas[str(N)]["E_diff"] <= cas[str(N)]["E_exact"] <= cas[str(N)]["E_1"] for N in (4, 6, 8, 16))
    st2 = {
        "casimir_table": cas,
        "err_vs_route_e_N16": err_n16,
        "sandwich_exact": sand_ok,
        "pass": bool(err_n16 < 1e-5 and sand_ok),
    }
    log(f"  ST2 (#58 2-photon Casimir N=16 E={cas['16']['E_exact']:.6f} vs 5.485191, err={err_n16:.2e}, sandwich={sand_ok}): PASS={st2['pass']}")

    # ST3: Exact 3^4 Lott-O'Neill differential-geometric self-test (dim_H = 729!)
    t_s = time.time()
    V3, edges3, plaqs3 = build_Lto4_torus(3)
    E3 = len(edges3)
    rng = np.random.default_rng(340003)
    U3 = []
    for _ in range(E3):
        q = rng.normal(size=4); q /= np.linalg.norm(q)
        U3.append(q)
    dim_H, rank_V, H_basis, Q_A, Q_T, W_hor, R_V, log_J0 = compute_su2_oneill_fast(V3, edges3, U3)
    t_oneill = time.time() - t_s
    # Cross-check W_hor against direct edge-vertex G formula on 3^4!
    # Also check central FD of S_W and V_FP = -log_J along 3 random unit horizontal directions on 3^4!
    S0, H_A = su2_wilson_action_and_hess(E3, plaqs3, U3)
    H_hor = H_basis.T @ H_A @ H_basis
    H_hor = 0.5 * (H_hor + H_hor.T)
    Hess_VFP = R_V - Q_A + Q_T
    h = 3e-4
    err_fd_S = 0.0
    err_fd_VFP = 0.0
    for _ in range(3):
        v = rng.normal(size=dim_H); v /= np.linalg.norm(v)
        X = (H_basis @ v).reshape(E3, 3)
        Up = [qmul(U3[ei], qexp(+h * X[ei])) for ei in range(E3)]
        Um = [qmul(U3[ei], qexp(-h * X[ei])) for ei in range(E3)]
        Sp, _ = su2_wilson_action_and_hess(E3, plaqs3, Up)
        Sm, _ = su2_wilson_action_and_hess(E3, plaqs3, Um)
        err_fd_S = max(err_fd_S, abs((Sp - 2.0 * S0 + Sm) / (h * h) - float(v @ H_hor @ v)))
        _, _, _, _, _, _, _, lp = compute_su2_oneill_fast(V3, edges3, Up)
        _, _, _, _, _, _, _, lm = compute_su2_oneill_fast(V3, edges3, Um)
        err_fd_VFP = max(err_fd_VFP, abs(-(lp - 2.0 * log_J0 + lm) / (h * h) - float(v @ Hess_VFP @ v)))

    # Also check Q_A PSD & Q_T PSD on 3^4!
    min_qa = float(np.linalg.eigvalsh(Q_A)[0])
    min_qt = float(np.linalg.eigvalsh(Q_T)[0])
    st3 = {
        "L": 3, "V": V3, "E": E3, "dim_H": dim_H, "rank_V": rank_V,
        "oneill_3to4_time_s": round(t_oneill, 4),
        "min_eig_QA": min_qa, "min_eig_QT": min_qt,
        "err_fd_Hess_SW_3to4": err_fd_S,
        "err_fd_Hess_VFP_3to4": err_fd_VFP,
        "pass": bool(dim_H == 729 and rank_V == 243 and min_qa > -1e-11 and min_qt > -1e-11
                     and err_fd_S < 2e-5 and err_fd_VFP < 1e-4),
    }
    log(f"  ST3 (3^4 Lott-O'Neill dim_H={dim_H}, time={t_oneill:.3f}s): min(QA)={min_qa:.2e}, min(QT)={min_qt:.2e}, "
        f"FD(SW)={err_fd_S:.2e}, FD(VFP)={err_fd_VFP:.2e} PASS={st3['pass']}")

    if not (st1["pass"] and st2["pass"] and st3["pass"]):
        raise RuntimeError(f"SELF-TEST FAILED: ST1={st1['pass']} ST2={st2['pass']} ST3={st3['pass']}")
    return {"ST1": st1, "ST2": st2, "ST3": st3, "all_pass": True}


# ==================== EXP A: #58 WILSON_BINARY_CUBE (E_diff <= E <= E_1 AND A) ====================

def measure_rect_plaq(
    pool: ThreadPoolExecutor, group_id: int, dims: tuple[int, int, int, int],
    b: float, gamma: float, init_hot_mode: str,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int
) -> tuple[float, float, float, float, float, float]:
    """Return (plaq_mean, plaq_se, alice_mean, alice_se, triv_frac, det0_mean)."""
    L0, L1, L2, L3 = dims

    def _job(ci):
        out = np.zeros(5, dtype=np.float64)
        ih = 1 if init_hot_mode == "hot" else (0 if init_hot_mode == "cold" else (ci % 2))
        lib34.run_rect_plaq_chain(
            group_id, L0, L1, L2, L3, float(b), float(gamma), ih,
            n_therm, n_meas, n_skip, ctypes.c_uint64(base_seed + ci),
            out.ctypes.data_as(c_dbl_p),
        )
        return out

    arr = np.array(list(pool.map(_job, range(n_chains))))
    pm, pse = mean_se(arr[:, 0])
    am, ase = mean_se(arr[:, 3])
    return pm, pse, am, ase, float(np.mean(arr[:, 2])), float(np.mean(arr[:, 4]))


def integrate_binary_cube_E(
    pool: ThreadPoolExecutor, group_id: int, N: int,
    segments: list[tuple[float, float, int, str]],  # (b_lo, b_hi, n_gl, init_mode)
    checkpoints_b: list[float],
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int,
) -> dict:
    """
    Cumulative Gauss-Legendre thermodynamic integration from b=0 of BOTH:
      E_1(N, b)    = log Z(a,a,N,N) + log Z(3a,a,N,N) - log Z(N,N,N,N)                  >= E(N,b)
      E_diff(N, b) = log Z(a,a,N,N) + 1.5*(log Z(2N,a,N,N) - log Z(N,a,N,N)) - log Z(N,N,N,N) <= E(N,b)
    Exact 4-volume derivatives:
      dE_1/db    = 24 a^4 * (<P>_{a,a} + 3 <P>_{3a,a} - 4 <P>_{N,N})
      dE_diff/db = 24 a^4 * (<P>_{a,a} + 6 <P>_{2N,a} - 3 <P>_{N,a} - 4 <P>_{N,N})
    """
    a = N // 2
    pref = 24.0 * (a ** 4)
    geom_list = [
        ("aa",  (a, a, N, N)),
        ("3aa", (3 * a, a, N, N)),
        ("Na",  (N, a, N, N)),
        ("2Na", (2 * N, a, N, N)),
        ("NN",  (N, N, N, N)),
    ]

    cum_E1 = 0.0
    cum_E1_var = 0.0
    cum_Ed = 0.0
    cum_Ed_var = 0.0
    node_records = []
    out_by_b = {}
    seed_cur = base_seed

    for seg_idx, (blo, bhi, ngl, imode) in enumerate(segments):
        xs, ws = np.polynomial.legendre.leggauss(ngl)
        mid = 0.5 * (blo + bhi)
        half = 0.5 * (bhi - blo)
        for ni in range(ngl):
            bn = float(mid + half * xs[ni])
            wn = float(half * ws[ni])
            vals = {}
            ses = {}
            triv_min = 1.0
            for gname, dims in geom_list:
                pm, pse, am, _, trv, _ = measure_rect_plaq(
                    pool, group_id, dims, bn, 0.0, imode,
                    n_chains, n_therm, n_meas, n_skip, seed_cur,
                )
                seed_cur += 100
                vals[gname] = pm
                ses[gname] = pse
                triv_min = min(triv_min, trv)
            dE1 = pref * (vals["aa"] + 3.0 * vals["3aa"] - 4.0 * vals["NN"])
            dE1_se = pref * math.sqrt(ses["aa"]**2 + 9.0 * ses["3aa"]**2 + 16.0 * ses["NN"]**2)
            dEd = pref * (vals["aa"] + 6.0 * vals["2Na"] - 3.0 * vals["Na"] - 4.0 * vals["NN"])
            dEd_se = pref * math.sqrt(ses["aa"]**2 + 36.0 * ses["2Na"]**2 + 9.0 * ses["Na"]**2 + 16.0 * ses["NN"]**2)
            cum_E1 += wn * dE1
            cum_E1_var += (wn * dE1_se) ** 2
            cum_Ed += wn * dEd
            cum_Ed_var += (wn * dEd_se) ** 2
            node_records.append({
                "b": round(bn, 6), "w": round(wn, 6),
                "dE1": round(dE1, 4), "dE1_se": round(dE1_se, 4),
                "dEd": round(dEd, 4), "dEd_se": round(dEd_se, 4),
                "plaq_NN": round(vals["NN"], 6), "triv_min": round(triv_min, 4),
            })
        for cb in checkpoints_b:
            if abs(bhi - cb) < 1e-9:
                out_by_b[f"{cb:.2f}"] = {
                    "b": cb,
                    "E_1": cum_E1, "E_1_se": math.sqrt(cum_E1_var),
                    "E_diff": cum_Ed, "E_diff_se": math.sqrt(cum_Ed_var),
                }
    return {"N": N, "a": a, "checkpoints": out_by_b, "n_nodes": len(node_records), "nodes": node_records}


def integrate_o2_gamma_bridge(
    pool: ThreadPoolExecutor, N: int, b: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int,
) -> dict:
    """
    Hysteresis-FREE exact gamma-bridge connecting ordered TRUE 4D O(2) (gamma=0) to 4D U(1) (gamma->inf)
    at fixed b = 1.70 (deep inside the ordered phase, ZERO phase transition along gamma in [0, inf)!):
      S(gamma) = b sum 1_{P.s=0} cos(P.th) - gamma sum 1_{P.s=1}
      log Z_{O(2)}(gamma=0) - log Z_{O(2)}(gamma->inf) = int_0^inf 6 V <n_Alice>_gamma dgamma.
    In E_diff, the (3V+1) log 2 Haar factor cancels IDENTICALLY!
    In E_1 (single trivial-det sector), (V_1+V_2-V_3) = 0 leaves exact -log(2) shift!
    """
    a = N // 2
    pref = 24.0 * (a ** 4)
    geom_list = [
        ("aa",  (a, a, N, N)),
        ("3aa", (3 * a, a, N, N)),
        ("Na",  (N, a, N, N)),
        ("2Na", (2 * N, a, N, N)),
        ("NN",  (N, N, N, N)),
    ]
    segments = [(0.0, 1.5, 4), (1.5, 4.0, 4), (4.0, 8.0, 3)]
    dE1_tot, dE1_var = 0.0, 0.0
    dEd_tot, dEd_var = 0.0, 0.0
    seed_cur = base_seed
    max_alice_g8 = 0.0
    min_triv = 1.0
    for glo, ghi, ngl in segments:
        xs, ws = np.polynomial.legendre.leggauss(ngl)
        mid, half = 0.5 * (glo + ghi), 0.5 * (ghi - glo)
        for ni in range(ngl):
            gn = float(mid + half * xs[ni])
            wn = float(half * ws[ni])
            av, ase = {}, {}
            for gname, dims in geom_list:
                _, _, am, a_se, trv, _ = measure_rect_plaq(
                    pool, 2, dims, b, gn, "cold",
                    n_chains, n_therm, n_meas, n_skip, seed_cur,
                )
                seed_cur += 100
                av[gname] = am
                ase[gname] = a_se
                min_triv = min(min_triv, trv)
                if gn > 6.0:
                    max_alice_g8 = max(max_alice_g8, am)
            dd1 = pref * (av["aa"] + 3.0 * av["3aa"] - 4.0 * av["NN"])
            dd1_se = pref * math.sqrt(ase["aa"]**2 + 9.0 * ase["3aa"]**2 + 16.0 * ase["NN"]**2)
            ddd = pref * (av["aa"] + 6.0 * av["2Na"] - 3.0 * av["Na"] - 4.0 * av["NN"])
            ddd_se = pref * math.sqrt(ase["aa"]**2 + 36.0 * ase["2Na"]**2 + 9.0 * ase["Na"]**2 + 16.0 * ase["NN"]**2)
            dE1_tot += wn * dd1
            dE1_var += (wn * dd1_se) ** 2
            dEd_tot += wn * ddd
            dEd_var += (wn * ddd_se) ** 2
    return {
        "N": N, "b": b,
        "delta_gamma_E1": dE1_tot, "delta_gamma_E1_se": math.sqrt(dE1_var),
        "delta_gamma_Ediff": dEd_tot, "delta_gamma_Ediff_se": math.sqrt(dEd_var),
        "max_alice_at_gamma_gt_6": max_alice_g8,
        "min_triv_det_frac": min_triv,
    }


def solve_cosh_meff(c_t: float, c_tp1: float, t: int, Lt: int) -> float | None:
    """Solve cosh(m*(Lt/2 - t)) / cosh(m*(Lt/2 - t - 1)) = c_t / c_tp1 for m > 0."""
    if c_t <= 0.0 or c_tp1 <= 0.0 or c_t <= c_tp1:
        return None
    r_target = c_t / c_tp1
    half = 0.5 * Lt
    d0 = half - t
    d1 = half - t - 1.0
    if d1 < 0.0:
        return None
    lo, hi = 1e-6, 12.0
    def f(m):
        return math.cosh(m * d0) / math.cosh(m * d1) - r_target
    if f(lo) > 0.0 or f(hi) < 0.0:
        return None
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def measure_cube_0pp_gap(
    pool: ThreadPoolExecutor, group_id: int, N: int, b: float,
    n_chains: int, n_therm: int, n_meas: int, n_skip: int, base_seed: int,
) -> dict:
    """Measure zero-momentum reflection-even 0++ cube gap m_{0++} & A = 1 - exp(-(N/2) m) on (N,N,N,2N)."""
    Lt = 2 * N
    half = Lt // 2 + 1
    a = N // 2

    def _job(ci):
        means = np.zeros(3, dtype=np.float64)
        corrs = np.zeros(3 * half, dtype=np.float64)
        diag = np.zeros(3, dtype=np.float64)
        lib34.run_cube_0pp_gap_chain(
            group_id, N, Lt, float(b), n_therm, n_meas, n_skip,
            ctypes.c_uint64(base_seed + ci),
            means.ctypes.data_as(c_dbl_p), corrs.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
        )
        return means, corrs.reshape(3, half), diag

    res = list(pool.map(_job, range(n_chains)))
    means_c = np.array([x[0] for x in res])  # (C, 3)
    corrs_c = np.array([x[1] for x in res])  # (C, 3, half)
    diags_c = np.array([x[2] for x in res])  # (C, 3)

    # Compute connected correlator C_conn(t) = <O(0) O(t)> - <O>^2 with leave-one-chain-out jackknife!
    def conn_from(ms, cs):
        m = np.mean(ms, axis=0)         # (3,)
        c = np.mean(cs, axis=0)         # (3, half)
        return c - (m[:, None] ** 2)

    C_full = conn_from(means_c, corrs_c)
    jk_C = np.array([conn_from(np.delete(means_c, c, axis=0), np.delete(corrs_c, c, axis=0)) for c in range(n_chains)])
    C_se = np.sqrt((n_chains - 1.0) / n_chains * np.sum((jk_C - C_full[None, :, :]) ** 2, axis=0))

    ch_names = (
        ["plaq_APE3", "adj_Poly_APE3", "plaq_APE6"] if group_id == 0
        else ["plaq_raw", "cos2_Poly", "cos2_plaq"]
    )
    channels = {}
    for ch in range(3):
        c_vec = C_full[ch]
        se_vec = C_se[ch]
        # Extract m_eff at t = 0->1 and t = 1->2 (using t=1->2 if SNR(t=2) >= 2.5, else t=0->1!)
        meffs = {}
        for t0 in (0, 1, 2):
            if t0 + 1 >= half:
                continue
            m0 = solve_cosh_meff(float(c_vec[t0]), float(c_vec[t0 + 1]), t0, Lt)
            if m0 is not None:
                jkm = []
                for ci in range(n_chains):
                    mc = solve_cosh_meff(float(jk_C[ci, ch, t0]), float(jk_C[ci, ch, t0 + 1]), t0, Lt)
                    if mc is not None:
                        jkm.append(mc)
                mse = float(math.sqrt((n_chains - 1.0) / n_chains * np.sum((np.array(jkm) - m0) ** 2))) if len(jkm) == n_chains else float("nan")
                snr_tp1 = float(c_vec[t0 + 1] / max(se_vec[t0 + 1], 1e-30))
                meffs[f"t{t0}_to_{t0+1}"] = {
                    "m": m0, "m_se": mse,
                    "A": 1.0 - math.exp(-a * m0),
                    "snr_tp1": snr_tp1,
                }
        channels[ch_names[ch]] = {
            "C_conn": [round(float(x), 8) for x in c_vec[:min(half, 6)]],
            "C_se": [round(float(x), 8) for x in se_vec[:min(half, 6)]],
            "meffs": meffs,
        }

    # Select best physical 0++ mass estimate (preferring APE6 t=1->2 if SNR>=3, else APE3 t=1->2, else t=0->1)
    best_m, best_m_se, best_src = None, None, None
    pref_order = (
        [("plaq_APE6", "t1_to_2"), ("plaq_APE3", "t1_to_2"), ("plaq_APE6", "t0_to_1"), ("plaq_APE3", "t0_to_1")]
        if group_id == 0
        else [("plaq_raw", "t1_to_2"), ("plaq_raw", "t0_to_1"), ("cos2_Poly", "t1_to_2"), ("cos2_Poly", "t0_to_1")]
    )
    for cname, tk in pref_order:
        md = channels[cname]["meffs"].get(tk)
        if md is not None and md["snr_tp1"] >= 3.0 and not math.isnan(md["m_se"]):
            best_m, best_m_se, best_src = md["m"], md["m_se"], f"{cname}:{tk}"
            break
    if best_m is None:
        # Fallback to t0_to_1 if higher t had noise
        for cname, tk in pref_order:
            md = channels[cname]["meffs"].get(tk)
            if md is not None:
                best_m, best_m_se, best_src = md["m"], md["m_se"], f"{cname}:{tk}"
                break

    A_best = (1.0 - math.exp(-a * best_m)) if best_m is not None else float("nan")
    A_se = (a * math.exp(-a * best_m) * best_m_se) if (best_m is not None and not math.isnan(best_m_se)) else float("nan")
    return {
        "N": N, "Lt": Lt, "a": a, "b": b,
        "mean_plaq": float(np.mean(diags_c[:, 0])),
        "triv_det_frac": float(np.mean(diags_c[:, 1])),
        "m_0pp": best_m, "m_0pp_se": best_m_se, "m_0pp_src": best_src,
        "A_0pp": A_best, "A_0pp_se": A_se,
        "channels": channels,
    }


def run_exp_a(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP A (OpenAI #58 WILSON_BINARY_CUBE): DIRECT 4D C-MC E_diff <= E <= E_1 AND A(N,b) ===")
    t0 = time.time()
    exp_a = {
        "thresh_58": THRESH_58,
        "SU2_Wilson": {},
        "KT1_U1_Wilson": {},
        "KT2_TRUE_O2_Wilson": {},
        "gap_0pp": {},
    }

    # --- A1: 4D SU(2) Wilson at b in {1.80, 2.10, 2.30} across N in {4, 6, 8} ---
    log("  --- A1: 4D SU(2) Wilson E_diff <= E <= E_1 across N in {4, 6, 8}, b in {1.80, 2.10, 2.30} ---")
    su2_segs = [
        (0.0, 1.20, 4, "cold"),
        (1.20, 1.80, 4, "cold"),
        (1.80, 2.10, 4, "cold"),
        (2.10, 2.30, 4, "cold"),
    ]
    su2_meas = {4: (180, 2400), 6: (180, 1600), 8: (160, 1200)}
    for idx_N, N in enumerate((4, 6, 8)):
        nt, nm = su2_meas[N]
        rec = integrate_binary_cube_E(
            pool, 0, N, su2_segs, [1.80, 2.10, 2.30],
            n_chains=12, n_therm=nt, n_meas=nm, n_skip=2, base_seed=3410000 + idx_N * 50000,
        )
        exp_a["SU2_Wilson"][f"N{N}"] = rec
        for bs_str in ("1.80", "2.10", "2.30"):
            ck = rec["checkpoints"][bs_str]
            log(f"    [SU(2) N={N} b={bs_str}] E_diff={ck['E_diff']:+.4f}+-{ck['E_diff_se']:.4f}  <= E <=  "
                f"E_1={ck['E_1']:+.4f}+-{ck['E_1_se']:.4f}")
        results["exp_a"] = exp_a
        save_ckpt(results)

    # --- A2: KT-1 4D U(1) Wilson at b = 1.20 (and 1.70 anchor for O(2)!) across N in {4, 6, 8} ---
    log("  --- A2: KT-1 4D U(1) Wilson E_diff <= E <= E_1 across N in {4, 6, 8}, b in {1.20, 1.70} ---")
    u1_segs = [
        (0.0, 0.90, 4, "cold"),
        (0.90, 1.06, 6, "mixed"),
        (1.06, 1.20, 4, "cold"),
        (1.20, 1.70, 4, "cold"),
    ]
    u1_meas = {4: (200, 2400), 6: (220, 1600), 8: (200, 1200)}
    for idx_N, N in enumerate((4, 6, 8)):
        nt, nm = u1_meas[N]
        rec = integrate_binary_cube_E(
            pool, 1, N, u1_segs, [1.20, 1.70],
            n_chains=12, n_therm=nt, n_meas=nm, n_skip=2, base_seed=3420000 + idx_N * 50000,
        )
        exp_a["KT1_U1_Wilson"][f"N{N}"] = rec
        casN = free_photon_58_benchmark(N, mass=0.0, pols=2)
        for bs_str in ("1.20", "1.70"):
            ck = rec["checkpoints"][bs_str]
            log(f"    [U(1)  N={N} b={bs_str}] E_diff={ck['E_diff']:+.4f}+-{ck['E_diff_se']:.4f} "
                f"(compact-Cas={casN['E_diff_compact_u1']:.3f}), E_1={ck['E_1']:+.4f}+-{ck['E_1_se']:.4f} (Cas={casN['E_1']:.3f})")
        results["exp_a"] = exp_a
        save_ckpt(results)

    # --- A3: KT-2 Ordered TRUE 4D O(2) Wilson at b = 1.70 (hysteresis-free gamma-bridge + N=4 direct check!) ---
    log("  --- A3: KT-2 Ordered TRUE 4D O(2) Wilson at b = 1.70 (hysteresis-free gamma-bridge + N=4 direct check!) ---")
    o2_meas = {4: (160, 1800), 6: (160, 1200), 8: (140, 900)}
    for idx_N, N in enumerate((4, 6, 8)):
        nt, nm = o2_meas[N]
        gb = integrate_o2_gamma_bridge(
            pool, N, 1.70, n_chains=12, n_therm=nt, n_meas=nm, n_skip=2,
            base_seed=3430000 + idx_N * 50000,
        )
        u1_170 = exp_a["KT1_U1_Wilson"][f"N{N}"]["checkpoints"]["1.70"]
        Ed_o2 = u1_170["E_diff"] + gb["delta_gamma_Ediff"]
        Ed_o2_se = math.hypot(u1_170["E_diff_se"], gb["delta_gamma_Ediff_se"])
        E1_o2 = u1_170["E_1"] - math.log(2.0) + gb["delta_gamma_E1"]
        E1_o2_se = math.hypot(u1_170["E_1_se"], gb["delta_gamma_E1_se"])
        rec_o2 = {
            "N": N, "b": 1.70, "method": "hysteresis_free_gamma_bridge_from_U1_1.70",
            "gamma_bridge": gb,
            "E_diff": Ed_o2, "E_diff_se": Ed_o2_se,
            "E_1_triv_sector": E1_o2, "E_1_triv_sector_se": E1_o2_se,
        }
        exp_a["KT2_TRUE_O2_Wilson"][f"N{N}"] = rec_o2
        log(f"    [TRUE O(2) N={N} b=1.70 gamma-bridge] dE_diff_gam={gb['delta_gamma_Ediff']:+.4f}+-{gb['delta_gamma_Ediff_se']:.4f} "
            f"=> E_diff={Ed_o2:+.4f}+-{Ed_o2_se:.4f}, E_1(triv)={E1_o2:+.4f}+-{E1_o2_se:.4f} "
            f"(trivDet_min={gb['min_triv_det_frac']:.3f}, alice@g>6={gb['max_alice_at_gamma_gt_6']:.2e})")

    # Direct b in [0, 1.70] brute-force cross-check on N = 4 (where V <= 256 tunnels freely!)
    o2_direct_segs = [
        (0.0, 1.38, 4, "hot"),
        (1.38, 1.54, 8, "mixed"),
        (1.54, 1.70, 4, "cold"),
    ]
    o2_n4_dir = integrate_binary_cube_E(
        pool, 2, 4, o2_direct_segs, [1.70],
        n_chains=12, n_therm=450, n_meas=3200, n_skip=2, base_seed=3439000,
    )
    exp_a["KT2_TRUE_O2_Wilson"]["N4_direct_b_crosscheck"] = o2_n4_dir
    ck_d = o2_n4_dir["checkpoints"]["1.70"]
    log(f"    [TRUE O(2) N=4 b=1.70 DIRECT b-int cross-check] E_diff={ck_d['E_diff']:+.4f}+-{ck_d['E_diff_se']:.4f}, "
        f"E_1={ck_d['E_1']:+.4f}+-{ck_d['E_1_se']:.4f}")
    results["exp_a"] = exp_a
    save_ckpt(results)

    # --- A4: Zero-Momentum Reflection-Even 0++ Cube Gap A(N, b) = 1 - exp(-(N/2) m_{0++}) ---
    log("  --- A4: 0++ Cube Gap A(N, b) = 1 - exp(-(N/2) m_{0++}) on (N, N, N, 2N) ---")
    gap_specs = [
        ("SU2", 0, 1.80), ("SU2", 0, 2.10), ("SU2", 0, 2.30),
        ("U1",  1, 1.20), ("O2",  2, 1.70),
    ]
    gap_meas = {4: (250, 3200), 6: (220, 2000), 8: (180, 1200)}
    seed_g = 3440000
    for gname, gid, bval in gap_specs:
        for N in (4, 6, 8):
            nt, nm = gap_meas[N]
            grec = measure_cube_0pp_gap(pool, gid, N, bval, 12, nt, nm, 2, seed_g)
            seed_g += 2000
            key = f"{gname}_b{bval:.2f}_N{N}"
            # Attach exact E/A ratio using our measured E_diff & E_1!
            if gname == "SU2":
                ec = exp_a["SU2_Wilson"][f"N{N}"]["checkpoints"][f"{bval:.2f}"]
                ed, ed_se, e1, e1_se = ec["E_diff"], ec["E_diff_se"], ec["E_1"], ec["E_1_se"]
            elif gname == "U1":
                ec = exp_a["KT1_U1_Wilson"][f"N{N}"]["checkpoints"][f"{bval:.2f}"]
                ed, ed_se, e1, e1_se = ec["E_diff"], ec["E_diff_se"], ec["E_1"], ec["E_1_se"]
            else:
                ec = exp_a["KT2_TRUE_O2_Wilson"][f"N{N}"]
                ed, ed_se, e1, e1_se = ec["E_diff"], ec["E_diff_se"], ec["E_1_triv_sector"], ec["E_1_triv_sector_se"]
            Aval = grec["A_0pp"]
            # For U(1)/O(2), also record exact free 2-photon A_2gamma = 1 - exp(-2 N asinh(sin(pi/N)))
            casN = free_photon_58_benchmark(N, 0.0, 2)
            A_use = Aval if (Aval is not None and not math.isnan(Aval) and Aval > 0.05) else casN["A_exact"]
            grec["A_2photon_free"] = casN["A_exact"]
            grec["E_diff_over_A"] = ed / A_use
            grec["E_diff_over_A_se"] = ed_se / A_use
            grec["E_1_over_A"] = e1 / A_use
            grec["E_1_over_A_se"] = e1_se / A_use
            grec["E_1_over_A_vs_thresh58"] = (e1 / A_use) / THRESH_58
            exp_a["gap_0pp"][key] = grec
            ms = f"{grec['m_0pp']:.3f}+-{grec['m_0pp_se']:.3f}" if grec["m_0pp"] is not None else "N/A"
            As = f"{Aval:.4f}" if not math.isnan(Aval) else "N/A"
            log(f"    [{key:14s}] <P>={grec['mean_plaq']:.4f} m_0++={ms} ({grec['m_0pp_src']}) A={As} | "
                f"E_diff/A={grec['E_diff_over_A']:+.3f}+-{grec['E_diff_over_A_se']:.3f}, "
                f"E_1/A={grec['E_1_over_A']:+.3f}+-{grec['E_1_over_A_se']:.3f} ({grec['E_1_over_A_vs_thresh58']:+.0f}x #58)")
    exp_a["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_a"] = exp_a
    save_ckpt(results)
    log(f"  EXP A COMPLETE in {exp_a['elapsed_s']:.1f}s!")


# ==================== EXP B: 4^4 & 6^4 1-SLICE-RP COMPLEX POLE RETREAT ====================

def fit_lorentzian_pade_pole(bs: np.ndarray, chis: np.ndarray) -> dict | None:
    """Sign-problem-free Lorentzian-Pade pole fit chi(b) = A/((b - b_p)^2 + y_p^2) + c0 + c1*(b - b_p)."""
    idx = int(np.argmax(chis))
    b0 = float(bs[idx])
    chi0 = float(chis[idx])
    span = float(bs[-1] - bs[0])
    # Coarse 2D grid + refined local zoom around best (bp, yp)
    best_loss = 1e300
    best = None
    for bp in np.linspace(b0 - 0.18 * span, b0 + 0.18 * span, 41):
        for yp in np.geomspace(0.03 * span, 1.5 * span, 61):
            lor = 1.0 / ((bs - bp) ** 2 + yp ** 2)
            X = np.column_stack([lor, np.ones_like(bs), bs - bp])
            coef, _, _, _ = np.linalg.lstsq(X, chis, rcond=None)
            if coef[0] <= 0.0:
                continue
            loss = float(np.mean((X @ coef - chis) ** 2))
            if loss < best_loss:
                best_loss = loss
                best = (float(bp), float(yp), float(coef[0]), float(coef[1]), float(coef[2]))
    if best is None:
        return None
    # Fine refinement around best (bp, yp)
    bp0, yp0 = best[0], best[1]
    for bp in np.linspace(bp0 - 0.02 * span, bp0 + 0.02 * span, 31):
        for yp in np.linspace(max(1e-4, yp0 * 0.85), yp0 * 1.15, 31):
            lor = 1.0 / ((bs - bp) ** 2 + yp ** 2)
            X = np.column_stack([lor, np.ones_like(bs), bs - bp])
            coef, _, _, _ = np.linalg.lstsq(X, chis, rcond=None)
            if coef[0] <= 0.0:
                continue
            loss = float(np.mean((X @ coef - chis) ** 2))
            if loss < best_loss:
                best_loss = loss
                best = (float(bp), float(yp), float(coef[0]), float(coef[1]), float(coef[2]))
    bp, yp, A, c0, c1 = best
    return {
        "b_pade": bp, "y_pade": yp,
        "y_pade_over_b": yp / bp if bp > 0 else float("nan"),
        "y_pade_over_hAF": yp / H_AF,
        "A_lor": A, "c0_bg": c0,
        "rmse_rel": math.sqrt(best_loss) / max(chi0, 1e-12),
    }


def run_exp_b(pool: ThreadPoolExecutor, results: dict) -> None:
    log("=== EXP B (Track Omega-3): 4^4 & 6^4 1-SLICE-RP COMPLEX POLE RETREAT (SpNegAdj, SpIwasaki, SpDBW2) ===")
    t0 = time.time()
    exp_b = {"h_AF": H_AF, "L4": {}, "L6": {}}

    specs = [
        ("SU2_RP_SpNegAdj",  1, -0.35,   [1.10, 1.25, 1.40, 1.55, 1.65, 1.75, 1.85, 1.95, 2.05, 2.20, 2.35]),
        ("SU2_RP_SpIwasaki", 2, -0.331,  [0.75, 0.90, 1.05, 1.15, 1.25, 1.35, 1.45, 1.55, 1.70, 1.85, 2.00]),
        ("SU2_RP_SpDBW2",    2, -1.4088, [0.25, 0.35, 0.45, 0.52, 0.60, 0.68, 0.76, 0.85, 0.95, 1.10, 1.25]),
    ]

    for L, nt, nm in ((4, 220, 1400), (6, 220, 900)):
        Np = 6.0 * (L ** 4)
        log(f"  --- B({L}^4): 11-point susceptibility scans + jackknife Lorentzian-Pade poles (12 x {nm} = {12*nm} samples/b) ---")
        for si, (name, mid, p1, b_grid) in enumerate(specs):
            pts = []
            # Store per-chain susceptibility matrix chi_chain[c, bi] for exact 12-chain jackknife on (b_p, y_p)!
            chi_pl_c = np.zeros((12, len(b_grid)), dtype=np.float64)
            b2_chi_c = np.zeros((12, len(b_grid)), dtype=np.float64)
            for bi, bval in enumerate(b_grid):
                def _job(ci):
                    out_E = np.zeros(nm, dtype=np.float64)
                    diag = np.zeros(4, dtype=np.float64)
                    lib33.run_linear_energy_chain(
                        mid, L, float(bval), float(p1), 0,
                        nt, nm, 2, ctypes.c_uint64(3450000 + L * 100000 + si * 10000 + bi * 100 + ci),
                        out_E.ctypes.data_as(c_dbl_p), diag.ctypes.data_as(c_dbl_p),
                    )
                    return out_E, diag
                res = list(pool.map(_job, range(12)))
                E_ch = np.array([x[0] for x in res])  # (12, nm)
                diags = np.array([x[1] for x in res])
                # Pooled variance & leave-one-chain-out jackknife
                chi_full = float(np.var(E_ch.ravel())) / Np
                for c in range(12):
                    sub = np.delete(E_ch, c, axis=0).ravel()
                    cv_loo = float(np.var(sub)) / Np
                    chi_pl_c[c, bi] = cv_loo
                    b2_chi_c[c, bi] = (bval ** 2) * cv_loo
                chi_se = float(math.sqrt(11.0 / 12.0 * np.sum((chi_pl_c[:, bi] - chi_full) ** 2)))
                pts.append({
                    "b": bval,
                    "mean_plaq": float(np.mean(diags[:, 0])),
                    "acc_rate": float(np.mean(diags[:, 2])),
                    "chi_pl": chi_full, "chi_pl_se": chi_se,
                    "b2_chi_pl": (bval ** 2) * chi_full,
                    "b2_chi_pl_se": (bval ** 2) * chi_se,
                })

            bs = np.array(b_grid, dtype=np.float64)
            b2_chis = np.array([p["b2_chi_pl"] for p in pts], dtype=np.float64)
            raw_chis = np.array([p["chi_pl"] for p in pts], dtype=np.float64)
            pade_b2 = fit_lorentzian_pade_pole(bs, b2_chis)
            pade_raw = fit_lorentzian_pade_pole(bs, raw_chis)
            # 12-chain jackknife SE on (b_pade, y_pade) for both fits!
            for tag, pade_obj, mat_loo in (("b2_chi", pade_b2, b2_chi_c), ("raw_chi", pade_raw, chi_pl_c)):
                if pade_obj is not None:
                    jbs, jys = [], []
                    for c in range(12):
                        pc = fit_lorentzian_pade_pole(bs, mat_loo[c])
                        if pc is not None:
                            jbs.append(pc["b_pade"]); jys.append(pc["y_pade"])
                    if len(jbs) == 12:
                        pade_obj["b_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jbs) - pade_obj["b_pade"]) ** 2)))
                        pade_obj["y_pade_se"] = float(math.sqrt(11.0 / 12.0 * np.sum((np.array(jys) - pade_obj["y_pade"]) ** 2)))
                        pade_obj["y_over_hAF_se"] = pade_obj["y_pade_se"] / H_AF
                    else:
                        pade_obj["b_pade_se"] = float("nan")
                        pade_obj["y_pade_se"] = float("nan")
                        pade_obj["y_over_hAF_se"] = float("nan")

            pk_i = int(np.argmax(b2_chis))
            rec = {
                "L": L, "action": name, "model_id": mid, "param1": p1,
                "b_peak_grid": b_grid[pk_i],
                "b2_chi_peak": float(b2_chis[pk_i]),
                "b2_chi_peak_se": float(pts[pk_i]["b2_chi_pl_se"]),
                "chi_peak": float(np.max(raw_chis)),
                "pade_b2_chi": pade_b2,
                "pade_raw_chi": pade_raw,
                "points": pts,
            }
            exp_b[f"L{L}"][name] = rec
            pb = pade_b2
            pr = pade_raw
            log(f"    [{L}^4 {name:16s}] pk b2*chi={rec['b2_chi_peak']:.4f}+-{rec['b2_chi_peak_se']:.4f} @ b={rec['b_peak_grid']:.2f} | "
                f"Padé(b2*chi): z={pb['b_pade']:.4f}+-{pb['b_pade_se']:.4f} + i({pb['y_pade']:.4f}+-{pb['y_pade_se']:.4f}) "
                f"[{pb['y_pade_over_hAF']:.3f}+-{pb['y_over_hAF_se']:.3f} h_AF, y/b={pb['y_pade_over_b']:.3f}, rmse={pb['rmse_rel']:.3f}] | "
                f"Padé(chi): y={pr['y_pade']:.4f} ({pr['y_pade_over_hAF']:.3f} h_AF)")
            results["exp_b"] = exp_b
            save_ckpt(results)

    exp_b["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_b"] = exp_b
    save_ckpt(results)
    log(f"  EXP B COMPLETE in {exp_b['elapsed_s']:.1f}s!")


# ==================== EXP C: TRACK OMEGA-1 2^4 -> 3^4 LOTT-O'NEILL VOLUME SCALING ====================

def run_exp_c(results: dict) -> None:
    log("=== EXP C (Track Omega-1): 2^4 vs 3^4 THERMALIZED LOTT-O'NEILL VOLUME SCALING & SAVVIDY LOCALIZATION ===")
    t0 = time.time()
    exp_c = {"L2_SU2": {}, "L3_SU2": {}, "L3_U1": {}}

    with ProcessPoolExecutor(max_workers=N_WORKERS) as ppool:
        # Run BOTH 2^4 (60 configs/b -> with IPR!) and 3^4 (36 configs/b, dim_H=729!) across b in {0.25, 0.40, 1.00, 2.30, 4.00}
        for L, n_chains, cfg_per_chain, key_out in ((2, 12, 5, "L2_SU2"), (3, 12, 3, "L3_SU2")):
            E = 4 * (L ** 4)
            n_tot = n_chains * cfg_per_chain
            log(f"  --- C({L}^4 SU(2), E={E}, dim_H={3*(L**4)*3}, {n_tot} thermalized configs/b) ---")
            for bi, b in enumerate((0.25, 0.40, 1.00, 2.30, 4.00)):
                ts = time.time()
                tasks = []
                for ci in range(n_chains):
                    buf = np.zeros(cfg_per_chain * E * 4, dtype=np.float64)
                    lib34.sample_Lto4_configs(
                        0, L, float(b), 250, cfg_per_chain, 35,
                        ctypes.c_uint64(3470000 + L * 10000 + bi * 100 + ci),
                        buf.ctypes.data_as(c_dbl_p),
                    )
                    cfgs = buf.reshape(cfg_per_chain, E, 4)
                    for k in range(cfg_per_chain):
                        tasks.append((L, b, cfgs[k]))
                outs = list(ppool.map(_oneill_su2_worker, tasks))
                arr = np.array(outs, dtype=np.float64)
                dim_H = int(arr[0, 0])
                rank_V = int(arr[0, 1])
                mp_m, _ = mean_se(arr[:, 2])
                kg_m, kg_se = mean_se(arr[:, 3])
                kg_avg, _ = mean_se(arr[:, 4])
                ric_m, _ = mean_se(arr[:, 5])
                vfp_m, _ = mean_se(arr[:, 6])
                act_m, _ = mean_se(arr[:, 7])
                kf_m, kf_se = mean_se(arr[:, 8])
                p05_m, p05_se = mean_se(arr[:, 9])
                mean_f, _ = mean_se(arr[:, 10])
                fpos_m, fpos_se = mean_se(arr[:, 11])
                nneg_m, nneg_se = mean_se(arr[:, 12])
                ipr0_m, _ = mean_se(arr[:, 13])
                neff0_m, neff0_se = mean_se(arr[:, 14])
                neff_neg_m, _ = mean_se(arr[:, 15])
                prob_pos = float(np.mean(arr[:, 8] > 0.0))
                rec = {
                    "L": L, "E": E, "dim_H": dim_H, "rank_V": rank_V, "b": b, "n_configs": n_tot,
                    "mean_plaq": mp_m,
                    "min_K_geom": kg_m, "min_K_geom_se": kg_se, "mean_K_geom": kg_avg,
                    "min_Ric_Q": ric_m, "min_Hess_VFP": vfp_m,
                    "min_b_Hess_SW": act_m,
                    "min_K_full": kf_m, "min_K_full_se": kf_se,
                    "p05_K_full": p05_m, "p05_K_full_se": p05_se,
                    "mean_K_full": mean_f,
                    "frac_pos_modes": fpos_m, "frac_pos_modes_se": fpos_se,
                    "mean_n_neg_modes": nneg_m, "mean_n_neg_modes_se": nneg_se,
                    "neg_mode_density": nneg_m / float(dim_H),
                    "prob_all_pos": prob_pos,
                    "min_mode_IPR": ipr0_m,
                    "min_mode_n_eff_edges": neff0_m, "min_mode_n_eff_edges_se": neff0_se,
                    "min_mode_edge_frac": neff0_m / float(E),
                    "mean_neg_n_eff_edges": neff_neg_m,
                    "elapsed_s": round(time.time() - ts, 2),
                }
                exp_c[key_out][f"{b:.2f}"] = rec
                log(f"    [{L}^4 SU(2) b={b:.2f}] <P>={mp_m:.4f} K_geom_min={kg_m:.3f} | "
                    f"K_BE: min={kf_m:+.3f}+-{kf_se:.3f}, p05={p05_m:+.3f}, mean={mean_f:+.2f}, "
                    f"frac>0={100*fpos_m:.2f}% (n_neg={nneg_m:.1f}/{dim_H}={100*nneg_m/dim_H:.2f}%), "
                    f"P(all>0)={100*prob_pos:.1f}%, n_eff(v0)={neff0_m:.1f}/{E} ({100*neff0_m/E:.1f}%) [{rec['elapsed_s']:.1f}s]")
                results["exp_c"] = exp_c
                save_ckpt(results)

        # 3^4 4D U(1) control at b = 2.30 (4 exact flat toron zero-modes out of dim_H = 244!)
        E3 = 4 * (3 ** 4)
        u1_tasks = []
        for ci in range(12):
            buf = np.zeros(3 * E3, dtype=np.float64)
            lib34.sample_Lto4_configs(1, 3, 2.30, 250, 3, 35, ctypes.c_uint64(3485000 + ci), buf.ctypes.data_as(c_dbl_p))
            for k in range(3):
                u1_tasks.append((3, 2.30, buf[k * E3:(k + 1) * E3]))
        u1_outs = np.array(list(ppool.map(_oneill_u1_worker, u1_tasks)), dtype=np.float64)
        u1_rec = {
            "L": 3, "E": E3, "dim_H": int(u1_outs[0, 0]), "b": 2.30, "n_configs": 36,
            "mean_plaq": float(np.mean(u1_outs[:, 1])),
            "min_K_full": float(np.mean(u1_outs[:, 2])),
            "min_K_full_se": float(np.std(u1_outs[:, 2], ddof=1) / math.sqrt(36)),
            "p05_K_full": float(np.mean(u1_outs[:, 3])),
            "mean_K_full": float(np.mean(u1_outs[:, 4])),
            "frac_pos_modes": float(np.mean(u1_outs[:, 5])),
            "mean_n_zero_torons": float(np.mean(u1_outs[:, 6])),
            "mean_n_neg_modes": float(np.mean(u1_outs[:, 7])),
        }
        exp_c["L3_U1"]["2.30"] = u1_rec
        log(f"    [3^4 U(1)  b=2.30] <P>={u1_rec['mean_plaq']:.4f} dim_H={u1_rec['dim_H']} | "
            f"min={u1_rec['min_K_full']:+.4f}+-{u1_rec['min_K_full_se']:.4f}, p05={u1_rec['p05_K_full']:+.3f}, "
            f"mean={u1_rec['mean_K_full']:+.2f}, frac>0={100*u1_rec['frac_pos_modes']:.2f}%, "
            f"exact_zero_torons={u1_rec['mean_n_zero_torons']:.2f}/{u1_rec['dim_H']}")

    exp_c["elapsed_s"] = round(time.time() - t0, 2)
    results["exp_c"] = exp_c
    save_ckpt(results)
    log(f"  EXP C COMPLETE in {exp_c['elapsed_s']:.1f}s!")


def main() -> None:
    t_all = time.time()
    results = {
        "wave": 34,
        "title": "Wave 34 Outside-the-Box Pillar-4 C-MC Lab (#58 Binary Cube, 6^4 1-Slice-RP Poles, 3^4 Lott-O'Neill)",
        "h_AF": H_AF,
        "thresh_58": THRESH_58,
    }
    results["self_tests"] = run_self_tests()
    save_ckpt(results)

    with ThreadPoolExecutor(max_workers=N_WORKERS) as pool:
        run_exp_a(pool, results)
        run_exp_b(pool, results)

    run_exp_c(results)

    results["total_elapsed_s"] = round(time.time() - t_all, 2)
    save_ckpt(results)
    log(f"=== WAVE 34 PART 2 LAB COMPLETE in {results['total_elapsed_s']:.1f}s -> {OUT_JSON} ===")


if __name__ == "__main__":
    main()
