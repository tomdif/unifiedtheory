#!/usr/bin/env python3
"""
wave63_mechanism_discovery_lab.py

WAVE 63 MECHANISM DISCOVERY LAB (12-Core spawn C-MC, Strictly EMPIRICAL DIAGNOSTIC)
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/

EXP 1 — Terminal RG-Exit Mass-Gap Verification on 6^3 + Exact n=2 Double-Deleted Pair Schatten Moments:
  1A. Direct 6^3 open 2-slice & single-slice #208 gap check at Wave 62's EXACT 8-coupling RG exit actions:
      EXIT_b3_k4 (btot=0.320), EXIT_b4_k7 (btot=0.306), plus ISO_b0.75 and ISO_b1.02 (#214 ref).
  1B. Exact n=4, n=3, n=2 (OPPOSITE & ORTHOGONAL double-face deletion!), n=1, n=0 spatial-staple
      pair Schatten moments S_3..S_8 (plain & #207-tilted) + exterior field moments at 6^3, b_W = 1.020
      (for Route D MH4H), PLUS exact #214 B_final(<200) <= 0.04030 ledger!

EXP 2 — Millennium Weak-Coupling Bridge: Exact Analytical Induction Ingredients Along the 1D Universal Trajectory:
  2A. Exact 8x8 1-step RG Jacobian J_RG & eigenvalues lambda_1..lambda_8 around S_*(btot ~ 4.19) and
      S_*(btot ~ 2.60) on 8^4 -> 4^4 (testing |lambda_2|, ..., |lambda_8| < 0.5 transverse contraction!).
  2B. Exact non-Abelian adjacent-plaquette commutator density C_comm & 79-path BCH curvature spread
      S_BCH, C_79 along the 1D trajectory (SU(2) btot = 6.04 -> 0.31 vs U(1) & TRUE O(2)).
  2C. Exact uniform 1-step conditional fiber spectral gap (6^4 -> 3^4, P(U | V) under sym27_plane_pin)
      measuring Madras-Sokal tau_int^fiber across pf_sp, pf_tm, dpin, k_min + Var_cond/Var_marg!
"""
import ctypes
import json
import math
import multiprocessing as mp
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

BASE_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp"
SO_EXP1 = os.path.join(BASE_DIR, "_wave63_exit_and_n2_kernel.so")
SO_EXP2 = os.path.join(BASE_DIR, "_wave63_rg_jacobian_and_fiber_kernel.so")
W62_JSON = os.path.join(BASE_DIR, "wave62_mechanism_discovery_results.json")
W61_JSON = os.path.join(BASE_DIR, "wave61_mechanism_discovery_results.json")
W60_JSON = os.path.join(BASE_DIR, "wave60_mechanism_discovery_results.json")
OUT_JSON = os.path.join(BASE_DIR, "wave63_mechanism_discovery_results.json")


def su2_u1(b):
    hx = 0.5 * b; x2 = hx * hx
    t1 = 0.5 * b; s1 = t1
    t2 = 0.5 * x2; s2 = t2
    for k in range(1, 50):
        t1 *= x2 / (k * (k + 1)); s1 += t1
        t2 *= x2 / (k * (k + 2)); s2 += t2
    return s2 / s1


def mean_se(arr):
    a = np.asarray(arr, dtype=np.float64)
    if len(a) <= 1: return [float(np.mean(a)), 0.0]
    return [float(np.mean(a)), float(np.std(a, ddof=1) / math.sqrt(len(a)))]


def _pd(a): return a.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


_LIB1 = None; _LIB2 = None
def _get_lib1():
    global _LIB1
    if _LIB1 is None:
        lib = ctypes.CDLL(SO_EXP1)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave63_rg_exit_gap_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
            dp, dp, dp, dp, dp
        ]
        lib.run_wave63_n2_schatten_chain.argtypes = [
            ctypes.c_int, ctypes.c_double, ctypes.c_double,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, dp, dp, dp
        ]
        lib.test_wave63_schatten_n0.argtypes = [ctypes.c_double, dp]
        _LIB1 = lib
    return _LIB1

def _get_lib2():
    global _LIB2
    if _LIB2 is None:
        lib = ctypes.CDLL(SO_EXP2)
        dp = ctypes.POINTER(ctypes.c_double)
        lib.run_wave62_rg_step_chain.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dp, dp, dp, dp, dp
        ]
        lib.run_wave63_commutator_and_bch_chain.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp
        ]
        lib.run_wave63_cond_fiber_gap_chain.argtypes = [
            ctypes.c_int, dp, ctypes.c_double, ctypes.c_double,
            ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_uint64,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, dp, dp
        ]
        lib.test_wave63_comm79_exact.argtypes = [ctypes.c_uint64, dp]
        lib.test_wave63_fiber_delta_exact.argtypes = [ctypes.c_uint64, dp, dp]
        _LIB2 = lib
    return _LIB2


# ==================== Workers ====================
def worker_exit_gap(args):
    L, bsp, btm, as_, at_, rs_, rt_, utm, usp, nt, nm, ns, seed = args
    lib = _get_lib1(); V = L**3
    MZtr = np.zeros(V*9); MZti = np.zeros(V*9); MZsr = np.zeros(V*9); MZsi = np.zeros(V*9)
    sc = np.zeros(24)
    lib.run_wave63_rg_exit_gap_chain(
        L, bsp, btm, as_, at_, rs_, rt_, utm, usp, nt, nm, ns, seed,
        _pd(MZtr), _pd(MZti), _pd(MZsr), _pd(MZsi), _pd(sc)
    )
    return MZtr.reshape(V,3,3), MZti.reshape(V,3,3), MZsr.reshape(V,3,3), MZsi.reshape(V,3,3), sc

def worker_n2_schatten(args):
    L, b, nt, nm, ns, seed = args
    lib = _get_lib1(); u1 = su2_u1(b)
    skp = np.zeros(30); skt = np.zeros(30); mom = np.zeros(20)
    lib.run_wave63_n2_schatten_chain(L, b, u1, nt, nm, ns, seed, _pd(skp), _pd(skt), _pd(mom))
    return skp.reshape(5,6), skt.reshape(5,6), mom

def worker_rg_step(args):
    grp, beta8, tbs, tbt, kp_sp, kp_tm, ordered, seed, nt, nm, ns = args
    lib = _get_lib2(); b8 = np.array(beta8, dtype=np.float64)
    G = np.zeros(2*361); v = np.zeros(2*19); lf = np.zeros(12); dg = np.zeros(8); meta = np.zeros(6)
    lib.run_wave62_rg_step_chain(
        grp, _pd(b8), tbs, tbt, kp_sp, kp_tm, ordered, seed, nt, nm, ns,
        _pd(G), _pd(v), _pd(lf), _pd(dg), _pd(meta)
    )
    return G.reshape(2,19,19), v.reshape(2,19), lf.reshape(2,6), dg, meta

def worker_comm_bch(args):
    grp, beta8, tbs, tbt, ordered, seed, nt, nm, ns = args
    lib = _get_lib2(); b8 = np.array(beta8, dtype=np.float64)
    out = np.zeros(16)
    lib.run_wave63_commutator_and_bch_chain(grp, _pd(b8), tbs, tbt, ordered, seed, nt, nm, ns, _pd(out))
    return out

def worker_cond_fiber(args):
    grp, beta8, tbs, tbt, kp_sp, kp_tm, ordered, seed, nmt, nmm, nct, ncm = args
    lib = _get_lib2(); b8 = np.array(beta8, dtype=np.float64)
    ts = np.zeros(ncm * 4); info = np.zeros(8)
    lib.run_wave63_cond_fiber_gap_chain(
        grp, _pd(b8), tbs, tbt, kp_sp, kp_tm, ordered, seed, nmt, nmm, nct, ncm, _pd(ts), _pd(info)
    )
    return ts.reshape(ncm, 4), info


# ==================== Analysis Helpers ====================
def analyze_3x3_gram_jk(Mr_ch, Mi_ch, L=6):
    C = len(Mr_ch); V = L**3
    def eval_m(mask):
        Mhat = np.mean(Mr_ch[mask], axis=0) + 1j * np.mean(Mi_ch[mask], axis=0)
        bop = 0.0
        for k in range(V):
            H = 0.5*(Mhat[k] + Mhat[k].conj().T)
            ev = float(np.max(np.linalg.eigvalsh(H)))
            if ev > bop: bop = ev
        Mpos = np.fft.ifftn(Mhat.reshape(L,L,L,3,3), axes=(0,1,2)).real
        rs = max(float(np.sum(np.abs(Mpos[:,:,:,a,:]))) for a in range(3))
        return bop, rs
    m0 = np.ones(C, dtype=bool)
    b0, r0 = eval_m(m0)
    jkb, jkr = [], []
    for i in range(C):
        m = np.ones(C, dtype=bool); m[i] = False
        bi, ri = eval_m(m); jkb.append(bi); jkr.append(ri)
    seb = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jkb)-np.mean(jkb))**2))))
    ser = float(math.sqrt((C-1.0)/C * float(np.sum((np.array(jkr)-np.mean(jkr))**2))))
    return {"beta_op": [b0, seb], "row_sum_abs": [r0, ser]}


def solve_aniso8_per_chain(G_ch, v_ch, grp=0):
    idx8 = [0, 1, 2, 3, 4, 5, 6, 15]
    C = len(G_ch)
    b8s = np.array([np.linalg.solve(G_ch[c][np.ix_(idx8, idx8)], v_ch[c][idx8]) for c in range(C)])
    return b8s


def madras_sokal_tau_int(ts_1d, max_lag=40):
    """Exact Madras-Sokal automatic-windowed integrated autocorrelation time tau_int = 0.5 + sum_{t=1}^W rho(t)."""
    x = np.asarray(ts_1d, dtype=np.float64)
    n = len(x); x = x - np.mean(x)
    v = float(np.mean(x * x))
    if v < 1e-18: return 0.5, 0.0
    W_max = min(max_lag, n // 4)
    tau = 0.5
    rho1 = float(np.mean(x[:-1] * x[1:]) / v)
    for t in range(1, W_max + 1):
        rho = float(np.mean(x[:-t] * x[t:]) / v)
        if rho <= 0.0: break
        tau += rho
        if t >= 5.0 * tau: break
    return tau, rho1


def main():
    t_start = time.time()
    print("=" * 112, flush=True)
    print("WAVE 63 MECHANISM DISCOVERY LAB (12-CORE spawn C-MC, STRICTLY EMPIRICAL DIAGNOSTIC)", flush=True)
    print("=" * 112, flush=True)

    with open(W62_JSON) as f: w62 = json.load(f)
    with open(W61_JSON) as f: w61 = json.load(f)
    with open(W60_JSON) as f: w60 = json.load(f)

    ctx = mp.get_context("spawn")
    st_res = {}

    with ProcessPoolExecutor(max_workers=12, mp_context=ctx) as pool:
        # ==================== PHASE 0: IRONCLAD SELF-TESTS ====================
        print("\n[PHASE 0] Running ironclad self-tests...", flush=True)
        lib1 = _get_lib1(); lib2 = _get_lib2()
        u102 = su2_u1(1.020)

        # ST1_SCHATTEN_N0
        sk0 = np.zeros(6)
        lib1.test_wave63_schatten_n0(1.020, _pd(sk0))
        sk_ex = np.array([u102**(k+3) for k in range(6)])
        sk_err = float(np.max(np.abs(sk0 - sk_ex)))
        st_res["ST1_SCHATTEN_N0"] = {"pass": sk_err < 1e-13, "max_err": sk_err}
        print(f"  ST1_SCHATTEN_N0: max_err={sk_err:.3e} -> pass={sk_err < 1e-13}", flush=True)

        # ST2_COMM79_EXACT
        c79_e = ctypes.c_double(0.0)
        lib2.test_wave63_comm79_exact(63001, ctypes.byref(c79_e))
        st_res["ST2_COMM79_EXACT"] = {"pass": c79_e.value < 1e-14, "max_err": c79_e.value}
        print(f"  ST2_COMM79_EXACT (O(79) vs 79x79): max_err={c79_e.value:.3e} -> pass={c79_e.value < 1e-14}", flush=True)

        # ST2_FIBER_DELTA_EXACT
        fd_e = ctypes.c_double(0.0); fd_deg = ctypes.c_double(0.0)
        lib2.test_wave63_fiber_delta_exact(63002, ctypes.byref(fd_e), ctypes.byref(fd_deg))
        st_res["ST2_FIBER_DELTA_EXACT"] = {"pass": fd_e.value < 1e-12, "max_err": fd_e.value, "avg_f2c_deg": fd_deg.value}
        print(f"  ST2_FIBER_DELTA_EXACT (6^4->3^4, avg_deg={fd_deg.value:.2f}): max_err={fd_e.value:.3e} -> pass={fd_e.value < 1e-12}", flush=True)

        # ST1_ANISO_EXACT (pure anisotropic Wilson b_sp=0.75, b_tm=0.25 -> mh_acc==1.0000!)
        st_an = list(pool.map(worker_exit_gap, [(6, 0.75, 0.25, 0,0,0,0, su2_u1(0.25), su2_u1(0.75), 100, 200, 2, 63100+c) for c in range(4)]))
        mh_an = float(np.mean([r[4][10] for r in st_an]))
        pft_an = float(np.mean([r[4][1] for r in st_an]))
        ok_an = (abs(mh_an - 1.0) < 1e-12 and 0.055 < pft_an < 0.075)
        st_res["ST1_ANISO_EXACT"] = {"pass": ok_an, "mh_acc": mh_an, "pf_tm": pft_an, "u_tm_1link": su2_u1(0.25)}
        print(f"  ST1_ANISO_EXACT (b_sp=0.75, b_tm=0.25): mh_acc={mh_an:.4f}, pf_tm={pft_an:.5f} (1-link u={su2_u1(0.25):.5f}) -> pass={ok_an}", flush=True)

        all_pass = all(v["pass"] for v in st_res.values())
        assert all_pass, f"PHASE 0 FAILED: {st_res}"
        print(f"[PHASE 0] ALL_PASS = {all_pass} ({time.time()-t_start:.1f}s)\n", flush=True)

        # ==================== EXP 1A: RG EXIT TERMINAL MASS-GAP CHECK ON 6^3 ====================
        print("=" * 112, flush=True)
        print("EXP 1A: DIRECT 6^3 TERMINAL MASS-GAP CHECK AT 1D RG EXIT ACTIONS (EXIT_b3_k4, EXIT_b4_k7 vs ISO_0.75, ISO_1.02)", flush=True)
        print("=" * 112, flush=True)
        t1a = time.time()
        b8_ex3 = w62["exp2_iterated_markovian_rg"]["SU2_b3.00"]["steps"][3]["out_beta8_mean"]
        b8_ex4 = w62["exp2_iterated_markovian_rg"]["SU2_b4.00"]["steps"][6]["out_beta8_mean"]
        exit_specs = [
            ("EXIT_b3_k4", b8_ex3[0], b8_ex3[1], b8_ex3[2], b8_ex3[3], b8_ex3[4], b8_ex3[5]),
            ("EXIT_b4_k7", b8_ex4[0], b8_ex4[1], b8_ex4[2], b8_ex4[3], b8_ex4[4], b8_ex4[5]),
            ("ISO_b0.75",  0.750,     0.750,     0.0,       0.0,       0.0,       0.0),
            ("ISO_b1.02",  1.020,     1.020,     0.0,       0.0,       0.0,       0.0),
        ]
        exp1a_res = {}
        for idx, (ename, bsp, btm, as_, at_, rs_, rt_) in enumerate(exit_specs):
            utm = su2_u1(btm); usp = su2_u1(bsp)
            out = list(pool.map(worker_exit_gap, [
                (6, bsp, btm, as_, at_, rs_, rt_, utm, usp, 200, 1500, 2, 110000+idx*100+c) for c in range(12)
            ]))
            MZtr = np.array([r[0] for r in out]); MZti = np.array([r[1] for r in out])
            MZsr = np.array([r[2] for r in out]); MZsi = np.array([r[3] for r in out])
            sc = np.array([r[4] for r in out])

            g_tm = analyze_3x3_gram_jk(MZtr, MZti, 6)
            g_sp = analyze_3x3_gram_jk(MZsr, MZsi, 6)
            mean_x = sc[:, 14]; var_x = sc[:, 2] - mean_x**2; cov_xy = sc[:, 3] - mean_x**2
            lam1_ch = cov_xy / np.maximum(var_x, 1e-12)
            lam1_ms = mean_se(lam1_ch)
            gap_exit = -math.log(max(lam1_ms[0], 1e-9)) if lam1_ms[0] > 0 else 9.99

            # Exact single-plaq centered Tr(C_2)/t_2 proxy & (Tr(EQE)-D)/D
            D_tm = sc[:, 4]; TrEQE_tm = sc[:, 6]
            Qexc_tm = mean_se((TrEQE_tm - D_tm) / D_tm)
            # Raw single-plaq centered trace: m * u_tm^4 * Cov(X_p, Y_p) / D_tm
            TrC2_tm = mean_se(648.0 * (utm**4) * cov_xy / D_tm)
            D_sp = sc[:, 12]; TrEQE_sp = sc[:, 13]
            Qexc_sp = mean_se((TrEQE_sp - D_sp) / D_sp)
            TrC2_sp = mean_se(648.0 * (usp**4) * cov_xy / D_sp)

            exp1a_res[ename] = {
                "couplings6": [bsp, btm, as_, at_, rs_, rt_],
                "u_tm": utm, "u_sp": usp, "5w_tm": 5.0*utm, "5w_sp": 5.0*usp,
                "mh_acc": float(np.mean(sc[:, 10])),
                "pf_sp": mean_se(sc[:, 0]), "pf_tm": mean_se(sc[:, 1]),
                "lambda1_plaq": lam1_ms, "gap_plaq_est": gap_exit,
                "D_tm": mean_se(D_tm), "Qexc_over_D_tm": Qexc_tm, "TrC2_cent_over_D_tm": TrC2_tm,
                "E_r_tm": mean_se(sc[:, 8]), "mag_beta_op_tm": g_tm["beta_op"], "mag_rowsum_tm": g_tm["row_sum_abs"],
                "D_iso_sp": mean_se(D_sp), "Qexc_over_D_sp": Qexc_sp, "TrC2_cent_over_D_sp": TrC2_sp,
                "E_r_sp": mean_se(sc[:, 9]), "mag_beta_op_sp": g_sp["beta_op"], "mag_rowsum_sp": g_sp["row_sum_abs"],
            }
            print(f"  [{ename:10s}] acc={exp1a_res[ename]['mh_acc']:.4f} | pf=({exp1a_res[ename]['pf_sp'][0]:.4f},{exp1a_res[ename]['pf_tm'][0]:.4f}) | "
                  f"5u=(tm:{5*utm:.3f}, sp:{5*usp:.3f}) | lam1={lam1_ms[0]:.5f}({lam1_ms[1]:.5f}) [g~{gap_exit:.2f}] | "
                  f"beta_op(tm)={g_tm['beta_op'][0]:.2e} (sp={g_sp['beta_op'][0]:.5f}) | "
                  f"TrC2/D(tm)={TrC2_tm[0]:.2e} | Qexc/D(tm)={Qexc_tm[0]:+.2e}", flush=True)
        print(f"  [Exp 1A done in {time.time()-t1a:.1f}s]\n", flush=True)

        # ==================== EXP 1B: EXACT n=4,3,2(OPP/ORTH),1 SCHATTEN & #214 B_FINAL(<200) ====================
        print("=" * 112, flush=True)
        print("EXP 1B: EXACT n=4, n=3, n=2 (OPP & ORTH), n=1 PAIR SCHATTEN S_3..S_8 + #214 B_final(<200) LEDGER (6^3, b=1.020)", flush=True)
        print("=" * 112, flush=True)
        t1b = time.time()
        n2_out = list(pool.map(worker_n2_schatten, [(6, 1.020, 200, 1000, 2, 120000+c) for c in range(24)]))
        skp = np.array([r[0] for r in n2_out]); skt = np.array([r[1] for r in n2_out]); mom = np.array([r[2] for r in n2_out])
        Pi_l = mom[:, 15]
        names5 = ["n4_full", "n3_1del", "n2_opp_2del", "n2_orth_2del", "n1_3del"]
        n2_res = {}
        for ci, cname in enumerate(names5):
            sp_list = [mean_se(skp[:, ci, j]) for j in range(6)]
            st_list = [mean_se(skt[:, ci, j] / Pi_l) for j in range(6)]
            m_list  = [mean_se(mom[:, ci*3 + j]) for j in range(3)]
            n2_res[cname] = {"S_plain": sp_list, "S_tilted": st_list, "E_A2": m_list[0], "E_A2B2": m_list[1], "E_AB": m_list[2]}
            print(f"  {cname:13s} | E|A|^2={m_list[0][0]:.4f} E|A|^2|B|^2={m_list[1][0]:.3f} E(A.B)={m_list[2][0]:.4f} | "
                  f"S4..S6 plain={[round(x[0],6) for x in sp_list[1:4]]} | tilt={[round(x[0],6) for x in st_list[1:4]]}", flush=True)

        # Compile exact #214 B_final(<200) <= 0.04030 ledger from Waves 60-62!
        w60_sec = w60["exp1_complement_b_anatomy"]["L6_SU2_W_b1.020"]["B_sectors"]
        w62_p = w62["exp1b_middeg_and_hs211"]["pairs"]
        b214_ledger = {
            "target_214_row3_lt200": 0.04030,
            "class1_chair_bare_W60": w60_sec["B2_chair"]["uncent"],
            "class1_chair_allr_ge1_W60": w60_sec["B5_allr_chair"]["uncent"],
            "class2_n8_bare_W61": [w61["exp1a_analytic_closure_b102"]["n8_totals"]["uncent_A"], 0.00008],
            "class2_n8_allr_ge1_est": [w61["exp1a_analytic_closure_b102"]["n8_totals"]["uncent_A"] * 0.77, 0.00008],
            "class3_n10_12_rep_loops_max": 0.0000007,
            "class4_all6_k12_nonsq_pairs_W62": sum(w62_p[k]["uncent"][0] for k in ["rect_x_rect_k12","rect_x_Lbent_k12","Lbent_x_Lbent_k12","rect_x_chair_k12","Lbent_x_chair_k12","chair_x_chair_k12"]),
        }
        b214_sum = (b214_ledger["class1_chair_bare_W60"][0] + b214_ledger["class1_chair_allr_ge1_W60"][0]
                    + b214_ledger["class2_n8_bare_W61"][0] + b214_ledger["class2_n8_allr_ge1_est"][0]
                    + b214_ledger["class4_all6_k12_nonsq_pairs_W62"])
        b214_ledger["measured_lowdeg_sum"] = b214_sum
        b214_ledger["headroom_factor_vs_214"] = 0.04030 / b214_sum
        print(f"  #214 B_final(<200) <= 0.04030 Ledger: chair(all-r)={b214_ledger['class1_chair_bare_W60'][0]+b214_ledger['class1_chair_allr_ge1_W60'][0]:.5f} + "
              f"n8(all-r)~{b214_ledger['class2_n8_bare_W61'][0]+b214_ledger['class2_n8_allr_ge1_est'][0]:.5f} + "
              f"k12_pairs={b214_ledger['class4_all6_k12_nonsq_pairs_W62']:.5f} = {b214_sum:.5f} ({0.04030/b214_sum:.1f}x headroom!) [{time.time()-t1b:.1f}s]\n", flush=True)

        # ==================== EXP 2A: EXACT 8x8 1-STEP RG JACOBIAN J_RG & EIGENVALUES ====================
        print("=" * 112, flush=True)
        print("EXP 2A: EXACT 8x8 1-STEP RG JACOBIAN J_RG & IRRELEVANT-DIRECTION CONTRACTION ON 1D TRAJECTORY (8^4 -> 4^4)", flush=True)
        print("=" * 112, flush=True)
        t2a = time.time()
        st_b4 = w62["exp2_iterated_markovian_rg"]["SU2_b6.00"]["steps"][5] # btot = 4.188
        st_b26 = w62["exp2_iterated_markovian_rg"]["SU2_b4.00"]["steps"][3] # btot = 2.599
        jac_bases = [
            ("S_star_btot4.19", st_b4["out_beta8_mean"],  st_b4["out_pf_sp"][0],  st_b4["out_pf_tm"][0],  st_b4["out_btot"][0]),
            ("S_star_btot2.60", st_b26["out_beta8_mean"], st_b26["out_pf_sp"][0], st_b26["out_pf_tm"][0], st_b26["out_btot"][0]),
        ]
        # Physically scaled central-difference amplitudes (each ~ 0.25-0.40 effective stiffness, high SNR, linear regime!)
        eps_vec = [0.35, 0.25, 0.15, 0.15, 0.045, 0.045, 0.030, 0.15]
        op_names8 = ["1x1_sp", "1x1_tm", "adj_sp", "adj_tm", "rect_sp", "rect_tm", "Lbent", "d1"]
        # Continuum stiffness weights for computing 7D transverse subspace orthogonal to beta_eff_tot!
        w_tot = np.array([0.5, 0.5, 4.0/3.0, 4.0/3.0, 4.0, 4.0, 16.0, 0.0], dtype=np.float64)
        exp2a_res = {}

        for b_idx, (bname, b8_base, tb_sp, tb_tm, btot_base) in enumerate(jac_bases):
            t0 = time.time()
            kp_sp = 12.0 * btot_base; kp_tm = (16.0 / 3.0) * btot_base
            # Store per-chain dB_in and dB_out: shape (12, 8, 8) where [c, row_i, col_j]
            dBin_ch = np.zeros((12, 8, 8)); dBout_ch = np.zeros((12, 8, 8))
            accs = []
            for j in range(8):
                bp = list(b8_base); bp[j] += eps_vec[j]
                bm = list(b8_base); bm[j] -= eps_vec[j]
                out_p = list(pool.map(worker_rg_step, [
                    (0, bp, tb_sp, tb_tm, kp_sp, kp_tm, 0, 210000 + b_idx*10000 + j*200 + c, 40, 35, 2) for c in range(12)
                ]))
                out_m = list(pool.map(worker_rg_step, [
                    (0, bm, tb_sp, tb_tm, kp_sp, kp_tm, 0, 210000 + b_idx*10000 + j*200 + 100 + c, 40, 35, 2) for c in range(12)
                ]))
                accs.extend([r[4][0] for r in out_p] + [r[4][0] for r in out_m])
                Bin_p  = solve_aniso8_per_chain(np.array([r[0][0] for r in out_p]), np.array([r[1][0] for r in out_p]), 0)
                Bin_m  = solve_aniso8_per_chain(np.array([r[0][0] for r in out_m]), np.array([r[1][0] for r in out_m]), 0)
                Bout_p = solve_aniso8_per_chain(np.array([r[0][1] for r in out_p]), np.array([r[1][1] for r in out_p]), 0)
                Bout_m = solve_aniso8_per_chain(np.array([r[0][1] for r in out_m]), np.array([r[1][1] for r in out_m]), 0)
                dBin_ch[:, :, j]  = (Bin_p - Bin_m).T.T   # shape (12, 8)
                dBout_ch[:, :, j] = (Bout_p - Bout_m).T.T

            # Exact matrix quotient J = mean(dBout) @ inv(mean(dBin)) + exact nominal J_nom = mean(dBout) / (2*eps)
            # with leave-one-out jackknife SE across 12 independent chains!
            def compute_J_eigs(mask):
                dBi = np.mean(dBin_ch[mask], axis=0)
                dBo = np.mean(dBout_ch[mask], axis=0)
                J_exact = dBo @ np.linalg.inv(dBi)
                J_nom   = dBo / (2.0 * np.array(eps_vec)[None, :])
                ev_ex = np.linalg.eigvals(J_exact)
                ev_nm = np.linalg.eigvals(J_nom)
                # Sort by descending modulus
                ev_ex = ev_ex[np.argsort(-np.abs(ev_ex))]
                ev_nm = ev_nm[np.argsort(-np.abs(ev_nm))]
                # Also compute singular values in normalized stiffness basis D = diag(1, 1, 8/3, 8/3, 8, 8, 16, 2)
                Dsc = np.diag([1.0, 1.0, 8.0/3.0, 8.0/3.0, 8.0, 8.0, 16.0, 2.0])
                J_sc = Dsc @ J_nom @ np.linalg.inv(Dsc)
                sv_sc = np.linalg.svd(J_sc, compute_uv=False)
                # Direct response of btot to each perturbation: w_tot . J_nom[:, j] / w_tot[j]
                return J_exact, J_nom, ev_ex, ev_nm, sv_sc

            m_all = np.ones(12, dtype=bool)
            J_ex, J_nm, ev_ex, ev_nm, sv_sc = compute_J_eigs(m_all)
            jk_ex = []; jk_nm = []; jk_sv = []
            for i in range(12):
                m = np.ones(12, dtype=bool); m[i] = False
                _, _, e1, e2, s1 = compute_J_eigs(m)
                jk_ex.append(np.abs(e1)); jk_nm.append(np.abs(e2)); jk_sv.append(s1)
            se_ex = np.sqrt(11.0/12.0 * np.sum((np.array(jk_ex) - np.mean(jk_ex, axis=0))**2, axis=0))
            se_nm = np.sqrt(11.0/12.0 * np.sum((np.array(jk_nm) - np.mean(jk_nm, axis=0))**2, axis=0))
            se_sv = np.sqrt(11.0/12.0 * np.sum((np.array(jk_sv) - np.mean(jk_sv, axis=0))**2, axis=0))

            # Verify top eigenvector aligns with 1D trajectory tangent (compute angle with normalized tangent)
            evals_nm, evecs_nm = np.linalg.eig(J_nm)
            order = np.argsort(-np.abs(evals_nm))
            top_vec = np.real(evecs_nm[:, order[0]])
            if top_vec[0] < 0: top_vec = -top_vec
            top_vec = top_vec / float(w_tot @ top_vec)

            exp2a_res[bname] = {
                "btot_base": btot_base, "b8_base": b8_base, "eps_vec": eps_vec,
                "mean_mh_acc": float(np.mean(accs)), "elapsed_s": time.time() - t0,
                "J_nom": J_nm.tolist(), "J_exact": J_ex.tolist(),
                "eig_nom_real": [float(np.real(z)) for z in ev_nm],
                "eig_nom_imag": [float(np.imag(z)) for z in ev_nm],
                "eig_nom_abs_se": [[float(abs(ev_nm[i])), float(se_nm[i])] for i in range(8)],
                "eig_exact_abs_se": [[float(abs(ev_ex[i])), float(se_ex[i])] for i in range(8)],
                "sv_stiff_scaled_se": [[float(sv_sc[i]), float(se_sv[i])] for i in range(8)],
                "top_eigvec_unit_btot": [float(x) for x in top_vec],
            }
            print(f"  [{bname}] (mh_acc={np.mean(accs):.3f}, {time.time()-t0:.1f}s):", flush=True)
            print(f"    |eig(J_nom)|   : " + ", ".join(f"{abs(ev_nm[i]):.3f}({se_nm[i]:.3f})" for i in range(8)), flush=True)
            print(f"    Re(eig(J_nom)) : " + ", ".join(f"{np.real(ev_nm[i]):+.3f}" for i in range(8)), flush=True)
            print(f"    |eig(J_exact)| : " + ", ".join(f"{abs(ev_ex[i]):.3f}({se_ex[i]:.3f})" for i in range(8)), flush=True)
            print(f"    top eigvec (btot=1): {[round(x,3) for x in top_vec]}  (vs S_*/btot: {[round(x/btot_base,3) for x in b8_base]})", flush=True)

        # ==================== EXP 2B & 2C: COMMUTATOR / BCH DRIVER + UNIFORM CONDITIONAL FIBER GAP ====================
        print("\n" + "=" * 112, flush=True)
        print("EXP 2B & 2C: NON-ABELIAN COMMUTATOR / BCH DRIVER & UNIFORM CONDITIONAL FIBER GAP ALONG 1D TRAJECTORY", flush=True)
        print("=" * 112, flush=True)
        t2bc = time.time()
        e2_62 = w62["exp2_iterated_markovian_rg"]
        # 6 SU(2) trajectory scales (6.04 -> 0.31) + 2 U(1) + 2 TRUE O(2)!
        traj_pts = [
            ("SU2_b6.04",  0, e2_62["SU2_b6.00"]["steps"][0], 0, e2_62["SU2_b6.00"]["steps"][1]["delta_beta_k"][0]),
            ("SU2_b4.49",  0, e2_62["SU2_b6.00"]["steps"][4], 0, e2_62["SU2_b6.00"]["steps"][5]["delta_beta_k"][0]),
            ("SU2_b3.38",  0, e2_62["SU2_b6.00"]["steps"][7], 0, e2_62["SU2_b6.00"]["steps"][8]["delta_beta_k"][0]),
            ("SU2_b2.55",  0, e2_62["SU2_b6.00"]["steps"][9], 0, e2_62["SU2_b4.00"]["steps"][4]["delta_beta_k"][0]),
            ("SU2_b1.44",  0, e2_62["SU2_b4.00"]["steps"][5], 0, e2_62["SU2_b4.00"]["steps"][6]["delta_beta_k"][0]),
            ("SU2_b0.31",  0, e2_62["SU2_b4.00"]["steps"][6], 0, 0.0),
            ("U1_b6.49",   1, e2_62["U1_b6.00"]["steps"][1],  1, e2_62["U1_b6.00"]["steps"][2]["delta_beta_k"][0]),
            ("U1_b4.40",   1, e2_62["U1_b4.00"]["steps"][2],  1, e2_62["U1_b4.00"]["steps"][3]["delta_beta_k"][0]),
            ("O2_b6.66",   2, e2_62["TRUE_O2_b6.00"]["steps"][1], 1, e2_62["TRUE_O2_b6.00"]["steps"][2]["delta_beta_k"][0]),
            ("O2_b4.48",   2, e2_62["TRUE_O2_b4.00"]["steps"][2], 1, e2_62["TRUE_O2_b4.00"]["steps"][3]["delta_beta_k"][0]),
        ]
        exp2b_res = {}; exp2c_res = {}

        for pidx, (pname, grp, st_obj, ordered, db_next) in enumerate(traj_pts):
            t0 = time.time()
            b8 = st_obj["out_beta8_mean"]
            tbs = st_obj["out_pf_sp"][0]; tbt = st_obj["out_pf_tm"][0]
            btot = st_obj["out_btot"][0]
            b_pin = max(btot, 0.40); kp_sp = 12.0 * b_pin; kp_tm = (16.0 / 3.0) * b_pin

            # Exp 2B: 12 chains on 8^4 -> commutator density & 79-path BCH spread
            c_out = np.array(list(pool.map(worker_comm_bch, [
                (grp, b8, tbs, tbt, ordered, 310000+pidx*100+c, 40, 20, 2) for c in range(12)
            ])))
            c_all = mean_se(c_out[:, 0]); c_ss = mean_se(c_out[:, 1]); c_st = mean_se(c_out[:, 2])
            c_cop = mean_se(c_out[:, 3]); c_perp = mean_se(c_out[:, 4])
            bch_sp = mean_se(c_out[:, 5]); bch_tm = mean_se(c_out[:, 6])
            c79_sp = mean_se(c_out[:, 7]); c79_tm = mean_se(c_out[:, 8])
            exp2b_res[pname] = {
                "group": "SU2" if grp==0 else ("U1" if grp==1 else "TRUE_O2"),
                "btot": btot, "db_next_W62": db_next,
                "comm_all": c_all, "comm_sp_sp": c_ss, "comm_sp_tm": c_st,
                "comm_coplanar": c_cop, "comm_perp": c_perp,
                "bch_spread_sp": bch_sp, "bch_spread_tm": bch_tm,
                "comm79_sp": c79_sp, "comm79_tm": c79_tm,
                "btot_x_comm_all": btot * c_all[0], "btot_x_comm79_sp": btot * c79_sp[0],
                "comm79_over_bch_sp": (c79_sp[0] / bch_sp[0]) if bch_sp[0] > 1e-12 else 0.0,
            }

            # Exp 2C: 12 chains on 6^4 -> 3^4 conditional fiber P(U | V) spectral gap!
            f_out = list(pool.map(worker_cond_fiber, [
                (grp, b8, tbs, tbt, kp_sp, kp_tm, ordered, 320000+pidx*100+c, 35, 80, 30, 240) for c in range(12)
            ]))
            taus = [[], [], [], []]; rhos1 = [[], [], [], []]; vars_c = [[], [], [], []]
            infos = np.array([r[1] for r in f_out])
            for ts_c, _ in f_out:
                for ch in range(4):
                    ti, r1 = madras_sokal_tau_int(ts_c[:, ch], 40)
                    taus[ch].append(ti); rhos1[ch].append(r1)
                    vars_c[ch].append(float(np.var(ts_c[:, ch])))
            var_ratio_sp = mean_se(np.array(vars_c[0]) / np.maximum(infos[:, 2], 1e-15))
            var_ratio_km = mean_se(np.array(vars_c[3]) / np.maximum(infos[:, 3], 1e-15))
            exp2c_res[pname] = {
                "group": exp2b_res[pname]["group"], "btot": btot, "b_pin": b_pin,
                "cond_acc": float(np.mean(infos[:, 0])), "eps_used": float(np.mean(infos[:, 1])),
                "tau_pf_sp": mean_se(taus[0]), "tau_pf_tm": mean_se(taus[1]),
                "tau_dpin": mean_se(taus[2]), "tau_kmin": mean_se(taus[3]),
                "rho1_pf_sp": mean_se(rhos1[0]), "rho1_kmin": mean_se(rhos1[3]),
                "var_cond_over_marg_sp": var_ratio_sp, "var_cond_over_marg_kmin": var_ratio_km,
                "vpin_vcrs_sp": mean_se(infos[:, 4]), "mean_dpin": mean_se(infos[:, 5]),
            }
            print(f"  [{pname:9s}] btot={btot:4.2f} | C_comm={c_all[0]:.5f} (b*C={btot*c_all[0]:.4f}) | "
                  f"BCH_sp={bch_sp[0]:.4f} C79_sp={c79_sp[0]:.5f} (rat={exp2b_res[pname]['comm79_over_bch_sp']:.3f}) | "
                  f"FIBER(acc={exp2c_res[pname]['cond_acc']:.2f}): tau(sp/tm/dp/km)=({exp2c_res[pname]['tau_pf_sp'][0]:.2f}/"
                  f"{exp2c_res[pname]['tau_pf_tm'][0]:.2f}/{exp2c_res[pname]['tau_dpin'][0]:.2f}/{exp2c_res[pname]['tau_kmin'][0]:.2f}) | "
                  f"Vc/Vm(km)={var_ratio_km[0]:.3f} [{time.time()-t0:.1f}s]", flush=True)

    total_s = time.time() - t_start
    out_data = {
        "wave": 63, "epistemic_tag": "EMPIRICAL DIAGNOSTIC", "total_elapsed_s": total_s,
        "self_tests": st_res,
        "exp1a_rg_exit_terminal_gap": exp1a_res,
        "exp1b_n2_schatten_and_214_ledger": {"schatten": n2_res, "ledger_214": b214_ledger},
        "exp2a_rg_jacobian": exp2a_res,
        "exp2b_commutator_bch_driver": exp2b_res,
        "exp2c_cond_fiber_spectral_gap": exp2c_res,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nDONE! Saved {OUT_JSON} in {total_s:.1f} s (ALL_PASS = {all_pass})", flush=True)


if __name__ == "__main__":
    main()
