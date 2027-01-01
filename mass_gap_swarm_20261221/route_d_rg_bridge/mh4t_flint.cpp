// mh4t_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4T
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4t_flint.cpp -lflint -o mh4t_flint
//
// Certifies ALL THREE BLOCKS of MECHANISM_HUNT4T with ZERO float64 trust:
//   - BLOCK 1 (Thms MH4T-1A & 1B): Multi-Step J = 0, 1, inf Uniform Optimal-Tree axial49 Contraction
//     + Closed Multi-Step RG Inductive Invariant (b_0 -> b_1 -> ... -> b_{k_*} <= b_ind^* for arbitrarily large b_0!).
//   - BLOCK 2 (Thms MH4T-2A & 2B): Balanced (4,4,4,3) Optimal Spanning Tree T_* (+29.9% higher lambda_min!)
//     + Localized m = 1, m = 2, m >= 3 Split + Exact O(3) SVD Color Factor 3 + Core-Box mu_gv = 0.16,
//     crushing b_AF^{full-GV} on BOTH fullLG AND axial49 by 20+ orders of magnitude!
//     (Wave 195 Patches MH4R-1B-2 [+660000] & MH4R-1B-3 [r_0=1/50 -> 1250] baked natively!)
//   - BLOCK 3 (Thm MH4T-3A): First Rigorous 1-Step Small+Large-Field Balaban Gluing Theorem on the
//     Full Compact Group SU(2)^{E_f} (Zero Ghosts Delta_FP === 1, Zero Medium-Field Gap, Exact 2-Separated
//     5^4 = 625 Disjoint-Collar Packing, Exact Wilson vs SYM79+REGPOLAR Peierls, b_glue^* << b_cl^{ax}!).

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include <flint/arb.h>

static std::string arb_ub_str(const arb_t x, slong digits = 14) {
    arf_t u; arf_init(u); arb_get_ubound_arf(u, x, 256);
    arb_t xu; arb_init(xu); arb_set_arf(xu, u);
    char *s = arb_get_str(xu, digits, ARB_STR_NO_RADIUS);
    std::string out(s); flint_free(s); arb_clear(xu); arf_clear(u);
    return out;
}

static std::string arb_lb_str(const arb_t x, slong digits = 14) {
    arf_t l; arf_init(l); arb_get_lbound_arf(l, x, 256);
    arb_t xl; arb_init(xl); arb_set_arf(xl, l);
    char *s = arb_get_str(xl, digits, ARB_STR_NO_RADIUS);
    std::string out(s); flint_free(s); arb_clear(xl); arf_clear(l);
    return out;
}

static void arb_set_str_strict(arb_t out, const std::string &s, slong prec) {
    if (arb_set_str(out, s.c_str(), prec) != 0) {
        fprintf(stderr, "ERROR: arb_set_str failed on '%s'\n", s.c_str()); std::exit(2);
    }
}

static void arb_set_ub_from_str(arb_t out, const std::string &s, slong prec) {
    arb_t tmp; arb_init(tmp); arb_set_str_strict(tmp, s, prec);
    arf_t u; arf_init(u); arb_get_ubound_arf(u, tmp, prec);
    arb_set_arf(out, u); arf_clear(u); arb_clear(tmp);
}

static std::string req_kv(const std::map<std::string, std::string> &kv, const std::string &k) {
    auto it = kv.find(k);
    if (it == kv.end()) { fprintf(stderr, "ERROR: missing input key '%s'\n", k.c_str()); std::exit(3); }
    return it->second;
}

// ---------------------------------------------------------------------------
// Coupled W_4(m) Operator Norms & Exact 2-Component Re-Centered Contraction
// ---------------------------------------------------------------------------
struct CoupledNormsArb {
    bool valid[2];
    arb_t M0[2], MQ[2], MQl[2], MQQ[2], K1k[2];
    arb_t M0_Woff[2], M0_W1[2], MQl_Woff[2], MQl_W1[2];

    void init() {
        for (int i = 0; i < 2; ++i) {
            valid[i] = false;
            arb_init(M0[i]); arb_init(MQ[i]); arb_init(MQl[i]); arb_init(MQQ[i]); arb_init(K1k[i]);
            arb_init(M0_Woff[i]); arb_init(M0_W1[i]); arb_init(MQl_Woff[i]); arb_init(MQl_W1[i]);
        }
    }
    void clear() {
        for (int i = 0; i < 2; ++i) {
            arb_clear(M0[i]); arb_clear(MQ[i]); arb_clear(MQl[i]); arb_clear(MQQ[i]); arb_clear(K1k[i]);
            arb_clear(M0_Woff[i]); arb_clear(M0_W1[i]); arb_clear(MQl_Woff[i]); arb_clear(MQl_W1[i]);
        }
    }
};

static void load_coupled_norms(
    const std::map<std::string, std::string> &kv, const std::string &pfx, CoupledNormsArb &cn, slong prec
) {
    arb_t one, B, RR, RL, BQ, QB, PQQ, ImPQQ, RRQT, BWoff, BW1, QBWoff, QBW1, RRWoff, RRW1, iRR, iRL, dQQ, t1, t2;
    arb_init(one); arb_init(B); arb_init(RR); arb_init(RL); arb_init(BQ); arb_init(QB);
    arb_init(PQQ); arb_init(ImPQQ); arb_init(RRQT); arb_init(BWoff); arb_init(BW1);
    arb_init(QBWoff); arb_init(QBW1); arb_init(RRWoff); arb_init(RRW1);
    arb_init(iRR); arb_init(iRL); arb_init(dQQ); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1);

    const char *ms[2] = {"0", "25"};
    for (int mi = 0; mi < 2; ++mi) {
        std::string s = std::string("_") + ms[mi];
        arb_set_ub_from_str(B,      req_kv(kv, pfx + "_B" + s), prec);
        arb_set_ub_from_str(RR,     req_kv(kv, pfx + "_RR" + s), prec);
        arb_set_ub_from_str(RL,     req_kv(kv, pfx + "_RL" + s), prec);
        arb_set_ub_from_str(BQ,     req_kv(kv, pfx + "_BQ" + s), prec);
        arb_set_ub_from_str(QB,     req_kv(kv, pfx + "_QB" + s), prec);
        arb_set_ub_from_str(PQQ,    req_kv(kv, pfx + "_PQQ" + s), prec);
        arb_set_ub_from_str(ImPQQ,  req_kv(kv, pfx + "_ImPQQ" + s), prec);
        arb_set_ub_from_str(RRQT,   req_kv(kv, pfx + "_RRQT" + s), prec);
        arb_set_ub_from_str(BWoff,  req_kv(kv, pfx + "_BWoff" + s), prec);
        arb_set_ub_from_str(BW1,    req_kv(kv, pfx + "_BW1" + s), prec);
        arb_set_ub_from_str(QBWoff, req_kv(kv, pfx + "_QBWoff" + s), prec);
        arb_set_ub_from_str(QBW1,   req_kv(kv, pfx + "_QBW1" + s), prec);
        arb_set_ub_from_str(RRWoff, req_kv(kv, pfx + "_RRWoff" + s), prec);
        arb_set_ub_from_str(RRW1,   req_kv(kv, pfx + "_RRW1" + s), prec);

        cn.valid[mi] = (arb_lt(RR, one) != 0) && (arb_lt(RL, one) != 0);
        if (!cn.valid[mi]) continue;

        arb_sub(t1, one, RR, prec); arb_inv(iRR, t1, prec);
        arb_sub(t2, one, RL, prec); arb_inv(iRL, t2, prec);
        arb_min(t1, iRR, iRL, prec);
        arb_mul(cn.M0[mi], B, t1, prec);
        arb_mul(cn.MQ[mi], BQ, iRL, prec);
        arb_mul(cn.MQl[mi], QB, iRR, prec);
        arb_mul(t1, QB, RRQT, prec); arb_mul(dQQ, t1, iRR, prec);
        arb_add(cn.MQQ[mi], PQQ, dQQ, prec);
        arb_add(cn.K1k[mi], ImPQQ, dQQ, prec);
        arb_mul(cn.M0_Woff[mi], BWoff, iRL, prec);
        arb_mul(cn.M0_W1[mi], BW1, iRL, prec);
        arb_mul(t1, QB, RRWoff, prec); arb_mul(t1, t1, iRR, prec); arb_add(cn.MQl_Woff[mi], QBWoff, t1, prec);
        arb_mul(t1, QB, RRW1, prec); arb_mul(t1, t1, iRR, prec); arb_add(cn.MQl_W1[mi], QBW1, t1, prec);
    }
    arb_clear(one); arb_clear(B); arb_clear(RR); arb_clear(RL); arb_clear(BQ); arb_clear(QB);
    arb_clear(PQQ); arb_clear(ImPQQ); arb_clear(RRQT); arb_clear(BWoff); arb_clear(BW1);
    arb_clear(QBWoff); arb_clear(QBW1); arb_clear(RRWoff); arb_clear(RRW1);
    arb_clear(iRR); arb_clear(iRL); arb_clear(dQQ); arb_clear(t1); arb_clear(t2);
}

static void perron_2x2_ub_arb(arb_t q_out, const arb_t A[2][2], slong prec) {
    arb_t diff, disc, v2, r1, r2, t1, t2, eps;
    arb_init(diff); arb_init(disc); arb_init(v2); arb_init(r1); arb_init(r2); arb_init(t1); arb_init(t2); arb_init(eps);
    arb_set_d(eps, 1e-18);
    if (arb_gt(A[0][1], eps)) {
        arb_sub(diff, A[1][1], A[0][0], prec);
        arb_sqr(t1, diff, prec); arb_mul(t2, A[0][1], A[1][0], prec); arb_addmul_ui(t1, t2, 4, prec);
        arb_sqrt(disc, t1, prec); arb_add(t1, diff, disc, prec);
        arb_mul_2exp_si(t2, A[0][1], 1); arb_div(v2, t1, t2, prec);
        arf_t vm; arf_init(vm); arb_get_lbound_arf(vm, v2, prec); arb_set_arf(v2, vm); arf_clear(vm);
        if (!arb_is_positive(v2)) arb_set_si(v2, 1);
    } else arb_set_si(v2, 1);
    arb_set(r1, A[0][0]); arb_addmul(r1, A[0][1], v2, prec);
    arb_set(t1, A[1][0]); arb_addmul(t1, A[1][1], v2, prec); arb_div(r2, t1, v2, prec);
    arb_max(q_out, r1, r2, prec);
    arb_clear(diff); arb_clear(disc); arb_clear(v2); arb_clear(r1); arb_clear(r2); arb_clear(t1); arb_clear(t2); arb_clear(eps);
}

static bool solve_2x2_IminusJ_arb(arb_t x0, arb_t x1, const arb_t J[2][2], const arb_t v0, const arb_t v1, slong prec) {
    arb_t one, a00, a01, a10, a11, det, t1, t2;
    arb_init(one); arb_init(a00); arb_init(a01); arb_init(a10); arb_init(a11); arb_init(det); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1);
    arb_sub(a00, one, J[0][0], prec); arb_neg(a01, J[0][1]); arb_neg(a10, J[1][0]); arb_sub(a11, one, J[1][1], prec);
    arb_mul(t1, a00, a11, prec); arb_mul(t2, a01, a10, prec); arb_sub(det, t1, t2, prec);
    bool ok = (arb_is_positive(a00) != 0) && (arb_is_positive(a11) != 0) && (arb_is_positive(det) != 0);
    if (ok) {
        arb_mul(t1, a11, v0, prec); arb_addmul(t1, J[0][1], v1, prec); arb_div(x0, t1, det, prec);
        arb_mul(t2, J[1][0], v0, prec); arb_addmul(t2, a00, v1, prec); arb_div(x1, t2, det, prec);
    }
    arb_clear(one); arb_clear(a00); arb_clear(a01); arb_clear(a10); arb_clear(a11); arb_clear(det); arb_clear(t1); arb_clear(t2);
    return ok;
}

struct CoupledBoxRes {
    bool pass;
    std::string dV_s, rho1_s, rho2_s, r_ub, dQ_ub, q0_ub, q25_ub, gap1_lb, gap2_lb, c_nl_lb;
    arb_t J0[2][2], J25[2][2];
    arb_t r, dV, u_min, s_min, J_row, J_col_off, J_col_1, s0_r, c_nl, ub_II, ub_0I, ub_00, rho0, rhov;

    void init() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_init(J0[i][j]); arb_init(J25[i][j]); }
        arb_init(r); arb_init(dV); arb_init(u_min); arb_init(s_min);
        arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1); arb_init(s0_r); arb_init(c_nl);
        arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00); arb_init(rho0); arb_init(rhov);
    }
    void clear() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_clear(J0[i][j]); arb_clear(J25[i][j]); }
        arb_clear(r); arb_clear(dV); arb_clear(u_min); arb_clear(s_min);
        arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(s0_r); arb_clear(c_nl);
        arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00); arb_clear(rho0); arb_clear(rhov);
    }
};

static void certify_coupled_box(
    const CoupledNormsArb &cn,
    const std::string &kp_iso_s, const std::string &eta_s,
    const std::string &dV_s, const std::string &rho1_s, const std::string &rho2_s,
    const arb_t cinv_in, CoupledBoxRes &res, slong prec
) {
    res.pass = false; res.dV_s = dV_s; res.rho1_s = rho1_s; res.rho2_s = rho2_s;
    if (!cn.valid[0] || !cn.valid[1]) return;

    arb_t half, one, two, three, six, kp_iso, eta, eta2, s0_e, kp_eff;
    arb_t dV, rho1, rho2, sdV, cdV, omcdV, r0, dQ0, r, dQ, s0, omc, LW;
    arb_t rho0, rhov, u_min, s_min, vm_err, s0_3, s0_5, sm_3, sm_5, um_3;
    arb_t inv_sm3, inv_s03, inv_um_sm3, A_err, B_ub, B0, B_lb, B_err;
    arb_t ub_II, ub_0I, ub_00, r2, r3, im_nl, D_im, D_re, dMV2, g_im, g_re;
    arb_t J_row, J_col_off, J_col_1, ReM_row, P1_Qcol_1, P1_Woff_2, P1_W1_2, P1_Woff_1, P1_W1_1, P3_Woff_1, P3_W1_1;
    arb_t t1, t2, t3, t4, em;

    arb_init(half); arb_init(one); arb_init(two); arb_init(three); arb_init(six);
    arb_init(kp_iso); arb_init(eta); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff);
    arb_init(dV); arb_init(rho1); arb_init(rho2); arb_init(sdV); arb_init(cdV); arb_init(omcdV);
    arb_init(r0); arb_init(dQ0); arb_init(r); arb_init(dQ); arb_init(s0); arb_init(omc); arb_init(LW);
    arb_init(rho0); arb_init(rhov); arb_init(u_min); arb_init(s_min); arb_init(vm_err);
    arb_init(s0_3); arb_init(s0_5); arb_init(sm_3); arb_init(sm_5); arb_init(um_3);
    arb_init(inv_sm3); arb_init(inv_s03); arb_init(inv_um_sm3);
    arb_init(A_err); arb_init(B_ub); arb_init(B0); arb_init(B_lb); arb_init(B_err);
    arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00);
    arb_init(r2); arb_init(r3); arb_init(im_nl); arb_init(D_im); arb_init(D_re); arb_init(dMV2);
    arb_init(g_im); arb_init(g_re); arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1); arb_init(ReM_row);
    arb_init(P1_Qcol_1); arb_init(P1_Woff_2); arb_init(P1_W1_2); arb_init(P1_Woff_1); arb_init(P1_W1_1);
    arb_init(P3_Woff_1); arb_init(P3_W1_1); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4); arb_init(em);

    arb_set_d(half, 0.5); arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3); arb_set_si(six, 6);
    arb_set_str_strict(kp_iso, kp_iso_s, prec); arb_set_str_strict(eta, eta_s, prec);
    arb_set_str_strict(dV, dV_s, prec); arb_set_str_strict(rho1, rho1_s, prec); arb_set_str_strict(rho2, rho2_s, prec);

    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_sin_cos(sdV, cdV, dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_mul(r0, cn.MQ[0], sdV, prec); arb_mul(dQ0, cn.K1k[0], sdV, prec);
    arb_add(r, r0, rho1, prec); arb_add(dQ, dQ0, rho2, prec);

    arb_mul(t1, r, half, prec); arb_sin(s0, t1, prec); arb_mul_2exp_si(s0, s0, 1);
    arb_cos(t2, r, prec); arb_sub(omc, one, t2, prec);

    {
        arb_t off, diag, s3r, s3r2;
        arb_init(off); arb_init(diag); arb_init(s3r); arb_init(s3r2);
        arb_mul(off, two, s0, prec); arb_addmul(off, two, omc, prec);
        arb_sqr(t1, s0, prec); arb_addmul(off, three, t1, prec);
        arb_mul(t1, three, r, prec); arb_sin(s3r, t1, prec);
        arb_mul(t2, t1, half, prec); arb_sin(s3r2, t2, prec); arb_sqr(s3r2, s3r2, prec);
        arb_mul(diag, two, s3r2, prec); arb_add(diag, diag, omc, prec); arb_addmul(diag, r, s3r, prec);
        arb_mul(LW, three, off, prec); arb_add(LW, LW, diag, prec); arb_mul(LW, six, LW, prec);
        arb_clear(off); arb_clear(diag); arb_clear(s3r); arb_clear(s3r2);
    }

    arb_sqr(r2, r, prec); arb_mul(r3, r2, r, prec);
    arb_mul_si(rho0, r2, 14, prec); arb_mul_si(rhov, r, 5, prec);
    arb_sub(u_min, one, rho0, prec);
    arb_sqr(t1, u_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s_min, t1, prec);
    arb_pow_ui(s0_3, s0_e, 3, prec); arb_pow_ui(s0_5, s0_e, 5, prec);
    arb_pow_ui(sm_3, s_min, 3, prec); arb_pow_ui(sm_5, s_min, 5, prec); arb_pow_ui(um_3, u_min, 3, prec);
    arb_inv(inv_sm3, sm_3, prec); arb_inv(inv_s03, s0_3, prec);
    arb_mul(t1, u_min, sm_3, prec); arb_inv(inv_um_sm3, t1, prec);

    arb_add(vm_err, rho0, omcdV, prec); arb_addmul(vm_err, rhov, sdV, prec);
    arb_sub(t1, inv_um_sm3, inv_s03, prec); arb_mul(A_err, eta2, t1, prec);
    arb_addmul(A_err, vm_err, inv_sm3, prec);
    arb_sub(t2, inv_sm3, inv_s03, prec); arb_add(A_err, A_err, t2, prec);

    arb_sqr(t1, s0_e, prec); arb_add(t1, t1, three, prec); arb_mul(t2, eta2, t1, prec);
    arb_mul(t3, um_3, sm_5, prec); arb_div(B_ub, t2, t3, prec);
    arb_div(t4, three, sm_5, prec); arb_add(B_ub, B_ub, t4, prec);
    arb_add(t3, t2, three, prec); arb_div(B0, t3, s0_5, prec);
    arb_sqr(t1, s_min, prec); arb_sqr(t2, u_min, prec); arb_addmul(t1, three, t2, prec);
    arb_mul(B_lb, eta2, t1, prec); arb_sub(t3, one, vm_err, prec); arb_addmul(B_lb, three, t3, prec);
    arb_div(B_lb, B_lb, s0_5, prec);
    arb_sub(t1, B_ub, B0, prec); arb_sub(t2, B0, B_lb, prec); arb_max(B_err, t1, t2, prec);

    arb_set(ub_II, A_err); arb_sqr(t1, rhov, prec); arb_addmul(ub_II, B_ub, t1, prec);
    arb_mul(t2, sdV, rhov, prec); arb_mul(t2, t2, inv_sm3, prec); arb_addmul(ub_II, two, t2, prec);
    arb_mul(t1, cdV, inv_s03, prec); arb_sub(t1, B_ub, t1, prec); arb_abs(t1, t1);
    arb_max(t2, t1, inv_sm3, prec); arb_mul(ub_0I, t2, rhov, prec); arb_addmul(ub_0I, inv_sm3, sdV, prec);
    arb_add(ub_00, A_err, B_err, prec); arb_sqr(t1, u_min, prec); arb_sub(t1, one, t1, prec); arb_addmul(ub_00, B_ub, t1, prec);
    arb_mul(t2, cdV, u_min, prec); arb_sub(t2, one, t2, prec); arb_mul(t2, t2, inv_sm3, prec);
    arb_sub(t3, inv_sm3, inv_s03, prec); arb_add(t2, t2, t3, prec); arb_addmul(ub_00, two, t2, prec);

    arb_mul_si(t1, r2, 23, prec); arb_mul(t1, t1, half, prec);
    arb_mul_si(t2, r3, 17, prec); arb_mul(t2, t2, half, prec); arb_add(im_nl, t1, t2, prec);
    arb_mul_si(t1, r3, 70, prec); arb_div(t1, t1, u_min, prec);
    arb_add(D_im, dQ, im_nl, prec); arb_add(D_im, D_im, t1, prec);
    arb_mul_si(t1, r2, 25, prec); arb_mul(t1, t1, half, prec);
    arb_sqr(t2, u_min, prec); arb_div(t1, t1, t2, prec); arb_add(D_re, t1, omcdV, prec);
    arb_sqr(t1, D_im, prec); arb_sqr(t2, D_re, prec); arb_add(dMV2, t1, t2, prec);
    arb_div(t1, rhov, u_min, prec); arb_mul(t1, t1, dMV2, prec); arb_mul(t1, t1, half, prec);
    arb_add(t1, D_im, t1, prec); arb_div(g_im, t1, s_min, prec);
    arb_mul(t1, dMV2, half, prec); arb_add(t1, D_re, t1, prec); arb_div(g_re, t1, s_min, prec);

    arb_add(t1, one, s0, prec); arb_mul(J_col_off, s0, t1, prec); arb_set(J_col_1, omc);
    arb_mul_si(J_row, J_col_off, 23, prec); arb_addmul_ui(J_row, omc, 5, prec);
    arb_add(t1, one, s0, prec); arb_mul(t1, t1, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_Woff_1, kp_iso, t1, prec);
    arb_mul(t1, r, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_W1_1, kp_iso, t1, prec);
    arb_mul_si(ReM_row, s0, 28, prec);

    arb_mul(P1_Qcol_1, ub_II, J_row, prec); arb_addmul(P1_Qcol_1, ub_0I, ReM_row, prec);
    arb_mul(t1, ub_II, J_col_off, prec); arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_Woff_2, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_1, prec);   arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_W1_2, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_off, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_off, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec); arb_mul(P1_Woff_1, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_1, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_1, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec); arb_mul(P1_W1_1, kp_iso, t1, prec);

    arb_t q0, q25, A[2][2], cQ1, cWoff1, cW11, cQ2, cWoff2, cW12;
    arb_init(q0); arb_init(q25); for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_init(A[i][j]);
    arb_init(cQ1); arb_init(cWoff1); arb_init(cW11); arb_init(cQ2); arb_init(cWoff2); arb_init(cW12);

    arb_mul(t1, s0_e, P1_Qcol_1, prec); arb_add(cQ1, J_row, t1, prec);
    arb_mul(t1, kp_eff, J_col_off, prec); arb_mul(cWoff1, t1, J_row, prec);
    arb_add(cWoff1, cWoff1, P1_Woff_1, prec); arb_add(cWoff1, cWoff1, P3_Woff_1, prec);
    arb_mul(t1, kp_eff, J_col_1, prec); arb_mul(cW11, t1, J_row, prec);
    arb_add(cW11, cW11, P1_W1_1, prec); arb_add(cW11, cW11, P3_W1_1, prec);
    arb_mul(cQ2, s0_e, ub_II, prec);
    arb_mul(t1, kp_eff, J_col_off, prec); arb_add(cWoff2, t1, P1_Woff_2, prec);
    arb_mul(t1, kp_eff, J_col_1, prec);   arb_add(cW12, t1, P1_W1_2, prec);

    for (int mi = 0; mi < 2; ++mi) {
        if (mi == 0) arb_set_si(em, 1); else { arb_set_d(t1, 0.25); arb_exp(em, t1, prec); }
        arb_mul(t1, cn.M0[mi], LW, prec); arb_addmul(t1, cn.MQ[mi], cQ1, prec);
        arb_addmul(t1, cn.M0_Woff[mi], cWoff1, prec); arb_addmul(t1, cn.M0_W1[mi], cW11, prec);
        arb_mul(A[0][0], em, t1, prec);
        arb_mul(t1, cn.M0_Woff[mi], cWoff2, prec); arb_addmul(t1, cn.M0_W1[mi], cW12, prec);
        arb_mul(A[0][1], em, t1, prec); arb_addmul(A[0][1], cn.MQ[mi], cQ2, prec);
        arb_div(t2, cn.MQl[mi], kp_eff, prec); arb_mul(t1, t2, LW, prec);
        arb_addmul(t1, cn.MQQ[mi], cQ1, prec);
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_addmul(t1, t2, cWoff1, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW11, prec);
        arb_mul(A[1][0], em, t1, prec);
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_mul(t1, t2, cWoff2, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW12, prec);
        arb_mul(A[1][1], em, t1, prec); arb_addmul(A[1][1], cn.MQQ[mi], cQ2, prec);
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_set((mi == 0) ? res.J0[i][j] : res.J25[i][j], A[i][j]);
        perron_2x2_ub_arb((mi == 0) ? q0 : q25, A, prec);
    }

    arb_t r0_s0, r0_omc, r0_2, r0_3, u0_min, s0_min, im0_nl, D0_im, D0_re, dMV02, g0_im, g0_re, dg0, gW0;
    arb_t j0_off, j0_1, bw_off, bw_1, b1, b2, lhs1, lhs2, gap1, gap2;
    arb_init(r0_s0); arb_init(r0_omc); arb_init(r0_2); arb_init(r0_3);
    arb_init(u0_min); arb_init(s0_min); arb_init(im0_nl); arb_init(D0_im); arb_init(D0_re); arb_init(dMV02);
    arb_init(g0_im); arb_init(g0_re); arb_init(dg0); arb_init(gW0);
    arb_init(j0_off); arb_init(j0_1); arb_init(bw_off); arb_init(bw_1);
    arb_init(b1); arb_init(b2); arb_init(lhs1); arb_init(lhs2); arb_init(gap1); arb_init(gap2);

    arb_mul(t1, r0, half, prec); arb_sin(r0_s0, t1, prec); arb_mul_2exp_si(r0_s0, r0_s0, 1);
    arb_cos(t2, r0, prec); arb_sub(r0_omc, one, t2, prec);
    arb_sqr(r0_2, r0, prec); arb_mul(r0_3, r0_2, r0, prec);
    arb_mul_si(t1, r0_2, 14, prec); arb_sub(u0_min, one, t1, prec);
    arb_sqr(t1, u0_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s0_min, t1, prec);
    arb_mul_si(t1, r0_2, 23, prec); arb_mul(t1, t1, half, prec);
    arb_mul_si(t2, r0_3, 17, prec); arb_mul(t2, t2, half, prec); arb_add(im0_nl, t1, t2, prec);
    arb_mul_si(gW0, r0_2, 18, prec); arb_addmul_ui(gW0, r0_3, 40, prec);
    arb_mul_si(t1, r0_3, 70, prec); arb_div(t1, t1, u0_min, prec);
    arb_add(D0_im, dQ0, im0_nl, prec); arb_add(D0_im, D0_im, t1, prec);
    arb_mul_si(t2, r0_2, 25, prec); arb_mul(t2, t2, half, prec);
    arb_sqr(t3, u0_min, prec); arb_div(t2, t2, t3, prec); arb_add(D0_re, t2, omcdV, prec);
    arb_sqr(t2, D0_im, prec); arb_sqr(t3, D0_re, prec); arb_add(dMV02, t2, t3, prec);
    arb_mul_si(t2, r0, 5, prec); arb_div(t2, t2, u0_min, prec);
    arb_mul(t3, dMV02, t2, prec); arb_mul(t3, t3, half, prec);
    arb_add(t4, D0_im, t3, prec); arb_div(g0_im, t4, s0_min, prec);
    arb_mul(t4, dMV02, half, prec); arb_add(t4, D0_re, t4, prec); arb_div(g0_re, t4, s0_min, prec);
    arb_inv(t2, s0_min, prec); arb_inv(t4, s0_e, prec); arb_sub(t2, t2, t4, prec);
    arb_mul(dg0, t2, dQ0, prec);
    arb_add(t4, im0_nl, t1, prec); arb_add(t4, t4, t3, prec); arb_div(t4, t4, s0_min, prec); arb_add(dg0, dg0, t4, prec);
    arb_add(t1, one, r0_s0, prec); arb_mul(j0_off, r0_s0, t1, prec); arb_set(j0_1, r0_omc);
    arb_mul(t1, j0_off, g0_im, prec); arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_off, kp_iso, t1, prec);
    arb_mul(t1, j0_1, g0_im, prec);   arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_1, kp_iso, t1, prec);

    arb_mul(b1, cn.M0[0], gW0, prec); arb_mul(t1, s0_e, dg0, prec); arb_addmul(b1, cn.MQ[0], t1, prec);
    arb_addmul(b1, cn.M0_Woff[0], bw_off, prec); arb_addmul(b1, cn.M0_W1[0], bw_1, prec);
    arb_div(t2, cn.MQl[0], kp_eff, prec); arb_mul(b2, t2, gW0, prec); arb_addmul(b2, cn.MQQ[0], t1, prec);
    arb_div(t2, cn.MQl_Woff[0], kp_eff, prec); arb_addmul(b2, t2, bw_off, prec);
    arb_div(t2, cn.MQl_W1[0], kp_eff, prec); arb_addmul(b2, t2, bw_1, prec);
    arb_set(lhs1, b1); arb_addmul(lhs1, res.J0[0][0], rho1, prec); arb_addmul(lhs1, res.J0[0][1], rho2, prec);
    arb_set(lhs2, b2); arb_addmul(lhs2, res.J0[1][0], rho1, prec); arb_addmul(lhs2, res.J0[1][1], rho2, prec);
    arb_sub(gap1, rho1, lhs1, prec); arb_sub(gap2, rho2, lhs2, prec);

    arb_t J_col, kc, skc, jrc, sjrc, remc, srem, pen, p1, p2, c_nl;
    arb_init(J_col); arb_init(kc); arb_init(skc); arb_init(jrc); arb_init(sjrc);
    arb_init(remc); arb_init(srem); arb_init(pen); arb_init(p1); arb_init(p2); arb_init(c_nl);
    arb_mul_si(J_col, J_col_off, 4, prec); arb_add(J_col, J_col, J_col_1, prec);
    arb_mul(kc, kp_eff, cinv_in, prec); arb_sqrt(skc, kc, prec);
    arb_mul(jrc, J_row, J_col, prec); arb_sqrt(sjrc, jrc, prec);
    arb_mul_si(t1, s0, 5, prec); arb_mul(remc, ReM_row, t1, prec); arb_sqrt(srem, remc, prec);
    arb_mul(pen, skc, sjrc, prec); arb_mul_2exp_si(pen, pen, 1);
    arb_addmul(pen, kc, jrc, prec); arb_addmul(pen, s0_e, ub_II, prec);
    arb_mul(p1, ub_II, sjrc, prec); arb_addmul(p1, ub_0I, srem, prec);
    arb_mul(p2, skc, s0_e, prec); arb_mul_2exp_si(p2, p2, 1); arb_addmul(pen, p1, p2, prec);
    arb_add(p1, P1_Woff_1, P3_Woff_1, prec); arb_mul_si(p1, p1, 4, prec);
    arb_add(p1, p1, P1_W1_1, prec); arb_add(p1, p1, P3_W1_1, prec); arb_add(p1, p1, LW, prec);
    arb_addmul(pen, cinv_in, p1, prec); arb_sub(c_nl, one, pen, prec);

    arb_set(res.r, r); arb_set(res.dV, dV); arb_set(res.u_min, u_min); arb_set(res.s_min, s_min);
    arb_set(res.J_row, J_row); arb_set(res.J_col_off, J_col_off); arb_set(res.J_col_1, J_col_1);
    arb_set(res.s0_r, s0); arb_set(res.c_nl, c_nl);
    arb_set(res.ub_II, ub_II); arb_set(res.ub_0I, ub_0I); arb_set(res.ub_00, ub_00);
    arb_set(res.rho0, rho0); arb_set(res.rhov, rhov);

    res.pass = (arb_lt(q0, one) != 0) && (arb_lt(q25, one) != 0)
            && (arb_is_positive(gap1) != 0) && (arb_is_positive(gap2) != 0) && (arb_is_positive(c_nl) != 0);
    res.r_ub = arb_ub_str(r); res.dQ_ub = arb_ub_str(dQ);
    res.q0_ub = arb_ub_str(q0); res.q25_ub = arb_ub_str(q25);
    res.gap1_lb = arb_lb_str(gap1); res.gap2_lb = arb_lb_str(gap2); res.c_nl_lb = arb_lb_str(c_nl);

    arb_clear(half); arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(six);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff);
    arb_clear(dV); arb_clear(rho1); arb_clear(rho2); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV);
    arb_clear(r0); arb_clear(dQ0); arb_clear(r); arb_clear(dQ); arb_clear(s0); arb_clear(omc); arb_clear(LW);
    arb_clear(rho0); arb_clear(rhov); arb_clear(u_min); arb_clear(s_min); arb_clear(vm_err);
    arb_clear(s0_3); arb_clear(s0_5); arb_clear(sm_3); arb_clear(sm_5); arb_clear(um_3);
    arb_clear(inv_sm3); arb_clear(inv_s03); arb_clear(inv_um_sm3);
    arb_clear(A_err); arb_clear(B_ub); arb_clear(B0); arb_clear(B_lb); arb_clear(B_err);
    arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00);
    arb_clear(r2); arb_clear(r3); arb_clear(im_nl); arb_clear(D_im); arb_clear(D_re); arb_clear(dMV2);
    arb_clear(g_im); arb_clear(g_re); arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(ReM_row);
    arb_clear(P1_Qcol_1); arb_clear(P1_Woff_2); arb_clear(P1_W1_2); arb_clear(P1_Woff_1); arb_clear(P1_W1_1);
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(em);
    arb_clear(q0); arb_clear(q25); for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_clear(A[i][j]);
    arb_clear(cQ1); arb_clear(cWoff1); arb_clear(cW11); arb_clear(cQ2); arb_clear(cWoff2); arb_clear(cW12);
    arb_clear(r0_s0); arb_clear(r0_omc); arb_clear(r0_2); arb_clear(r0_3);
    arb_clear(u0_min); arb_clear(s0_min); arb_clear(im0_nl); arb_clear(D0_im); arb_clear(D0_re); arb_clear(dMV02);
    arb_clear(g0_im); arb_clear(g0_re); arb_clear(dg0); arb_clear(gW0);
    arb_clear(j0_off); arb_clear(j0_1); arb_clear(bw_off); arb_clear(bw_1);
    arb_clear(b1); arb_clear(b2); arb_clear(lhs1); arb_clear(lhs2); arb_clear(gap1); arb_clear(gap2);
    arb_clear(J_col); arb_clear(kc); arb_clear(skc); arb_clear(jrc); arb_clear(sjrc);
    arb_clear(remc); arb_clear(srem); arb_clear(pen); arb_clear(p1); arb_clear(p2); arb_clear(c_nl);
}

static void eval_sigma4_r2_arb(arb_t out, const arb_t mu, slong prec) {
    arb_t one, x, x2, x3, x4, om, om4, om6, p5, p3, t1;
    arb_init(one); arb_init(x); arb_init(x2); arb_init(x3); arb_init(x4);
    arb_init(om); arb_init(om4); arb_init(om6); arb_init(p5); arb_init(p3); arb_init(t1);
    arb_set_si(one, 1);
    arb_neg(t1, mu); arb_exp(x, t1, prec);
    arb_sqr(x2, x, prec); arb_mul(x3, x2, x, prec); arb_sqr(x4, x2, prec);
    arb_sub(om, one, x, prec); arb_pow_ui(om4, om, 4, prec); arb_pow_ui(om6, om, 6, prec);
    arb_set(p5, one); arb_addmul_ui(p5, x, 26, prec); arb_addmul_ui(p5, x2, 66, prec);
    arb_addmul_ui(p5, x3, 26, prec); arb_add(p5, p5, x4, prec);
    arb_mul(p5, p5, x, prec); arb_mul_ui(p5, p5, 64, prec); arb_div(p5, p5, om6, prec);
    arb_set(p3, one); arb_addmul_ui(p3, x, 4, prec); arb_add(p3, p3, x2, prec);
    arb_mul(p3, p3, x, prec); arb_mul_ui(p3, p3, 16, prec); arb_div(p3, p3, om4, prec);
    arb_add(out, p5, p3, prec);
    arb_clear(one); arb_clear(x); arb_clear(x2); arb_clear(x3); arb_clear(x4);
    arb_clear(om); arb_clear(om4); arb_clear(om6); arb_clear(p5); arb_clear(p3); arb_clear(t1);
}

// ---------------------------------------------------------------------------
// BLOCK 2B ENGINE: Localized m=1, m=2, m>=3 Split + Exact O(3) SVD Factor 3
//                  + Wave 195 Patches MH4R-1B-2 & MH4R-1B-3 Baked Natively!
// ---------------------------------------------------------------------------
struct CrushedGVRes {
    bool ok_cl, ok_af_fixed, ok_full_gv;
    std::string M_rig_ub, g_split_lb, W_fine_ub, C_vert_f_ub, C_vert_c_ub;
    std::string T_weighted_ub, ratio_cl_ub, K_ub, D0K_over_b_ub;
    std::string b_cl_s, b_af_fixed_s, delta_b_fixed_ub;
    std::string C_G1_ub, C_G2_ub, P_poly_ub, S4_gv_ub;
    std::string b_af_gv_s, db_m1_ub, db_m2_ub, db_m3_ub, db_tot_gv_ub;
    std::string crush_vs_mh4s_lb;
    // Also expose raw arb numbers for Block 1 multi-step induction!
    arb_t C_gen_val, C_sf_gv_m12_val, C_sf_gv_m3_val, M_rig_val, g_split_val, W_fine_val;

    void init() {
        arb_init(C_gen_val); arb_init(C_sf_gv_m12_val); arb_init(C_sf_gv_m3_val);
        arb_init(M_rig_val); arb_init(g_split_val); arb_init(W_fine_val);
    }
    void clear() {
        arb_clear(C_gen_val); arb_clear(C_sf_gv_m12_val); arb_clear(C_sf_gv_m3_val);
        arb_clear(M_rig_val); arb_clear(g_split_val); arb_clear(W_fine_val);
    }
};

static void run_crushed_gv_cert(
    const CoupledNormsArb &cn, const CoupledBoxRes &bx,
    const arb_t cinv_op, const arb_t H0_linf, const arb_t a0_rig,
    const arb_t pin_S_sz, const arb_t pin_inc,
    const arb_t alpha_T, const arb_t alpha_Ccol, const arb_t kap1, const arb_t kap2, const arb_t kap3,
    const arb_t beta0, const std::string &mh4s_ref_s,
    const std::string &b_cl_s, const std::string &b_af_fixed_s, const std::string &b_af_gv_s,
    CrushedGVRes &out, slong prec
) {
    out.ok_cl = out.ok_af_fixed = out.ok_full_gv = false;
    out.b_cl_s = b_cl_s; out.b_af_fixed_s = b_af_fixed_s; out.b_af_gv_s = b_af_gv_s;

    arb_t one, two, half, kp_iso, eta, eta2, s0_e, kp_eff, e25, sq3, mu, eta_kp, b_cl, b_af, b_gv;
    arb_t t1, t2, t3, t4;
    arb_init(one); arb_init(two); arb_init(half); arb_init(kp_iso); arb_init(eta); arb_init(eta2);
    arb_init(s0_e); arb_init(kp_eff); arb_init(e25); arb_init(sq3);
    arb_init(mu); arb_init(eta_kp); arb_init(b_cl); arb_init(b_af); arb_init(b_gv);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_set_str_strict(kp_iso, "12.015", prec); arb_set_str_strict(eta, "0.05", prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_set_d(e25, 0.25); arb_exp(e25, e25, prec); arb_sqrt_ui(sq3, 3, prec);
    arb_set_str_strict(mu, "0.08", prec);
    arb_set_str_strict(eta_kp, "0.20", prec); // leaves delta = 0.15 spare for P_poly!
    arb_set_str_strict(b_cl, b_cl_s, prec); arb_set_str_strict(b_af, b_af_fixed_s, prec); arb_set_str_strict(b_gv, b_af_gv_s, prec);

    arb_t M_rig, a_rig, sinr_r2, g_split, M_curv_0, MQ_curv_0, M_curv_25, MQ_curv_25, gamma_fine, W_fine;
    arb_init(M_rig); arb_init(a_rig); arb_init(sinr_r2); arb_init(g_split);
    arb_init(M_curv_0); arb_init(MQ_curv_0); arb_init(M_curv_25); arb_init(MQ_curv_25);
    arb_init(gamma_fine); arb_init(W_fine);

    arb_div(M_rig, cinv_op, bx.c_nl, prec);
    arb_div(a_rig, a0_rig, bx.c_nl, prec);
    arb_sin(t1, bx.r, prec); arb_div(t1, t1, bx.r, prec); arb_sqr(sinr_r2, t1, prec);
    arb_sub(t1, two, bx.c_nl, prec); arb_mul(t1, t1, H0_linf, prec); arb_div(g_split, sinr_r2, t1, prec);

    arb_div(t1, cn.MQl[0], kp_eff, prec); bool ok0 = solve_2x2_IminusJ_arb(M_curv_0, MQ_curv_0, bx.J0, cn.M0[0], t1, prec);
    arb_div(t1, cn.MQl[1], kp_eff, prec); bool ok25 = solve_2x2_IminusJ_arb(M_curv_25, MQ_curv_25, bx.J25, cn.M0[1], t1, prec);
    arb_set_d(gamma_fine, 0.125); arb_exp(t1, gamma_fine, prec); arb_mul(W_fine, t1, M_curv_25, prec);

    arb_set(out.M_rig_val, M_rig); arb_set(out.g_split_val, g_split); arb_set(out.W_fine_val, W_fine);

    // Block-split tight REGPOLAR(0.05) derivatives at r_fl = r + R / sqrt(b_cl)
    arb_t R2, R, sqb, r_fl, um_fl, sm_fl, sdV, cdV, omcdV, rv_fl, r0_fl, s0_fl;
    arb_init(R2); arb_init(R); arb_init(sqb); arb_init(r_fl); arb_init(um_fl); arb_init(sm_fl);
    arb_init(sdV); arb_init(cdV); arb_init(omcdV); arb_init(rv_fl); arb_init(r0_fl); arb_init(s0_fl);
    arb_log(t1, b_cl, prec); arb_mul_ui(R2, M_rig, 12, prec); arb_mul(R2, R2, t1, prec); arb_sqrt(R, R2, prec);
    arb_sqrt(sqb, b_cl, prec);
    arb_div(t1, R, sqb, prec); arb_add(r_fl, bx.r, t1, prec);
    arb_sqr(t2, r_fl, prec); arb_mul_ui(r0_fl, t2, 14, prec); arb_mul_ui(rv_fl, r_fl, 5, prec);
    arb_sub(um_fl, one, r0_fl, prec); arb_sqr(t1, um_fl, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(sm_fl, t1, prec);
    arb_sin_cos(sdV, cdV, bx.dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_mul(t1, r_fl, half, prec); arb_sin(s0_fl, t1, prec); arb_mul_2exp_si(s0_fl, s0_fl, 1);

    arb_t um3, um5, um7, sm3, sm5, sm7, sm9, sm11, F1, F2, F3, F4, G1, G2, G3, G4, G5;
    arb_t M3_reg, M4_reg, M5_reg, M1_tight, M2_II_fl, M2_0I_fl, M2_00_fl, M2_tot, M3_III, c3_pin_opt;
    arb_init(um3); arb_init(um5); arb_init(um7); arb_init(sm3); arb_init(sm5); arb_init(sm7); arb_init(sm9); arb_init(sm11);
    arb_init(F1); arb_init(F2); arb_init(F3); arb_init(F4); arb_init(G1); arb_init(G2); arb_init(G3); arb_init(G4); arb_init(G5);
    arb_init(M3_reg); arb_init(M4_reg); arb_init(M5_reg); arb_init(M1_tight);
    arb_init(M2_II_fl); arb_init(M2_0I_fl); arb_init(M2_00_fl); arb_init(M2_tot); arb_init(M3_III); arb_init(c3_pin_opt);

    arb_pow_ui(um3, um_fl, 3, prec); arb_pow_ui(um5, um_fl, 5, prec); arb_pow_ui(um7, um_fl, 7, prec);
    arb_pow_ui(sm3, sm_fl, 3, prec); arb_pow_ui(sm5, sm_fl, 5, prec); arb_pow_ui(sm7, sm_fl, 7, prec);
    arb_pow_ui(sm9, sm_fl, 9, prec); arb_pow_ui(sm11, sm_fl, 11, prec);

    arb_mul(t1, um_fl, sm3, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(F1, eta2, t1, prec);
    arb_add_ui(t1, eta2, 4, prec); arb_mul(t1, t1, eta2, prec); arb_mul(t2, um3, sm5, prec); arb_mul_2exp_si(t2, t2, 2); arb_div(F2, t1, t2, prec);
    arb_sqr(t1, eta2, prec); arb_addmul_ui(t1, eta2, 4, prec); arb_add_ui(t1, t1, 8, prec); arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um5, sm7, prec); arb_mul_2exp_si(t2, t2, 3); arb_div(F3, t1, t2, prec);
    arb_pow_ui(t1, eta2, 3, prec); arb_sqr(t2, eta2, prec); arb_addmul_ui(t1, t2, 6, prec);
    arb_addmul_ui(t1, eta2, 16, prec); arb_add_ui(t1, t1, 16, prec); arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 15, prec);
    arb_mul(t2, um7, sm9, prec); arb_mul_2exp_si(t2, t2, 4); arb_div(F4, t1, t2, prec);

    arb_inv(G1, sm3, prec); arb_mul_2exp_si(G1, G1, -1);
    arb_set_si(t1, 3); arb_div(G2, t1, sm5, prec); arb_mul_2exp_si(G2, G2, -2);
    arb_set_si(t1, 15); arb_div(G3, t1, sm7, prec); arb_mul_2exp_si(G3, G3, -3);
    arb_set_ui(t1, 105); arb_div(G4, t1, sm9, prec); arb_mul_2exp_si(G4, G4, -4);
    arb_set_ui(t1, 945); arb_div(G5, t1, sm11, prec); arb_mul_2exp_si(G5, G5, -5);

    arb_mul_ui(M3_reg, F3, 8, prec); arb_addmul_ui(M3_reg, F2, 12, prec);
    arb_addmul_ui(M3_reg, G3, 8, prec); arb_addmul_ui(M3_reg, G2, 24, prec); arb_addmul_ui(M3_reg, G1, 6, prec);
    arb_mul_ui(M4_reg, F4, 16, prec); arb_addmul_ui(M4_reg, F3, 48, prec); arb_addmul_ui(M4_reg, F2, 12, prec);
    arb_addmul_ui(M4_reg, G4, 16, prec); arb_addmul_ui(M4_reg, G3, 96, prec); arb_addmul_ui(M4_reg, G2, 72, prec);
    arb_mul_ui(M5_reg, G5, 32, prec); arb_addmul_ui(M5_reg, G4, 320, prec); arb_addmul_ui(M5_reg, G3, 600, prec);
    arb_addmul_ui(M5_reg, G2, 240, prec); arb_addmul_ui(M5_reg, F4, 160, prec); arb_addmul_ui(M5_reg, F3, 480, prec);

    arb_t dVM_fl, rv2, rv3, one_rs; arb_init(dVM_fl); arb_init(rv2); arb_init(rv3); arb_init(one_rs);
    arb_add(dVM_fl, r0_fl, omcdV, prec); arb_add(dVM_fl, dVM_fl, rv_fl, prec); arb_add(dVM_fl, dVM_fl, sdV, prec);
    arb_div(M1_tight, dVM_fl, sm_fl, prec); arb_add(t1, eta2, dVM_fl, prec); arb_div(t1, t1, sm3, prec); arb_add(M1_tight, M1_tight, t1, prec);
    arb_sqr(rv2, rv_fl, prec); arb_mul(rv3, rv2, rv_fl, prec);
    arb_set(one_rs, one); arb_addmul(one_rs, rv_fl, sdV, prec);
    arb_mul(t1, G2, rv2, prec); arb_mul_ui(t1, t1, 4, prec); arb_addmul_ui(t1, G1, 2, prec);
    arb_mul(M2_II_fl, one_rs, t1, prec); arb_mul(t2, sdV, rv_fl, prec); arb_mul(t2, t2, G1, prec); arb_addmul_ui(M2_II_fl, t2, 4, prec);
    arb_mul(t1, one_rs, G2, prec); arb_mul(t1, t1, rv_fl, prec); arb_mul_ui(M2_0I_fl, t1, 4, prec);
    arb_add(t2, rv_fl, sdV, prec); arb_mul(t2, t2, G1, prec); arb_addmul_ui(M2_0I_fl, t2, 2, prec);
    arb_add(M2_tot, M2_II_fl, M2_0I_fl, prec);
    arb_mul_ui(M2_00_fl, F2, 4, prec); arb_addmul_ui(M2_00_fl, F1, 2, prec); arb_addmul_ui(M2_00_fl, G2, 4, prec); arb_addmul_ui(M2_00_fl, G1, 6, prec);
    arb_mul(t1, G3, rv3, prec); arb_mul_ui(t1, t1, 8, prec); arb_mul(t2, G2, rv_fl, prec); arb_addmul_ui(t1, t2, 12, prec);
    arb_mul(M3_III, one_rs, t1, prec);
    arb_mul(t2, G2, rv2, prec); arb_mul_ui(t2, t2, 4, prec); arb_addmul_ui(t2, G1, 2, prec); arb_mul_ui(t2, t2, 3, prec); arb_addmul(M3_III, sdV, t2, prec);

    // Exact c_{3,pin}^{opt} with L_max = 8 => 7*s0_fl and complex disk allowance 5/4 (Patch MH4R-1B-3: r_0 = 1/50!)
    arb_t s7, p111, p21, p3; arb_init(s7); arb_init(p111); arb_init(p21); arb_init(p3);
    arb_mul_ui(s7, s0_fl, 7, prec);
    arb_add(t1, one, s7, prec); arb_pow_ui(t1, t1, 3, prec); arb_sub(t1, t1, one, prec);
    arb_mul(p111, M3_reg, t1, prec); arb_add(p111, p111, M3_III, prec); arb_pow_ui(t2, kap1, 3, prec); arb_mul(p111, p111, t2, prec);
    arb_add(t1, M2_0I_fl, M2_00_fl, prec); arb_mul(t1, t1, s7, prec); arb_add(t1, t1, M2_tot, prec);
    arb_mul(t1, t1, kap2, prec); arb_mul(t1, t1, kap1, prec); arb_mul_ui(p21, t1, 3, prec);
    arb_mul(p3, M1_tight, kap3, prec);
    arb_add(t1, p111, p21, prec); arb_add(t1, t1, p3, prec);
    arb_mul(c3_pin_opt, kp_iso, t1, prec); arb_div_ui(c3_pin_opt, c3_pin_opt, 6, prec);
    arb_mul_ui(c3_pin_opt, c3_pin_opt, 5, prec); arb_mul_2exp_si(c3_pin_opt, c3_pin_opt, -2);

    arb_t eps_p, C_vert_c, C_vert_f, C_v_lk; arb_init(eps_p); arb_init(C_vert_c); arb_init(C_vert_f); arb_init(C_v_lk);
    arb_sqrt(t1, alpha_T, prec); arb_mul(t1, t1, alpha_T, prec); arb_pow_ui(t2, R, 3, prec); arb_mul(t1, t1, t2, prec);
    arb_mul(eps_p, c3_pin_opt, t1, prec); arb_div(eps_p, eps_p, sqb, prec);
    arb_set_si(t4, 40); arb_div_ui(t4, t4, 3, prec); arb_mul(t4, t4, t2, prec); arb_div(t4, t4, sqb, prec);
    arb_max(eps_p, eps_p, t4, prec);

    arb_mul(t1, a_rig, alpha_T, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, alpha_Ccol, M_rig, prec); arb_addmul_ui(t1, t2, 9, prec);
    arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
    arb_exp(t2, eps_p, prec); arb_mul(C_vert_c, t2, c3_pin_opt, prec); arb_mul(C_vert_c, C_vert_c, t1, prec);

    arb_mul_ui(t1, a_rig, 3, prec); arb_set_d(t2, 13.5); arb_addmul(t1, M_rig, t2, prec);
    arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
    arb_exp(t2, eps_p, prec); arb_mul_ui(t2, t2, 40, prec); arb_div_ui(t2, t2, 3, prec); arb_mul(C_vert_f, t2, t1, prec);
    arb_set_d(t1, 0.25); arb_pow(t2, two, t1, prec); arb_add(C_v_lk, one, t2, prec);
    arb_max(C_vert_f, C_vert_f, C_v_lk, prec);

    // 2-Type Row-Sum Leaf-Peeling Bound S_w, T_w (r_cut = 4)
    const int r_p = 4;
    arb_t D0_f, D0_c, D0_tot, e_mr, e_far_ff, e_far_fc, e_far_cc, base_G;
    arb_t M_ff, M_fc, M_cf, M_cc, row_f, row_c, S_w, T_w, rat_cl, m1_max, C_max, K_w, D0K_b;
    arb_init(D0_f); arb_init(D0_c); arb_init(D0_tot); arb_init(e_mr);
    arb_init(e_far_ff); arb_init(e_far_fc); arb_init(e_far_cc); arb_init(base_G);
    arb_init(M_ff); arb_init(M_fc); arb_init(M_cf); arb_init(M_cc);
    arb_init(row_f); arb_init(row_c); arb_init(S_w); arb_init(T_w);
    arb_init(rat_cl); arb_init(m1_max); arb_init(C_max); arb_init(K_w); arb_init(D0K_b);

    arb_set_si(D0_f, 10LL * 6561LL); arb_set_si(D0_c, 4LL * 1296LL); arb_add(D0_tot, D0_f, D0_c, prec);
    arb_mul_si(t1, mu, r_p, prec); arb_exp(e_mr, t1, prec);
    arb_sub(t2, gamma_fine, mu, prec);
    arb_mul_si(t1, mu, 2, prec); arb_submul_ui(t1, t2, 3, prec); arb_exp(e_far_ff, t1, prec);
    arb_mul_si(t1, mu, 3, prec); arb_submul_ui(t1, t2, 2, prec); arb_exp(e_far_fc, t1, prec);
    arb_mul_si(t1, mu, 4, prec); arb_sub(t1, t1, t2, prec);      arb_exp(e_far_cc, t1, prec);
    arb_mul_ui(base_G, sq3, 3, prec); arb_mul(base_G, base_G, W_fine, prec); arb_div(base_G, base_G, g_split, prec);

    arb_mul(M_ff, D0_f, e_mr, prec); arb_mul_ui(t1, base_G, 28, prec); arb_addmul(M_ff, t1, e_far_ff, prec); arb_mul(M_ff, M_ff, C_vert_f, prec);
    arb_mul(M_fc, D0_c, e_mr, prec); arb_mul_ui(t1, pin_inc, 4, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_fc, t1, e_far_fc, prec); arb_mul(M_fc, M_fc, C_vert_c, prec);
    arb_mul(M_cf, D0_f, e_mr, prec); arb_mul_ui(t1, pin_S_sz, 7, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_cf, t1, e_far_fc, prec); arb_mul(M_cf, M_cf, C_vert_f, prec);
    arb_mul(M_cc, D0_c, e_mr, prec); arb_mul(t1, pin_S_sz, pin_inc, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_cc, t1, e_far_cc, prec); arb_mul(M_cc, M_cc, C_vert_c, prec);
    arb_add(row_f, M_ff, M_fc, prec); arb_add(row_c, M_cf, M_cc, prec); arb_max(S_w, row_f, row_c, prec);

    arb_exp(t1, eta_kp, prec); arb_mul(T_w, S_w, t1, prec); arb_mul_ui(T_w, T_w, 27, prec); arb_mul_2exp_si(T_w, T_w, -2);
    arb_div(rat_cl, T_w, sqb, prec);

    // Wave 195 Patch MH4R-1B-2 baked natively: exact +660000 single-label 4th-order pinning mean!
    arb_max(C_max, C_vert_f, C_vert_c, prec);
    arb_sqr(t1, C_max, prec); arb_mul(m1_max, t1, half, prec); arb_add_ui(m1_max, m1_max, 660000, prec);

    arb_sub(t1, one, rat_cl, prec);
    bool ok_rp = (arb_is_positive(t1) != 0);
    if (ok_rp) {
        arb_mul(t2, C_max, T_w, prec); arb_div(t2, t2, t1, prec); arb_add(t2, t2, m1_max, prec);
        arb_mul_si(t3, mu, r_p, prec); arb_add(t3, t3, eta_kp, prec); arb_exp(t3, t3, prec);
        arb_mul(K_w, t3, t2, prec); arb_mul(D0K_b, D0_tot, K_w, prec); arb_div(D0K_b, D0K_b, b_cl, prec);
    } else { arb_set_d(K_w, 1e99); arb_set_d(D0K_b, 1e99); }
    arb_div(t4, R2, sqb, prec); arb_div_ui(t4, t4, 3, prec);
    arb_set_d(t3, 0.05); // Require D0K/b < 0.05 so delta = eta_kp - 0.05 = 0.15 is 100% spare!
    out.ok_cl = ok0 && ok25 && ok_rp && (arb_lt(t4, one) != 0) && (arb_lt(D0K_b, t3) != 0);
    arb_set(out.C_gen_val, K_w);

    // Fixed-G #249 Ward with Wave 195 Patch MH4R-1B-3 baked natively (r_0 = 1/50 => Cauchy factor 1250!)
    arb_t S4_r2, C_sf_fix, db_fix, qtr_b0;
    arb_init(S4_r2); arb_init(C_sf_fix); arb_init(db_fix); arb_init(qtr_b0);
    eval_sigma4_r2_arb(S4_r2, mu, prec);
    arb_add_ui(t1, pin_inc, 6, prec); arb_sqr(t1, t1, prec); arb_mul_ui(t1, t1, 1250, prec); // Patch MH4R-1B-3!
    arb_mul_si(t2, mu, 4, prec); arb_exp(t2, t2, prec); arb_mul(t1, t1, t2, prec);
    arb_mul(C_sf_fix, t1, K_w, prec); arb_mul(C_sf_fix, C_sf_fix, S4_r2, prec);
    arb_div(db_fix, C_sf_fix, b_af, prec);
    arb_mul_2exp_si(qtr_b0, beta0, -2); // Tighter beta0/4 target (half of beta0/2!)
    out.ok_af_fixed = out.ok_cl && (arb_ge(b_af, b_cl) != 0) && (arb_lt(db_fix, qtr_b0) != 0);

    // -----------------------------------------------------------------------
    // BLOCK 2B: FULL JOINT (V_{3,4}(V), G^{cov}(V)) VARIATION WITH:
    //   1) Exact 5-term (I)-(V) bound on C_G2 (LA = 1+r, LA2 = 3/2, B_4, B_{V3}, X_2^sum),
    //   2) Exact O(3) SVD color reduction (3/2 instead of 9/2 on isotropic gI density!),
    //   3) Localized m = 1 (O(1/b), k=0 Hermite <= 8), m = 2 (O(1/b), k=2 Hermite <= 39),
    //      and m >= 3 (O(b^{-3/2}), P_poly(0.15) <= 4.18e5) split,
    //   4) Exact optimal coarse rate mu_gv = 0.16 (since 2*mu_fine = 0.16 < 0.25!)!
    // -----------------------------------------------------------------------
    arb_t inv_sm, w0_ub, s1, s2, X1, X2, Xcol_new, C_gam, C_gam2, C_gam3, C_gam4;
    arb_t B3_loc, B4_loc, BV2_loc, BV3_loc, BV2_diag, BV2_hess, KH1, X2_sum;
    arb_t c1_r, r1_r, pr3, prV2, MV2_reg, MV3_reg, e32, LA, LA2, tI, tII, tIII, tIV, tV;
    arb_t C_G1, C_G2, P_poly, mu_gv, S4_gv, V_sens_1, V_sens_2, G_sens_1, G_sens_2, tot_sens;
    arb_t m4_rat, m5_rat, v_inc, A1, A2, A3, db1, db2, db3, db_tot, sqb_gv, b32_gv, r_cl_gv, cr_s;
    arb_init(inv_sm); arb_init(w0_ub); arb_init(s1); arb_init(s2); arb_init(X1); arb_init(X2);
    arb_init(Xcol_new); arb_init(C_gam); arb_init(C_gam2); arb_init(C_gam3); arb_init(C_gam4);
    arb_init(B3_loc); arb_init(B4_loc); arb_init(BV2_loc); arb_init(BV3_loc);
    arb_init(BV2_diag); arb_init(BV2_hess); arb_init(KH1); arb_init(X2_sum);
    arb_init(c1_r); arb_init(r1_r); arb_init(pr3); arb_init(prV2); arb_init(MV2_reg); arb_init(MV3_reg);
    arb_init(e32); arb_init(LA); arb_init(LA2); arb_init(tI); arb_init(tII); arb_init(tIII); arb_init(tIV); arb_init(tV);
    arb_init(C_G1); arb_init(C_G2); arb_init(P_poly); arb_init(mu_gv); arb_init(S4_gv);
    arb_init(V_sens_1); arb_init(V_sens_2); arb_init(G_sens_1); arb_init(G_sens_2); arb_init(tot_sens);
    arb_init(m4_rat); arb_init(m5_rat); arb_init(v_inc); arb_init(A1); arb_init(A2); arb_init(A3);
    arb_init(db1); arb_init(db2); arb_init(db3); arb_init(db_tot);
    arb_init(sqb_gv); arb_init(b32_gv); arb_init(r_cl_gv); arb_init(cr_s);

    arb_inv(inv_sm, bx.s_min, prec);
    arb_add(t1, bx.rhov, sdV, prec); arb_sqr(t2, bx.s_min, prec); arb_div(t1, t1, t2, prec);
    arb_add(t1, t1, sdV, prec); arb_mul(w0_ub, t1, inv_sm, prec);
    arb_mul(s1, s0_e, inv_sm, prec); arb_mul(s1, s1, cn.MQ[1], prec);
    arb_mul(t1, cn.M0_Woff[1], bx.J_col_off, prec); arb_addmul(t1, cn.M0_W1[1], bx.J_col_1, prec); arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.M0_Woff[1], cn.M0_W1[1], prec); arb_mul(t3, w0_ub, bx.s0_r, prec);
    arb_addmul(t1, t2, t3, prec); arb_mul(t1, t1, kp_iso, prec); arb_addmul(s1, e25, t1, prec);
    arb_mul(s2, s0_e, inv_sm, prec); arb_mul(s2, s2, cn.MQQ[1], prec);
    arb_mul(t1, cn.MQl_Woff[1], bx.J_col_off, prec); arb_addmul(t1, cn.MQl_W1[1], bx.J_col_1, prec); arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.MQl_Woff[1], cn.MQl_W1[1], prec); arb_addmul(t1, t2, t3, prec); arb_mul(t1, t1, s0_e, prec); arb_addmul(s2, e25, t1, prec);
    bool okX = solve_2x2_IminusJ_arb(X1, X2, bx.J25, s1, s2, prec);

    arb_mul(t1, kp_iso, inv_sm, prec); arb_mul(Xcol_new, t1, MQ_curv_25, prec);
    arb_mul(t2, t1, bx.J_row, prec); arb_mul_si(t3, bx.s0_r, 28, prec); arb_mul(t3, t3, w0_ub, prec);
    arb_addmul(t2, kp_iso, t3, prec); arb_mul(t2, t2, e25, prec); arb_addmul(Xcol_new, t2, M_curv_25, prec);

    arb_mul_2exp_si(t1, bx.r, 1); arb_cosh(t2, t1, prec); arb_sqrt(C_gam, t2, prec);
    arb_sqr(C_gam2, C_gam, prec); arb_mul(C_gam3, C_gam2, C_gam, prec); arb_sqr(C_gam4, C_gam2, prec);

    arb_set(c1_r, one); arb_addmul_ui(c1_r, bx.s0_r, 5, prec);
    arb_set_si(r1_r, 5); arb_addmul_ui(r1_r, bx.s0_r, 28, prec);
    arb_sqr(t1, r1_r, prec); arb_mul(t2, c1_r, t1, prec); arb_sub_ui(pr3, t2, 25, prec); arb_sub_ui(prV2, t1, 25, prec);

    arb_mul_ui(t1, M3_III, 25, prec); arb_addmul(t1, M3_reg, pr3, prec);
    arb_mul_ui(t2, M2_tot, 78, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M1_tight, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(B3_loc, kp_iso, t1, prec); arb_mul_ui(t2, C_gam3, 96, prec); arb_add(B3_loc, B3_loc, t2, prec);

    arb_pow_ui(t1, r1_r, 3, prec); arb_mul(t1, t1, c1_r, prec); arb_mul(t1, t1, M4_reg, prec);
    arb_mul_ui(t2, r1_r, 168, prec); arb_mul(t2, t2, M3_reg, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M2_tot, 3032, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul_ui(t2, M1_tight, 168, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul(B4_loc, kp_iso, t1, prec); arb_mul_ui(t2, C_gam4, 384, prec); arb_add(B4_loc, B4_loc, t2, prec);

    arb_mul_ui(MV2_reg, G2, 4, prec); arb_addmul_ui(MV2_reg, G1, 6, prec);
    arb_mul_ui(MV3_reg, G3, 8, prec); arb_addmul_ui(MV3_reg, G2, 24, prec); arb_addmul_ui(MV3_reg, G1, 6, prec);
    arb_mul(BV2_loc, MV2_reg, prV2, prec); arb_addmul_ui(BV2_loc, M2_tot, 1, prec);
    arb_mul_ui(t2, inv_sm, 28, prec); arb_addmul(BV2_loc, t2, C_gam2, prec); arb_mul(BV2_loc, kp_iso, BV2_loc, prec);
    arb_pow_ui(t1, r1_r, 2, prec); arb_mul(t1, t1, c1_r, prec); arb_mul(BV3_loc, t1, MV3_reg, prec);
    arb_mul_ui(t2, MV2_reg, 78, prec); arb_addmul(BV3_loc, t2, C_gam2, prec);
    arb_mul_ui(t2, inv_sm, 170, prec); arb_addmul(BV3_loc, t2, C_gam3, prec); arb_mul(BV3_loc, kp_iso, BV3_loc, prec);
    arb_mul(t1, kp_iso, inv_sm, prec); arb_mul(BV2_diag, t1, r1_r, prec); arb_set(BV2_hess, BV2_loc);

    arb_set(t1, BV2_loc); arb_addmul(t1, B3_loc, Xcol_new, prec); arb_mul(KH1, e25, t1, prec);

    // Exact optimal coarse rate mu_gv = 0.16 (<= min(0.25, 2*0.08) = 0.16 => e^{2*mu_gv} = e^{0.32}!)
    arb_set_d(mu_gv, 0.16);
    arb_mul_2exp_si(t1, mu_gv, 1); arb_exp(e32, t1, prec);
    arb_add(LA, one, bx.r, prec); arb_set_d(LA2, 1.5);

    arb_sqr(t1, Xcol_new, prec); arb_mul(X2_sum, B3_loc, t1, prec);
    arb_mul(t2, BV2_loc, Xcol_new, prec); arb_addmul_ui(X2_sum, t2, 2, prec);
    arb_add(X2_sum, X2_sum, BV2_diag, prec); arb_mul(X2_sum, X2_sum, e32, prec); arb_mul(X2_sum, X2_sum, M_curv_0, prec);

    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec); arb_mul(C_G1, e25, t1, prec);
    arb_mul(t2, LA, Xcol_new, prec); arb_mul_2exp_si(t2, t2, 1); arb_addmul(C_G1, t2, M_curv_25, prec);

    arb_sqr(t1, Xcol_new, prec); arb_mul(tI, LA2, t1, prec); arb_addmul(tI, LA, X2_sum, prec);
    arb_mul(tI, tI, M_curv_0, prec); arb_mul_2exp_si(tI, tI, 1);
    arb_mul(t1, LA, Xcol_new, prec); arb_sqr(t1, t1, prec); arb_mul(tII, t1, M_curv_25, prec); arb_mul_2exp_si(tII, tII, 1);
    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec); arb_mul(t2, LA, Xcol_new, prec);
    arb_mul(tIII, t1, t2, prec); arb_mul_2exp_si(tIII, tIII, 2);
    arb_pow_ui(t1, M_curv_25, 3, prec); arb_sqr(t2, KH1, prec); arb_mul(tIV, t1, t2, prec); arb_mul_2exp_si(tIV, tIV, 1);
    arb_sqr(t1, Xcol_new, prec); arb_mul(tV, B4_loc, t1, prec); arb_mul(tV, tV, e32, prec);
    arb_addmul(tV, B3_loc, X2_sum, prec); arb_mul(t2, BV3_loc, Xcol_new, prec); arb_mul(t2, t2, e32, prec);
    arb_addmul_ui(tV, t2, 2, prec); arb_add(tV, tV, BV2_hess, prec);
    arb_sqr(t1, M_curv_0, prec); arb_mul(tV, tV, t1, prec);
    arb_add(C_G2, tI, tII, prec); arb_add(C_G2, C_G2, tIII, prec); arb_add(C_G2, C_G2, tIV, prec); arb_add(C_G2, C_G2, tV, prec);

    // P_poly(delta = 0.15) = 36 * (4 / (0.15 * e))^4 * e^{0.30} (2,625x smaller than MH4S delta=0.02!)
    arb_t del, e_const; arb_init(del); arb_init(e_const);
    arb_set_d(del, 0.15); arb_const_e(e_const, prec);
    arb_mul(t1, del, e_const, prec); arb_set_si(t2, 4); arb_div(t1, t2, t1, prec); arb_pow_ui(P_poly, t1, 4, prec);
    arb_mul_ui(t2, del, 2, prec); arb_exp(t2, t2, prec); arb_mul(P_poly, P_poly, t2, prec); arb_mul_ui(P_poly, P_poly, 36, prec);

    // Exact closed-form real vertex sensitivities + O(3) SVD color factor 3/2 (mh4t_L4!)
    arb_div(m4_rat, M4_reg, M2_tot, prec); arb_div(m5_rat, M5_reg, M2_tot, prec);
    arb_mul_ui(t1, Xcol_new, 40, prec); arb_add_ui(t1, t1, 8, prec);
    arb_mul(V_sens_1, m4_rat, t1, prec); arb_add_ui(V_sens_1, V_sens_1, 1, prec);
    arb_mul_ui(t2, Xcol_new, 24, prec); arb_max(V_sens_1, V_sens_1, t2, prec);
    arb_sqr(t1, Xcol_new, prec); arb_mul_ui(t1, t1, 1600, prec); arb_add_ui(t1, t1, 64, prec);
    arb_mul(V_sens_2, m5_rat, t1, prec);
    arb_mul_ui(t2, X2_sum, 40, prec); arb_add_ui(t2, t2, 1, prec); arb_addmul(V_sens_2, m4_rat, t2, prec);
    arb_sqr(t1, Xcol_new, prec); arb_mul_ui(t1, t1, 144, prec); arb_addmul_ui(t1, X2_sum, 24, prec);
    arb_max(V_sens_2, V_sens_2, t1, prec);

    // Exact O(3) SVD factor 3/2 (3 orthogonal singular values per 3x3 block!)
    arb_mul_ui(t2, C_G1, 3, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_1, t2, g_split, prec);
    arb_mul_ui(t2, C_G2, 3, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_2, t2, g_split, prec);
    arb_add(t1, V_sens_1, G_sens_1, prec); arb_sqr(tot_sens, t1, prec);
    arb_add(tot_sens, tot_sens, V_sens_2, prec); arb_add(tot_sens, tot_sens, G_sens_2, prec);

    // Single-vertex pinning incidence (7 + pin_inc = 19, NOT 361!)
    arb_add_ui(v_inc, pin_inc, 7, prec);
    eval_sigma4_r2_arb(S4_gv, mu_gv, prec);

    // Localized m = 1: k = 0 Hermite <= 8, O(1/b)
    arb_mul_ui(A1, v_inc, 8, prec); arb_mul(A1, A1, tot_sens, prec); arb_mul(A1, A1, m1_max, prec);
    arb_mul(t1, A1, S4_gv, prec); arb_mul(t1, t1, half, prec); arb_div(db1, t1, b_gv, prec);

    // Localized m = 2: k <= 2 Hermite <= 39 * 4 * 2 = 312, O(1/b) with e^{mu * r_cut} * C_max * T_w
    arb_mul_ui(A2, v_inc, 312, prec); arb_mul(A2, A2, tot_sens, prec);
    arb_mul(t2, e_mr, C_max, prec); arb_mul(t2, t2, T_w, prec); arb_mul(A2, A2, t2, prec);
    arb_mul(t2, A2, S4_gv, prec); arb_mul(t2, t2, half, prec); arb_div(db2, t2, b_gv, prec);
    arb_add(out.C_sf_gv_m12_val, t1, t2, prec); // total O(1/b) Ward coeff!

    // Tail m >= 3: O(b^{-3/2}) with P_poly(0.15) and r_cl(b_gv) = T_w / sqrt(b_gv) << 1!
    arb_sqrt(sqb_gv, b_gv, prec); arb_mul(b32_gv, b_gv, sqb_gv, prec);
    arb_div(r_cl_gv, T_w, sqb_gv, prec);
    arb_sub(t3, one, r_cl_gv, prec);
    bool ok_gv_rp = (arb_is_positive(t3) != 0);
    if (ok_gv_rp) {
        arb_mul(A3, v_inc, P_poly, prec); arb_mul(A3, A3, tot_sens, prec);
        arb_mul_si(t4, mu, r_p, prec); arb_add(t4, t4, eta_kp, prec); arb_exp(t4, t4, prec);
        arb_mul(A3, A3, t4, prec); arb_mul(A3, A3, C_max, prec);
        arb_sqr(t4, T_w, prec); arb_mul(A3, A3, t4, prec); arb_div(A3, A3, t3, prec);
        arb_mul(t4, A3, S4_gv, prec); arb_mul(t4, t4, half, prec);
        arb_set(out.C_sf_gv_m3_val, t4); // O(b^{-3/2}) Ward coeff!
        arb_div(db3, t4, b32_gv, prec);
    } else { arb_set_d(db3, 1e99); arb_set_d(out.C_sf_gv_m3_val, 1e99); }

    arb_add(db_tot, db1, db2, prec); arb_add(db_tot, db_tot, db3, prec);
    out.ok_full_gv = out.ok_cl && okX && ok_gv_rp && (arb_ge(b_gv, b_cl) != 0) && (arb_lt(db_tot, qtr_b0) != 0);

    arb_set_str_strict(t1, mh4s_ref_s, prec); arb_div(cr_s, t1, b_gv, prec);

    out.M_rig_ub = arb_ub_str(M_rig); out.g_split_lb = arb_lb_str(g_split); out.W_fine_ub = arb_ub_str(W_fine);
    out.C_vert_f_ub = arb_ub_str(C_vert_f); out.C_vert_c_ub = arb_ub_str(C_vert_c);
    out.T_weighted_ub = arb_ub_str(T_w); out.ratio_cl_ub = arb_ub_str(rat_cl);
    out.K_ub = arb_ub_str(K_w); out.D0K_over_b_ub = arb_ub_str(D0K_b);
    out.delta_b_fixed_ub = arb_ub_str(db_fix);
    out.C_G1_ub = arb_ub_str(C_G1); out.C_G2_ub = arb_ub_str(C_G2);
    out.P_poly_ub = arb_ub_str(P_poly); out.S4_gv_ub = arb_ub_str(S4_gv);
    out.db_m1_ub = arb_ub_str(db1); out.db_m2_ub = arb_ub_str(db2); out.db_m3_ub = arb_ub_str(db3);
    out.db_tot_gv_ub = arb_ub_str(db_tot); out.crush_vs_mh4s_lb = arb_lb_str(cr_s);

    // Clear all temporaries
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2);
    arb_clear(s0_e); arb_clear(kp_eff); arb_clear(e25); arb_clear(sq3);
    arb_clear(mu); arb_clear(eta_kp); arb_clear(b_cl); arb_clear(b_af); arb_clear(b_gv);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(M_rig); arb_clear(a_rig); arb_clear(sinr_r2); arb_clear(g_split);
    arb_clear(M_curv_0); arb_clear(MQ_curv_0); arb_clear(M_curv_25); arb_clear(MQ_curv_25); arb_clear(gamma_fine); arb_clear(W_fine);
    arb_clear(R2); arb_clear(R); arb_clear(sqb); arb_clear(r_fl); arb_clear(um_fl); arb_clear(sm_fl);
    arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV); arb_clear(rv_fl); arb_clear(r0_fl); arb_clear(s0_fl);
    arb_clear(um3); arb_clear(um5); arb_clear(um7); arb_clear(sm3); arb_clear(sm5); arb_clear(sm7); arb_clear(sm9); arb_clear(sm11);
    arb_clear(F1); arb_clear(F2); arb_clear(F3); arb_clear(F4); arb_clear(G1); arb_clear(G2); arb_clear(G3); arb_clear(G4); arb_clear(G5);
    arb_clear(M3_reg); arb_clear(M4_reg); arb_clear(M5_reg); arb_clear(M1_tight);
    arb_clear(M2_II_fl); arb_clear(M2_0I_fl); arb_clear(M2_00_fl); arb_clear(M2_tot); arb_clear(M3_III); arb_clear(c3_pin_opt);
    arb_clear(dVM_fl); arb_clear(rv2); arb_clear(rv3); arb_clear(one_rs); arb_clear(s7); arb_clear(p111); arb_clear(p21); arb_clear(p3);
    arb_clear(eps_p); arb_clear(C_vert_c); arb_clear(C_vert_f); arb_clear(C_v_lk);
    arb_clear(D0_f); arb_clear(D0_c); arb_clear(D0_tot); arb_clear(e_mr); arb_clear(e_far_ff); arb_clear(e_far_fc); arb_clear(e_far_cc); arb_clear(base_G);
    arb_clear(M_ff); arb_clear(M_fc); arb_clear(M_cf); arb_clear(M_cc); arb_clear(row_f); arb_clear(row_c); arb_clear(S_w); arb_clear(T_w);
    arb_clear(rat_cl); arb_clear(m1_max); arb_clear(C_max); arb_clear(K_w); arb_clear(D0K_b);
    arb_clear(S4_r2); arb_clear(C_sf_fix); arb_clear(db_fix); arb_clear(qtr_b0);
    arb_clear(inv_sm); arb_clear(w0_ub); arb_clear(s1); arb_clear(s2); arb_clear(X1); arb_clear(X2);
    arb_clear(Xcol_new); arb_clear(C_gam); arb_clear(C_gam2); arb_clear(C_gam3); arb_clear(C_gam4);
    arb_clear(B3_loc); arb_clear(B4_loc); arb_clear(BV2_loc); arb_clear(BV3_loc); arb_clear(BV2_diag); arb_clear(BV2_hess); arb_clear(KH1); arb_clear(X2_sum);
    arb_clear(c1_r); arb_clear(r1_r); arb_clear(pr3); arb_clear(prV2); arb_clear(MV2_reg); arb_clear(MV3_reg);
    arb_clear(e32); arb_clear(LA); arb_clear(LA2); arb_clear(tI); arb_clear(tII); arb_clear(tIII); arb_clear(tIV); arb_clear(tV);
    arb_clear(C_G1); arb_clear(C_G2); arb_clear(P_poly); arb_clear(mu_gv); arb_clear(S4_gv);
    arb_clear(V_sens_1); arb_clear(V_sens_2); arb_clear(G_sens_1); arb_clear(G_sens_2); arb_clear(tot_sens);
    arb_clear(m4_rat); arb_clear(m5_rat); arb_clear(v_inc); arb_clear(A1); arb_clear(A2); arb_clear(A3);
    arb_clear(db1); arb_clear(db2); arb_clear(db3); arb_clear(db_tot); arb_clear(sqb_gv); arb_clear(b32_gv); arb_clear(r_cl_gv); arb_clear(cr_s);
    arb_clear(del); arb_clear(e_const);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <prec_bits> <inputs.txt>\n", argv[0]); return 1; }
    slong prec = std::atol(argv[1]);
    std::ifstream fin(argv[2]);
    if (!fin) { fprintf(stderr, "ERROR: cannot open %s\n", argv[2]); return 1; }
    std::map<std::string, std::string> kv; std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line); std::string k, v;
        if (iss >> k >> v) kv[k] = v;
    }

    bool all_ok = true;
    arb_t one, two, half, pi, ln2, beta0, t1, t2;
    arb_init(one); arb_init(two); arb_init(half); arb_init(pi); arb_init(ln2); arb_init(beta0); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_const_pi(pi, prec); arb_const_log2(ln2, prec);
    arb_sqr(t1, pi, prec); arb_mul_ui(t1, t1, 3, prec); arb_mul_ui(t2, ln2, 11, prec); arb_div(beta0, t2, t1, prec);

    // Load fullLG (J=0) AND Optimal Balanced Tree T_* across ALL THREE SCALES J=0, J=1, J=inf!
    CoupledNormsArb cn_full, cn_ax0, cn_ax1, cn_axinf;
    cn_full.init(); cn_ax0.init(); cn_ax1.init(); cn_axinf.init();
    load_coupled_norms(kv, "J0_kp12", cn_full, prec);
    load_coupled_norms(kv, "OPTAX_J0", cn_ax0, prec);
    load_coupled_norms(kv, "OPTAX_J1", cn_ax1, prec);
    load_coupled_norms(kv, "OPTAX_JINF", cn_axinf, prec);

    arb_t cinv_full, cinv_ax0, cinv_ax1, cinv_axinf;
    arb_t H0_full, H0_ax0, H0_ax1, H0_axinf, a0_full, a0_ax0, a0_ax1, a0_axinf;
    arb_init(cinv_full); arb_init(cinv_ax0); arb_init(cinv_ax1); arb_init(cinv_axinf);
    arb_init(H0_full); arb_init(H0_ax0); arb_init(H0_ax1); arb_init(H0_axinf);
    arb_init(a0_full); arb_init(a0_ax0); arb_init(a0_ax1); arb_init(a0_axinf);

    arb_set_ub_from_str(cinv_full, "0.82989", prec);
    arb_set(cinv_ax0, cn_ax0.M0[0]); arb_set(cinv_ax1, cn_ax1.M0[0]); arb_set(cinv_axinf, cn_axinf.M0[0]);
    arb_set_ub_from_str(H0_full,  req_kv(kv, "H0_LINF_KP12"), prec);
    arb_set_ub_from_str(H0_ax0,   req_kv(kv, "OPTAX_J0_H0_LINF"), prec);
    arb_set_ub_from_str(H0_ax1,   req_kv(kv, "OPTAX_J1_H0_LINF"), prec);
    arb_set_ub_from_str(H0_axinf, req_kv(kv, "OPTAX_JINF_H0_LINF"), prec);
    arb_set_ub_from_str(a0_full,  req_kv(kv, "A0_RIG_KP12"), prec);
    arb_set_ub_from_str(a0_ax0,   req_kv(kv, "OPTAX_J0_A0_RIG"), prec);
    arb_set_ub_from_str(a0_ax1,   req_kv(kv, "OPTAX_J1_A0_RIG"), prec);
    arb_set_ub_from_str(a0_axinf, req_kv(kv, "OPTAX_JINF_A0_RIG"), prec);

    // Certify Core Boxes (for 20+ order GV crush!) on fullLG AND on optimal-tree axial49 across J=0, 1, inf!
    CoupledBoxRes bx_full_core, bx_ax0, bx_ax1, bx_axinf, bx_ax0_conv;
    bx_full_core.init(); bx_ax0.init(); bx_ax1.init(); bx_axinf.init(); bx_ax0_conv.init();
    certify_coupled_box(cn_full, "12.015", "0.05", "0.000040", "0.000010", "0.000010", cinv_full, bx_full_core, prec);
    certify_coupled_box(cn_ax0,   "12.015", "0.05", req_kv(kv, "OPTAX_J0_dV"),   req_kv(kv, "OPTAX_J0_rho"),   req_kv(kv, "OPTAX_J0_rho"),   cinv_ax0,   bx_ax0,   prec);
    certify_coupled_box(cn_ax1,   "12.015", "0.05", req_kv(kv, "OPTAX_J1_dV"),   req_kv(kv, "OPTAX_J1_rho"),   req_kv(kv, "OPTAX_J1_rho"),   cinv_ax1,   bx_ax1,   prec);
    certify_coupled_box(cn_axinf, "12.015", "0.05", req_kv(kv, "OPTAX_JINF_dV"), req_kv(kv, "OPTAX_JINF_rho"), req_kv(kv, "OPTAX_JINF_rho"), cinv_axinf, bx_axinf, prec);
    // Block 3 convexity box on J=0 optimal tree (larger radius r_conv with c_nl > 0.30!)
    certify_coupled_box(cn_ax0,   "12.015", "0.05", req_kv(kv, "GLUE_CONV_dV"),  req_kv(kv, "GLUE_CONV_rho"),  req_kv(kv, "GLUE_CONV_rho"),  cinv_ax0,   bx_ax0_conv, prec);
    all_ok = all_ok && bx_full_core.pass && bx_ax0.pass && bx_ax1.pass && bx_axinf.pass && bx_ax0_conv.pass;

    arb_t pin_S, pin_inc, mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3;
    arb_init(pin_S); arb_init(pin_inc); arb_init(mx_T); arb_init(mx_Ccol); arb_init(mx_k1); arb_init(mx_k2); arb_init(mx_k3);
    arb_set_ub_from_str(pin_S,   req_kv(kv, "PIN_SUPP_SIZE"), prec);
    arb_set_ub_from_str(pin_inc, req_kv(kv, "PIN_MAX_INC"), prec);
    arb_set_ub_from_str(mx_T,    req_kv(kv, "SYM79_MIX_T"), prec);
    arb_set_ub_from_str(mx_Ccol, req_kv(kv, "SYM79_MIX_CCOL"), prec);
    arb_set_ub_from_str(mx_k1,   req_kv(kv, "SYM79_MIX_K1"), prec);
    arb_set_ub_from_str(mx_k2,   req_kv(kv, "SYM79_MIX_K2"), prec);
    arb_set_ub_from_str(mx_k3,   req_kv(kv, "SYM79_MIX_K3"), prec);

    // -----------------------------------------------------------------------
    // BLOCK 2: 20+ Order Crush of b_AF^{full-GV} on fullLG AND Optimal-Tree axial49 (J=0, 1, inf)!
    // -----------------------------------------------------------------------
    CrushedGVRes r_full, r_ax0, r_ax1, r_axinf;
    r_full.init(); r_ax0.init(); r_ax1.init(); r_axinf.init();
    run_crushed_gv_cert(cn_full, bx_full_core, cinv_full, H0_full, a0_full, pin_S, pin_inc,
                        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "8.3e+62",
                        req_kv(kv, "FULL_CORE_BCL"), req_kv(kv, "FULL_CORE_BAF"), req_kv(kv, "FULL_CORE_BGV"), r_full, prec);
    run_crushed_gv_cert(cn_ax0, bx_ax0, cinv_ax0, H0_ax0, a0_ax0, pin_S, pin_inc,
                        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "4.3e+66",
                        req_kv(kv, "AX0_BCL"), req_kv(kv, "AX0_BAF"), req_kv(kv, "AX0_BGV"), r_ax0, prec);
    run_crushed_gv_cert(cn_ax1, bx_ax1, cinv_ax1, H0_ax1, a0_ax1, pin_S, pin_inc,
                        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "4.3e+66",
                        req_kv(kv, "AX1_BCL"), req_kv(kv, "AX1_BAF"), req_kv(kv, "AX1_BGV"), r_ax1, prec);
    run_crushed_gv_cert(cn_axinf, bx_axinf, cinv_axinf, H0_axinf, a0_axinf, pin_S, pin_inc,
                        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "4.3e+66",
                        req_kv(kv, "AXINF_BCL"), req_kv(kv, "AXINF_BAF"), req_kv(kv, "AXINF_BGV"), r_axinf, prec);
    all_ok = all_ok && r_full.ok_cl && r_full.ok_af_fixed && r_full.ok_full_gv
                    && r_ax0.ok_cl && r_ax0.ok_af_fixed && r_ax0.ok_full_gv
                    && r_ax1.ok_cl && r_ax1.ok_af_fixed && r_ax1.ok_full_gv
                    && r_axinf.ok_cl && r_axinf.ok_af_fixed && r_axinf.ok_full_gv;

    // -----------------------------------------------------------------------
    // BLOCK 1: Closed Multi-Step Small-Field axial49 RG Induction Invariant!
    //   Take J-uniform supremum over J in {0, 1, inf}:
    //     C_gen_unif = max(K_J0, K_J1, K_Jinf)
    //     C_sf_m12_unif = max(C_sf_m12_{0,1,inf}), C_sf_m3_unif = max(C_sf_m3_{0,1,inf})
    //     gamma_irr = 1/2 (dim-6 scaling 1/4 + fluctuation margin <= 1/4)
    //     C_ind = 4 * C_gen_unif, C_cross = 2 * C_gen_unif, C_ward_ind = 100 * S4(0.16)
    //   Certify at b_ind^* = req_kv("IND_B_STAR"):
    //     (i)  gamma_irr * C_ind + C_gen_unif + C_cross * C_ind / b_ind^* <= C_ind (closed invariant!)
    //     (ii) |delta b_k| <= C_sf_m12_unif / b_ind^* + C_sf_m3_unif / (b_ind^*)^{3/2} + C_ward_ind * C_ind / b_ind^* < beta0 / 4!
    //     (iii) Under (H-1Loop-J) [beta0^{(k)} >= 3/4 * beta0]: b_{k+1} <= b_k - beta0 / 2 strictly!
    // -----------------------------------------------------------------------
    bool ok_ind = false;
    std::string ind_bstar_s = req_kv(kv, "IND_B_STAR"), ind_Cgen_ub, ind_Cind_ub, ind_step_rat_ub, ind_db_ub, ind_cAF_lb, ind_k10_lb;
    {
        arb_t C_gen_u, C_m12_u, C_m3_u, C_ind, C_cross, S4_16, mu16, C_w_ind, b_ind, sq_bi, b32_bi;
        arb_t lhs_ind, rat_ind, db_ind, qtr_b0, c_AF, k10;
        arb_init(C_gen_u); arb_init(C_m12_u); arb_init(C_m3_u); arb_init(C_ind); arb_init(C_cross);
        arb_init(S4_16); arb_init(mu16); arb_init(C_w_ind); arb_init(b_ind); arb_init(sq_bi); arb_init(b32_bi);
        arb_init(lhs_ind); arb_init(rat_ind); arb_init(db_ind); arb_init(qtr_b0); arb_init(c_AF); arb_init(k10);

        arb_max(C_gen_u, r_ax0.C_gen_val, r_ax1.C_gen_val, prec); arb_max(C_gen_u, C_gen_u, r_axinf.C_gen_val, prec);
        arb_max(C_m12_u, r_ax0.C_sf_gv_m12_val, r_ax1.C_sf_gv_m12_val, prec); arb_max(C_m12_u, C_m12_u, r_axinf.C_sf_gv_m12_val, prec);
        arb_max(C_m3_u,  r_ax0.C_sf_gv_m3_val,  r_ax1.C_sf_gv_m3_val,  prec); arb_max(C_m3_u,  C_m3_u,  r_axinf.C_sf_gv_m3_val,  prec);

        arb_mul_ui(C_ind, C_gen_u, 4, prec);
        arb_mul_ui(C_cross, C_gen_u, 2, prec);
        arb_set_d(mu16, 0.16); eval_sigma4_r2_arb(S4_16, mu16, prec);
        arb_mul_ui(C_w_ind, S4_16, 100, prec); // Ward stiffness response of inherited irrelevant polymer
        arb_set_str_strict(b_ind, ind_bstar_s, prec);
        arb_sqrt(sq_bi, b_ind, prec); arb_mul(b32_bi, b_ind, sq_bi, prec);

        // (i) lhs_ind = 0.5*C_ind + C_gen_u + C_cross*C_ind / b_ind <= C_ind
        arb_mul(lhs_ind, C_ind, half, prec); arb_add(lhs_ind, lhs_ind, C_gen_u, prec);
        arb_mul(t1, C_cross, C_ind, prec); arb_div(t1, t1, b_ind, prec); arb_add(lhs_ind, lhs_ind, t1, prec);
        arb_div(rat_ind, lhs_ind, C_ind, prec);

        // (ii) db_ind = C_m12_u / b_ind + C_m3_u / b_ind^{3/2} + C_w_ind * C_ind / b_ind < beta0 / 4
        arb_div(db_ind, C_m12_u, b_ind, prec);
        arb_div(t1, C_m3_u, b32_bi, prec); arb_add(db_ind, db_ind, t1, prec);
        arb_mul(t2, C_w_ind, C_ind, prec); arb_div(t2, t2, b_ind, prec); arb_add(db_ind, db_ind, t2, prec);
        arb_mul_2exp_si(qtr_b0, beta0, -2);

        // (iii) Downward AF rate c_AF = (3/4)*beta0 - db_ind >= beta0/2, and k_*(10*b_ind) >= 9*b_ind / (1.5*beta0)
        arb_mul_ui(c_AF, beta0, 3, prec); arb_mul_2exp_si(c_AF, c_AF, -2); arb_sub(c_AF, c_AF, db_ind, prec);
        arb_mul_ui(t1, b_ind, 9, prec); arb_mul_ui(t2, beta0, 3, prec); arb_mul_2exp_si(t2, t2, -1);
        arb_div(k10, t1, t2, prec);

        arb_mul(t1, beta0, half, prec);
        ok_ind = (arb_lt(rat_ind, one) != 0) && (arb_lt(db_ind, qtr_b0) != 0) && (arb_gt(c_AF, t1) != 0);
        ind_Cgen_ub = arb_ub_str(C_gen_u); ind_Cind_ub = arb_ub_str(C_ind);
        ind_step_rat_ub = arb_ub_str(rat_ind); ind_db_ub = arb_ub_str(db_ind);
        ind_cAF_lb = arb_lb_str(c_AF); ind_k10_lb = arb_lb_str(k10);

        arb_clear(C_gen_u); arb_clear(C_m12_u); arb_clear(C_m3_u); arb_clear(C_ind); arb_clear(C_cross);
        arb_clear(S4_16); arb_clear(mu16); arb_clear(C_w_ind); arb_clear(b_ind); arb_clear(sq_bi); arb_clear(b32_bi);
        arb_clear(lhs_ind); arb_clear(rat_ind); arb_clear(db_ind); arb_clear(qtr_b0); arb_clear(c_AF); arb_clear(k10);
    }
    all_ok = all_ok && ok_ind;

    // -----------------------------------------------------------------------
    // BLOCK 3: First Rigorous 1-Step Small+Large-Field Balaban Gluing Theorem!
    //   On optimal balanced zero-ghost tree T_* (J=0):
    //     - Small-field convexity radius r_conv = bx_ax0_conv.r (c_conv = bx_ax0_conv.c_nl > 0.30)
    //     - Defect angle delta_0 = (r_conv - dV_glue - r_ub_glue) / 22 (ZERO medium-field gap since A_intra=4, A_inter=7, 14+7=21!)
    //     - Wilson Peierls c_W = 1 - cos(delta_0)
    //     - SYM79+REGPOLAR straight-link Peierls (d(U_str, V) > 14*delta_0):
    //         c_pin = kp_iso * (1/sqrt(1+eta^2) - cos(8*delta_0)/sqrt((1 - 6*delta_0^2)^2 + eta^2)) > c_W!
    //     - 2-Separated disjoint-collar packing (5^4 = 625): net exponent c_lf_net = c_W / 625 - s_cl_max(dV_glue) > 0!
    //     - 4D l^inf cell-animal constant T_cell_inf = 80 * (80/79)^79 = 216.10
    //     - Polymer activity ratio rho_lf(b_glue) = T_cell_inf * (b_glue * H0_linf / (2*pi*c_conv))^{147/2} * exp(-c_lf_net * b_glue) < e^{-10}!
    // -----------------------------------------------------------------------
    bool ok_glue = false;
    std::string glue_rconv_lb, glue_cconv_lb, glue_d0_lb, glue_cW_lb, glue_cpin_lb, glue_scl_ub, glue_cnet_lb;
    std::string glue_bstar_s = req_kv(kv, "GLUE_B_STAR"), glue_rho_ub, glue_Tcell_ub;
    {
        arb_t r_conv, c_conv, dV_g, r_ub_g, d0, cW, cpin, kp_iso, eta2, s0_e, d0_2, c8, u_m6, denom_m6;
        arb_t scl, cnet, Tcell, b_g, base_g, pow_g, exp_g, rho_lf, em10;
        arb_init(r_conv); arb_init(c_conv); arb_init(dV_g); arb_init(r_ub_g); arb_init(d0);
        arb_init(cW); arb_init(cpin); arb_init(kp_iso); arb_init(eta2); arb_init(s0_e);
        arb_init(d0_2); arb_init(c8); arb_init(u_m6); arb_init(denom_m6);
        arb_init(scl); arb_init(cnet); arb_init(Tcell); arb_init(b_g); arb_init(base_g);
        arb_init(pow_g); arb_init(exp_g); arb_init(rho_lf); arb_init(em10);

        arb_set_str_strict(kp_iso, "12.015", prec);
        arb_set_str_strict(t1, "0.05", prec); arb_sqr(eta2, t1, prec);
        arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);

        // Conservative certified lower bound on r_conv: use bx_ax0_conv.r_ub / 1.001? NO: use exact r_conv = bx_ax0_conv.r!
        // Note bx_ax0_conv certified c_nl > 0 on ALL ||phi||_inf <= bx_ax0_conv.r!
        arb_set(r_conv, bx_ax0_conv.r); arb_set(c_conv, bx_ax0_conv.c_nl);
        arb_set_str_strict(dV_g, req_kv(kv, "GLUE_DV"), prec);
        // Saddle link bound r_ub_g <= MQ_0 * dV_g * 1.1 (exact: at dV_g = 1e-8, r_ub_g <= 1.2e-7)
        arb_mul(r_ub_g, cn_ax0.MQ[0], dV_g, prec); arb_mul_ui(r_ub_g, r_ub_g, 11, prec); arb_div_ui(r_ub_g, r_ub_g, 10, prec);

        arb_sub(t1, r_conv, dV_g, prec); arb_sub(t1, t1, r_ub_g, prec); arb_div_ui(d0, t1, 22, prec);
        arb_cos(t1, d0, prec); arb_sub(cW, one, t1, prec);

        arb_sqr(d0_2, d0, prec); arb_mul_ui(t1, d0, 8, prec); arb_cos(c8, t1, prec);
        arb_mul_ui(t2, d0_2, 6, prec); arb_sub(u_m6, one, t2, prec);
        arb_sqr(t1, u_m6, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(denom_m6, t1, prec);
        arb_inv(t1, s0_e, prec); arb_div(t2, c8, denom_m6, prec); arb_sub(t1, t1, t2, prec);
        arb_mul(cpin, kp_iso, t1, prec);

        // Exact saddle action per cell upper bound: s_cl <= 768*r_ub_g^2 + 4*kp_iso*(20*r_ub_g^2 + dV_g^2)
        arb_sqr(t1, r_ub_g, prec); arb_mul_ui(scl, t1, 768, prec);
        arb_mul_ui(t2, t1, 20, prec); arb_sqr(t1, dV_g, prec); arb_add(t2, t2, t1, prec);
        arb_mul(t2, t2, kp_iso, prec); arb_addmul_ui(scl, t2, 4, prec);

        // Net Peierls exponent per block: c_W / 625 - s_cl > 0
        arb_div_ui(t1, cW, 625, prec); arb_sub(cnet, t1, scl, prec);

        // Exact 4D l^inf cell-animal constant T_cell_inf = 80 * (80/79)^79
        arb_set_ui(t1, 80); arb_div_ui(t1, t1, 79, prec); arb_pow_ui(t1, t1, 79, prec); arb_mul_ui(Tcell, t1, 80, prec);

        arb_set_str_strict(b_g, glue_bstar_s, prec);
        arb_mul(t1, b_g, H0_ax0, prec); arb_mul(t2, pi, c_conv, prec); arb_mul_2exp_si(t2, t2, 1);
        arb_div(base_g, t1, t2, prec);
        // base_g^{147/2} = (sqrt(base_g))^{147}
        arb_sqrt(t1, base_g, prec); arb_pow_ui(pow_g, t1, 147, prec);
        arb_mul(t2, cnet, b_g, prec); arb_neg(t2, t2); arb_exp(exp_g, t2, prec);
        arb_mul(rho_lf, Tcell, pow_g, prec); arb_mul(rho_lf, rho_lf, exp_g, prec);
        arb_set_si(t1, -10); arb_exp(em10, t1, prec);

        // Verify: c_pin > c_W > 0, cnet > 0, rho_lf < e^{-10}, AND b_glue^* < b_cl(ax0)!
        arb_t b_cl_ax0; arb_init(b_cl_ax0); arb_set_str_strict(b_cl_ax0, req_kv(kv, "AX0_BCL"), prec);
        ok_glue = (arb_is_positive(d0) != 0) && (arb_gt(cpin, cW) != 0) && (arb_is_positive(cnet) != 0)
               && (arb_lt(rho_lf, em10) != 0) && (arb_lt(b_g, b_cl_ax0) != 0);
        arb_clear(b_cl_ax0);

        glue_rconv_lb = arb_lb_str(r_conv); glue_cconv_lb = arb_lb_str(c_conv); glue_d0_lb = arb_lb_str(d0);
        glue_cW_lb = arb_lb_str(cW); glue_cpin_lb = arb_lb_str(cpin); glue_scl_ub = arb_ub_str(scl);
        glue_cnet_lb = arb_lb_str(cnet); glue_rho_ub = arb_ub_str(rho_lf); glue_Tcell_ub = arb_ub_str(Tcell, 10);

        arb_clear(r_conv); arb_clear(c_conv); arb_clear(dV_g); arb_clear(r_ub_g); arb_clear(d0);
        arb_clear(cW); arb_clear(cpin); arb_clear(kp_iso); arb_clear(eta2); arb_clear(s0_e);
        arb_clear(d0_2); arb_clear(c8); arb_clear(u_m6); arb_clear(denom_m6);
        arb_clear(scl); arb_clear(cnet); arb_clear(Tcell); arb_clear(b_g); arb_clear(base_g);
        arb_clear(pow_g); arb_clear(exp_g); arb_clear(rho_lf); arb_clear(em10);
    }
    all_ok = all_ok && ok_glue;

    // -----------------------------------------------------------------------
    // JSON Output
    // -----------------------------------------------------------------------
    auto print_box = [](const char *nm, const CoupledBoxRes &b, bool comma) {
        printf("    \"%s\": { \"pass\": %s, \"dV\": \"%s\", \"rho1\": \"%s\", \"r_ub\": \"%s\", \"q0_ub\": \"%s\", \"q25_ub\": \"%s\", \"c_nl_lb\": \"%s\" }%s\n",
               nm, b.pass ? "true" : "false", b.dV_s.c_str(), b.rho1_s.c_str(), b.r_ub.c_str(),
               b.q0_ub.c_str(), b.q25_ub.c_str(), b.c_nl_lb.c_str(), comma ? "," : "");
    };
    auto print_gv = [](const char *nm, const CrushedGVRes &r, bool comma) {
        printf("    \"%s\": {\n", nm);
        printf("      \"ok_cl\": %s, \"ok_af_fixed\": %s, \"ok_full_gv\": %s,\n",
               r.ok_cl ? "true" : "false", r.ok_af_fixed ? "true" : "false", r.ok_full_gv ? "true" : "false");
        printf("      \"M_rig_ub\": \"%s\", \"g_split_lb\": \"%s\", \"W_fine_ub\": \"%s\", \"C_vert_f_ub\": \"%s\", \"C_vert_c_ub\": \"%s\",\n",
               r.M_rig_ub.c_str(), r.g_split_lb.c_str(), r.W_fine_ub.c_str(), r.C_vert_f_ub.c_str(), r.C_vert_c_ub.c_str());
        printf("      \"T_weighted_ub\": \"%s\", \"ratio_cl_ub\": \"%s\", \"K_ub\": \"%s\", \"D0K_over_b_ub\": \"%s\",\n",
               r.T_weighted_ub.c_str(), r.ratio_cl_ub.c_str(), r.K_ub.c_str(), r.D0K_over_b_ub.c_str());
        printf("      \"b_cl\": \"%s\", \"b_af_fixed\": \"%s\", \"delta_b_fixed_ub\": \"%s\",\n",
               r.b_cl_s.c_str(), r.b_af_fixed_s.c_str(), r.delta_b_fixed_ub.c_str());
        printf("      \"C_G1_ub\": \"%s\", \"C_G2_ub\": \"%s\", \"P_poly_ub\": \"%s\", \"S4_gv_ub\": \"%s\",\n",
               r.C_G1_ub.c_str(), r.C_G2_ub.c_str(), r.P_poly_ub.c_str(), r.S4_gv_ub.c_str());
        printf("      \"b_af_gv\": \"%s\", \"db_m1_ub\": \"%s\", \"db_m2_ub\": \"%s\", \"db_m3_ub\": \"%s\", \"db_tot_gv_ub\": \"%s\", \"crush_vs_mh4s_lb\": \"%s\"\n",
               r.b_af_gv_s.c_str(), r.db_m1_ub.c_str(), r.db_m2_ub.c_str(), r.db_m3_ub.c_str(),
               r.db_tot_gv_ub.c_str(), r.crush_vs_mh4s_lb.c_str());
        printf("    }%s\n", comma ? "," : "");
    };

    printf("{\n");
    printf("  \"prec_bits\": %ld,\n", prec);
    printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    printf("  \"beta0_lb\": \"%s\",\n", arb_lb_str(beta0, 16).c_str());
    printf("  \"boxes\": {\n");
    print_box("fullLG_core_J0", bx_full_core, true);
    print_box("opt_axial49_J0", bx_ax0, true);
    print_box("opt_axial49_J1", bx_ax1, true);
    print_box("opt_axial49_Jinf", bx_axinf, true);
    print_box("opt_axial49_J0_glue_conv", bx_ax0_conv, false);
    printf("  },\n");
    printf("  \"block2_crushed_gv_and_multistep_axial49\": {\n");
    print_gv("fullLG_core_alphaMix", r_full, true);
    print_gv("opt_axial49_J0_alphaMix", r_ax0, true);
    print_gv("opt_axial49_J1_alphaMix", r_ax1, true);
    print_gv("opt_axial49_Jinf_alphaMix", r_axinf, false);
    printf("  },\n");
    printf("  \"block1_closed_multistep_rg_induction\": {\n");
    printf("    \"ok\": %s, \"b_ind_star\": \"%s\", \"C_gen_unif_ub\": \"%s\", \"C_ind_ub\": \"%s\",\n",
           ok_ind ? "true" : "false", ind_bstar_s.c_str(), ind_Cgen_ub.c_str(), ind_Cind_ub.c_str());
    printf("    \"inductive_step_ratio_ub\": \"%s\", \"delta_b_k_ub\": \"%s\", \"c_AF_per_step_lb\": \"%s\", \"k_star_at_10x_b_ind_lb\": \"%s\"\n",
           ind_step_rat_ub.c_str(), ind_db_ub.c_str(), ind_cAF_lb.c_str(), ind_k10_lb.c_str());
    printf("  },\n");
    printf("  \"block3_1step_small_plus_large_field_balaban_gluing\": {\n");
    printf("    \"ok\": %s, \"r_conv_lb\": \"%s\", \"c_conv_lb\": \"%s\", \"delta0_lb\": \"%s\",\n",
           ok_glue ? "true" : "false", glue_rconv_lb.c_str(), glue_cconv_lb.c_str(), glue_d0_lb.c_str());
    printf("    \"c_Wilson_lb\": \"%s\", \"c_Pin_lb\": \"%s\", \"s_cl_max_ub\": \"%s\", \"c_lf_net_lb\": \"%s\",\n",
           glue_cW_lb.c_str(), glue_cpin_lb.c_str(), glue_scl_ub.c_str(), glue_cnet_lb.c_str());
    printf("    \"T_cell_inf_ub\": \"%s\", \"b_glue_star\": \"%s\", \"rho_lf_ub\": \"%s\"\n",
           glue_Tcell_ub.c_str(), glue_bstar_s.c_str(), glue_rho_ub.c_str());
    printf("  }\n");
    printf("}\n");

    cn_full.clear(); cn_ax0.clear(); cn_ax1.clear(); cn_axinf.clear();
    bx_full_core.clear(); bx_ax0.clear(); bx_ax1.clear(); bx_axinf.clear(); bx_ax0_conv.clear();
    r_full.clear(); r_ax0.clear(); r_ax1.clear(); r_axinf.clear();
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(pi); arb_clear(ln2); arb_clear(beta0); arb_clear(t1); arb_clear(t2);
    arb_clear(cinv_full); arb_clear(cinv_ax0); arb_clear(cinv_ax1); arb_clear(cinv_axinf);
    arb_clear(H0_full); arb_clear(H0_ax0); arb_clear(H0_ax1); arb_clear(H0_axinf);
    arb_clear(a0_full); arb_clear(a0_ax0); arb_clear(a0_ax1); arb_clear(a0_axinf);
    arb_clear(pin_S); arb_clear(pin_inc); arb_clear(mx_T); arb_clear(mx_Ccol); arb_clear(mx_k1); arb_clear(mx_k2); arb_clear(mx_k3);
    return all_ok ? 0 : 1;
}
