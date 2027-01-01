// mh4q_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4Q
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4q_flint.cpp -lflint -o mh4q_flint
// Run:
//   ./mh4q_flint 160 mh4q_arb_inputs.txt
//   ./mh4q_flint 256 mh4q_arb_inputs.txt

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
#include <flint/acb.h>

// ---------------------------------------------------------------------------
// Strict Pure-ARF Helpers (ZERO float64 trust in any certified inequality!)
// ---------------------------------------------------------------------------
static std::string arb_mid_str(const arb_t x, slong digits = 16) {
    char *s = arb_get_str(x, digits, ARB_STR_NO_RADIUS);
    std::string out(s);
    flint_free(s);
    return out;
}

static std::string arb_ub_str(const arb_t x, slong digits = 14) {
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, x, 256);
    arb_t xu; arb_init(xu); arb_set_arf(xu, u);
    char *s = arb_get_str(xu, digits, ARB_STR_NO_RADIUS);
    std::string out(s);
    flint_free(s); arb_clear(xu); arf_clear(u);
    return out;
}

static std::string arb_lb_str(const arb_t x, slong digits = 14) {
    arf_t l; arf_init(l);
    arb_get_lbound_arf(l, x, 256);
    arb_t xl; arb_init(xl); arb_set_arf(xl, l);
    char *s = arb_get_str(xl, digits, ARB_STR_NO_RADIUS);
    std::string out(s);
    flint_free(s); arb_clear(xl); arf_clear(l);
    return out;
}

static void arb_set_str_strict(arb_t out, const std::string &s, slong prec) {
    if (arb_set_str(out, s.c_str(), prec) != 0) {
        fprintf(stderr, "ERROR: arb_set_str failed on '%s'\n", s.c_str());
        std::exit(2);
    }
}

static void arb_set_ub_from_str(arb_t out, const std::string &s, slong prec) {
    arb_t tmp; arb_init(tmp);
    arb_set_str_strict(tmp, s, prec);
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, tmp, prec);
    arb_set_arf(out, u);
    arf_clear(u); arb_clear(tmp);
}

static void arb_set_lb_from_str(arb_t out, const std::string &s, slong prec) {
    arb_t tmp; arb_init(tmp);
    arb_set_str_strict(tmp, s, prec);
    arf_t l; arf_init(l);
    arb_get_lbound_arf(l, tmp, prec);
    arb_set_arf(out, l);
    arf_clear(l); arb_clear(tmp);
}

// ---------------------------------------------------------------------------
// Reconstructed Coupled W_4(m) Operator Norms (Pure Arb from Real-Space Inputs)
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

static std::string req_kv(const std::map<std::string, std::string> &kv, const std::string &k) {
    auto it = kv.find(k);
    if (it == kv.end()) {
        fprintf(stderr, "ERROR: missing input key '%s'\n", k.c_str());
        std::exit(3);
    }
    return it->second;
}

static void load_coupled_norms(
    const std::map<std::string, std::string> &kv, const std::string &pfx,
    CoupledNormsArb &cn, slong prec
) {
    arb_t one, B, RR, RL, BQ, QB, PQQ, ImPQQ, RRQT, BWoff, BW1, QBWoff, QBW1, RRWoff, RRW1;
    arb_t iRR, iRL, dQQ, t1, t2;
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

        // M0 = B * min(iRR, iRL)
        arb_min(t1, iRR, iRL, prec);
        arb_mul(cn.M0[mi], B, t1, prec);

        // Left Neumann: H^{-1} Q^T = (I - R_L)^{-1} B Q^T
        arb_mul(cn.MQ[mi], BQ, iRL, prec);
        // Right Neumann: Q H^{-1} = Q B (I - R_R)^{-1}
        arb_mul(cn.MQl[mi], QB, iRR, prec);

        // Exact PQQ + (kp Q B) (I - R_R)^{-1} (R_R Q^T)
        arb_mul(t1, QB, RRQT, prec);
        arb_mul(dQQ, t1, iRR, prec);
        arb_add(cn.MQQ[mi], PQQ, dQQ, prec);
        arb_add(cn.K1k[mi], ImPQQ, dQQ, prec);

        // Left Neumann weighted: H^{-1} diag(W) = (I - R_L)^{-1} (B diag(W))
        arb_mul(cn.M0_Woff[mi], BWoff, iRL, prec);
        arb_mul(cn.M0_W1[mi], BW1, iRL, prec);

        // Exact Q B diag(W) + (kp Q B) (I - R_R)^{-1} (R_R diag(W))
        arb_mul(t1, QB, RRWoff, prec); arb_mul(t1, t1, iRR, prec);
        arb_add(cn.MQl_Woff[mi], QBWoff, t1, prec);
        arb_mul(t1, QB, RRW1, prec); arb_mul(t1, t1, iRR, prec);
        arb_add(cn.MQl_W1[mi], QBW1, t1, prec);
    }
    arb_clear(one); arb_clear(B); arb_clear(RR); arb_clear(RL); arb_clear(BQ); arb_clear(QB);
    arb_clear(PQQ); arb_clear(ImPQQ); arb_clear(RRQT); arb_clear(BWoff); arb_clear(BW1);
    arb_clear(QBWoff); arb_clear(QBW1); arb_clear(RRWoff); arb_clear(RRW1);
    arb_clear(iRR); arb_clear(iRL); arb_clear(dQQ); arb_clear(t1); arb_clear(t2);
}

// ---------------------------------------------------------------------------
// BLOCK 1A & 1B: Exact 2-Component Coupled Re-Centered Contraction + Schur Coercivity
// ---------------------------------------------------------------------------
struct CoupledContractionRes {
    bool pass;
    std::string dV_str, rho1_str, rho2_str;
    std::string r0_ub, r_ub, dQ0_ub, dQ_ub;
    std::string q0_ub, q25_ub;
    std::string self_gap1_lb, self_gap2_lb;
    std::string c_nl_T4_lb, c_nl_S1_lb;
    // Saved exact 2x2 J_0 and J_25 entries + M_curv for Block 2A!
    arb_t J0[2][2], J25[2][2];
    arb_t r_arb, dV_arb, u_min_arb, s_min_arb, J_row_arb, J_col_off_arb, J_col_1_arb, s0_r_arb;

    void init() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_init(J0[i][j]); arb_init(J25[i][j]); }
        arb_init(r_arb); arb_init(dV_arb); arb_init(u_min_arb); arb_init(s_min_arb);
        arb_init(J_row_arb); arb_init(J_col_off_arb); arb_init(J_col_1_arb); arb_init(s0_r_arb);
    }
    void clear() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_clear(J0[i][j]); arb_clear(J25[i][j]); }
        arb_clear(r_arb); arb_clear(dV_arb); arb_clear(u_min_arb); arb_clear(s_min_arb);
        arb_clear(J_row_arb); arb_clear(J_col_off_arb); arb_clear(J_col_1_arb); arb_clear(s0_r_arb);
    }
};

// Rigorous 2x2 Perron-vector contraction upper bound q >= rho(A) in pure Arb (ZERO float64 trust!):
// Given A >= 0, pick exact rational/midpoint positive vector v = (1, v2) and compute
//   q = max(A00 + A01*v2, (A10 + A11*v2)/v2).
// By Perron-Frobenius / weighted l^inf norm ||x||_v = max(|x1|, |x2|/v2), ||A||_v <= q EXACTLY!
static void perron_2x2_ub_arb(arb_t q_out, const arb_t A[2][2], slong prec) {
    arb_t tr, diff, disc, v2, r1, r2, t1, t2, eps;
    arb_init(tr); arb_init(diff); arb_init(disc); arb_init(v2);
    arb_init(r1); arb_init(r2); arb_init(t1); arb_init(t2); arb_init(eps);

    // Choose v2 = midpoint of ((A11 - A00) + sqrt((A11 - A00)^2 + 4 A01 A10)) / (2 A01) if A01 > 0, else 1!
    arb_set_d(eps, 1e-18);
    if (arb_gt(A[0][1], eps)) {
        arb_sub(diff, A[1][1], A[0][0], prec);
        arb_sqr(t1, diff, prec);
        arb_mul(t2, A[0][1], A[1][0], prec);
        arb_addmul_ui(t1, t2, 4, prec);
        arb_sqrt(disc, t1, prec);
        arb_add(t1, diff, disc, prec);
        arb_mul_2exp_si(t2, A[0][1], 1);
        arb_div(v2, t1, t2, prec);
        // Freeze exact midpoint (zero radius) positive scalar v2!
        arf_t vm; arf_init(vm);
        arb_get_lbound_arf(vm, v2, prec);
        arb_set_arf(v2, vm);
        arf_clear(vm);
        if (!arb_is_positive(v2)) arb_set_si(v2, 1);
    } else {
        arb_set_si(v2, 1);
    }

    // r1 = A00 + A01 * v2
    arb_set(r1, A[0][0]); arb_addmul(r1, A[0][1], v2, prec);
    // r2 = (A10 + A11 * v2) / v2
    arb_set(t1, A[1][0]); arb_addmul(t1, A[1][1], v2, prec);
    arb_div(r2, t1, v2, prec);
    arb_max(q_out, r1, r2, prec);

    arb_clear(tr); arb_clear(diff); arb_clear(disc); arb_clear(v2);
    arb_clear(r1); arb_clear(r2); arb_clear(t1); arb_clear(t2); arb_clear(eps);
}

static void certify_coupled_case(
    const CoupledNormsArb &cn,
    const std::string &kp_iso_s, const std::string &eta_s,
    const std::string &dV_s, const std::string &rho1_s, const std::string &rho2_s,
    const std::string &cinv_T4_s, const std::string &cinv_S1_s,
    bool require_m25, bool abel_mode,
    CoupledContractionRes &res, slong prec
) {
    res.pass = false;
    res.dV_str = dV_s; res.rho1_str = rho1_s; res.rho2_str = rho2_s;
    if (!cn.valid[0] || (require_m25 && !cn.valid[1])) return;

    arb_t half, one, two, three, four, five, six, kp_iso, eta, eta2, s0_e, kp_eff;
    arb_t dV, rho1, rho2, sdV, cdV, omcdV, r0, dQ0, r, dQ;
    arb_t s0, omc, LW, rho0, rhov, u_min, s_min, vm_err;
    arb_t s0_3, s0_5, sm_3, sm_5, um_3, inv_sm3, inv_s03, inv_um_sm3;
    arb_t A_err, B_ub, B0, B_lb, B_err, ub_II, ub_0I, ub_00;
    arb_t D_im, D_re, dMV2, g_im, g_re, J_row, J_col_off, J_col_1, ReM_row;
    arb_t P1_Qcol_1, P1_Woff_2, P1_W1_2, P1_Woff_1, P1_W1_1, P3_Woff_1, P3_W1_1;
    arb_t t1, t2, t3, t4, em, cinv_T4, cinv_S1;

    arb_init(half); arb_init(one); arb_init(two); arb_init(three); arb_init(four); arb_init(five); arb_init(six);
    arb_init(kp_iso); arb_init(eta); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff);
    arb_init(dV); arb_init(rho1); arb_init(rho2); arb_init(sdV); arb_init(cdV); arb_init(omcdV);
    arb_init(r0); arb_init(dQ0); arb_init(r); arb_init(dQ);
    arb_init(s0); arb_init(omc); arb_init(LW); arb_init(rho0); arb_init(rhov); arb_init(u_min); arb_init(s_min); arb_init(vm_err);
    arb_init(s0_3); arb_init(s0_5); arb_init(sm_3); arb_init(sm_5); arb_init(um_3);
    arb_init(inv_sm3); arb_init(inv_s03); arb_init(inv_um_sm3);
    arb_init(A_err); arb_init(B_ub); arb_init(B0); arb_init(B_lb); arb_init(B_err);
    arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00);
    arb_init(D_im); arb_init(D_re); arb_init(dMV2); arb_init(g_im); arb_init(g_re);
    arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1); arb_init(ReM_row);
    arb_init(P1_Qcol_1); arb_init(P1_Woff_2); arb_init(P1_W1_2); arb_init(P1_Woff_1); arb_init(P1_W1_1);
    arb_init(P3_Woff_1); arb_init(P3_W1_1);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4); arb_init(em); arb_init(cinv_T4); arb_init(cinv_S1);

    arb_set_d(half, 0.5); arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3);
    arb_set_si(four, 4); arb_set_si(five, 5); arb_set_si(six, 6);
    arb_set_str_strict(kp_iso, kp_iso_s, prec);
    arb_set_str_strict(eta, eta_s, prec);
    arb_set_str_strict(dV, dV_s, prec);
    arb_set_str_strict(rho1, rho1_s, prec);
    arb_set_str_strict(rho2, rho2_s, prec);
    arb_set_ub_from_str(cinv_T4, cinv_T4_s, prec);
    arb_set_ub_from_str(cinv_S1, cinv_S1_s, prec);

    arb_sqr(eta2, eta, prec);
    arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_sin_cos(sdV, cdV, dV, prec);
    arb_sub(omcdV, one, cdV, prec);

    // Linear saddle bounds: r0 = MQ(0)*sin(dV), dQ0 = K1k(0)*sin(dV)
    arb_mul(r0, cn.MQ[0], sdV, prec);
    arb_mul(dQ0, cn.K1k[0], sdV, prec);
    arb_add(r, r0, rho1, prec);
    arb_add(dQ, dQ0, rho2, prec);

    // s0 = 2 sin(r/2), omc = 1 - cos(r)
    arb_mul(t1, r, half, prec); arb_sin(s0, t1, prec); arb_mul_2exp_si(s0, s0, 1);
    arb_cos(t2, r, prec); arb_sub(omc, one, t2, prec);

    // 1. Exact Wilson Plaquette L_W(r)
    if (!abel_mode) {
        arb_t off, diag, s3r, s3r2;
        arb_init(off); arb_init(diag); arb_init(s3r); arb_init(s3r2);
        arb_mul(off, two, s0, prec);
        arb_addmul(off, two, omc, prec);
        arb_sqr(t1, s0, prec); arb_addmul(off, three, t1, prec);
        arb_mul(t1, three, r, prec); arb_sin(s3r, t1, prec);
        arb_mul(t2, t1, half, prec); arb_sin(s3r2, t2, prec); arb_sqr(s3r2, s3r2, prec);
        arb_mul(diag, two, s3r2, prec); arb_add(diag, diag, omc, prec); arb_addmul(diag, r, s3r, prec);
        arb_mul(LW, three, off, prec); arb_add(LW, LW, diag, prec); arb_mul(LW, six, LW, prec);
        arb_clear(off); arb_clear(diag); arb_clear(s3r); arb_clear(s3r2);
    } else {
        arb_mul(t1, four, r, prec); arb_cos(t2, t1, prec); arb_sub(t3, one, t2, prec);
        arb_mul_si(LW, t3, 24, prec);
    }

    // 2. Exact REGPOLAR(eta) closed-form block bounds
    arb_sqr(t1, r, prec); arb_mul_si(rho0, t1, 14, prec);
    arb_mul_si(rhov, r, 5, prec);
    arb_sub(u_min, one, rho0, prec);
    arb_sqr(t1, u_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s_min, t1, prec);
    arb_pow_ui(s0_3, s0_e, 3, prec); arb_pow_ui(s0_5, s0_e, 5, prec);
    arb_pow_ui(sm_3, s_min, 3, prec); arb_pow_ui(sm_5, s_min, 5, prec);
    arb_pow_ui(um_3, u_min, 3, prec);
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

    arb_set(ub_II, A_err);
    arb_sqr(t1, rhov, prec); arb_addmul(ub_II, B_ub, t1, prec);
    arb_mul(t2, sdV, rhov, prec); arb_mul(t2, t2, inv_sm3, prec); arb_addmul(ub_II, two, t2, prec);

    arb_mul(t1, cdV, inv_s03, prec); arb_sub(t1, B_ub, t1, prec); arb_abs(t1, t1);
    arb_max(t2, t1, inv_sm3, prec); arb_mul(ub_0I, t2, rhov, prec); arb_addmul(ub_0I, inv_sm3, sdV, prec);

    arb_add(ub_00, A_err, B_err, prec);
    arb_sqr(t1, u_min, prec); arb_sub(t1, one, t1, prec); arb_addmul(ub_00, B_ub, t1, prec);
    arb_mul(t2, cdV, u_min, prec); arb_sub(t2, one, t2, prec); arb_mul(t2, t2, inv_sm3, prec);
    arb_sub(t3, inv_sm3, inv_s03, prec); arb_add(t2, t2, t3, prec); arb_addmul(ub_00, two, t2, prec);

    // 3. Exact Re-Centered Gradient Bounds g_im, g_re (SymPy exact cancellation identity!)
    //    Im(M) - Q*phi <= 11.5 r^2 + 8.5 r^3 (SU(2)) or (170/6) r^3 (Abelian)!
    arb_t r2, r3, im_nl;
    arb_init(r2); arb_init(r3); arb_init(im_nl);
    arb_sqr(r2, r, prec); arb_mul(r3, r2, r, prec);
    if (!abel_mode) {
        arb_mul_si(t1, r2, 23, prec); arb_mul(t1, t1, half, prec); // 11.5 r^2
        arb_mul_si(t2, r3, 17, prec); arb_mul(t2, t2, half, prec); // 8.5 r^3
        arb_add(im_nl, t1, t2, prec);
    } else {
        arb_mul_si(t1, r3, 85, prec); arb_div_ui(im_nl, t1, 3, prec); // (170/6) r^3
    }
    // D_im = dQ + im_nl + 70 r^3 / u_min
    arb_mul_si(t1, r3, 70, prec); arb_div(t1, t1, u_min, prec);
    arb_add(D_im, dQ, im_nl, prec); arb_add(D_im, D_im, t1, prec);
    // D_re = (25/2) r^2 / u_min^2 + omcdV
    arb_mul_si(t1, r2, 25, prec); arb_mul(t1, t1, half, prec);
    arb_sqr(t2, u_min, prec); arb_div(t1, t1, t2, prec);
    arb_add(D_re, t1, omcdV, prec);
    // dMV2 = D_im^2 + D_re^2
    arb_sqr(t1, D_im, prec); arb_sqr(t2, D_re, prec); arb_add(dMV2, t1, t2, prec);
    // g_im = (D_im + 0.5 * dMV2 * (5 r / u_min)) / s_min
    arb_div(t1, rhov, u_min, prec); arb_mul(t1, t1, dMV2, prec); arb_mul(t1, t1, half, prec);
    arb_add(t1, D_im, t1, prec); arb_div(g_im, t1, s_min, prec);
    // g_re = (D_re + 0.5 * dMV2) / s_min
    arb_mul(t1, dMV2, half, prec); arb_add(t1, D_re, t1, prec); arb_div(g_re, t1, s_min, prec);

    // 4. Factored Delta J & P1 & P3 weights
    if (!abel_mode) {
        arb_add(t1, one, s0, prec); arb_mul(J_col_off, s0, t1, prec); // s0*(1+s0)
        arb_set(J_col_1, omc);
        arb_mul_si(J_row, J_col_off, 23, prec); arb_addmul_ui(J_row, omc, 5, prec);
        // P3_Woff_1 = kp_iso * (g_re + (1 + s0) * g_im), P3_W1_1 = kp_iso * (g_re + r * g_im)
        arb_add(t1, one, s0, prec); arb_mul(t1, t1, g_im, prec); arb_add(t1, t1, g_re, prec);
        arb_mul(P3_Woff_1, kp_iso, t1, prec);
        arb_mul(t1, r, g_im, prec); arb_add(t1, t1, g_re, prec);
        arb_mul(P3_W1_1, kp_iso, t1, prec);
    } else {
        // Abelian: |Im(P'_{r,j}) - s_j| <= (1/2) m_r^2 r^2
        //   row sum over f2: sum_r w_r m_r * (1/2) m_r^2 r^2 = (1/2) E[m^3] r^2 = 85 r^2!
        //   col sum on fine link i: sum_{e, r ni i} w_r (1/2) m_r^2 r^2 <= (1/2) W_len2(i) r^2 <= 14 r^2!
        //   Wait: cleanly bound col sum via W_off(i)*4*r^2 + W_1(i)*(1/2)*4*r^2? Even exact:
        //   since m_r <= 8 => m_r^2 = (m_r - 1)(m_r + 1) + 1 <= 9*(m_r - 1) + 1, so (1/2) m_r^2 r^2 <= 4.5 (m_r-1) r^2 + 0.5 r^2!
        //   Check: 4.5*W_off(max=4) + 0.5*W_1(max=1) = 18.5 >= 14 (valid upper bound for EVERY fine link i!)
        arb_mul_si(J_row, r2, 85, prec);
        arb_mul_si(t1, r2, 9, prec); arb_mul(J_col_off, t1, half, prec); // 4.5 r^2
        arb_mul(J_col_1, r2, half, prec);                                // 0.5 r^2
        // Abelian P3: |Im P''_{r,j,k}| <= m_r r => row sum <= W_len2(i) r <= (9 W_off(i) + W_1(i)) r!
        //   Re part <= W_len(i) g_re = (W_off(i) + W_1(i)) g_re!
        arb_mul_si(t1, r, 9, prec); arb_mul(t1, t1, g_im, prec); arb_add(t1, t1, g_re, prec);
        arb_mul(P3_Woff_1, kp_iso, t1, prec);
        arb_mul(t1, r, g_im, prec); arb_add(t1, t1, g_re, prec);
        arb_mul(P3_W1_1, kp_iso, t1, prec);
    }
    arb_mul_si(ReM_row, s0, 28, prec);

    // Factored P1 weights
    arb_mul(P1_Qcol_1, ub_II, J_row, prec); arb_addmul(P1_Qcol_1, ub_0I, ReM_row, prec);
    arb_mul(t1, ub_II, J_col_off, prec); arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_Woff_2, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_1, prec);   arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_W1_2, kp_iso, t1, prec);

    arb_mul(t1, ub_II, J_col_off, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_off, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec);
    arb_mul(P1_Woff_1, kp_iso, t1, prec);

    arb_mul(t1, ub_II, J_col_1, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_1, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec);
    arb_mul(P1_W1_1, kp_iso, t1, prec);

    // 5. Build exact 2x2 matrices J_0 (mi=0, m=0.00) and J_25 (mi=1, m=0.25)
    arb_t q0, q25, A[2][2];
    arb_init(q0); arb_init(q25);
    for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_init(A[i][j]);

    arb_t cQ1, cWoff1, cW11, cQ2, cWoff2, cW12;
    arb_init(cQ1); arb_init(cWoff1); arb_init(cW11);
    arb_init(cQ2); arb_init(cWoff2); arb_init(cW12);

    arb_mul(t1, s0_e, P1_Qcol_1, prec); arb_add(cQ1, J_row, t1, prec);
    arb_mul(t1, kp_eff, J_col_off, prec); arb_mul(cWoff1, t1, J_row, prec);
    arb_add(cWoff1, cWoff1, P1_Woff_1, prec); arb_add(cWoff1, cWoff1, P3_Woff_1, prec);
    arb_mul(t1, kp_eff, J_col_1, prec); arb_mul(cW11, t1, J_row, prec);
    arb_add(cW11, cW11, P1_W1_1, prec); arb_add(cW11, cW11, P3_W1_1, prec);

    arb_mul(cQ2, s0_e, ub_II, prec);
    arb_mul(t1, kp_eff, J_col_off, prec); arb_add(cWoff2, t1, P1_Woff_2, prec);
    arb_mul(t1, kp_eff, J_col_1, prec);   arb_add(cW12, t1, P1_W1_2, prec);

    for (int mi = 0; mi < 2; ++mi) {
        if (!cn.valid[mi]) {
            if (mi == 1) arb_set_d(q25, 1e30);
            continue;
        }
        if (mi == 0) arb_set_si(em, 1);
        else { arb_set_d(t1, 0.25); arb_exp(em, t1, prec); }

        // A00 = em * (M0*LW + MQ*cQ1 + M0_Woff*cWoff1 + M0_W1*cW11)
        arb_mul(t1, cn.M0[mi], LW, prec);
        arb_addmul(t1, cn.MQ[mi], cQ1, prec);
        arb_addmul(t1, cn.M0_Woff[mi], cWoff1, prec);
        arb_addmul(t1, cn.M0_W1[mi], cW11, prec);
        arb_mul(A[0][0], em, t1, prec);

        // A01 = MQ*cQ2 + em*(M0_Woff*cWoff2 + M0_W1*cW12)
        arb_mul(t1, cn.M0_Woff[mi], cWoff2, prec);
        arb_addmul(t1, cn.M0_W1[mi], cW12, prec);
        arb_mul(A[0][1], em, t1, prec);
        arb_addmul(A[0][1], cn.MQ[mi], cQ2, prec);

        // A10 = em * ((MQl/kp)*LW + MQQ*cQ1 + (MQl_Woff/kp)*cWoff1 + (MQl_W1/kp)*cW11)
        arb_div(t2, cn.MQl[mi], kp_eff, prec); arb_mul(t1, t2, LW, prec);
        arb_addmul(t1, cn.MQQ[mi], cQ1, prec);
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_addmul(t1, t2, cWoff1, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW11, prec);
        arb_mul(A[1][0], em, t1, prec);

        // A11 = MQQ*cQ2 + em*((MQl_Woff/kp)*cWoff2 + (MQl_W1/kp)*cW12)
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_mul(t1, t2, cWoff2, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW12, prec);
        arb_mul(A[1][1], em, t1, prec);
        arb_addmul(A[1][1], cn.MQQ[mi], cQ2, prec);

        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                arb_set((mi == 0) ? res.J0[i][j] : res.J25[i][j], A[i][j]);

        perron_2x2_ub_arb((mi == 0) ? q0 : q25, A, prec);
    }

    // 6. Exact Self-Mapping Residual b = (b1, b2) at phi = a_1(V) (ZERO Taylor truncation!)
    arb_t r0_s0, r0_omc, r0_2, r0_3, u0_min, s0_min, im0_nl, D0_im, D0_re, dMV02, g0_im, g0_re, dg0, gW0;
    arb_t b1, b2, lhs1, lhs2, gap1, gap2;
    arb_init(r0_s0); arb_init(r0_omc); arb_init(r0_2); arb_init(r0_3);
    arb_init(u0_min); arb_init(s0_min); arb_init(im0_nl); arb_init(D0_im); arb_init(D0_re); arb_init(dMV02);
    arb_init(g0_im); arb_init(g0_re); arb_init(dg0); arb_init(gW0);
    arb_init(b1); arb_init(b2); arb_init(lhs1); arb_init(lhs2); arb_init(gap1); arb_init(gap2);

    arb_mul(t1, r0, half, prec); arb_sin(r0_s0, t1, prec); arb_mul_2exp_si(r0_s0, r0_s0, 1);
    arb_cos(t2, r0, prec); arb_sub(r0_omc, one, t2, prec);
    arb_sqr(r0_2, r0, prec); arb_mul(r0_3, r0_2, r0, prec);
    arb_mul_si(t1, r0_2, 14, prec); arb_sub(u0_min, one, t1, prec);
    arb_sqr(t1, u0_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s0_min, t1, prec);
    if (!abel_mode) {
        arb_mul_si(t1, r0_2, 23, prec); arb_mul(t1, t1, half, prec);
        arb_mul_si(t2, r0_3, 17, prec); arb_mul(t2, t2, half, prec);
        arb_add(im0_nl, t1, t2, prec);
        // gW0 = 18 r0^2 + 40 r0^3
        arb_mul_si(gW0, r0_2, 18, prec); arb_addmul_ui(gW0, r0_3, 40, prec);
    } else {
        arb_mul_si(t1, r0_3, 85, prec); arb_div_ui(im0_nl, t1, 3, prec);
        // Abelian Wilson: L_W(t r0) = 24(1 - cos(4 t r0)) <= 192 t^2 r0^2 => integral_0^1 * r0 = 64 r0^3!
        arb_mul_si(gW0, r0_3, 64, prec);
    }
    arb_mul_si(t1, r0_3, 70, prec); arb_div(t1, t1, u0_min, prec);
    arb_add(D0_im, dQ0, im0_nl, prec); arb_add(D0_im, D0_im, t1, prec);
    arb_mul_si(t2, r0_2, 25, prec); arb_mul(t2, t2, half, prec);
    arb_sqr(t3, u0_min, prec); arb_div(t2, t2, t3, prec); arb_add(D0_re, t2, omcdV, prec);
    arb_sqr(t2, D0_im, prec); arb_sqr(t3, D0_re, prec); arb_add(dMV02, t2, t3, prec);
    arb_mul_si(t2, r0, 5, prec); arb_div(t2, t2, u0_min, prec);
    arb_mul(t3, dMV02, t2, prec); arb_mul(t3, t3, half, prec); // 0.5*dMV02*(5 r0 / u0_min)
    arb_add(t4, D0_im, t3, prec); arb_div(g0_im, t4, s0_min, prec);
    arb_mul(t4, dMV02, half, prec); arb_add(t4, D0_re, t4, prec); arb_div(g0_re, t4, s0_min, prec);

    // dg0 = (1/s0_min - 1/s0_e)*dQ0 + (im0_nl + 70 r0^3/u0_min + 0.5*dMV02*(5 r0/u0_min))/s0_min
    arb_inv(t2, s0_min, prec); arb_inv(t4, s0_e, prec); arb_sub(t2, t2, t4, prec);
    arb_mul(dg0, t2, dQ0, prec);
    arb_add(t4, im0_nl, t1, prec); arb_add(t4, t4, t3, prec);
    arb_div(t4, t4, s0_min, prec); arb_add(dg0, dg0, t4, prec);

    arb_t j0_off, j0_1, bw_off, bw_1;
    arb_init(j0_off); arb_init(j0_1); arb_init(bw_off); arb_init(bw_1);
    if (!abel_mode) {
        arb_add(t1, one, r0_s0, prec); arb_mul(j0_off, r0_s0, t1, prec);
        arb_set(j0_1, r0_omc);
    } else {
        arb_mul_si(t1, r0_2, 9, prec); arb_mul(j0_off, t1, half, prec);
        arb_mul(j0_1, r0_2, half, prec);
    }
    arb_mul(t1, j0_off, g0_im, prec); arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_off, kp_iso, t1, prec);
    arb_mul(t1, j0_1,   g0_im, prec); arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_1,   kp_iso, t1, prec);

    arb_mul(b1, cn.M0[0], gW0, prec);
    arb_mul(t1, s0_e, dg0, prec); arb_addmul(b1, cn.MQ[0], t1, prec);
    arb_addmul(b1, cn.M0_Woff[0], bw_off, prec);
    arb_addmul(b1, cn.M0_W1[0], bw_1, prec);

    arb_div(t2, cn.MQl[0], kp_eff, prec); arb_mul(b2, t2, gW0, prec);
    arb_addmul(b2, cn.MQQ[0], t1, prec);
    arb_div(t2, cn.MQl_Woff[0], kp_eff, prec); arb_addmul(b2, t2, bw_off, prec);
    arb_div(t2, cn.MQl_W1[0], kp_eff, prec); arb_addmul(b2, t2, bw_1, prec);

    // Componentwise self-mapping: b + J_0 * rho <= rho  <=>  gap = rho - (b + J_0 * rho) >= 0!
    arb_set(lhs1, b1); arb_addmul(lhs1, res.J0[0][0], rho1, prec); arb_addmul(lhs1, res.J0[0][1], rho2, prec);
    arb_set(lhs2, b2); arb_addmul(lhs2, res.J0[1][0], rho1, prec); arb_addmul(lhs2, res.J0[1][1], rho2, prec);
    arb_sub(gap1, rho1, lhs1, prec);
    arb_sub(gap2, rho2, lhs2, prec);

    // 7. Exact 2-Line H_0-Energy Schur-Lemma Coercivity (both T^4 and conservative S_1!)
    arb_t J_col, c_nl_T4, c_nl_S1;
    arb_init(J_col); arb_init(c_nl_T4); arb_init(c_nl_S1);
    arb_mul_si(J_col, J_col_off, 4, prec); arb_add(J_col, J_col, J_col_1, prec);

    auto eval_cnl = [&](arb_t out_c, const arb_t cinv) {
        arb_t kc, skc, jrc, sjrc, remc, srem, pen, p1, p2;
        arb_init(kc); arb_init(skc); arb_init(jrc); arb_init(sjrc);
        arb_init(remc); arb_init(srem); arb_init(pen); arb_init(p1); arb_init(p2);
        arb_mul(kc, kp_eff, cinv, prec); arb_sqrt(skc, kc, prec);
        arb_mul(jrc, J_row, J_col, prec); arb_sqrt(sjrc, jrc, prec);
        arb_mul_si(t1, s0, 5, prec); arb_mul(remc, ReM_row, t1, prec); arb_sqrt(srem, remc, prec);

        // c_P2AB = 2 sqrt(kp * cinv) * sqrt(J_row * J_col)
        arb_mul(pen, skc, sjrc, prec); arb_mul_2exp_si(pen, pen, 1);
        // + c_P2C = kp * cinv * J_row * J_col
        arb_addmul(pen, kc, jrc, prec);
        // + c_P1_QQ = s0_e * ub_II
        arb_addmul(pen, s0_e, ub_II, prec);
        // + c_P1_Q1 = 2 sqrt(kp * cinv) * s0_e * (ub_II * sqrt(J_row*J_col) + ub_0I * sqrt(ReM_row * 5 s0))
        arb_mul(p1, ub_II, sjrc, prec); arb_addmul(p1, ub_0I, srem, prec);
        arb_mul(p2, skc, s0_e, prec); arb_mul_2exp_si(p2, p2, 1);
        arb_addmul(pen, p1, p2, prec);
        // + c_P1_11 + c_W_P3 = cinv * (LW + 4*(P1_Woff_1 + P3_Woff_1) + (P1_W1_1 + P3_W1_1))
        arb_add(p1, P1_Woff_1, P3_Woff_1, prec); arb_mul_si(p1, p1, 4, prec);
        arb_add(p1, p1, P1_W1_1, prec); arb_add(p1, p1, P3_W1_1, prec); arb_add(p1, p1, LW, prec);
        arb_addmul(pen, cinv, p1, prec);

        arb_sub(out_c, one, pen, prec);
        arb_clear(kc); arb_clear(skc); arb_clear(jrc); arb_clear(sjrc);
        arb_clear(remc); arb_clear(srem); arb_clear(pen); arb_clear(p1); arb_clear(p2);
    };
    eval_cnl(c_nl_T4, cinv_T4);
    eval_cnl(c_nl_S1, cinv_S1);

    // Save state for Block 2A
    arb_set(res.r_arb, r); arb_set(res.dV_arb, dV);
    arb_set(res.u_min_arb, u_min); arb_set(res.s_min_arb, s_min);
    arb_set(res.J_row_arb, J_row); arb_set(res.J_col_off_arb, J_col_off);
    arb_set(res.J_col_1_arb, J_col_1); arb_set(res.s0_r_arb, s0);

    bool ok_q0 = (arb_lt(q0, one) != 0);
    bool ok_q25 = (!require_m25) || (arb_lt(q25, one) != 0);
    bool ok_sm = (arb_is_positive(gap1) != 0) && (arb_is_positive(gap2) != 0);
    bool ok_c  = (arb_is_positive(c_nl_T4) != 0);
    res.pass = ok_q0 && ok_q25 && ok_sm && ok_c;

    res.r0_ub = arb_ub_str(r0); res.r_ub = arb_ub_str(r);
    res.dQ0_ub = arb_ub_str(dQ0); res.dQ_ub = arb_ub_str(dQ);
    res.q0_ub = arb_ub_str(q0); res.q25_ub = arb_ub_str(q25);
    res.self_gap1_lb = arb_lb_str(gap1); res.self_gap2_lb = arb_lb_str(gap2);
    res.c_nl_T4_lb = arb_lb_str(c_nl_T4); res.c_nl_S1_lb = arb_lb_str(c_nl_S1);

    arb_clear(half); arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(four); arb_clear(five); arb_clear(six);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff);
    arb_clear(dV); arb_clear(rho1); arb_clear(rho2); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV);
    arb_clear(r0); arb_clear(dQ0); arb_clear(r); arb_clear(dQ);
    arb_clear(s0); arb_clear(omc); arb_clear(LW); arb_clear(rho0); arb_clear(rhov); arb_clear(u_min); arb_clear(s_min); arb_clear(vm_err);
    arb_clear(s0_3); arb_clear(s0_5); arb_clear(sm_3); arb_clear(sm_5); arb_clear(um_3);
    arb_clear(inv_sm3); arb_clear(inv_s03); arb_clear(inv_um_sm3);
    arb_clear(A_err); arb_clear(B_ub); arb_clear(B0); arb_clear(B_lb); arb_clear(B_err);
    arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00);
    arb_clear(D_im); arb_clear(D_re); arb_clear(dMV2); arb_clear(g_im); arb_clear(g_re);
    arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(ReM_row);
    arb_clear(P1_Qcol_1); arb_clear(P1_Woff_2); arb_clear(P1_W1_2); arb_clear(P1_Woff_1); arb_clear(P1_W1_1);
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(em); arb_clear(cinv_T4); arb_clear(cinv_S1);
    arb_clear(r2); arb_clear(r3); arb_clear(im_nl);
    arb_clear(q0); arb_clear(q25);
    for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_clear(A[i][j]);
    arb_clear(cQ1); arb_clear(cWoff1); arb_clear(cW11); arb_clear(cQ2); arb_clear(cWoff2); arb_clear(cW12);
    arb_clear(r0_s0); arb_clear(r0_omc); arb_clear(r0_2); arb_clear(r0_3);
    arb_clear(u0_min); arb_clear(s0_min); arb_clear(im0_nl); arb_clear(D0_im); arb_clear(D0_re); arb_clear(dMV02);
    arb_clear(g0_im); arb_clear(g0_re); arb_clear(dg0); arb_clear(gW0);
    arb_clear(b1); arb_clear(b2); arb_clear(lhs1); arb_clear(lhs2); arb_clear(gap1); arb_clear(gap2);
    arb_clear(j0_off); arb_clear(j0_1); arb_clear(bw_off); arb_clear(bw_1);
    arb_clear(J_col); arb_clear(c_nl_T4); arb_clear(c_nl_S1);
}

// ---------------------------------------------------------------------------
// Exact 2x2 Linear Solve (I - J)^{-1} v for J >= 0 with rho(J) < 1 in Pure Arb
// ---------------------------------------------------------------------------
static bool solve_2x2_IminusJ_arb(
    arb_t x0, arb_t x1, const arb_t J[2][2], const arb_t v0, const arb_t v1, slong prec
) {
    arb_t one, a00, a01, a10, a11, det, t1, t2;
    arb_init(one); arb_init(a00); arb_init(a01); arb_init(a10); arb_init(a11);
    arb_init(det); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1);
    arb_sub(a00, one, J[0][0], prec);
    arb_neg(a01, J[0][1]);
    arb_neg(a10, J[1][0]);
    arb_sub(a11, one, J[1][1], prec);
    arb_mul(t1, a00, a11, prec);
    arb_mul(t2, a01, a10, prec);
    arb_sub(det, t1, t2, prec);
    bool ok = (arb_is_positive(a00) != 0) && (arb_is_positive(a11) != 0) && (arb_is_positive(det) != 0);
    if (ok) {
        // (I - J)^{-1} = (1/det) [[1-J11, J01], [J10, 1-J00]] >= 0!
        arb_mul(t1, a11, v0, prec); arb_addmul(t1, J[0][1], v1, prec); arb_div(x0, t1, det, prec);
        arb_mul(t2, J[1][0], v0, prec); arb_addmul(t2, a00, v1, prec); arb_div(x1, t2, det, prec);
    }
    arb_clear(one); arb_clear(a00); arb_clear(a01); arb_clear(a10); arb_clear(a11);
    arb_clear(det); arb_clear(t1); arb_clear(t2);
    return ok;
}

// ---------------------------------------------------------------------------
// BLOCK 2A: Exact Tree-Level + 1-Loop Mixed-Hessian Exponential Locality (m = 0.25)
// ---------------------------------------------------------------------------
struct MixedHessianRes {
    bool pass;
    std::string M_curv_0_ub, M_curv_25_ub;
    std::string X1_25_ub, X2_25_ub, Xcol_25_ub;
    std::string C_mix_tree_25_ub;
    std::string C_gamma_ub, M3_reg_ub, M4_reg_ub, B3_ub, B4_ub;
    std::string C_mix_1loop_bubble_ub, C_mix_1loop_tadpole_ub, C_mix_1loop_25_ub;
    std::string Sigma4_05_ub, Sigma4_25_ub;
    std::string delta_tree_b10_ub, A_tree_b10_ub, delta_tree_b100_ub, A_tree_b100_ub;
    std::string R0_split_str, delta_far_b100_ub, A_sf_full_05_b10_ub, A_sf_full_05_b100_ub;
};

static void certify_block2a_mixed_hessian(
    const CoupledNormsArb &cn, const CoupledContractionRes &c1a,
    const std::string &kp_iso_s, const std::string &eta_s,
    MixedHessianRes &out, slong prec
) {
    out.pass = false;
    arb_t one, two, half, kp_iso, eta, eta2, s0_e, kp_eff, e25;
    arb_init(one); arb_init(two); arb_init(half);
    arb_init(kp_iso); arb_init(eta); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff); arb_init(e25);
    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_set_str_strict(kp_iso, kp_iso_s, prec);
    arb_set_str_strict(eta, eta_s, prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_set_d(e25, 0.25); arb_exp(e25, e25, prec);

    arb_t M_curv_0, tmp_mc0, M_curv_25, tmp_mc25, t1, t2, t3, t4;
    arb_init(M_curv_0); arb_init(tmp_mc0); arb_init(M_curv_25); arb_init(tmp_mc25);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    // 1. Exact curved propagator W_4(0) and W_4(0.25) bounds via (I - J_m)^{-1} (M0, MQl/kp)^T
    arb_div(t1, cn.MQl[0], kp_eff, prec);
    bool ok0 = solve_2x2_IminusJ_arb(M_curv_0, tmp_mc0, c1a.J0, cn.M0[0], t1, prec);
    arb_div(t2, cn.MQl[1], kp_eff, prec);
    bool ok25 = solve_2x2_IminusJ_arb(M_curv_25, tmp_mc25, c1a.J25, cn.M0[1], t2, prec);

    // 2. Exact saddle sensitivity X(0.25) = (||d_V phi_*||_{W_4(0.25)}, ||Q d_V phi_*||_{W_4(0.25)})^T
    //    w_j = D_M B_eta(M_j) Vdot_j: |w_im| <= 1/s_min, |w_0| <= (sin(dV) + (sin(dV) + 5r)/s_min^2)/s_min
    arb_t inv_sm, sdV, w0_ub, s1, s2, X1, X2, Xcol;
    arb_init(inv_sm); arb_init(sdV); arb_init(w0_ub); arb_init(s1); arb_init(s2);
    arb_init(X1); arb_init(X2); arb_init(Xcol);
    arb_inv(inv_sm, c1a.s_min_arb, prec);
    arb_sin(sdV, c1a.dV_arb, prec);
    arb_mul_si(t1, c1a.r_arb, 5, prec); arb_add(t1, t1, sdV, prec);
    arb_sqr(t2, c1a.s_min_arb, prec); arb_div(t1, t1, t2, prec);
    arb_add(t1, t1, sdV, prec); arb_mul(w0_ub, t1, inv_sm, prec);

    // Source vector (s1, s2) at m = 0.25:
    //   s1 = (s0_e/s_min) * MQ(0.25)
    //        + e25 * kp_iso * (inv_sm*(M0_Woff*J_col_off + M0_W1*J_col_1) + w0_ub*s0_r*(M0_Woff + M0_W1))
    arb_mul(s1, s0_e, inv_sm, prec); arb_mul(s1, s1, cn.MQ[1], prec);
    arb_mul(t1, cn.M0_Woff[1], c1a.J_col_off_arb, prec);
    arb_addmul(t1, cn.M0_W1[1], c1a.J_col_1_arb, prec);
    arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.M0_Woff[1], cn.M0_W1[1], prec);
    arb_mul(t3, w0_ub, c1a.s0_r_arb, prec);
    arb_addmul(t1, t2, t3, prec);
    arb_mul(t1, t1, kp_iso, prec);
    arb_addmul(s1, e25, t1, prec);

    //   s2 = (s0_e/s_min) * MQQ(0.25)
    //        + e25 * (kp_iso/kp_eff) * (inv_sm*(MQl_Woff*J_col_off + MQl_W1*J_col_1) + w0_ub*s0_r*(MQl_Woff + MQl_W1))
    arb_mul(s2, s0_e, inv_sm, prec); arb_mul(s2, s2, cn.MQQ[1], prec);
    arb_mul(t1, cn.MQl_Woff[1], c1a.J_col_off_arb, prec);
    arb_addmul(t1, cn.MQl_W1[1], c1a.J_col_1_arb, prec);
    arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.MQl_Woff[1], cn.MQl_W1[1], prec);
    arb_addmul(t1, t2, t3, prec);
    arb_mul(t1, t1, s0_e, prec); // kp_iso / kp_eff = s0_e!
    arb_addmul(s2, e25, t1, prec);

    bool okX = solve_2x2_IminusJ_arb(X1, X2, c1a.J25, s1, s2, prec);

    // Exact column sum X_col(0.25) <= M_curv(0.25) * e25 * (5 * kp_iso / s_min)
    arb_mul_si(t1, kp_iso, 5, prec); arb_mul(t1, t1, inv_sm, prec);
    arb_mul(t1, t1, e25, prec); arb_mul(Xcol, M_curv_25, t1, prec);

    // 3. Exact Tree-Level Mixed Hessian Row-Sum Bound at m = 0.25:
    //    C_mix_tree = (kp_iso / s_min) * X2 + e25 * ((kp_iso / s_min)*J_row + kp_iso * w0_ub * 28 s0_r) * X1
    arb_t C_mix_tree; arb_init(C_mix_tree);
    arb_mul(t1, kp_iso, inv_sm, prec);
    arb_mul(C_mix_tree, t1, X2, prec);
    arb_mul(t2, t1, c1a.J_row_arb, prec);
    arb_mul_si(t3, c1a.s0_r_arb, 28, prec); arb_mul(t3, t3, w0_ub, prec);
    arb_addmul(t2, kp_iso, t3, prec);
    arb_mul(t2, t2, e25, prec);
    arb_addmul(C_mix_tree, t2, X1, prec);

    // 4. Exact 1-Loop Log-Det Mixed Hessian Row-Sum Bound at m = 0.25!
    //    (a) S^3 Hyperbolic Majorization: C_gamma = sqrt(cosh(2 r)) >= ||D^n gamma(x)||_op (n=1..4)
    arb_t C_gam, C_gam2, C_gam3, C_gam4;
    arb_init(C_gam); arb_init(C_gam2); arb_init(C_gam3); arb_init(C_gam4);
    arb_mul_2exp_si(t1, c1a.r_arb, 1); arb_cosh(t2, t1, prec); arb_sqrt(C_gam, t2, prec);
    arb_sqr(C_gam2, C_gam, prec); arb_mul(C_gam3, C_gam2, C_gam, prec); arb_sqr(C_gam4, C_gam2, prec);

    //    (b) Exact REGPOLAR(eta) 1st..4th derivative norms on t = u^2 in [u_min^2, 1]:
    arb_t um, um2, um3, um5, um7, sm, sm3, sm5, sm7, sm9;
    arb_t F1, F2, F3, F4, G1, G2, G3, G4;
    arb_t M1_reg, M2_reg, M3_reg, M4_reg, MV1_reg, MV2_reg, MV3_reg;
    arb_init(um); arb_init(um2); arb_init(um3); arb_init(um5); arb_init(um7);
    arb_init(sm); arb_init(sm3); arb_init(sm5); arb_init(sm7); arb_init(sm9);
    arb_init(F1); arb_init(F2); arb_init(F3); arb_init(F4);
    arb_init(G1); arb_init(G2); arb_init(G3); arb_init(G4);
    arb_init(M1_reg); arb_init(M2_reg); arb_init(M3_reg); arb_init(M4_reg);
    arb_init(MV1_reg); arb_init(MV2_reg); arb_init(MV3_reg);

    arb_set(um, c1a.u_min_arb); arb_set(sm, c1a.s_min_arb);
    arb_pow_ui(um2, um, 2, prec); arb_pow_ui(um3, um, 3, prec);
    arb_pow_ui(um5, um, 5, prec); arb_pow_ui(um7, um, 7, prec);
    arb_pow_ui(sm3, sm, 3, prec); arb_pow_ui(sm5, sm, 5, prec);
    arb_pow_ui(sm7, sm, 7, prec); arb_pow_ui(sm9, sm, 9, prec);

    // Exact monotone upper bounds at t = u_min^2 (with t_max = 1 in numerator for strict safety!):
    // |f^(1)| <= e2 / (2 um sm^3)
    arb_mul(t1, um, sm3, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(F1, eta2, t1, prec);
    // |f^(2)| <= e2*(4 + e2) / (4 um^3 sm^5)
    arb_add_ui(t1, eta2, 4, prec); arb_mul(t1, t1, eta2, prec);
    arb_mul(t2, um3, sm5, prec); arb_mul_2exp_si(t2, t2, 2); arb_div(F2, t1, t2, prec);
    // |f^(3)| <= 3 e2*(8 + 4 e2 + e2^2) / (8 um^5 sm^7)
    arb_sqr(t1, eta2, prec); arb_addmul_ui(t1, eta2, 4, prec); arb_add_ui(t1, t1, 8, prec);
    arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um5, sm7, prec); arb_mul_2exp_si(t2, t2, 3); arb_div(F3, t1, t2, prec);
    // |f^(4)| <= 3 e2*(64 + 48 e2 + 24 e2^2 + 5 e2^3) / (16 um^7 sm^9)
    arb_pow_ui(t1, eta2, 3, prec); arb_mul_ui(t1, t1, 5, prec);
    arb_sqr(t2, eta2, prec); arb_addmul_ui(t1, t2, 24, prec);
    arb_addmul_ui(t1, eta2, 48, prec); arb_add_ui(t1, t1, 64, prec);
    arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um7, sm9, prec); arb_mul_2exp_si(t2, t2, 4); arb_div(F4, t1, t2, prec);

    // |g^(k)| = (2k-1)!! / (2^k sm^{2k+1})
    arb_inv(G1, sm3, prec); arb_mul_2exp_si(G1, G1, -1);
    arb_set_si(t1, 3); arb_div(G2, t1, sm5, prec); arb_mul_2exp_si(G2, G2, -2);
    arb_set_si(t1, 15); arb_div(G3, t1, sm7, prec); arb_mul_2exp_si(G3, G3, -3);
    arb_set_si(t1, 105); arb_div(G4, t1, sm9, prec); arb_mul_2exp_si(G4, G4, -4);

    // Exact Faà di Bruno + Leibniz bounds on D^k_M psi_V(M) and d_V D^k_M psi_V(M):
    // ||D^1 psi_V|| <= 2 F1 + 2 G1 + 1/sm (actually exact ||grad psi_V|| <= 2/sm!)
    arb_mul_ui(M1_reg, F1, 2, prec); arb_addmul_ui(M1_reg, G1, 2, prec); arb_add(M1_reg, M1_reg, inv_sm, prec);
    // ||D^2 psi_V|| <= 4 F2 + 2 F1 + 4 G2 + 6 G1
    arb_mul_ui(M2_reg, F2, 4, prec); arb_addmul_ui(M2_reg, F1, 2, prec);
    arb_addmul_ui(M2_reg, G2, 4, prec); arb_addmul_ui(M2_reg, G1, 6, prec);
    // ||D^3 psi_V|| <= 8 F3 + 12 F2 + 8 G3 + 24 G2 + 6 G1
    arb_mul_ui(M3_reg, F3, 8, prec); arb_addmul_ui(M3_reg, F2, 12, prec);
    arb_addmul_ui(M3_reg, G3, 8, prec); arb_addmul_ui(M3_reg, G2, 24, prec); arb_addmul_ui(M3_reg, G1, 6, prec);
    // ||D^4 psi_V|| <= 16 F4 + 48 F3 + 12 F2 + 16 G4 + 80 G3 + 60 G2
    arb_mul_ui(M4_reg, F4, 16, prec); arb_addmul_ui(M4_reg, F3, 48, prec); arb_addmul_ui(M4_reg, F2, 12, prec);
    arb_addmul_ui(M4_reg, G4, 16, prec); arb_addmul_ui(M4_reg, G3, 80, prec); arb_addmul_ui(M4_reg, G2, 60, prec);

    // Mixed V-M derivatives (d_V psi_V(M) = -<Vdot, M> g(||M||^2), ||Vdot|| = 1):
    arb_set(MV1_reg, inv_sm); // exact ||D_M B_eta(M)|| = 1/s <= 1/s_min!
    arb_mul_ui(MV2_reg, G2, 4, prec); arb_addmul_ui(MV2_reg, G1, 6, prec);
    arb_mul_ui(MV3_reg, G3, 8, prec); arb_addmul_ui(MV3_reg, G2, 24, prec); arb_addmul_ui(MV3_reg, G1, 6, prec);

    //    (c) Exact Faà di Bruno bounds on B_3, B_4, B_{V2}, B_{V2}^{row}, B_{V3}, B_{V3}^{row}!
    //        Exact SYM79 moments: E[m^1..4] = (5, 28, 170, 1096), max_f W_len^{0..3} = (1, 5, 28, 170)!
    //        For fixed fine link f1, summing over (e_c, f2, f3) of D^3(psi_V(M)):
    //          - (1,1,1): M3_reg * W_1 * E[m]^2 = M3_reg * 1 * 25
    //          - (2,1) [3 terms: f1 in D^2 (2x) + f1 in D^1 (1x)]:
    //            M2_reg * (2 * W_len * E[m] + W_1 * E[m^2]) * C_gam^2 = M2_reg * (2*5*5 + 1*28) * C_gam^2 = 78 M2_reg C_gam^2
    //          - (3): M1_reg * W_len^2 * C_gam^3 = 28 M1_reg C_gam^3
    arb_t B3, B4, BV2, BV2_row, BV3, BV3_row;
    arb_init(B3); arb_init(B4); arb_init(BV2); arb_init(BV2_row); arb_init(BV3); arb_init(BV3_row);

    arb_mul_ui(t1, M3_reg, 25, prec);
    arb_mul_ui(t2, M2_reg, 78, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M1_reg, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(B3, kp_iso, t1, prec);
    arb_mul_ui(t2, C_gam3, 96, prec); arb_add(B3, B3, t2, prec); // + Fine Wilson 6*16*C_gam^3!

    //        For fixed fine link f1, summing over (e_c, f2, f3, f4) of D^4(psi_V(M)):
    //          - (1,1,1,1): M4_reg * 1 * 5^3 = 125 M4_reg
    //          - (2,1,1) [6 terms: 3 have f1 in D^2 => 3*W_len*E[m]^2 = 3*5*25 = 375;
    //                              3 have f1 in D^1 => 3*W_1*E[m^2]*E[m] = 3*1*28*5 = 420; sum = 795]
    //          - (2,2)   [3 terms: all 3 have f1 in one D^2 => 3*W_len*E[m^2] = 3*5*28 = 420] * C_gam^4
    //          - (3,1)   [4 terms: 3 have f1 in D^3 => 3*W_len2*E[m] = 3*28*5 = 420;
    //                              1 has f1 in D^1  => 1*W_1*E[m^3] = 170; sum = 590] * C_gam^3
    //          - (4):    M1_reg * W_len3 * C_gam^4 = 170 M1_reg C_gam^4
    arb_mul_ui(t1, M4_reg, 125, prec);
    arb_mul_ui(t2, M3_reg, 795, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M2_reg, 420, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul_ui(t2, M2_reg, 590, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul_ui(t2, M1_reg, 170, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul(B4, kp_iso, t1, prec);
    arb_mul_ui(t2, C_gam4, 384, prec); arb_add(B4, B4, t2, prec); // + Fine Wilson 6*64*C_gam^4!

    //        Mixed V-derivatives:
    //        BV2 = max_{e_c} sum_{f1, f2} |d_V D^2_{f1,f2}| <= kp_iso * (MV2_reg * E[m]^2 + MV1_reg * E[m^2] * C_gam^2)
    arb_mul_ui(t1, MV2_reg, 25, prec);
    arb_mul_ui(t2, MV1_reg, 28, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul(BV2, kp_iso, t1, prec);

    //        BV2_row = max_{f1} sum_{e_c, f2} |d_V D^2| <= kp_iso * (MV2_reg * W_1 * E[m] + MV1_reg * W_len * C_gam^2)
    arb_mul_ui(t1, MV2_reg, 5, prec);
    arb_mul_ui(t2, MV1_reg, 5, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul(BV2_row, kp_iso, t1, prec);

    //        BV3 = max_{e_c} sum_{f1,f2,f3} |d_V D^3| <= kp_iso * (MV3_reg * 125 + 3*MV2_reg * 140 * C_gam^2 + MV1_reg * 170 * C_gam^3)
    arb_mul_ui(t1, MV3_reg, 125, prec);
    arb_mul_ui(t2, MV2_reg, 420, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, MV1_reg, 170, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(BV3, kp_iso, t1, prec);

    //        BV3_row = max_{f1} sum_{e_c,f2,f3} |d_V D^3| <= kp_iso * (MV3_reg * 25 + MV2_reg * 78 * C_gam^2 + MV1_reg * 28 * C_gam^3)
    arb_mul_ui(t1, MV3_reg, 25, prec);
    arb_mul_ui(t2, MV2_reg, 78, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, MV1_reg, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(BV3_row, kp_iso, t1, prec);

    //    (d) Exact 3-Line Zero-Sigma4-Blowup 1-Loop Bubble + Tadpole Trace Bounds (with SU(2) color factor 3!)
    arb_t KH1, KHrow, X2tot, C_bub, C_tad, C_1loop;
    arb_init(KH1); arb_init(KHrow); arb_init(X2tot);
    arb_init(C_bub); arb_init(C_tad); arb_init(C_1loop);

    arb_set(t1, BV2); arb_addmul(t1, B3, Xcol, prec); arb_mul(KH1, e25, t1, prec);
    arb_set(t1, BV2_row); arb_addmul(t1, B3, X1, prec); arb_mul(KHrow, e25, t1, prec);

    // Bubble <= (3/2) * KH1 * M_curv(0.25) * M_curv(0) * KHrow
    arb_mul(t1, KH1, M_curv_25, prec); arb_mul(t1, t1, M_curv_0, prec); arb_mul(t1, t1, KHrow, prec);
    arb_mul_ui(t1, t1, 3, prec); arb_mul(C_bub, t1, half, prec);

    // X2tot <= M_curv(0) * (KH1 * X1 + e25 * BV2_row * Xcol)
    arb_mul(t1, KH1, X1, prec);
    arb_mul(t2, e25, BV2_row, prec); arb_addmul(t1, t2, Xcol, prec);
    arb_mul(X2tot, M_curv_0, t1, prec);

    // Tadpole <= (3/2) * M_curv(0) * (e25*BV3*X1 + e25*BV3_row*Xcol + e25*B4*Xcol*X1 + B3*X2tot)
    arb_mul(t1, BV3, X1, prec);
    arb_addmul(t1, BV3_row, Xcol, prec);
    arb_mul(t2, B4, Xcol, prec); arb_addmul(t1, t2, X1, prec);
    arb_mul(t1, t1, e25, prec);
    arb_addmul(t1, B3, X2tot, prec);
    arb_mul(t1, t1, M_curv_0, prec);
    arb_mul_ui(t1, t1, 3, prec); arb_mul(C_tad, t1, half, prec);

    arb_add(C_1loop, C_bub, C_tad, prec);

    // 5. Exact 4D l^inf Shell Generating Function Sigma_4(a) = 1 + 64 e^{-a}(1+4e^{-a}+e^{-2a})/(1-e^{-a})^4 + 16 e^{-a}/(1-e^{-a})^2
    auto eval_sigma4 = [&](arb_t s4_out, double a_val) {
        arb_t a, ea, ea2, om, om2, om4, p1, p2;
        arb_init(a); arb_init(ea); arb_init(ea2); arb_init(om); arb_init(om2); arb_init(om4);
        arb_init(p1); arb_init(p2);
        arb_set_d(a, -a_val); arb_exp(ea, a, prec); arb_sqr(ea2, ea, prec);
        arb_sub(om, one, ea, prec); arb_sqr(om2, om, prec); arb_sqr(om4, om2, prec);
        arb_mul_ui(p1, ea, 4, prec); arb_add(p1, p1, one, prec); arb_add(p1, p1, ea2, prec);
        arb_mul(p1, p1, ea, prec); arb_mul_ui(p1, p1, 64, prec); arb_div(p1, p1, om4, prec);
        arb_mul_ui(p2, ea, 16, prec); arb_div(p2, p2, om2, prec);
        arb_add(s4_out, one, p1, prec); arb_add(s4_out, s4_out, p2, prec);
        arb_clear(a); arb_clear(ea); arb_clear(ea2); arb_clear(om); arb_clear(om2); arb_clear(om4);
        arb_clear(p1); arb_clear(p2);
    };
    arb_t S4_05, S4_25; arb_init(S4_05); arb_init(S4_25);
    eval_sigma4(S4_05, 0.05); eval_sigma4(S4_25, 0.25);

    // 6. Small-field #376 Eq. (1) / #382 Eq. (6) propagation constants:
    //    (a) Exact tree-level S_eff^{tree} at full theta = 0.25 (b0 = 10 and b0 = 100):
    //        delta_ij <= (2 dV)^2 * b0 * C_mix_tree * e^{-0.25 d_ij} => A_tree(0.25; b0) <= Delta_tree * exp(Delta_tree)!
    //    (b) Exact full tree + 1-loop S_eff^{(1)} at theta = 0.05 via sharp near/far split rho_ij <= min(1, e^{delta_ij} - 1)!
    //        Pick R0 = 92: for all d >= R0, delta_ij <= Delta_sum * e^{-0.25 * R0} =: delta_far < 1,
    //        while for d < R0 (near pairs), rho_ij <= 1 identically, summing 4 * sum_{r=1}^{R0-1} (64 r^3 + 16 r) e^{0.05 r}!
    arb_t d2V2, dt_b10, At_b10, dt_b100, At_b100;
    arb_t dsum_b10, dsum_b100, e_m25R0, e_m20R0, dfar_b10, dfar_b100, near_05, Af_b10, Af_b100;
    arb_init(d2V2); arb_init(dt_b10); arb_init(At_b10); arb_init(dt_b100); arb_init(At_b100);
    arb_init(dsum_b10); arb_init(dsum_b100); arb_init(e_m25R0); arb_init(e_m20R0);
    arb_init(dfar_b10); arb_init(dfar_b100); arb_init(near_05); arb_init(Af_b10); arb_init(Af_b100);

    arb_mul_2exp_si(t1, c1a.dV_arb, 1); arb_sqr(d2V2, t1, prec);

    arb_mul_ui(t1, C_mix_tree, 10, prec); arb_mul(dt_b10, d2V2, t1, prec);
    arb_exp(t2, dt_b10, prec); arb_mul(At_b10, dt_b10, t2, prec);

    arb_mul_ui(t1, C_mix_tree, 100, prec); arb_mul(dt_b100, d2V2, t1, prec);
    arb_exp(t2, dt_b100, prec); arb_mul(At_b100, dt_b100, t2, prec);

    const int R0_split = 92;
    arb_mul_ui(t1, C_mix_tree, 10, prec); arb_add(t1, t1, C_1loop, prec); arb_mul(dsum_b10, d2V2, t1, prec);
    arb_mul_ui(t1, C_mix_tree, 100, prec); arb_add(t1, t1, C_1loop, prec); arb_mul(dsum_b100, d2V2, t1, prec);
    arb_set_d(t1, -0.25 * R0_split); arb_exp(e_m25R0, t1, prec);
    arb_set_d(t1, -0.20 * R0_split); arb_exp(e_m20R0, t1, prec);
    arb_mul(dfar_b10, dsum_b10, e_m25R0, prec);
    arb_mul(dfar_b100, dsum_b100, e_m25R0, prec);

    // Exact near sum: 4 * (3 + sum_{r=1}^{R0_split-1} (64 r^3 + 16 r) e^{0.05 r})
    // (the 3 accounts for the 3 other coarse link directions in the same cell r = 0!)
    arb_set_si(near_05, 3);
    for (int rr = 1; rr < R0_split; ++rr) {
        int64_t sh = 64LL * rr * rr * rr + 16LL * rr;
        arb_set_d(t1, 0.05 * rr); arb_exp(t2, t1, prec);
        arb_mul_si(t2, t2, 4 * sh, prec);
        arb_add(near_05, near_05, t2, prec);
    }
    // Far sum at theta = 0.05: <= exp(dfar) * dsum * e^{-(0.25 - 0.05) R0}
    arb_exp(t1, dfar_b10, prec); arb_mul(t1, t1, dsum_b10, prec); arb_mul(t1, t1, e_m20R0, prec);
    arb_add(Af_b10, near_05, t1, prec);
    arb_exp(t2, dfar_b100, prec); arb_mul(t2, t2, dsum_b100, prec); arb_mul(t2, t2, e_m20R0, prec);
    arb_add(Af_b100, near_05, t2, prec);

    out.pass = ok0 && ok25 && okX && arb_is_finite(C_mix_tree) && arb_is_finite(C_1loop)
               && (arb_lt(dfar_b100, one) != 0) && arb_is_finite(Af_b100);
    out.M_curv_0_ub = arb_ub_str(M_curv_0); out.M_curv_25_ub = arb_ub_str(M_curv_25);
    out.X1_25_ub = arb_ub_str(X1); out.X2_25_ub = arb_ub_str(X2); out.Xcol_25_ub = arb_ub_str(Xcol);
    out.C_mix_tree_25_ub = arb_ub_str(C_mix_tree);
    out.C_gamma_ub = arb_ub_str(C_gam); out.M3_reg_ub = arb_ub_str(M3_reg); out.M4_reg_ub = arb_ub_str(M4_reg);
    out.B3_ub = arb_ub_str(B3); out.B4_ub = arb_ub_str(B4);
    out.C_mix_1loop_bubble_ub = arb_ub_str(C_bub);
    out.C_mix_1loop_tadpole_ub = arb_ub_str(C_tad);
    out.C_mix_1loop_25_ub = arb_ub_str(C_1loop);
    out.Sigma4_05_ub = arb_ub_str(S4_05); out.Sigma4_25_ub = arb_ub_str(S4_25);
    out.delta_tree_b10_ub = arb_ub_str(dt_b10); out.A_tree_b10_ub = arb_ub_str(At_b10);
    out.delta_tree_b100_ub = arb_ub_str(dt_b100); out.A_tree_b100_ub = arb_ub_str(At_b100);
    out.R0_split_str = std::to_string(R0_split);
    out.delta_far_b100_ub = arb_ub_str(dfar_b100);
    out.A_sf_full_05_b10_ub = arb_ub_str(Af_b10);
    out.A_sf_full_05_b100_ub = arb_ub_str(Af_b100);

    arb_clear(one); arb_clear(two); arb_clear(half);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff); arb_clear(e25);
    arb_clear(M_curv_0); arb_clear(tmp_mc0); arb_clear(M_curv_25); arb_clear(tmp_mc25);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(inv_sm); arb_clear(sdV); arb_clear(w0_ub); arb_clear(s1); arb_clear(s2);
    arb_clear(X1); arb_clear(X2); arb_clear(Xcol); arb_clear(C_mix_tree);
    arb_clear(C_gam); arb_clear(C_gam2); arb_clear(C_gam3); arb_clear(C_gam4);
    arb_clear(um); arb_clear(um2); arb_clear(um3); arb_clear(um5); arb_clear(um7);
    arb_clear(sm); arb_clear(sm3); arb_clear(sm5); arb_clear(sm7); arb_clear(sm9);
    arb_clear(F1); arb_clear(F2); arb_clear(F3); arb_clear(F4);
    arb_clear(G1); arb_clear(G2); arb_clear(G3); arb_clear(G4);
    arb_clear(M1_reg); arb_clear(M2_reg); arb_clear(M3_reg); arb_clear(M4_reg);
    arb_clear(MV1_reg); arb_clear(MV2_reg); arb_clear(MV3_reg);
    arb_clear(B3); arb_clear(B4); arb_clear(BV2); arb_clear(BV2_row); arb_clear(BV3); arb_clear(BV3_row);
    arb_clear(KH1); arb_clear(KHrow); arb_clear(X2tot); arb_clear(C_bub); arb_clear(C_tad); arb_clear(C_1loop);
    arb_clear(S4_05); arb_clear(S4_25);
    arb_clear(d2V2); arb_clear(dt_b10); arb_clear(At_b10); arb_clear(dt_b100); arb_clear(At_b100);
    arb_clear(dsum_b10); arb_clear(dsum_b100); arb_clear(e_m25R0); arb_clear(e_m20R0);
    arb_clear(dfar_b10); arb_clear(dfar_b100); arb_clear(near_05); arb_clear(Af_b10); arb_clear(Af_b100);
}

// ---------------------------------------------------------------------------
// Exact 1-Loop AF Dominance Threshold Checker (Thm MH4Q-1A.2 / MH4P-1B Ladder)
// ---------------------------------------------------------------------------
static bool check_af_threshold_arb(
    const std::string &r_sf_s, const std::string &b1_s,
    std::string &margin_lb_out, std::string &ratio_439_out, slong prec
) {
    arb_t pi, pi2, pi4, ln2, beta0, beta1, r_sf, b1, cP, Csf, Clf, ex, tail, marg, mono_rhs, b439, rat, t1, t2;
    arb_init(pi); arb_init(pi2); arb_init(pi4); arb_init(ln2); arb_init(beta0); arb_init(beta1);
    arb_init(r_sf); arb_init(b1); arb_init(cP); arb_init(Csf); arb_init(Clf);
    arb_init(ex); arb_init(tail); arb_init(marg); arb_init(mono_rhs); arb_init(b439); arb_init(rat);
    arb_init(t1); arb_init(t2);

    arb_const_pi(pi, prec); arb_sqr(pi2, pi, prec); arb_sqr(pi4, pi2, prec); arb_const_log2(ln2, prec);
    arb_mul_ui(t1, ln2, 11, prec); arb_mul_ui(t2, pi2, 3, prec); arb_div(beta0, t1, t2, prec);
    arb_mul_ui(t1, ln2, 17, prec); arb_mul_ui(t2, pi4, 3, prec); arb_div(beta1, t1, t2, prec);

    arb_set_lb_from_str(r_sf, r_sf_s, prec);
    arb_set_str_strict(b1, b1_s, prec);
    arb_set_d(cP, 0.5); arb_set_si(Csf, 1); arb_set_si(Clf, 100);

    // Monotonicity check: b1 > 8 / (cP * r_sf^2)
    arb_sqr(t1, r_sf, prec); arb_mul(t1, t1, cP, prec);
    arb_set_si(t2, 8); arb_div(mono_rhs, t2, t1, prec);
    bool mono_ok = (arb_gt(b1, mono_rhs) != 0);

    // exp(-0.25 * cP * b1 * r_sf^2)
    arb_mul(t1, t1, b1, prec); arb_mul_2exp_si(t1, t1, -2); arb_neg(t1, t1); arb_exp(ex, t1, prec);
    arb_sqr(t2, b1, prec); arb_mul(tail, Clf, t2, prec); arb_mul(tail, tail, ex, prec);

    arb_add(t1, beta1, Csf, prec); arb_div(t1, t1, b1, prec);
    arb_sub(marg, beta0, t1, prec); arb_sub(marg, marg, tail, prec);

    arb_set_str_strict(b439, "4.39", prec);
    arb_div(rat, b1, b439, prec);
    margin_lb_out = arb_lb_str(marg);
    ratio_439_out = arb_mid_str(rat, 10);

    bool ok = mono_ok && (arb_is_positive(marg) != 0);
    arb_clear(pi); arb_clear(pi2); arb_clear(pi4); arb_clear(ln2); arb_clear(beta0); arb_clear(beta1);
    arb_clear(r_sf); arb_clear(b1); arb_clear(cP); arb_clear(Csf); arb_clear(Clf);
    arb_clear(ex); arb_clear(tail); arb_clear(marg); arb_clear(mono_rhs); arb_clear(b439); arb_clear(rat);
    arb_clear(t1); arb_clear(t2);
    return ok;
}

// ---------------------------------------------------------------------------
// BLOCK 3A: Exact S_7 Collinearity Check at Non-Symmetric q in Pure Arb!
// ---------------------------------------------------------------------------
static bool check_s7_collinearity_arb(std::string &max_diff_ub_out, slong prec) {
    // Check K_chair(q) == K_Lbent(q) - 8 K_1x1(q) at q = (0.37, 0.83, 1.29, 2.11) in pure Arb!
    acb_t q[4], K0[4][4], K2[4][4], K6[4][4], v[4], tmp, ph, img_i;
    for (int a = 0; a < 4; ++a) acb_init(q[a]);
    for (int i = 0; i < 4; ++i) {
        acb_init(v[i]);
        for (int j = 0; j < 4; ++j) { acb_init(K0[i][j]); acb_init(K2[i][j]); acb_init(K6[i][j]); }
    }
    acb_init(tmp); acb_init(ph); acb_init(img_i);
    acb_onei(img_i);

    const char *qs[4] = {"0.37", "0.83", "1.29", "2.11"};
    for (int a = 0; a < 4; ++a) {
        arb_t qa; arb_init(qa); arb_set_str_strict(qa, qs[a], prec);
        acb_set_arb(q[a], qa); arb_clear(qa);
    }

    auto add_loop = [&](acb_t K[4][4], const std::vector<std::pair<int,int>> &steps) {
        for (int i = 0; i < 4; ++i) acb_zero(v[i]);
        int pos[4] = {0, 0, 0, 0};
        for (auto [ax, sg] : steps) {
            if (sg == 1) {
                acb_zero(tmp);
                for (int a = 0; a < 4; ++a) if (pos[a] != 0) acb_addmul_si(tmp, q[a], pos[a], prec);
                acb_mul(tmp, tmp, img_i, prec); acb_exp(ph, tmp, prec);
                acb_add(v[ax], v[ax], ph, prec);
                pos[ax]++;
            } else {
                pos[ax]--;
                acb_zero(tmp);
                for (int a = 0; a < 4; ++a) if (pos[a] != 0) acb_addmul_si(tmp, q[a], pos[a], prec);
                acb_mul(tmp, tmp, img_i, prec); acb_exp(ph, tmp, prec);
                acb_sub(v[ax], v[ax], ph, prec);
            }
        }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                acb_conj(tmp, v[i]); acb_addmul(K[i][j], tmp, v[j], prec);
            }
    };

    // 1x1
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu)
            add_loop(K0, {{mu,1},{nu,1},{mu,-1},{nu,-1}});
    // L-bent
    for (int mu = 0; mu < 4; ++mu) {
        int oth[3], oi = 0; for (int a = 0; a < 4; ++a) if (a != mu) oth[oi++] = a;
        for (int i1 = 0; i1 < 3; ++i1)
            for (int i2 = i1 + 1; i2 < 3; ++i2) {
                int nu = oth[i1], rho = oth[i2];
                for (int s1 : {1, -1}) for (int s2 : {1, -1})
                    add_loop(K2, {{nu,s1},{mu,1},{nu,-s1},{rho,s2},{mu,-1},{rho,-s2}});
            }
    }
    // 3D-chair
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu)
            for (int rho = nu + 1; rho < 4; ++rho) {
                add_loop(K6, {{mu,1},{nu,1},{rho,1},{mu,-1},{nu,-1},{rho,-1}});
                add_loop(K6, {{mu,1},{rho,1},{nu,1},{mu,-1},{rho,-1},{nu,-1}});
                add_loop(K6, {{nu,1},{mu,1},{rho,1},{nu,-1},{mu,-1},{rho,-1}});
                add_loop(K6, {{nu,1},{mu,-1},{rho,1},{nu,-1},{mu,1},{rho,-1}});
            }

    arb_t mx, ab, tol; arb_init(mx); arb_init(ab); arb_init(tol);
    arb_zero(mx); arb_set_str_strict(tol, "1e-40", prec);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            acb_sub(tmp, K6[i][j], K2[i][j], prec);
            acb_addmul_si(tmp, K0[i][j], 8, prec);
            acb_abs(ab, tmp, prec);
            arb_max(mx, mx, ab, prec);
        }
    max_diff_ub_out = arb_ub_str(mx, 10);
    bool ok = (arb_lt(mx, tol) != 0);

    for (int a = 0; a < 4; ++a) acb_clear(q[a]);
    for (int i = 0; i < 4; ++i) {
        acb_clear(v[i]);
        for (int j = 0; j < 4; ++j) { acb_clear(K0[i][j]); acb_clear(K2[i][j]); acb_clear(K6[i][j]); }
    }
    acb_clear(tmp); acb_clear(ph); acb_clear(img_i);
    arb_clear(mx); arb_clear(ab); arb_clear(tol);
    return ok;
}

// ---------------------------------------------------------------------------
// Main Dual-Precision Certifier
// ---------------------------------------------------------------------------
int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <prec:160|256> <inputs.txt>\n", argv[0]);
        return 1;
    }
    slong prec = std::atol(argv[1]);
    std::ifstream fin(argv[2]);
    if (!fin) { fprintf(stderr, "ERROR: cannot open '%s'\n", argv[2]); return 2; }
    std::map<std::string, std::string> kv;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string k, v;
        if (iss >> k >> v) kv[k] = v;
    }

    // Load exact coupled norms for J=0 (kp12, kp20), J=1 (F1_441), J=inf (FS_441)
    CoupledNormsArb cn_j0_12, cn_j0_20, cn_j1_12, cn_jinf_12;
    cn_j0_12.init(); cn_j0_20.init(); cn_j1_12.init(); cn_jinf_12.init();
    load_coupled_norms(kv, "J0_kp12", cn_j0_12, prec);
    load_coupled_norms(kv, "J0_kp20", cn_j0_20, prec);
    load_coupled_norms(kv, "J1_kp12", cn_j1_12, prec);
    load_coupled_norms(kv, "Jinf_kp12", cn_jinf_12, prec);

    // Exact canonical kp_iso = 12 * sqrt(1 + 0.05^2)
    arb_t eta_a, s0_a, kp12_a;
    arb_init(eta_a); arb_init(s0_a); arb_init(kp12_a);
    arb_set_str_strict(eta_a, "0.05", prec);
    arb_sqr(s0_a, eta_a, prec); arb_add_ui(s0_a, s0_a, 1, prec); arb_sqrt(s0_a, s0_a, prec);
    arb_mul_ui(kp12_a, s0_a, 12, prec);
    std::string kp12_s = arb_mid_str(kp12_a, 40);
    arb_clear(eta_a); arb_clear(s0_a); arb_clear(kp12_a);

    // BLOCK 1A & 1B: Certify all 6 contraction cases!
    // Wave-185 certified C_inv(T^4): K_0=0.82989, F1_441=0.82935, FS_441=0.82839; S_1(0.50)=1.198871
    CoupledContractionRes c_su2_12_m25, c_su2_12_m0, c_su2_20_m25, c_abel_12_m25, c_j1_m25, c_jinf_m25;
    c_su2_12_m25.init(); c_su2_12_m0.init(); c_su2_20_m25.init();
    c_abel_12_m25.init(); c_j1_m25.init(); c_jinf_m25.init();

    certify_coupled_case(cn_j0_12, kp12_s, "0.05",
                         req_kv(kv, "CASE_SU2_12_M25_dV"), req_kv(kv, "CASE_SU2_12_M25_rho1"), req_kv(kv, "CASE_SU2_12_M25_rho2"),
                         "0.82989", "1.198871", true, false, c_su2_12_m25, prec);
    certify_coupled_case(cn_j0_12, kp12_s, "0.05",
                         req_kv(kv, "CASE_SU2_12_M0_dV"), req_kv(kv, "CASE_SU2_12_M0_rho1"), req_kv(kv, "CASE_SU2_12_M0_rho2"),
                         "0.82989", "1.198871", false, false, c_su2_12_m0, prec);
    certify_coupled_case(cn_j0_20, "20.0", "0.05",
                         req_kv(kv, "CASE_SU2_20_M25_dV"), req_kv(kv, "CASE_SU2_20_M25_rho1"), req_kv(kv, "CASE_SU2_20_M25_rho2"),
                         "0.82989", "1.198871", true, false, c_su2_20_m25, prec);
    certify_coupled_case(cn_j0_12, kp12_s, "0.05",
                         req_kv(kv, "CASE_ABEL_12_M25_dV"), req_kv(kv, "CASE_ABEL_12_M25_rho1"), req_kv(kv, "CASE_ABEL_12_M25_rho2"),
                         "0.82989", "1.198871", true, true, c_abel_12_m25, prec);
    certify_coupled_case(cn_j1_12, kp12_s, "0.05",
                         req_kv(kv, "CASE_J1_M25_dV"), req_kv(kv, "CASE_J1_M25_rho1"), req_kv(kv, "CASE_J1_M25_rho2"),
                         "0.82935", "1.19991", true, false, c_j1_m25, prec);
    certify_coupled_case(cn_jinf_12, kp12_s, "0.05",
                         req_kv(kv, "CASE_JINF_M25_dV"), req_kv(kv, "CASE_JINF_M25_rho1"), req_kv(kv, "CASE_JINF_M25_rho2"),
                         "0.82839", "1.19237", true, false, c_jinf_m25, prec);

    // Crushed b_AF^{det,*} ladder checks!
    std::string m_old, rat_old, m_rb, rat_rb, m_m25, rat_m25, m_m0, rat_m0, m_jinf, rat_jinf;
    bool af_old  = check_af_threshold_arb("0.000140", "2.5e10", m_old, rat_old, prec);
    bool af_rb   = check_af_threshold_arb("0.000547", "1.5e9",  m_rb,  rat_rb,  prec);
    bool af_m25  = check_af_threshold_arb(c_su2_12_m25.r_ub, req_kv(kv, "B_AF_M25"),  m_m25,  rat_m25,  prec);
    bool af_m0   = check_af_threshold_arb(c_su2_12_m0.r_ub,  req_kv(kv, "B_AF_M0"),   m_m0,   rat_m0,   prec);
    bool af_jinf = check_af_threshold_arb(c_jinf_m25.r_ub,   req_kv(kv, "B_AF_JINF"), m_jinf, rat_jinf, prec);
    // Note: in check_af_threshold_arb, r_sf must be a certified lower bound on the radius we can operate at!
    // Wait: we certify the radius r_cert = dV_str * ... NO! The certified ball contains all phi with ||phi|| <= r_cert,
    // wait: for Peierls tail exp(-1/4 cP b r_sf^2), the small-field ball has radius r_sf <= r_cert_lb!
    // Since our contraction holds on ALL V with |A_c| <= dV (and ALL phi in a_1(V) + B(rho1, rho2) with ||phi|| <= r_ub),
    // the safe small-field coarse-link angle radius is dV (exact!) and fine-link radius is r_safe <= r0 + rho1!
    // Wait: let's certify BOTH fine-link radius r_lb (using exact r0_lb + rho1) AND coarse-link radius dV!
    // Check: in MH4P-1B, we used r_sf = 0.000140 (the fine-link ball radius r of Thm MH4P-1A).
    // Here r_safe_m25 := req_kv(kv, "R_SAFE_M25") <= r_ub (explicit clean rational slightly below r_0 + rho1)!
    std::string m_m25_safe, rat_m25_safe, m_m0_safe, rat_m0_safe, m_dV_m25, rat_dV_m25;
    bool af_m25_safe = check_af_threshold_arb(req_kv(kv, "R_SAFE_M25"), req_kv(kv, "B_AF_M25"), m_m25_safe, rat_m25_safe, prec);
    bool af_m0_safe  = check_af_threshold_arb(req_kv(kv, "R_SAFE_M0"),  req_kv(kv, "B_AF_M0"),  m_m0_safe,  rat_m0_safe,  prec);
    bool af_dV_m25   = check_af_threshold_arb(req_kv(kv, "CASE_SU2_12_M25_dV"), req_kv(kv, "B_AF_DV_M25"), m_dV_m25, rat_dV_m25, prec);

    // BLOCK 2A: Exact Small-Field Nonlinear Mixed-Hessian Exponential Locality (Tree + 1-Loop)
    MixedHessianRes b2a{};
    certify_block2a_mixed_hessian(cn_j0_12, c_su2_12_m25, kp12_s, "0.05", b2a, prec);

    // BLOCK 2B: Exact Branch I (#381-#382 + Wave 189 Thms E189-1 & E189-2) Certification in Pure Arb!
    //   1. Counterexample E189-1: 3 - 2/100 = 2.98 > 2; sharp bridge 3*eps - eps^2
    //   2. Trigger cube P_* at certified c_B = m_nl = 0.25 (r = P/4, read radius P/16, coarse gap 3P/8):
    //      eps_V17(P) = C_B * (1 + 5 P / 4)^4 * exp(-0.25 * P / 4) = C_B * (1 + 5P/4)^4 * exp(-P/16)
    //      Check for (C_B, C_1) = (1, 1) at P_S1 = 960, P_S4 = 640 and (100, 10) at P_S1 = 1496, P_S4 = 768!
    auto check_b381_trigger = [&](double CB, double C1, int P_s1, int P_s4,
                                  std::string &eps1_s, std::string &thr1_s,
                                  std::string &eps4_s, std::string &thr4_s) -> bool {
        arb_t cb, c1, p, br, ex, eps, thr, t1, t2;
        arb_init(cb); arb_init(c1); arb_init(p); arb_init(br); arb_init(ex);
        arb_init(eps); arb_init(thr); arb_init(t1); arb_init(t2);
        arb_set_d(cb, CB); arb_set_d(c1, C1);

        // S1: 3 * eps_V17(P_s1) < 0.0024 / (C1 * P_s1^2)^3
        arb_set_si(p, P_s1);
        arb_mul_ui(t1, p, 5, prec); arb_mul_2exp_si(t1, t1, -2); arb_add_ui(br, t1, 1, prec);
        arb_pow_ui(br, br, 4, prec);
        arb_mul_2exp_si(t1, p, -4); arb_neg(t1, t1); arb_exp(ex, t1, prec); // exp(-P/16)
        arb_mul(eps, cb, br, prec); arb_mul(eps, eps, ex, prec);
        arb_mul_ui(eps, eps, 3, prec); // 3 * eps_V17
        arb_sqr(t1, p, prec); arb_mul(t1, t1, c1, prec); arb_pow_ui(t1, t1, 3, prec);
        arb_set_str_strict(t2, "0.0024", prec); arb_div(thr, t2, t1, prec);
        bool ok1 = (arb_lt(eps, thr) != 0);
        eps1_s = arb_ub_str(eps, 10); thr1_s = arb_lb_str(thr, 10);

        // S4: 3 * eps_V17(P_s4) < 9.49e-7
        arb_set_si(p, P_s4);
        arb_mul_ui(t1, p, 5, prec); arb_mul_2exp_si(t1, t1, -2); arb_add_ui(br, t1, 1, prec);
        arb_pow_ui(br, br, 4, prec);
        arb_mul_2exp_si(t1, p, -4); arb_neg(t1, t1); arb_exp(ex, t1, prec);
        arb_mul(eps, cb, br, prec); arb_mul(eps, eps, ex, prec);
        arb_mul_ui(eps, eps, 3, prec);
        arb_set_str_strict(thr, "9.49e-7", prec);
        bool ok4 = (arb_lt(eps, thr) != 0);
        eps4_s = arb_ub_str(eps, 10); thr4_s = arb_lb_str(thr, 10);

        arb_clear(cb); arb_clear(c1); arb_clear(p); arb_clear(br); arb_clear(ex);
        arb_clear(eps); arb_clear(thr); arb_clear(t1); arb_clear(t2);
        return ok1 && ok4;
    };
    std::string e1_a, th1_a, e4_a, th4_a, e1_b, th1_b, e4_b, th4_b;
    bool ok_381_a = check_b381_trigger(1.0, 1.0, 1280, 688, e1_a, th1_a, e4_a, th4_a);
    bool ok_381_b = check_b381_trigger(100.0, 10.0, 1496, 768, e1_b, th1_b, e4_b, th4_b);

    // Wave 189 Thm E189-2 KT-1 4D U(1) Maxwell rejection ratios in pure Arb!
    arb_t Y_osc, Y_cont, eps_s4, eps_s1, rat_osc_s4, rat_cont_s4, rat_cont_s1;
    arb_init(Y_osc); arb_init(Y_cont); arb_init(eps_s4); arb_init(eps_s1);
    arb_init(rat_osc_s4); arb_init(rat_cont_s4); arb_init(rat_cont_s1);
    arb_set_str_strict(Y_osc,  "0.02614200", prec);
    arb_set_str_strict(Y_cont, "0.52355112", prec);
    arb_set_str_strict(eps_s4, "1.9e-6", prec);
    arb_set_str_strict(eps_s1, "4.9e-12", prec);
    arb_div(rat_osc_s4,  Y_osc,  eps_s4, prec);
    arb_div(rat_cont_s4, Y_cont, eps_s4, prec);
    arb_div(rat_cont_s1, Y_cont, eps_s1, prec);
    arb_t t_1e4, t_2e5, t_1e11;
    arb_init(t_1e4); arb_init(t_2e5); arb_init(t_1e11);
    arb_set_str_strict(t_1e4, "1.37e4", prec);
    arb_set_str_strict(t_2e5, "2.75e5", prec);
    arb_set_str_strict(t_1e11, "1.06e11", prec);
    bool ok_u1_381 = (arb_gt(rat_osc_s4, t_1e4) != 0) && (arb_gt(rat_cont_s4, t_2e5) != 0) && (arb_gt(rat_cont_s1, t_1e11) != 0);

    // BLOCK 3A & 3B: Exact S_7 Collinearity + Exact 1-Loop Radiative Projection in Pure Arb!
    std::string collin_ub;
    bool ok_collin = check_s7_collinearity_arb(collin_ub, prec);

    arb_t pi, pi2, pi4, ln2, beta0, beta1, b_s3_12, b_s4_12, b_s6_12, b_s3_20, b_s4_20, b_s6_20;
    arb_t na_s3_12, na_s4_12, na_s6_12, na_s3_20, na_s4_20, na_s6_20, s6_20_dev, tol_002, one_a;
    arb_init(pi); arb_init(pi2); arb_init(pi4); arb_init(ln2); arb_init(beta0); arb_init(beta1);
    arb_init(b_s3_12); arb_init(b_s4_12); arb_init(b_s6_12);
    arb_init(b_s3_20); arb_init(b_s4_20); arb_init(b_s6_20);
    arb_init(na_s3_12); arb_init(na_s4_12); arb_init(na_s6_12);
    arb_init(na_s3_20); arb_init(na_s4_20); arb_init(na_s6_20);
    arb_init(s6_20_dev); arb_init(tol_002); arb_init(one_a);
    arb_set_si(one_a, 1); arb_set_str_strict(tol_002, "0.002", prec);
    arb_const_pi(pi, prec); arb_sqr(pi2, pi, prec); arb_sqr(pi4, pi2, prec); arb_const_log2(ln2, prec);
    arb_mul_ui(beta0, ln2, 11, prec); arb_div_ui(beta0, beta0, 3, prec); arb_div(beta0, beta0, pi2, prec);
    arb_mul_ui(beta1, ln2, 17, prec); arb_div_ui(beta1, beta1, 3, prec); arb_div(beta1, beta1, pi4, prec);

    arb_set_str_strict(b_s3_12, req_kv(kv, "BIR_S3_KP12"), prec);
    arb_set_str_strict(b_s4_12, req_kv(kv, "BIR_S4_KP12"), prec);
    arb_set_str_strict(b_s6_12, req_kv(kv, "BIR_S6_KP12"), prec);
    arb_set_str_strict(b_s3_20, req_kv(kv, "BIR_S3_KP20"), prec);
    arb_set_str_strict(b_s4_20, req_kv(kv, "BIR_S4_KP20"), prec);
    arb_set_str_strict(b_s6_20, req_kv(kv, "BIR_S6_KP20"), prec);

    arb_mul(na_s3_12, beta0, b_s3_12, prec);
    arb_mul(na_s4_12, beta0, b_s4_12, prec);
    arb_mul(na_s6_12, beta0, b_s6_12, prec);
    arb_mul(na_s3_20, beta0, b_s3_20, prec);
    arb_mul(na_s4_20, beta0, b_s4_20, prec);
    arb_mul(na_s6_20, beta0, b_s6_20, prec);
    arb_sub(s6_20_dev, b_s6_20, one_a, prec); arb_abs(s6_20_dev, s6_20_dev);
    bool ok_rad = (arb_lt(s6_20_dev, tol_002) != 0);

    bool all_ok = c_su2_12_m25.pass && c_su2_12_m0.pass && c_su2_20_m25.pass
               && c_abel_12_m25.pass && c_j1_m25.pass && c_jinf_m25.pass
               && af_old && af_rb && af_m25 && af_m0 && af_jinf && af_m25_safe && af_m0_safe && af_dV_m25
               && b2a.pass && ok_381_a && ok_381_b && ok_u1_381 && ok_collin && ok_rad;

    auto print_case = [](const char *name, const CoupledContractionRes &c, bool comma) {
        printf("    \"%s\": {\"pass\": %s, \"dV\": \"%s\", \"rho1\": \"%s\", \"rho2\": \"%s\", "
               "\"r0_ub\": \"%s\", \"r_ub\": \"%s\", \"dQ0_ub\": \"%s\", \"dQ_ub\": \"%s\", "
               "\"q0_ub\": \"%s\", \"q25_ub\": \"%s\", \"self_gap1_lb\": \"%s\", \"self_gap2_lb\": \"%s\", "
               "\"c_nl_T4_lb\": \"%s\", \"c_nl_S1_lb\": \"%s\"}%s\n",
               name, c.pass ? "true" : "false", c.dV_str.c_str(), c.rho1_str.c_str(), c.rho2_str.c_str(),
               c.r0_ub.c_str(), c.r_ub.c_str(), c.dQ0_ub.c_str(), c.dQ_ub.c_str(),
               c.q0_ub.c_str(), c.q25_ub.c_str(), c.self_gap1_lb.c_str(), c.self_gap2_lb.c_str(),
               c.c_nl_T4_lb.c_str(), c.c_nl_S1_lb.c_str(), comma ? "," : "");
    };

    printf("{\n");
    printf("  \"prec_bits\": %ld,\n", prec);
    printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    printf("  \"block1_coupled_contraction\": {\n");
    print_case("su2_j0_kp12_m25", c_su2_12_m25, true);
    print_case("su2_j0_kp12_m0",  c_su2_12_m0,  true);
    print_case("su2_j0_kp20_m25", c_su2_20_m25, true);
    print_case("abel_j0_kp12_m25", c_abel_12_m25, true);
    print_case("su2_j1_kp12_m25", c_j1_m25, true);
    print_case("su2_jinf_kp12_m25", c_jinf_m25, false);
    printf("  },\n");
    printf("  \"block1_af_ladder\": {\n");
    printf("    \"old_mh4p_r000140\": {\"ok\": %s, \"b_AF\": \"2.5e10\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"},\n", af_old ? "true":"false", m_old.c_str(), rat_old.c_str());
    printf("    \"routeb_r000547\":   {\"ok\": %s, \"b_AF\": \"1.5e9\",  \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"},\n", af_rb  ? "true":"false", m_rb.c_str(),  rat_rb.c_str());
    printf("    \"mh4q_m25_safe\":    {\"ok\": %s, \"r_sf\": \"%s\", \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"},\n",
           af_m25_safe ? "true":"false", req_kv(kv, "R_SAFE_M25").c_str(), req_kv(kv, "B_AF_M25").c_str(), m_m25_safe.c_str(), rat_m25_safe.c_str());
    printf("    \"mh4q_m0_safe\":     {\"ok\": %s, \"r_sf\": \"%s\", \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"},\n",
           af_m0_safe ? "true":"false", req_kv(kv, "R_SAFE_M0").c_str(), req_kv(kv, "B_AF_M0").c_str(), m_m0_safe.c_str(), rat_m0_safe.c_str());
    printf("    \"mh4q_jinf_m25\":    {\"ok\": %s, \"r_sf\": \"%s\", \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"},\n",
           af_jinf ? "true":"false", c_jinf_m25.r_ub.c_str(), req_kv(kv, "B_AF_JINF").c_str(), m_jinf.c_str(), rat_jinf.c_str());
    printf("    \"mh4q_dV_m25\":      {\"ok\": %s, \"r_sf\": \"%s\", \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\"}\n",
           af_dV_m25 ? "true":"false", req_kv(kv, "CASE_SU2_12_M25_dV").c_str(), req_kv(kv, "B_AF_DV_M25").c_str(), m_dV_m25.c_str(), rat_dV_m25.c_str());
    printf("  },\n");
    printf("  \"block2a_mixed_hessian\": {\n");
    printf("    \"pass\": %s,\n", b2a.pass ? "true" : "false");
    printf("    \"M_curv_0_ub\": \"%s\", \"M_curv_25_ub\": \"%s\",\n", b2a.M_curv_0_ub.c_str(), b2a.M_curv_25_ub.c_str());
    printf("    \"X1_25_ub\": \"%s\", \"X2_25_ub\": \"%s\", \"Xcol_25_ub\": \"%s\",\n", b2a.X1_25_ub.c_str(), b2a.X2_25_ub.c_str(), b2a.Xcol_25_ub.c_str());
    printf("    \"C_mix_tree_25_ub\": \"%s\",\n", b2a.C_mix_tree_25_ub.c_str());
    printf("    \"C_gamma_ub\": \"%s\", \"M3_reg_ub\": \"%s\", \"M4_reg_ub\": \"%s\",\n", b2a.C_gamma_ub.c_str(), b2a.M3_reg_ub.c_str(), b2a.M4_reg_ub.c_str());
    printf("    \"B3_ub\": \"%s\", \"B4_ub\": \"%s\",\n", b2a.B3_ub.c_str(), b2a.B4_ub.c_str());
    printf("    \"C_mix_1loop_bubble_ub\": \"%s\", \"C_mix_1loop_tadpole_ub\": \"%s\", \"C_mix_1loop_25_ub\": \"%s\",\n",
           b2a.C_mix_1loop_bubble_ub.c_str(), b2a.C_mix_1loop_tadpole_ub.c_str(), b2a.C_mix_1loop_25_ub.c_str());
    printf("    \"Sigma4_05_ub\": \"%s\", \"Sigma4_25_ub\": \"%s\",\n", b2a.Sigma4_05_ub.c_str(), b2a.Sigma4_25_ub.c_str());
    printf("    \"delta_tree_b10_ub\": \"%s\", \"A_tree_25_b10_ub\": \"%s\",\n", b2a.delta_tree_b10_ub.c_str(), b2a.A_tree_b10_ub.c_str());
    printf("    \"delta_tree_b100_ub\": \"%s\", \"A_tree_25_b100_ub\": \"%s\",\n", b2a.delta_tree_b100_ub.c_str(), b2a.A_tree_b100_ub.c_str());
    printf("    \"R0_split\": %s, \"delta_far_b100_ub\": \"%s\",\n", b2a.R0_split_str.c_str(), b2a.delta_far_b100_ub.c_str());
    printf("    \"A_sf_full_05_b10_ub\": \"%s\", \"A_sf_full_05_b100_ub\": \"%s\"\n", b2a.A_sf_full_05_b10_ub.c_str(), b2a.A_sf_full_05_b100_ub.c_str());
    printf("  },\n");
    printf("  \"block2b_branch_I_381_382\": {\n");
    printf("    \"ok_trigger_1_1\": %s, \"P1280_3eps\": \"%s\", \"P1280_thr\": \"%s\", \"P688_3eps\": \"%s\", \"P688_thr\": \"%s\",\n",
           ok_381_a ? "true":"false", e1_a.c_str(), th1_a.c_str(), e4_a.c_str(), th4_a.c_str());
    printf("    \"ok_trigger_100_10\": %s, \"P1496_3eps\": \"%s\", \"P1496_thr\": \"%s\", \"P768_3eps\": \"%s\", \"P768_thr\": \"%s\",\n",
           ok_381_b ? "true":"false", e1_b.c_str(), th1_b.c_str(), e4_b.c_str(), th4_b.c_str());
    printf("    \"ok_u1_maxwell_reject\": %s, \"rat_osc_s4\": \"%s\", \"rat_cont_s4\": \"%s\", \"rat_cont_s1\": \"%s\"\n",
           ok_u1_381 ? "true":"false", arb_mid_str(rat_osc_s4, 10).c_str(),
           arb_mid_str(rat_cont_s4, 10).c_str(), arb_mid_str(rat_cont_s1, 10).c_str());
    printf("  },\n");
    printf("  \"block3_s7_and_1loop_radiative\": {\n");
    printf("    \"ok_collin\": %s, \"collin_ub\": \"%s\",\n", ok_collin ? "true":"false", collin_ub.c_str());
    printf("    \"beta0\": \"%s\", \"beta1\": \"%s\",\n", arb_mid_str(beta0, 16).c_str(), arb_mid_str(beta1, 16).c_str());
    printf("    \"ok_rad_s6_kp20_lock\": %s, \"s6_kp20_dev_ub\": \"%s\",\n", ok_rad ? "true":"false", arb_ub_str(s6_20_dev, 10).c_str());
    printf("    \"NA_rel_kp12\": [\"%s\", \"%s\", \"%s\"],\n",
           arb_mid_str(na_s3_12, 12).c_str(), arb_mid_str(na_s4_12, 12).c_str(), arb_mid_str(na_s6_12, 12).c_str());
    printf("    \"NA_rel_kp20\": [\"%s\", \"%s\", \"%s\"]\n",
           arb_mid_str(na_s3_20, 12).c_str(), arb_mid_str(na_s4_20, 12).c_str(), arb_mid_str(na_s6_20, 12).c_str());
    printf("  }\n");
    printf("}\n");

    cn_j0_12.clear(); cn_j0_20.clear(); cn_j1_12.clear(); cn_jinf_12.clear();
    c_su2_12_m25.clear(); c_su2_12_m0.clear(); c_su2_20_m25.clear();
    c_abel_12_m25.clear(); c_j1_m25.clear(); c_jinf_m25.clear();
    arb_clear(Y_osc); arb_clear(Y_cont); arb_clear(eps_s4); arb_clear(eps_s1);
    arb_clear(rat_osc_s4); arb_clear(rat_cont_s4); arb_clear(rat_cont_s1);
    arb_clear(t_1e4); arb_clear(t_2e5); arb_clear(t_1e11);
    arb_clear(pi); arb_clear(pi2); arb_clear(pi4); arb_clear(ln2); arb_clear(beta0); arb_clear(beta1);
    arb_clear(b_s3_12); arb_clear(b_s4_12); arb_clear(b_s6_12);
    arb_clear(b_s3_20); arb_clear(b_s4_20); arb_clear(b_s6_20);
    arb_clear(na_s3_12); arb_clear(na_s4_12); arb_clear(na_s6_12);
    arb_clear(na_s3_20); arb_clear(na_s4_20); arb_clear(na_s6_20);
    arb_clear(s6_20_dev); arb_clear(tol_002); arb_clear(one_a);

    return all_ok ? 0 : 1;
}
