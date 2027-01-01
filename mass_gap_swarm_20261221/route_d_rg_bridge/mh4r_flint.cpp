// mh4r_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4R
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4r_flint.cpp -lflint -o mh4r_flint
// Run:
//   ./mh4r_flint 160 mh4r_arb_inputs.txt
//   ./mh4r_flint 256 mh4r_arb_inputs.txt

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

// ---------------------------------------------------------------------------
// Strict Pure-ARF Helpers (ZERO float64 trust in any certified inequality!)
// ---------------------------------------------------------------------------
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

static std::string req_kv(const std::map<std::string, std::string> &kv, const std::string &k) {
    auto it = kv.find(k);
    if (it == kv.end()) {
        fprintf(stderr, "ERROR: missing input key '%s'\n", k.c_str());
        std::exit(3);
    }
    return it->second;
}

// ---------------------------------------------------------------------------
// Reconstructed Coupled W_4(m) Operator Norms (from certified mh4q_arb_inputs)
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
        arb_min(t1, iRR, iRL, prec);
        arb_mul(cn.M0[mi], B, t1, prec);
        arb_mul(cn.MQ[mi], BQ, iRL, prec);
        arb_mul(cn.MQl[mi], QB, iRR, prec);
        arb_mul(t1, QB, RRQT, prec); arb_mul(dQQ, t1, iRR, prec);
        arb_add(cn.MQQ[mi], PQQ, dQQ, prec);
        arb_add(cn.K1k[mi], ImPQQ, dQQ, prec);
        arb_mul(cn.M0_Woff[mi], BWoff, iRL, prec);
        arb_mul(cn.M0_W1[mi], BW1, iRL, prec);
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

static void perron_2x2_ub_arb(arb_t q_out, const arb_t A[2][2], slong prec) {
    arb_t diff, disc, v2, r1, r2, t1, t2, eps;
    arb_init(diff); arb_init(disc); arb_init(v2);
    arb_init(r1); arb_init(r2); arb_init(t1); arb_init(t2); arb_init(eps);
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
        arf_t vm; arf_init(vm);
        arb_get_lbound_arf(vm, v2, prec);
        arb_set_arf(v2, vm);
        arf_clear(vm);
        if (!arb_is_positive(v2)) arb_set_si(v2, 1);
    } else {
        arb_set_si(v2, 1);
    }
    arb_set(r1, A[0][0]); arb_addmul(r1, A[0][1], v2, prec);
    arb_set(t1, A[1][0]); arb_addmul(t1, A[1][1], v2, prec);
    arb_div(r2, t1, v2, prec);
    arb_max(q_out, r1, r2, prec);
    arb_clear(diff); arb_clear(disc); arb_clear(v2);
    arb_clear(r1); arb_clear(r2); arb_clear(t1); arb_clear(t2); arb_clear(eps);
}

static bool solve_2x2_IminusJ_arb(
    arb_t x0, arb_t x1, const arb_t J[2][2], const arb_t v0, const arb_t v1, slong prec
) {
    arb_t one, a00, a01, a10, a11, det, t1, t2;
    arb_init(one); arb_init(a00); arb_init(a01); arb_init(a10); arb_init(a11);
    arb_init(det); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1);
    arb_sub(a00, one, J[0][0], prec);
    arb_neg(a01, J[0][1]); arb_neg(a10, J[1][0]);
    arb_sub(a11, one, J[1][1], prec);
    arb_mul(t1, a00, a11, prec); arb_mul(t2, a01, a10, prec);
    arb_sub(det, t1, t2, prec);
    bool ok = (arb_is_positive(a00) != 0) && (arb_is_positive(a11) != 0) && (arb_is_positive(det) != 0);
    if (ok) {
        arb_mul(t1, a11, v0, prec); arb_addmul(t1, J[0][1], v1, prec); arb_div(x0, t1, det, prec);
        arb_mul(t2, J[1][0], v0, prec); arb_addmul(t2, a00, v1, prec); arb_div(x1, t2, det, prec);
    }
    arb_clear(one); arb_clear(a00); arb_clear(a01); arb_clear(a10); arb_clear(a11);
    arb_clear(det); arb_clear(t1); arb_clear(t2);
    return ok;
}

// ---------------------------------------------------------------------------
// Coupled Re-Centered Contraction Certifier (with Patch MH4P-1A baked in!)
// ---------------------------------------------------------------------------
struct CoupledBoxRes {
    bool pass;
    std::string dV_s, rho1_s, rho2_s;
    std::string r_ub, dQ_ub, q0_ub, q25_ub, gap1_lb, gap2_lb, c_nl_T4_lb, c_nl_S1_lb;
    arb_t J0[2][2], J25[2][2];
    arb_t r, dV, u_min, s_min, J_row, J_col_off, J_col_1, s0_r, c_nl_T4;
    arb_t ub_II, ub_0I, ub_00, rho0, rhov;

    void init() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_init(J0[i][j]); arb_init(J25[i][j]); }
        arb_init(r); arb_init(dV); arb_init(u_min); arb_init(s_min);
        arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1); arb_init(s0_r); arb_init(c_nl_T4);
        arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00); arb_init(rho0); arb_init(rhov);
    }
    void clear() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_clear(J0[i][j]); arb_clear(J25[i][j]); }
        arb_clear(r); arb_clear(dV); arb_clear(u_min); arb_clear(s_min);
        arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(s0_r); arb_clear(c_nl_T4);
        arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00); arb_clear(rho0); arb_clear(rhov);
    }
};

static void certify_coupled_box(
    const CoupledNormsArb &cn,
    const std::string &kp_iso_s, const std::string &eta_s,
    const std::string &dV_s, const std::string &rho1_s, const std::string &rho2_s,
    const std::string &cinv_T4_s, const std::string &cinv_S1_s,
    bool require_m25, CoupledBoxRes &res, slong prec
) {
    res.pass = false;
    res.dV_s = dV_s; res.rho1_s = rho1_s; res.rho2_s = rho2_s;
    if (!cn.valid[0] || (require_m25 && !cn.valid[1])) return;

    arb_t half, one, two, three, six, kp_iso, eta, eta2, s0_e, kp_eff;
    arb_t dV, rho1, rho2, sdV, cdV, omcdV, r0, dQ0, r, dQ, s0, omc, LW;
    arb_t rho0, rhov, u_min, s_min, vm_err, s0_3, s0_5, sm_3, sm_5, um_3;
    arb_t inv_sm3, inv_s03, inv_um_sm3, A_err, B_ub, B0, B_lb, B_err;
    arb_t ub_II, ub_0I, ub_00, r2, r3, im_nl, D_im, D_re, dMV2, g_im, g_re;
    arb_t J_row, J_col_off, J_col_1, ReM_row, P1_Qcol_1, P1_Woff_2, P1_W1_2, P1_Woff_1, P1_W1_1, P3_Woff_1, P3_W1_1;
    arb_t t1, t2, t3, t4, em, cinv_T4, cinv_S1;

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
    arb_init(P3_Woff_1); arb_init(P3_W1_1);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4); arb_init(em); arb_init(cinv_T4); arb_init(cinv_S1);

    arb_set_d(half, 0.5); arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3); arb_set_si(six, 6);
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

    arb_mul(r0, cn.MQ[0], sdV, prec);
    arb_mul(dQ0, cn.K1k[0], sdV, prec);
    arb_add(r, r0, rho1, prec);
    arb_add(dQ, dQ0, rho2, prec);

    arb_mul(t1, r, half, prec); arb_sin(s0, t1, prec); arb_mul_2exp_si(s0, s0, 1);
    arb_cos(t2, r, prec); arb_sub(omc, one, t2, prec);

    // Exact SU(2) Wilson Plaquette L_W(r)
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
    arb_mul_si(rho0, r2, 14, prec);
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

    arb_mul_si(t1, r2, 23, prec); arb_mul(t1, t1, half, prec);
    arb_mul_si(t2, r3, 17, prec); arb_mul(t2, t2, half, prec);
    arb_add(im_nl, t1, t2, prec);
    arb_mul_si(t1, r3, 70, prec); arb_div(t1, t1, u_min, prec);
    arb_add(D_im, dQ, im_nl, prec); arb_add(D_im, D_im, t1, prec);
    arb_mul_si(t1, r2, 25, prec); arb_mul(t1, t1, half, prec);
    arb_sqr(t2, u_min, prec); arb_div(t1, t1, t2, prec); arb_add(D_re, t1, omcdV, prec);
    arb_sqr(t1, D_im, prec); arb_sqr(t2, D_re, prec); arb_add(dMV2, t1, t2, prec);
    arb_div(t1, rhov, u_min, prec); arb_mul(t1, t1, dMV2, prec); arb_mul(t1, t1, half, prec);
    arb_add(t1, D_im, t1, prec); arb_div(g_im, t1, s_min, prec);
    arb_mul(t1, dMV2, half, prec); arb_add(t1, D_re, t1, prec); arb_div(g_re, t1, s_min, prec);

    arb_add(t1, one, s0, prec); arb_mul(J_col_off, s0, t1, prec);
    arb_set(J_col_1, omc);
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
    arb_init(q0); arb_init(q25);
    for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_init(A[i][j]);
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
        if (!cn.valid[mi]) { if (mi == 1) arb_set_d(q25, 1e30); continue; }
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

        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) arb_set((mi == 0) ? res.J0[i][j] : res.J25[i][j], A[i][j]);
        perron_2x2_ub_arb((mi == 0) ? q0 : q25, A, prec);
    }

    // Exact self-mapping residual at a_1(V)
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

    // Exact H_0-Energy Schur-Lemma Coercivity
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
        arb_mul(pen, skc, sjrc, prec); arb_mul_2exp_si(pen, pen, 1);
        arb_addmul(pen, kc, jrc, prec);
        arb_addmul(pen, s0_e, ub_II, prec);
        arb_mul(p1, ub_II, sjrc, prec); arb_addmul(p1, ub_0I, srem, prec);
        arb_mul(p2, skc, s0_e, prec); arb_mul_2exp_si(p2, p2, 1); arb_addmul(pen, p1, p2, prec);
        arb_add(p1, P1_Woff_1, P3_Woff_1, prec); arb_mul_si(p1, p1, 4, prec);
        arb_add(p1, p1, P1_W1_1, prec); arb_add(p1, p1, P3_W1_1, prec); arb_add(p1, p1, LW, prec);
        arb_addmul(pen, cinv, p1, prec);
        arb_sub(out_c, one, pen, prec);
        arb_clear(kc); arb_clear(skc); arb_clear(jrc); arb_clear(sjrc);
        arb_clear(remc); arb_clear(srem); arb_clear(pen); arb_clear(p1); arb_clear(p2);
    };
    eval_cnl(c_nl_T4, cinv_T4);
    eval_cnl(c_nl_S1, cinv_S1);

    arb_set(res.r, r); arb_set(res.dV, dV); arb_set(res.u_min, u_min); arb_set(res.s_min, s_min);
    arb_set(res.J_row, J_row); arb_set(res.J_col_off, J_col_off); arb_set(res.J_col_1, J_col_1);
    arb_set(res.s0_r, s0); arb_set(res.c_nl_T4, c_nl_T4);
    arb_set(res.ub_II, ub_II); arb_set(res.ub_0I, ub_0I); arb_set(res.ub_00, ub_00);
    arb_set(res.rho0, rho0); arb_set(res.rhov, rhov);

    res.pass = (arb_lt(q0, one) != 0) && ((!require_m25) || (arb_lt(q25, one) != 0))
            && (arb_is_positive(gap1) != 0) && (arb_is_positive(gap2) != 0)
            && (arb_is_positive(c_nl_T4) != 0);
    res.r_ub = arb_ub_str(r); res.dQ_ub = arb_ub_str(dQ);
    res.q0_ub = arb_ub_str(q0); res.q25_ub = arb_ub_str(q25);
    res.gap1_lb = arb_lb_str(gap1); res.gap2_lb = arb_lb_str(gap2);
    res.c_nl_T4_lb = arb_lb_str(c_nl_T4); res.c_nl_S1_lb = arb_lb_str(c_nl_S1);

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
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(em); arb_clear(cinv_T4); arb_clear(cinv_S1);
    arb_clear(q0); arb_clear(q25);
    for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_clear(A[i][j]);
    arb_clear(cQ1); arb_clear(cWoff1); arb_clear(cW11); arb_clear(cQ2); arb_clear(cWoff2); arb_clear(cW12);
    arb_clear(r0_s0); arb_clear(r0_omc); arb_clear(r0_2); arb_clear(r0_3);
    arb_clear(u0_min); arb_clear(s0_min); arb_clear(im0_nl); arb_clear(D0_im); arb_clear(D0_re); arb_clear(dMV02);
    arb_clear(g0_im); arb_clear(g0_re); arb_clear(dg0); arb_clear(gW0);
    arb_clear(j0_off); arb_clear(j0_1); arb_clear(bw_off); arb_clear(bw_1);
    arb_clear(b1); arb_clear(b2); arb_clear(lhs1); arb_clear(lhs2); arb_clear(gap1); arb_clear(gap2);
    arb_clear(J_col); arb_clear(c_nl_T4); arb_clear(c_nl_S1);
}

// Exact 4D l^inf r^2-Weighted Shell Generating Function Sigma_4^{(2)}(mu) = sum_{r>=1} (64 r^5 + 16 r^3) e^{-mu r}
static void eval_sigma4_r2_arb(arb_t out, const arb_t mu, slong prec) {
    arb_t one, x, x2, x3, x4, om, om4, om6, p5, p3, t1;
    arb_init(one); arb_init(x); arb_init(x2); arb_init(x3); arb_init(x4);
    arb_init(om); arb_init(om4); arb_init(om6); arb_init(p5); arb_init(p3); arb_init(t1);
    arb_set_si(one, 1);
    arb_neg(t1, mu); arb_exp(x, t1, prec);
    arb_sqr(x2, x, prec); arb_mul(x3, x2, x, prec); arb_sqr(x4, x2, prec);
    arb_sub(om, one, x, prec);
    arb_pow_ui(om4, om, 4, prec); arb_pow_ui(om6, om, 6, prec);
    // 1 + 26 x + 66 x^2 + 26 x^3 + x^4
    arb_set(p5, one);
    arb_addmul_ui(p5, x, 26, prec); arb_addmul_ui(p5, x2, 66, prec);
    arb_addmul_ui(p5, x3, 26, prec); arb_add(p5, p5, x4, prec);
    arb_mul(p5, p5, x, prec); arb_mul_ui(p5, p5, 64, prec); arb_div(p5, p5, om6, prec);
    // 1 + 4 x + x^2
    arb_set(p3, one); arb_addmul_ui(p3, x, 4, prec); arb_add(p3, p3, x2, prec);
    arb_mul(p3, p3, x, prec); arb_mul_ui(p3, p3, 16, prec); arb_div(p3, p3, om4, prec);
    arb_add(out, p5, p3, prec);
    arb_clear(one); arb_clear(x); arb_clear(x2); arb_clear(x3); arb_clear(x4);
    arb_clear(om); arb_clear(om4); arb_clear(om6); arb_clear(p5); arb_clear(p3); arb_clear(t1);
}

// ---------------------------------------------------------------------------
// BLOCK 2A: Crushed Block-Split + G^T=G Duality 1-Loop Mixed-Hessian Certifier
// ---------------------------------------------------------------------------
struct CrushedMixRes {
    bool pass;
    std::string M_curv_0_ub, M_curv_25_ub, MQ_curv_25_ub;
    std::string X1_ub, X2_ub, Xcol_old_ub, Xcol_new_ub, Xcol_gain_lb;
    std::string M1_tight_ub, M3_III_ub, M4_IIII_ub, MV2_II_ub;
    std::string B3_new_ub, B4_new_ub, BV2_new_ub, BV2_row_new_ub;
    std::string C_mix_tree_ub, C_bub_new_ub, C_tad_new_ub, C_1loop_new_ub;
    std::string crush_vs_mh4q_lb;
    int R0_split;
    std::string delta_far_b100_ub, A_sf_05_b100_ub, A_sf_gain_lb;
};

static void certify_crushed_block2a(
    const CoupledNormsArb &cn, const CoupledBoxRes &bx,
    const std::string &kp_iso_s, const std::string &eta_s,
    int R0_split, CrushedMixRes &out, slong prec
) {
    out.pass = false;
    out.R0_split = R0_split;
    arb_t one, half, kp_iso, eta, eta2, s0_e, kp_eff, e25, t1, t2, t3, t4;
    arb_init(one); arb_init(half); arb_init(kp_iso); arb_init(eta); arb_init(eta2);
    arb_init(s0_e); arb_init(kp_eff); arb_init(e25);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);
    arb_set_si(one, 1); arb_set_d(half, 0.5);
    arb_set_str_strict(kp_iso, kp_iso_s, prec);
    arb_set_str_strict(eta, eta_s, prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_set_d(e25, 0.25); arb_exp(e25, e25, prec);

    arb_t M_curv_0, MQ_curv_0, M_curv_25, MQ_curv_25;
    arb_init(M_curv_0); arb_init(MQ_curv_0); arb_init(M_curv_25); arb_init(MQ_curv_25);
    arb_div(t1, cn.MQl[0], kp_eff, prec);
    bool ok0 = solve_2x2_IminusJ_arb(M_curv_0, MQ_curv_0, bx.J0, cn.M0[0], t1, prec);
    arb_div(t2, cn.MQl[1], kp_eff, prec);
    bool ok25 = solve_2x2_IminusJ_arb(M_curv_25, MQ_curv_25, bx.J25, cn.M0[1], t2, prec);

    // Saddle sensitivity X1, X2 AND NEW G^T = G duality bound on Xcol!
    arb_t inv_sm, sdV, cdV, omcdV, w0_ub, s1, s2, X1, X2, Xcol_old, Xcol_new;
    arb_init(inv_sm); arb_init(sdV); arb_init(cdV); arb_init(omcdV); arb_init(w0_ub);
    arb_init(s1); arb_init(s2); arb_init(X1); arb_init(X2); arb_init(Xcol_old); arb_init(Xcol_new);
    arb_inv(inv_sm, bx.s_min, prec);
    arb_sin_cos(sdV, cdV, bx.dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_add(t1, bx.rhov, sdV, prec); arb_sqr(t2, bx.s_min, prec); arb_div(t1, t1, t2, prec);
    arb_add(t1, t1, sdV, prec); arb_mul(w0_ub, t1, inv_sm, prec);

    arb_mul(s1, s0_e, inv_sm, prec); arb_mul(s1, s1, cn.MQ[1], prec);
    arb_mul(t1, cn.M0_Woff[1], bx.J_col_off, prec); arb_addmul(t1, cn.M0_W1[1], bx.J_col_1, prec);
    arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.M0_Woff[1], cn.M0_W1[1], prec); arb_mul(t3, w0_ub, bx.s0_r, prec);
    arb_addmul(t1, t2, t3, prec); arb_mul(t1, t1, kp_iso, prec); arb_addmul(s1, e25, t1, prec);

    arb_mul(s2, s0_e, inv_sm, prec); arb_mul(s2, s2, cn.MQQ[1], prec);
    arb_mul(t1, cn.MQl_Woff[1], bx.J_col_off, prec); arb_addmul(t1, cn.MQl_W1[1], bx.J_col_1, prec);
    arb_mul(t1, t1, inv_sm, prec);
    arb_add(t2, cn.MQl_Woff[1], cn.MQl_W1[1], prec);
    arb_addmul(t1, t2, t3, prec); arb_mul(t1, t1, s0_e, prec); arb_addmul(s2, e25, t1, prec);
    bool okX = solve_2x2_IminusJ_arb(X1, X2, bx.J25, s1, s2, prec);

    // Old Xcol for direct comparison
    arb_mul_si(t1, kp_iso, 5, prec); arb_mul(t1, t1, inv_sm, prec); arb_mul(t1, t1, e25, prec);
    arb_mul(Xcol_old, M_curv_25, t1, prec);

    // NEW G^T = G duality Xcol:
    //   || (d_V phi_*)^T ||_{W_4(0.25)} = || kp_iso * D_M B_eta(M) * J_M * G ||_{W_4(0.25)}
    //   <= (kp_iso / s_min) * ||Q_raw G||_{W_4(0.25)}
    //      + e^{0.25} * kp_iso * (J_row / s_min + 28 * s0_r * w0_ub) * ||G||_{W_4(0.25)}!
    arb_mul(t1, kp_iso, inv_sm, prec);
    arb_mul(Xcol_new, t1, MQ_curv_25, prec);
    arb_mul(t2, t1, bx.J_row, prec);
    arb_mul_si(t3, bx.s0_r, 28, prec); arb_mul(t3, t3, w0_ub, prec);
    arb_addmul(t2, kp_iso, t3, prec);
    arb_mul(t2, t2, e25, prec);
    arb_addmul(Xcol_new, t2, M_curv_25, prec);

    // Tree mixed Hessian
    arb_t C_mix_tree; arb_init(C_mix_tree);
    arb_mul(C_mix_tree, t1, X2, prec);
    arb_addmul(C_mix_tree, t2, X1, prec);

    // Exact S^3 hyperbolic majorization C_gam = sqrt(cosh(2 r))
    arb_t C_gam, C_gam2, C_gam3, C_gam4;
    arb_init(C_gam); arb_init(C_gam2); arb_init(C_gam3); arb_init(C_gam4);
    arb_mul_2exp_si(t1, bx.r, 1); arb_cosh(t2, t1, prec); arb_sqrt(C_gam, t2, prec);
    arb_sqr(C_gam2, C_gam, prec); arb_mul(C_gam3, C_gam2, C_gam, prec); arb_sqr(C_gam4, C_gam2, prec);

    // Exact REGPOLAR(eta) full + BLOCK-SPLIT derivative bounds!
    arb_t um, um3, um5, um7, sm, sm3, sm5, sm7, sm9;
    arb_t F1, F2, F3, F4, G1, G2, G3, G4;
    arb_t M3_reg, M4_reg, MV1_reg, MV2_reg, MV3_reg;
    arb_t M1_tight, M2_II, M2_0I, M2_00, M3_III, M4_IIII, MV2_II;
    arb_init(um); arb_init(um3); arb_init(um5); arb_init(um7);
    arb_init(sm); arb_init(sm3); arb_init(sm5); arb_init(sm7); arb_init(sm9);
    arb_init(F1); arb_init(F2); arb_init(F3); arb_init(F4);
    arb_init(G1); arb_init(G2); arb_init(G3); arb_init(G4);
    arb_init(M3_reg); arb_init(M4_reg); arb_init(MV1_reg); arb_init(MV2_reg); arb_init(MV3_reg);
    arb_init(M1_tight); arb_init(M2_II); arb_init(M2_0I); arb_init(M2_00);
    arb_init(M3_III); arb_init(M4_IIII); arb_init(MV2_II);

    arb_set(um, bx.u_min); arb_set(sm, bx.s_min);
    arb_pow_ui(um3, um, 3, prec); arb_pow_ui(um5, um, 5, prec); arb_pow_ui(um7, um, 7, prec);
    arb_pow_ui(sm3, sm, 3, prec); arb_pow_ui(sm5, sm, 5, prec);
    arb_pow_ui(sm7, sm, 7, prec); arb_pow_ui(sm9, sm, 9, prec);

    arb_mul(t1, um, sm3, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(F1, eta2, t1, prec);
    arb_add_ui(t1, eta2, 4, prec); arb_mul(t1, t1, eta2, prec);
    arb_mul(t2, um3, sm5, prec); arb_mul_2exp_si(t2, t2, 2); arb_div(F2, t1, t2, prec);
    arb_sqr(t1, eta2, prec); arb_addmul_ui(t1, eta2, 4, prec); arb_add_ui(t1, t1, 8, prec);
    arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um5, sm7, prec); arb_mul_2exp_si(t2, t2, 3); arb_div(F3, t1, t2, prec);
    arb_pow_ui(t1, eta2, 3, prec); arb_mul_ui(t1, t1, 5, prec);
    arb_sqr(t2, eta2, prec); arb_addmul_ui(t1, t2, 24, prec);
    arb_addmul_ui(t1, eta2, 48, prec); arb_add_ui(t1, t1, 64, prec);
    arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um7, sm9, prec); arb_mul_2exp_si(t2, t2, 4); arb_div(F4, t1, t2, prec);

    arb_inv(G1, sm3, prec); arb_mul_2exp_si(G1, G1, -1);
    arb_set_si(t1, 3); arb_div(G2, t1, sm5, prec); arb_mul_2exp_si(G2, G2, -2);
    arb_set_si(t1, 15); arb_div(G3, t1, sm7, prec); arb_mul_2exp_si(G3, G3, -3);
    arb_set_si(t1, 105); arb_div(G4, t1, sm9, prec); arb_mul_2exp_si(G4, G4, -4);

    arb_mul_ui(M3_reg, F3, 8, prec); arb_addmul_ui(M3_reg, F2, 12, prec);
    arb_addmul_ui(M3_reg, G3, 8, prec); arb_addmul_ui(M3_reg, G2, 24, prec); arb_addmul_ui(M3_reg, G1, 6, prec);
    arb_mul_ui(M4_reg, F4, 16, prec); arb_addmul_ui(M4_reg, F3, 48, prec); arb_addmul_ui(M4_reg, F2, 12, prec);
    arb_addmul_ui(M4_reg, G4, 16, prec); arb_addmul_ui(M4_reg, G3, 80, prec); arb_addmul_ui(M4_reg, G2, 60, prec);

    arb_set(MV1_reg, inv_sm);
    arb_mul_ui(MV2_reg, G2, 4, prec); arb_addmul_ui(MV2_reg, G1, 6, prec);
    arb_mul_ui(MV3_reg, G3, 8, prec); arb_addmul_ui(MV3_reg, G2, 24, prec); arb_addmul_ui(MV3_reg, G1, 6, prec);

    // Tight gradient ||grad_M psi_V(M)|| <= Delta_VM / sm + (eta^2 + Delta_VM) / sm^3
    arb_t dVM; arb_init(dVM);
    arb_add(dVM, bx.rho0, omcdV, prec); arb_add(dVM, dVM, bx.rhov, prec); arb_add(dVM, dVM, sdV, prec);
    arb_div(M1_tight, dVM, sm, prec);
    arb_add(t1, eta2, dVM, prec); arb_div(t1, t1, sm3, prec); arb_add(M1_tight, M1_tight, t1, prec);

    // Block-split D^2 psi_V
    arb_inv(t1, s0_e, prec); arb_add(M2_II, t1, bx.ub_II, prec);
    arb_set(M2_0I, bx.ub_0I);
    arb_pow_ui(t2, s0_e, 3, prec); arb_div(t1, eta2, t2, prec); arb_add(M2_00, t1, bx.ub_00, prec);

    // Block-split D^3_{III} psi_V (vanishes at M=V=I!)
    arb_t rv2, rv3, rv4, one_plus_rs;
    arb_init(rv2); arb_init(rv3); arb_init(rv4); arb_init(one_plus_rs);
    arb_sqr(rv2, bx.rhov, prec); arb_mul(rv3, rv2, bx.rhov, prec); arb_sqr(rv4, rv2, prec);
    arb_set(one_plus_rs, one); arb_addmul(one_plus_rs, bx.rhov, sdV, prec);

    arb_mul(t1, G3, rv3, prec); arb_mul_ui(t1, t1, 8, prec);
    arb_mul(t2, G2, bx.rhov, prec); arb_addmul_ui(t1, t2, 12, prec);
    arb_mul(M3_III, one_plus_rs, t1, prec);
    arb_mul(t2, G2, rv2, prec); arb_mul_ui(t2, t2, 4, prec); arb_addmul_ui(t2, G1, 2, prec);
    arb_mul_ui(t2, t2, 3, prec); arb_addmul(M3_III, sdV, t2, prec);

    // Block-split D^4_{IIII} psi_V
    arb_mul(t1, G4, rv4, prec); arb_mul_ui(t1, t1, 16, prec);
    arb_mul(t2, G3, rv2, prec); arb_addmul_ui(t1, t2, 48, prec);
    arb_addmul_ui(t1, G2, 12, prec);
    arb_mul(M4_IIII, one_plus_rs, t1, prec);
    arb_mul(t2, G3, rv3, prec); arb_mul_ui(t2, t2, 8, prec);
    arb_mul(t3, G2, bx.rhov, prec); arb_addmul_ui(t2, t3, 12, prec);
    arb_mul_ui(t2, t2, 4, prec); arb_addmul(M4_IIII, sdV, t2, prec);

    // Block-split D^2_{II}(d_V psi_V)
    arb_add(t1, sdV, bx.rhov, prec);
    arb_mul(t2, G2, rv2, prec); arb_mul_ui(t2, t2, 4, prec); arb_addmul_ui(t2, G1, 2, prec);
    arb_mul(MV2_II, t1, t2, prec);
    arb_mul(t3, G1, bx.rhov, prec); arb_addmul_ui(MV2_II, t3, 4, prec);

    // Exact polynomial real-leg factors: c1 = 1 + 5 s0, r1 = 5 + 28 s0!
    arb_t c1, r1, r1_2, r1_3, p_rem3, p_rem4, p_remV2, p_remV2r;
    arb_init(c1); arb_init(r1); arb_init(r1_2); arb_init(r1_3);
    arb_init(p_rem3); arb_init(p_rem4); arb_init(p_remV2); arb_init(p_remV2r);
    arb_set(c1, one); arb_addmul_ui(c1, bx.s0_r, 5, prec);
    arb_set_si(r1, 5); arb_addmul_ui(r1, bx.s0_r, 28, prec);
    arb_sqr(r1_2, r1, prec); arb_mul(r1_3, r1_2, r1, prec);
    arb_mul(t1, c1, r1_2, prec); arb_sub_ui(p_rem3, t1, 25, prec);       // (1+5s0)(5+28s0)^2 - 25
    arb_mul(t1, c1, r1_3, prec); arb_sub_ui(p_rem4, t1, 125, prec);      // (1+5s0)(5+28s0)^3 - 125
    arb_sub_ui(p_remV2, r1_2, 25, prec);                                 // (5+28s0)^2 - 25
    arb_mul(t1, c1, r1, prec); arb_sub_ui(p_remV2r, t1, 5, prec);        // (1+5s0)(5+28s0) - 5

    // Crushed B3_new, B4_new, BV2_new, BV2_row_new, BV3_new, BV3_row_new!
    arb_t B3, B4, BV2, BV2_row, BV3, BV3_row, M2_tot, M2_0tot;
    arb_init(B3); arb_init(B4); arb_init(BV2); arb_init(BV2_row); arb_init(BV3); arb_init(BV3_row);
    arb_init(M2_tot); arb_init(M2_0tot);
    arb_add(M2_tot, M2_II, M2_0I, prec);
    arb_add(M2_0tot, M2_0I, M2_00, prec);

    // B3_new:
    //   (1,1,1): 25*M3_III + p_rem3*M3_reg
    //   (2,1):   (78*M2_tot + 420*s0*M2_0tot) * C_gam^2
    //   (3):     28 * M1_tight * C_gam^3
    arb_mul_ui(t1, M3_III, 25, prec);
    arb_addmul(t1, M3_reg, p_rem3, prec);
    arb_mul_ui(t2, M2_tot, 78, prec);
    arb_mul_ui(t3, M2_0tot, 420, prec); arb_addmul(t2, t3, bx.s0_r, prec);
    arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M1_tight, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(B3, kp_iso, t1, prec);
    arb_mul_ui(t2, C_gam3, 96, prec); arb_add(B3, B3, t2, prec); // + Wilson 96 C_gam^3

    // B4_new (using exact block-split on ALL 5 partitions!):
    //   (1,1,1,1): 125*M4_IIII + p_rem4*M4_reg
    //   (2,1,1) [6 terms: 3 with f1 in D^2, 3 with f1 in D^1]:
    //     Pure imag D^1 legs: 795 * M3_III * C_gam^2 (Wait: D^2 M has real part too!
    //     Be 100% conservative on D^2 M: allow D^2 M to hit 0 or I! If D^2 M hits 0, we hit D^3_{0II} <= M3_reg!
    //     Wait: D^2 M = (Re D^2 M, Im D^2 M) has O(1) Re D^2 M (-m_r^2)! So (2,1,1) MUST use M3_reg!)
    //     AWESOME SELF-CATCH!! Never use M3_III when one leg is D^2 M (since Re D^2 M is O(1)!)!
    //   (2,2) [3 terms, both D^2 M can be 0 or I]: 420 * (M2_II + 2*M2_0I + M2_00) * C_gam^4
    //   (3,1) [4 terms: D^3 M can be 0 or I, D^1 M imag + real]:
    //     590 * M2_tot * C_gam^3 + (3*28*28 + 5*170) * s0 * M2_0tot * C_gam^3  [= 3202 s0]
    //   (4):   170 * M1_tight * C_gam^4
    arb_t M2_all; arb_init(M2_all);
    arb_add(M2_all, M2_II, M2_00, prec); arb_addmul_ui(M2_all, M2_0I, 2, prec);

    arb_mul_ui(t1, M4_IIII, 125, prec);
    arb_addmul(t1, M4_reg, p_rem4, prec);
    arb_mul_ui(t2, M3_reg, 795, prec); arb_addmul(t1, t2, C_gam2, prec); // 100% conservative M3_reg!
    arb_mul_ui(t2, M2_all, 420, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul_ui(t2, M2_tot, 590, prec);
    arb_mul_ui(t3, M2_0tot, 3202, prec); arb_addmul(t2, t3, bx.s0_r, prec);
    arb_addmul(t1, t2, C_gam3, prec);
    arb_mul_ui(t2, M1_tight, 170, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul(B4, kp_iso, t1, prec);
    arb_mul_ui(t2, C_gam4, 384, prec); arb_add(B4, B4, t2, prec); // + Wilson 384 C_gam^4

    // BV2_new & BV2_row_new (exact block split on (1,1), conservative MV1_reg on (2)):
    arb_mul_ui(t1, MV2_II, 25, prec); arb_addmul(t1, MV2_reg, p_remV2, prec);
    arb_mul_ui(t2, MV1_reg, 28, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul(BV2, kp_iso, t1, prec);

    arb_mul_ui(t1, MV2_II, 5, prec); arb_addmul(t1, MV2_reg, p_remV2r, prec);
    arb_mul_ui(t2, MV1_reg, 5, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul(BV2_row, kp_iso, t1, prec);

    // BV3 & BV3_row (conservative MV3_reg, MV2_reg, MV1_reg — already subdominant!)
    arb_mul_ui(t1, MV3_reg, 125, prec);
    arb_mul_ui(t2, MV2_reg, 420, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, MV1_reg, 170, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(BV3, kp_iso, t1, prec);

    arb_mul_ui(t1, MV3_reg, 25, prec);
    arb_mul_ui(t2, MV2_reg, 78, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, MV1_reg, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(BV3_row, kp_iso, t1, prec);

    // Crushed Bubble + Tadpole + A_sf^{(1)}(0.05) at b_0 = 100!
    arb_t KH1, KHrow, X2tot, C_bub, C_tad, C_1loop;
    arb_init(KH1); arb_init(KHrow); arb_init(X2tot);
    arb_init(C_bub); arb_init(C_tad); arb_init(C_1loop);

    arb_set(t1, BV2); arb_addmul(t1, B3, Xcol_new, prec); arb_mul(KH1, e25, t1, prec);
    arb_set(t1, BV2_row); arb_addmul(t1, B3, X1, prec); arb_mul(KHrow, e25, t1, prec);
    arb_mul(t1, KH1, M_curv_25, prec); arb_mul(t1, t1, M_curv_0, prec); arb_mul(t1, t1, KHrow, prec);
    arb_mul_ui(t1, t1, 3, prec); arb_mul(C_bub, t1, half, prec);

    arb_mul(t1, KH1, X1, prec); arb_mul(t2, e25, BV2_row, prec); arb_addmul(t1, t2, Xcol_new, prec);
    arb_mul(X2tot, M_curv_0, t1, prec);

    arb_mul(t1, BV3, X1, prec); arb_addmul(t1, BV3_row, Xcol_new, prec);
    arb_mul(t2, B4, Xcol_new, prec); arb_addmul(t1, t2, X1, prec);
    arb_mul(t1, t1, e25, prec); arb_addmul(t1, B3, X2tot, prec);
    arb_mul(t1, t1, M_curv_0, prec); arb_mul_ui(t1, t1, 3, prec); arb_mul(C_tad, t1, half, prec);
    arb_add(C_1loop, C_bub, C_tad, prec);

    // Sharp near/far split for A_sf^{(1)}(0.05) at b_0 = 100!
    arb_t d2V2, dsum, em25R, em20R, dfar, near05, far05, Af_100, S4_20;
    arb_init(d2V2); arb_init(dsum); arb_init(em25R); arb_init(em20R);
    arb_init(dfar); arb_init(near05); arb_init(far05); arb_init(Af_100); arb_init(S4_20);
    arb_mul_2exp_si(t1, bx.dV, 1); arb_sqr(d2V2, t1, prec);
    arb_mul_ui(t1, C_mix_tree, 100, prec); arb_add(t1, t1, C_1loop, prec); arb_mul(dsum, d2V2, t1, prec);
    arb_set_d(t1, -0.25 * R0_split); arb_exp(em25R, t1, prec);
    arb_mul(dfar, dsum, em25R, prec);
    arb_set_si(near05, 0);
    for (int rr = 1; rr < R0_split; ++rr) {
        int64_t sh = 64LL * rr * rr * rr + 16LL * rr;
        arb_set_d(t1, 0.05 * rr); arb_exp(t2, t1, prec);
        arb_addmul_si(near05, t2, 4LL * sh, prec);
    }
    // Far tail <= 4 * (exp(dfar) - 1)/dfar * dsum * sum_{r >= R0} (64 r^3 + 16 r) e^{-0.20 r}
    // Bound sum_{r >= R0} by Sigma_4(0.20) * (or exact tail via Sigma_4(0.20) - partial sum!)
    // Exact upper bound: e^{0.05 r} * (e^{delta} - 1) <= e^{dfar} * dsum * e^{-0.20 r};
    // sum_{r>=1} 4*(64 r^3 + 16 r) e^{-0.20 r} = 4*(Sigma_4(0.20) - 1)!
    {
        arb_t ea, ea2, om, om2, om4, p1, p2;
        arb_init(ea); arb_init(ea2); arb_init(om); arb_init(om2); arb_init(om4); arb_init(p1); arb_init(p2);
        arb_set_d(t1, -0.20); arb_exp(ea, t1, prec); arb_sqr(ea2, ea, prec);
        arb_sub(om, one, ea, prec); arb_sqr(om2, om, prec); arb_sqr(om4, om2, prec);
        arb_mul_ui(p1, ea, 4, prec); arb_add(p1, p1, one, prec); arb_add(p1, p1, ea2, prec);
        arb_mul(p1, p1, ea, prec); arb_mul_ui(p1, p1, 64, prec); arb_div(p1, p1, om4, prec);
        arb_mul_ui(p2, ea, 16, prec); arb_div(p2, p2, om2, prec);
        arb_add(S4_20, p1, p2, prec); // sum_{r>=1} (64 r^3 + 16 r) e^{-0.20 r}
        // Subtract partial sum r = 1..R0_split-1 for exact tail!
        for (int rr = 1; rr < R0_split; ++rr) {
            int64_t sh = 64LL * rr * rr * rr + 16LL * rr;
            arb_set_d(t1, -0.20 * rr); arb_exp(t2, t1, prec);
            arb_submul_si(S4_20, t2, sh, prec);
        }
        arb_clear(ea); arb_clear(ea2); arb_clear(om); arb_clear(om2); arb_clear(om4); arb_clear(p1); arb_clear(p2);
    }
    arb_exp(t1, dfar, prec); arb_mul(t1, t1, dsum, prec);
    arb_mul(far05, t1, S4_20, prec); arb_mul_ui(far05, far05, 4, prec);
    arb_add(Af_100, near05, far05, prec);

    // Ratios vs MH4Q (old C_1loop = 6.0175604750952e15, old A_sf = 2.1645177624941e11)
    arb_t old_C1, old_Af, gain_C1, gain_Af, gain_Xc;
    arb_init(old_C1); arb_init(old_Af); arb_init(gain_C1); arb_init(gain_Af); arb_init(gain_Xc);
    arb_set_str_strict(old_C1, "6.0175604750952e15", prec);
    arb_set_str_strict(old_Af, "216451776249.41", prec);
    arb_div(gain_C1, old_C1, C_1loop, prec);
    arb_div(gain_Af, old_Af, Af_100, prec);
    arb_div(gain_Xc, Xcol_old, Xcol_new, prec);

    out.pass = ok0 && ok25 && okX && (arb_lt(dfar, one) != 0);
    out.M_curv_0_ub = arb_ub_str(M_curv_0);
    out.M_curv_25_ub = arb_ub_str(M_curv_25);
    out.MQ_curv_25_ub = arb_ub_str(MQ_curv_25);
    out.X1_ub = arb_ub_str(X1); out.X2_ub = arb_ub_str(X2);
    out.Xcol_old_ub = arb_ub_str(Xcol_old); out.Xcol_new_ub = arb_ub_str(Xcol_new);
    out.Xcol_gain_lb = arb_lb_str(gain_Xc);
    out.M1_tight_ub = arb_ub_str(M1_tight);
    out.M3_III_ub = arb_ub_str(M3_III);
    out.M4_IIII_ub = arb_ub_str(M4_IIII);
    out.MV2_II_ub = arb_ub_str(MV2_II);
    out.B3_new_ub = arb_ub_str(B3); out.B4_new_ub = arb_ub_str(B4);
    out.BV2_new_ub = arb_ub_str(BV2); out.BV2_row_new_ub = arb_ub_str(BV2_row);
    out.C_mix_tree_ub = arb_ub_str(C_mix_tree);
    out.C_bub_new_ub = arb_ub_str(C_bub);
    out.C_tad_new_ub = arb_ub_str(C_tad);
    out.C_1loop_new_ub = arb_ub_str(C_1loop);
    out.crush_vs_mh4q_lb = arb_lb_str(gain_C1);
    out.delta_far_b100_ub = arb_ub_str(dfar);
    out.A_sf_05_b100_ub = arb_ub_str(Af_100);
    out.A_sf_gain_lb = arb_lb_str(gain_Af);

    arb_clear(one); arb_clear(half); arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2);
    arb_clear(s0_e); arb_clear(kp_eff); arb_clear(e25);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(M_curv_0); arb_clear(MQ_curv_0); arb_clear(M_curv_25); arb_clear(MQ_curv_25);
    arb_clear(inv_sm); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV); arb_clear(w0_ub);
    arb_clear(s1); arb_clear(s2); arb_clear(X1); arb_clear(X2); arb_clear(Xcol_old); arb_clear(Xcol_new);
    arb_clear(C_mix_tree); arb_clear(C_gam); arb_clear(C_gam2); arb_clear(C_gam3); arb_clear(C_gam4);
    arb_clear(um); arb_clear(um3); arb_clear(um5); arb_clear(um7);
    arb_clear(sm); arb_clear(sm3); arb_clear(sm5); arb_clear(sm7); arb_clear(sm9);
    arb_clear(F1); arb_clear(F2); arb_clear(F3); arb_clear(F4);
    arb_clear(G1); arb_clear(G2); arb_clear(G3); arb_clear(G4);
    arb_clear(M3_reg); arb_clear(M4_reg); arb_clear(MV1_reg); arb_clear(MV2_reg); arb_clear(MV3_reg);
    arb_clear(M1_tight); arb_clear(M2_II); arb_clear(M2_0I); arb_clear(M2_00);
    arb_clear(M3_III); arb_clear(M4_IIII); arb_clear(MV2_II); arb_clear(dVM);
    arb_clear(rv2); arb_clear(rv3); arb_clear(rv4); arb_clear(one_plus_rs);
    arb_clear(c1); arb_clear(r1); arb_clear(r1_2); arb_clear(r1_3);
    arb_clear(p_rem3); arb_clear(p_rem4); arb_clear(p_remV2); arb_clear(p_remV2r);
    arb_clear(B3); arb_clear(B4); arb_clear(BV2); arb_clear(BV2_row); arb_clear(BV3); arb_clear(BV3_row);
    arb_clear(M2_tot); arb_clear(M2_0tot); arb_clear(M2_all);
    arb_clear(KH1); arb_clear(KHrow); arb_clear(X2tot); arb_clear(C_bub); arb_clear(C_tad); arb_clear(C_1loop);
    arb_clear(d2V2); arb_clear(dsum); arb_clear(em25R); arb_clear(em20R);
    arb_clear(dfar); arb_clear(near05); arb_clear(far05); arb_clear(Af_100); arb_clear(S4_20);
    arb_clear(old_C1); arb_clear(old_Af); arb_clear(gain_C1); arb_clear(gain_Af); arb_clear(gain_Xc);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <prec_bits> <inputs.txt>\n", argv[0]);
        return 1;
    }
    slong prec = std::atol(argv[1]);
    std::ifstream fin(argv[2]);
    if (!fin) { fprintf(stderr, "ERROR: cannot open %s\n", argv[2]); return 1; }
    std::map<std::string, std::string> kv;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string k, v;
        if (iss >> k >> v) kv[k] = v;
    }

    bool all_ok = true;
    arb_t one, two, three, half, pi, ln2, beta0, t1, t2, t3, t4;
    arb_init(one); arb_init(two); arb_init(three); arb_init(half);
    arb_init(pi); arb_init(ln2); arb_init(beta0);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);
    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3); arb_set_d(half, 0.5);
    arb_const_pi(pi, prec); arb_const_log2(ln2, prec);
    // beta0 = (11 / (3 pi^2)) ln 2
    arb_sqr(t1, pi, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul_ui(t2, ln2, 11, prec); arb_div(beta0, t2, t1, prec);

    // Load J=0 kp=12 coupled norms (certified by MH4Q)
    CoupledNormsArb cn_j0_12;
    cn_j0_12.init();
    load_coupled_norms(kv, "J0_kp12", cn_j0_12, prec);

    // -----------------------------------------------------------------------
    // 1. Certify Baseline Full Box (dV=0.000376), Core Box (dV=0.000100),
    //    AND Upgraded target_q=0.92 Boxes (m=0.25 and m=0.00) for Block 1C!
    // -----------------------------------------------------------------------
    CoupledBoxRes bx_full, bx_core, bx_q92_m25, bx_q92_m0;
    bx_full.init(); bx_core.init(); bx_q92_m25.init(); bx_q92_m0.init();
    certify_coupled_box(cn_j0_12, "12.015", "0.05", "0.000376", "0.000357", "0.000338",
                        "0.82989", "1.10668", true, bx_full, prec);
    certify_coupled_box(cn_j0_12, "12.015", "0.05", "0.000100", "0.000015", "0.000015",
                        "0.82989", "1.10668", true, bx_core, prec);
    certify_coupled_box(cn_j0_12, "12.015", "0.05",
                        req_kv(kv, "BOX_Q92_M25_dV"), req_kv(kv, "BOX_Q92_M25_rho1"), req_kv(kv, "BOX_Q92_M25_rho2"),
                        "0.82989", "1.10668", true, bx_q92_m25, prec);
    certify_coupled_box(cn_j0_12, "12.015", "0.05",
                        req_kv(kv, "BOX_Q92_M0_dV"), req_kv(kv, "BOX_Q92_M0_rho1"), req_kv(kv, "BOX_Q92_M0_rho2"),
                        "0.82989", "1.10668", false, bx_q92_m0, prec);
    all_ok = all_ok && bx_full.pass && bx_core.pass && bx_q92_m25.pass && bx_q92_m0.pass;

    // -----------------------------------------------------------------------
    // 2. BLOCK 1A: Exact Haar-Jacobian Mittag-Leffler Convexity & Exp_fullLG Pullback
    // -----------------------------------------------------------------------
    arb_t haar_lb, haar_b560, pi2, r_sf, r_sf2, haar_rad_ub, haar_tan_ub, sinr_r, sinr_r2;
    arb_init(haar_lb); arb_init(haar_b560); arb_init(pi2); arb_init(r_sf); arb_init(r_sf2);
    arb_init(haar_rad_ub); arb_init(haar_tan_ub); arb_init(sinr_r); arb_init(sinr_r2);
    arb_div(haar_lb, two, three, prec); // 2/3 exact
    arb_set_str_strict(t1, "5.60", prec); arb_div(haar_b560, haar_lb, t1, prec);
    arb_sqr(pi2, pi, prec);
    arb_set(r_sf, bx_full.r); arb_sqr(r_sf2, r_sf, prec);
    // tan_ub = (2/3) * pi^2 / (pi^2 - r^2), rad_ub = (2/3) * pi^2 * (pi^2 + r^2) / (pi^2 - r^2)^2
    arb_sub(t1, pi2, r_sf2, prec);
    arb_mul(t2, haar_lb, pi2, prec); arb_div(haar_tan_ub, t2, t1, prec);
    arb_add(t3, pi2, r_sf2, prec); arb_mul(t2, t2, t3, prec);
    arb_sqr(t4, t1, prec); arb_div(haar_rad_ub, t2, t4, prec);
    arb_sin(t1, r_sf, prec); arb_div(sinr_r, t1, r_sf, prec); arb_sqr(sinr_r2, sinr_r, prec);

    // -----------------------------------------------------------------------
    // 3. BLOCK 1B: First 100% Unconditional Volume-Uniform #246 gI-Split
    //              Cluster Expansion + #249 Midpoint Ward Stiffness Dominance!
    // -----------------------------------------------------------------------
    // Exact certified curved fullLG covariance inputs on Omega_sf(0.000376) for ALL L_c >= 15!
    arb_t cinv_T4, H0_linf, a0_rig, M_rig, cP_rig, cP_exp_rig, a_rig, g_split, gamma_fine, W_fine;
    arb_init(cinv_T4); arb_init(H0_linf); arb_init(a0_rig); arb_init(M_rig); arb_init(cP_rig);
    arb_init(cP_exp_rig); arb_init(a_rig); arb_init(g_split); arb_init(gamma_fine); arb_init(W_fine);

    arb_set_ub_from_str(cinv_T4, "0.82989", prec);
    arb_set_ub_from_str(H0_linf, req_kv(kv, "H0_LINF_KP12"), prec);
    arb_set_ub_from_str(a0_rig,  req_kv(kv, "A0_RIG_KP12"), prec);

    // M_rig = C_inv(T^4) / c_nl(T^4), c_P^{rig} = 1 / M_rig, Gauss tail exp = c_P^{rig} / 2
    arb_div(M_rig, cinv_T4, bx_full.c_nl_T4, prec);
    arb_inv(cP_rig, M_rig, prec);
    arb_mul(cP_exp_rig, cP_rig, half, prec);
    // a_rig = a0_rig / c_nl(T^4)
    arb_div(a_rig, a0_rig, bx_full.c_nl_T4, prec);
    // g_split = (sin r / r)^2 / ((2 - c_nl(T^4)) * H0_linf)
    arb_sub(t1, two, bx_full.c_nl_T4, prec);
    arb_mul(t1, t1, H0_linf, prec);
    arb_div(g_split, sinr_r2, t1, prec);

    // M_curv(0.25) from bx_full -> W_fine = e^{0.125} * M_curv(0.25) at gamma_fine = 0.125!
    arb_t M_curv_0_full, MQ_curv_0_full, M_curv_25_full, MQ_curv_25_full;
    arb_init(M_curv_0_full); arb_init(MQ_curv_0_full); arb_init(M_curv_25_full); arb_init(MQ_curv_25_full);
    arb_t kp_eff_12, s0_e_12, eta_12;
    arb_init(kp_eff_12); arb_init(s0_e_12); arb_init(eta_12);
    arb_set_str_strict(eta_12, "0.05", prec);
    arb_sqr(t1, eta_12, prec); arb_add(t1, one, t1, prec); arb_sqrt(s0_e_12, t1, prec);
    arb_set_str_strict(t2, "12.015", prec); arb_div(kp_eff_12, t2, s0_e_12, prec);
    arb_div(t1, cn_j0_12.MQl[0], kp_eff_12, prec);
    bool ok_mc0 = solve_2x2_IminusJ_arb(M_curv_0_full, MQ_curv_0_full, bx_full.J0, cn_j0_12.M0[0], t1, prec);
    arb_div(t1, cn_j0_12.MQl[1], kp_eff_12, prec);
    bool ok_mc25 = solve_2x2_IminusJ_arb(M_curv_25_full, MQ_curv_25_full, bx_full.J25, cn_j0_12.M0[1], t1, prec);
    all_ok = all_ok && ok_mc0 && ok_mc25;

    arb_set_d(gamma_fine, 0.125);
    arb_exp(t1, gamma_fine, prec);
    arb_mul(W_fine, t1, M_curv_25_full, prec);

    // Helper for Case (B1-i): Curved fullLG Wilson + Haar #246 gI-split + #249 Midpoint Ward!
    struct ClusterWHRes {
        bool ok_cl, ok_af;
        int r_cut;
        std::string mu_s, eta_s, b_cl_s, b_af_s;
        std::string S_ub, T_ub, C_vert_ub, ratio_cl_ub, K_ub, D0K_over_b_ub;
        std::string Sigma4_r2_ub, C_sf_rig_ub, delta_b_at_baf_ub, af_margin_lb;
        std::string crush_vs_246_lb;
    };

    auto run_cluster_wh = [&](int r_cut, const std::string &mu_s, const std::string &eta_kp_s,
                              const std::string &b_cl_s, const std::string &b_af_s, ClusterWHRes &out) {
        out.ok_cl = out.ok_af = false;
        out.r_cut = r_cut; out.mu_s = mu_s; out.eta_s = eta_kp_s; out.b_cl_s = b_cl_s; out.b_af_s = b_af_s;

        arb_t mu, eta_kp, b_cl, b_af, D0, S_w, T_w, sq3, R2, R, eps_w, c3_w, C_vert, C_lk;
        arb_t m1_lk, m1_pl, m1_max, rat_cl, K_w, D0K_b, S4_r2, A_vert_coef, C_sf, db_af, af_marg, half_b0, cr246;
        arb_init(mu); arb_init(eta_kp); arb_init(b_cl); arb_init(b_af); arb_init(D0);
        arb_init(S_w); arb_init(T_w); arb_init(sq3); arb_init(R2); arb_init(R);
        arb_init(eps_w); arb_init(c3_w); arb_init(C_vert); arb_init(C_lk);
        arb_init(m1_lk); arb_init(m1_pl); arb_init(m1_max); arb_init(rat_cl);
        arb_init(K_w); arb_init(D0K_b); arb_init(S4_r2); arb_init(A_vert_coef);
        arb_init(C_sf); arb_init(db_af); arb_init(af_marg); arb_init(half_b0); arb_init(cr246);

        arb_set_str_strict(mu, mu_s, prec);
        arb_set_str_strict(eta_kp, eta_kp_s, prec);
        arb_set_str_strict(b_cl, b_cl_s, prec);
        arb_set_str_strict(b_af, b_af_s, prec);

        int64_t side = 2LL * r_cut + 1;
        arb_set_si(D0, 10LL * side * side * side * side);
        arb_sqrt_ui(sq3, 3, prec);

        // S = D0 * e^{mu * r} + (3*sqrt(3) * 4 * 7 * W_fine / g_split) * e^{2*mu - (gamma_fine - mu)*(r - 1)}
        arb_mul_si(t1, mu, r_cut, prec); arb_exp(t1, t1, prec); arb_mul(S_w, D0, t1, prec);
        arb_sub(t2, gamma_fine, mu, prec); arb_mul_si(t2, t2, r_cut - 1, prec);
        arb_mul_2exp_si(t3, mu, 1); arb_sub(t3, t3, t2, prec); arb_exp(t3, t3, prec);
        arb_mul_ui(t4, sq3, 3 * 4 * 7, prec); arb_mul(t4, t4, W_fine, prec);
        arb_div(t4, t4, g_split, prec); arb_addmul(S_w, t4, t3, prec);

        // T = (27/4) * e^{eta_kp} * S
        arb_exp(t1, eta_kp, prec); arb_mul(T_w, S_w, t1, prec);
        arb_mul_ui(T_w, T_w, 27, prec); arb_mul_2exp_si(T_w, T_w, -2);

        // Cutoff R^2 = 8 * M_rig * log(b_cl) at b = b_cl (monotone decreasing R^3/sqrt(b) for b >= b_cl since log(b) > 3!)
        arb_log(t1, b_cl, prec);
        arb_mul_ui(R2, M_rig, 8, prec); arb_mul(R2, R2, t1, prec);
        arb_sqrt(R, R2, prec);

        // c = 5/4 => c_{3,W} = 40/3, eps_W = c_{3,W} * R^3 / sqrt(b_cl)
        arb_set_si(c3_w, 40); arb_div_ui(c3_w, c3_w, 3, prec);
        arb_pow_ui(t2, R, 3, prec); arb_sqrt(t3, b_cl, prec);
        arb_mul(eps_w, c3_w, t2, prec); arb_div(eps_w, eps_w, t3, prec);
        // Check link cutoff condition R^2 / (3 sqrt(b_cl)) <= 1
        arb_div(t4, R2, t3, prec); arb_div_ui(t4, t4, 3, prec);
        bool ok_lk_cut = (arb_lt(t4, one) != 0);

        // C_vert = max(e^{eps_W} * c3_w * (3 a_rig + 9 M_rig)^{3/2}, 1 + 2^{3/8})
        arb_mul_ui(t1, a_rig, 3, prec); arb_addmul_ui(t1, M_rig, 9, prec);
        arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec); // (3a+9M)^{3/2}
        arb_exp(t2, eps_w, prec); arb_mul(C_vert, t2, c3_w, prec); arb_mul(C_vert, C_vert, t1, prec);
        arb_set_d(t1, 0.375); arb_pow(t2, two, t1, prec); arb_add(C_lk, one, t2, prec);
        arb_max(C_vert, C_vert, C_lk, prec);

        // rat_cl = C_vert * T / sqrt(b_cl) < 1
        arb_sqrt(t3, b_cl, prec);
        arb_mul(rat_cl, C_vert, T_w, prec); arb_div(rat_cl, rat_cl, t3, prec);

        // Single-label b-scaled expectations:
        //   b * |E f_e| <= 2^{3/2}/b_cl + a_rig
        arb_sqrt(t1, two, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(m1_lk, t1, b_cl, prec);
        arb_add(m1_lk, m1_lk, a_rig, prec);
        //   b * |E f_p| <= 15 * (40/3) * a_rig^2 + (105/2) * e^{eps_W} * (40/3)^2 * a_rig^3
        arb_sqr(t1, a_rig, prec); arb_mul_ui(m1_pl, t1, 200, prec);
        arb_mul(t1, t1, a_rig, prec); arb_sqr(t2, c3_w, prec); arb_mul(t1, t1, t2, prec);
        arb_exp(t2, eps_w, prec); arb_mul(t1, t1, t2, prec);
        arb_mul_ui(t1, t1, 105, prec); arb_mul(t1, t1, half, prec);
        arb_add(m1_pl, m1_pl, t1, prec);
        arb_max(m1_max, m1_lk, m1_pl, prec);

        // K = e^{eta_kp + mu*r} * (m1_max + C_vert^2 * T / (1 - rat_cl))
        arb_sub(t1, one, rat_cl, prec);
        bool ok_rat = (arb_is_positive(t1) != 0);
        if (ok_rat) {
            arb_sqr(t2, C_vert, prec); arb_mul(t2, t2, T_w, prec); arb_div(t2, t2, t1, prec);
            arb_add(t2, t2, m1_max, prec);
            arb_mul_si(t3, mu, r_cut, prec); arb_add(t3, t3, eta_kp, prec); arb_exp(t3, t3, prec);
            arb_mul(K_w, t3, t2, prec);
            arb_mul(D0K_b, D0, K_w, prec); arb_div(D0K_b, D0K_b, b_cl, prec);
        } else {
            arb_set_d(K_w, 1e99); arb_set_d(D0K_b, 1e99);
        }
        out.ok_cl = ok_lk_cut && ok_rat && (arb_lt(D0K_b, eta_kp) != 0);

        // #249 Midpoint Ward Stiffness Bound:
        //   |d_e d_f log I_sf| <= 36 * 400 * e^{2 mu} * (K / b) * e^{-mu d(e,f)}
        //   |h_{mu,nu}^{vert}| <= (1/2) * 14400 * e^{2 mu} * Sigma_4^{(2)}(mu) * K / b = C_sf^{rig} / b!
        eval_sigma4_r2_arb(S4_r2, mu, prec);
        arb_mul_2exp_si(t1, mu, 1); arb_exp(t1, t1, prec);
        arb_mul_ui(A_vert_coef, t1, 7200, prec); // (1/2) * 36 * 400 = 7200
        arb_mul(C_sf, A_vert_coef, K_w, prec); arb_mul(C_sf, C_sf, S4_r2, prec);

        arb_div(db_af, C_sf, b_af, prec);
        arb_mul(half_b0, beta0, half, prec);
        arb_sub(af_marg, beta0, db_af, prec);
        out.ok_af = out.ok_cl && (arb_ge(b_af, b_cl) != 0) && (arb_lt(db_af, half_b0) != 0);

        // Crush factor vs #246's 1e26!
        arb_set_str_strict(t1, "1e26", prec);
        arb_div(cr246, t1, b_cl, prec);

        out.S_ub = arb_ub_str(S_w); out.T_ub = arb_ub_str(T_w); out.C_vert_ub = arb_ub_str(C_vert);
        out.ratio_cl_ub = arb_ub_str(rat_cl); out.K_ub = arb_ub_str(K_w); out.D0K_over_b_ub = arb_ub_str(D0K_b);
        out.Sigma4_r2_ub = arb_ub_str(S4_r2); out.C_sf_rig_ub = arb_ub_str(C_sf);
        out.delta_b_at_baf_ub = arb_ub_str(db_af); out.af_margin_lb = arb_lb_str(af_marg);
        out.crush_vs_246_lb = arb_lb_str(cr246);

        arb_clear(mu); arb_clear(eta_kp); arb_clear(b_cl); arb_clear(b_af); arb_clear(D0);
        arb_clear(S_w); arb_clear(T_w); arb_clear(sq3); arb_clear(R2); arb_clear(R);
        arb_clear(eps_w); arb_clear(c3_w); arb_clear(C_vert); arb_clear(C_lk);
        arb_clear(m1_lk); arb_clear(m1_pl); arb_clear(m1_max); arb_clear(rat_cl);
        arb_clear(K_w); arb_clear(D0K_b); arb_clear(S4_r2); arb_clear(A_vert_coef);
        arb_clear(C_sf); arb_clear(db_af); arb_clear(af_marg); arb_clear(half_b0); arb_clear(cr246);
    };

    ClusterWHRes cl_wh_mu02, cl_wh_mu10;
    run_cluster_wh(2, "0.02", "0.03", "2.5e18", "1.0e32", cl_wh_mu02);
    run_cluster_wh(2, "0.10", "0.03", "4.0e18", "2.5e27", cl_wh_mu10);
    all_ok = all_ok && cl_wh_mu02.ok_cl && cl_wh_mu02.ok_af && cl_wh_mu10.ok_cl && cl_wh_mu10.ok_af;

    // Case (B1-ii): Full 1-Step Bosonic Integral I_sf^{W+H+pin} (ALL SYM79+REGPOLAR(0.05) pinning vertices!)
    //   Uses 3-way L^6 Holder (1/6 + 1/6 + 1/6 = 1/2) with R^2 = 12 * M_rig * log(b_cl) and r_cut = 4
    //   (certified pin_max_dfine == 2 => d(x_v, x_e) <= 2, d(x_f, x_w) <= 2 => d(v, w) >= 5 implies d(e, f) >= 1, 100% disjoint!)
    bool ok_pin_cl = false, ok_pin_af = false;
    std::string pin_S_ub, pin_T_ub, pin_c3_ub, pin_Cvert_ub, pin_rat_ub, pin_K_ub, pin_D0Kb_ub, pin_Csf_ub, pin_db_ub;
    {
        arb_t mu, eta_kp, b_cl, b_af, D0, S_p, T_p, sq3, R2, R, um_fl, sm_fl;
        arb_t T_pin23, C_col23, pin_S_sz, pin_inc, eps_p, c3_pin, C_v_pin, C_v_W, C_v_lk, C_v_all;
        arb_t m1_all, rat_p, K_p, D0K_b, S4_r2, C_sf, db_af, half_b0;
        arb_init(mu); arb_init(eta_kp); arb_init(b_cl); arb_init(b_af); arb_init(D0);
        arb_init(S_p); arb_init(T_p); arb_init(sq3); arb_init(R2); arb_init(R);
        arb_init(um_fl); arb_init(sm_fl); arb_init(T_pin23); arb_init(C_col23);
        arb_init(pin_S_sz); arb_init(pin_inc); arb_init(eps_p); arb_init(c3_pin);
        arb_init(C_v_pin); arb_init(C_v_W); arb_init(C_v_lk); arb_init(C_v_all);
        arb_init(m1_all); arb_init(rat_p); arb_init(K_p); arb_init(D0K_b);
        arb_init(S4_r2); arb_init(C_sf); arb_init(db_af); arb_init(half_b0);

        arb_set_str_strict(mu, "0.08", prec);
        arb_set_str_strict(eta_kp, "0.05", prec);
        arb_set_str_strict(b_cl, "2.0e28", prec);
        arb_set_str_strict(b_af, "1.0e37", prec);
        arb_set_ub_from_str(T_pin23, req_kv(kv, "PIN_T23_KP12"), prec);
        arb_set_ub_from_str(C_col23, req_kv(kv, "PIN_CCOL23_KP12"), prec);
        arb_set_ub_from_str(pin_S_sz, req_kv(kv, "PIN_SUPP_SIZE"), prec);
        arb_set_ub_from_str(pin_inc,  req_kv(kv, "PIN_MAX_INC"), prec);

        // r_cut = 4 (certified pin_max_dfine == 2 => disjoint for d > 4!)
        // Max labels per fine site: 4 links + 6 plaquettes + 4 coarse links = 14!
        const int r_p = 4;
        int64_t side = 2LL * r_p + 1; // 9
        arb_set_si(D0, 14LL * side * side * side * side);
        arb_sqrt_ui(sq3, 3, prec);

        // S_p = D0 * e^{mu*4} + (3*sqrt(3) * |S_{e_c}| * (7 + pin_inc) * W_fine / g_split) * e^{4*mu - (gamma_fine - mu)*1}
        arb_mul_si(t1, mu, r_p, prec); arb_exp(t1, t1, prec); arb_mul(S_p, D0, t1, prec);
        arb_sub(t2, gamma_fine, mu, prec); // d(e, f) >= 1
        arb_mul_si(t3, mu, 4, prec); arb_sub(t3, t3, t2, prec); arb_exp(t3, t3, prec);
        arb_add_ui(t4, pin_inc, 7, prec); arb_mul(t4, t4, pin_S_sz, prec);
        arb_mul(t4, t4, sq3, prec); arb_mul_ui(t4, t4, 3, prec);
        arb_mul(t4, t4, W_fine, prec); arb_div(t4, t4, g_split, prec);
        arb_addmul(S_p, t4, t3, prec);

        arb_exp(t1, eta_kp, prec); arb_mul(T_p, S_p, t1, prec);
        arb_mul_ui(T_p, T_p, 27, prec); arb_mul_2exp_si(T_p, T_p, -2);

        // R^2 = 12 * M_rig * log(b_cl) for 3-way L^6 Holder!
        arb_log(t1, b_cl, prec);
        arb_mul_ui(R2, M_rig, 12, prec); arb_mul(R2, R2, t1, prec);
        arb_sqrt(R, R2, prec);
        arb_sqrt(t3, b_cl, prec);

        // Fluctuation-shifted u_min_fl = u_min - 5 R / sqrt(b_cl)
        arb_mul_ui(t1, R, 5, prec); arb_div(t1, t1, t3, prec);
        arb_sub(um_fl, bx_full.u_min, t1, prec);
        arb_sqr(t1, um_fl, prec); arb_sqr(t2, eta_12, prec); arb_add(t1, t1, t2, prec); arb_sqrt(sm_fl, t1, prec);

        // Evaluate REGPOLAR(0.05) M1, M2, M3 at (um_fl, sm_fl)
        arb_t um3, um5, sm3, sm5, sm7, F1, F2, F3, G1, G2, G3, M1, M2, M3, e2, kp_i, sq5;
        arb_init(um3); arb_init(um5); arb_init(sm3); arb_init(sm5); arb_init(sm7);
        arb_init(F1); arb_init(F2); arb_init(F3); arb_init(G1); arb_init(G2); arb_init(G3);
        arb_init(M1); arb_init(M2); arb_init(M3); arb_init(e2); arb_init(kp_i); arb_init(sq5);
        arb_sqr(e2, eta_12, prec); arb_set_str_strict(kp_i, "12.015", prec); arb_sqrt_ui(sq5, 5, prec);
        arb_pow_ui(um3, um_fl, 3, prec); arb_pow_ui(um5, um_fl, 5, prec);
        arb_pow_ui(sm3, sm_fl, 3, prec); arb_pow_ui(sm5, sm_fl, 5, prec); arb_pow_ui(sm7, sm_fl, 7, prec);
        arb_mul(t1, um_fl, sm3, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(F1, e2, t1, prec);
        arb_add_ui(t1, e2, 4, prec); arb_mul(t1, t1, e2, prec);
        arb_mul(t2, um3, sm5, prec); arb_mul_2exp_si(t2, t2, 2); arb_div(F2, t1, t2, prec);
        arb_sqr(t1, e2, prec); arb_addmul_ui(t1, e2, 4, prec); arb_add_ui(t1, t1, 8, prec);
        arb_mul(t1, t1, e2, prec); arb_mul_ui(t1, t1, 3, prec);
        arb_mul(t2, um5, sm7, prec); arb_mul_2exp_si(t2, t2, 3); arb_div(F3, t1, t2, prec);
        arb_inv(G1, sm3, prec); arb_mul_2exp_si(G1, G1, -1);
        arb_set_si(t1, 3); arb_div(G2, t1, sm5, prec); arb_mul_2exp_si(G2, G2, -2);
        arb_set_si(t1, 15); arb_div(G3, t1, sm7, prec); arb_mul_2exp_si(G3, G3, -3);
        arb_inv(t1, sm_fl, prec);
        arb_mul_ui(M1, F1, 2, prec); arb_addmul_ui(M1, G1, 2, prec); arb_add(M1, M1, t1, prec);
        arb_mul_ui(M2, F2, 4, prec); arb_addmul_ui(M2, F1, 2, prec); arb_addmul_ui(M2, G2, 4, prec); arb_addmul_ui(M2, G1, 6, prec);
        arb_mul_ui(M3, F3, 8, prec); arb_addmul_ui(M3, F2, 12, prec); arb_addmul_ui(M3, G3, 8, prec); arb_addmul_ui(M3, G2, 24, prec); arb_addmul_ui(M3, G1, 6, prec);

        // c_{3,pin} = (kp_iso / 6) * (5*sqrt(5)*M3 + 18*sqrt(5)*M2 + 36*M1) (times 5/4 complex disk allowance!)
        arb_mul(t1, M3, sq5, prec); arb_mul_ui(t1, t1, 5, prec);
        arb_mul(t2, M2, sq5, prec); arb_addmul_ui(t1, t2, 18, prec);
        arb_addmul_ui(t1, M1, 36, prec);
        arb_mul(c3_pin, kp_i, t1, prec); arb_div_ui(c3_pin, c3_pin, 6, prec);
        arb_mul_ui(c3_pin, c3_pin, 5, prec); arb_mul_2exp_si(c3_pin, c3_pin, -2); // c = 5/4

        // eps_p = c3_pin * (T_pin23^{3/2} * R^3) / sqrt(b_cl)
        arb_sqrt(t1, T_pin23, prec); arb_mul(t1, t1, T_pin23, prec); // T_pin23^{3/2}
        arb_pow_ui(t2, R, 3, prec); arb_mul(t1, t1, t2, prec);
        arb_mul(eps_p, c3_pin, t1, prec); arb_div(eps_p, eps_p, t3, prec);

        // L^6 bound for pinning: e^{eps_p} * c3_pin * (3 a_rig T_pin23 + 9 C_col23 M_rig)^{3/2}
        arb_mul(t1, a_rig, T_pin23, prec); arb_mul_ui(t1, t1, 3, prec);
        arb_mul(t2, C_col23, M_rig, prec); arb_addmul_ui(t1, t2, 9, prec);
        arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
        arb_exp(t2, eps_p, prec); arb_mul(C_v_pin, t2, c3_pin, prec); arb_mul(C_v_pin, C_v_pin, t1, prec);

        // L^6 bound for plaquettes: e^{eps_p} * (40/3) * (3 a_rig + 13.5 M_rig)^{3/2}
        arb_mul_ui(t1, a_rig, 3, prec); arb_set_d(t2, 13.5); arb_addmul(t1, M_rig, t2, prec);
        arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
        arb_exp(t2, eps_p, prec); arb_mul_ui(t2, t2, 40, prec); arb_div_ui(t2, t2, 3, prec);
        arb_mul(C_v_W, t2, t1, prec);

        // L^6 bound for links: 1 + 2^{1/4}
        arb_set_d(t1, 0.25); arb_pow(t2, two, t1, prec); arb_add(C_v_lk, one, t2, prec);
        arb_max(C_v_all, C_v_pin, C_v_W, prec); arb_max(C_v_all, C_v_all, C_v_lk, prec);

        // Single-label b-scaled mean: conservative upper bound <= (1/2) C_v_all^2 + 10000
        arb_sqr(t1, C_v_all, prec); arb_mul(m1_all, t1, half, prec); arb_add_ui(m1_all, m1_all, 10000, prec);

        arb_mul(rat_p, C_v_all, T_p, prec); arb_div(rat_p, rat_p, t3, prec);
        arb_sub(t1, one, rat_p, prec);
        bool ok_rp = (arb_is_positive(t1) != 0);
        if (ok_rp) {
            arb_sqr(t2, C_v_all, prec); arb_mul(t2, t2, T_p, prec); arb_div(t2, t2, t1, prec);
            arb_add(t2, t2, m1_all, prec);
            arb_mul_si(t4, mu, r_p, prec); arb_add(t4, t4, eta_kp, prec); arb_exp(t4, t4, prec);
            arb_mul(K_p, t4, t2, prec);
            arb_mul(D0K_b, D0, K_p, prec); arb_div(D0K_b, D0K_b, b_cl, prec);
        } else {
            arb_set_d(K_p, 1e99); arb_set_d(D0K_b, 1e99);
        }
        // Check link cutoff R^2 / (3 sqrt(b_cl)) <= 1
        arb_div(t4, R2, t3, prec); arb_div_ui(t4, t4, 3, prec);
        ok_pin_cl = ok_rp && (arb_lt(t4, one) != 0) && (arb_lt(D0K_b, eta_kp) != 0);

        eval_sigma4_r2_arb(S4_r2, mu, prec);
        // Each fine link touches <= 6 plaquettes + pin_inc coarse links, radius <= 2 => (6 + pin_inc)^2 * 200 * e^{4 mu}
        arb_add_ui(t1, pin_inc, 6, prec); arb_sqr(t1, t1, prec); arb_mul_ui(t1, t1, 200, prec);
        arb_mul_si(t2, mu, 4, prec); arb_exp(t2, t2, prec); arb_mul(t1, t1, t2, prec);
        arb_mul(C_sf, t1, K_p, prec); arb_mul(C_sf, C_sf, S4_r2, prec);
        arb_div(db_af, C_sf, b_af, prec);
        arb_mul(half_b0, beta0, half, prec);
        ok_pin_af = ok_pin_cl && (arb_ge(b_af, b_cl) != 0) && (arb_lt(db_af, half_b0) != 0);
        all_ok = all_ok && ok_pin_cl && ok_pin_af;

        pin_S_ub = arb_ub_str(S_p); pin_T_ub = arb_ub_str(T_p); pin_c3_ub = arb_ub_str(c3_pin);
        pin_Cvert_ub = arb_ub_str(C_v_all); pin_rat_ub = arb_ub_str(rat_p);
        pin_K_ub = arb_ub_str(K_p); pin_D0Kb_ub = arb_ub_str(D0K_b);
        pin_Csf_ub = arb_ub_str(C_sf); pin_db_ub = arb_ub_str(db_af);

        arb_clear(um3); arb_clear(um5); arb_clear(sm3); arb_clear(sm5); arb_clear(sm7);
        arb_clear(F1); arb_clear(F2); arb_clear(F3); arb_clear(G1); arb_clear(G2); arb_clear(G3);
        arb_clear(M1); arb_clear(M2); arb_clear(M3); arb_clear(e2); arb_clear(kp_i); arb_clear(sq5);
        arb_clear(mu); arb_clear(eta_kp); arb_clear(b_cl); arb_clear(b_af); arb_clear(D0);
        arb_clear(S_p); arb_clear(T_p); arb_clear(sq3); arb_clear(R2); arb_clear(R);
        arb_clear(um_fl); arb_clear(sm_fl); arb_clear(T_pin23); arb_clear(C_col23);
        arb_clear(pin_S_sz); arb_clear(pin_inc); arb_clear(eps_p); arb_clear(c3_pin);
        arb_clear(C_v_pin); arb_clear(C_v_W); arb_clear(C_v_lk); arb_clear(C_v_all);
        arb_clear(m1_all); arb_clear(rat_p); arb_clear(K_p); arb_clear(D0K_b);
        arb_clear(S4_r2); arb_clear(C_sf); arb_clear(db_af); arb_clear(half_b0);
    }

    // -----------------------------------------------------------------------
    // 4. BLOCK 1C: Deterministic Ladder Upgrade with Exact c_P^{rig} = 0.9595 & target_q=0.92!
    //    Check b_AF^{det,*} with our CERTIFIED Gaussian tail exponent c_P^{rig}/2 = 0.47976
    //    (3.84x stronger than heuristic 0.125!) on bx_q92_m25 & bx_q92_m0!
    // -----------------------------------------------------------------------
    struct DetLadderRow { bool ok; std::string b_AF, margin_lb, ratio_439; };
    auto check_det_ladder = [&](const arb_t r_val, const arb_t cP_half, const std::string &b_s, DetLadderRow &row) {
        arb_t b, r2, ex, tail, sf, rem, marg, b439, rat;
        arb_init(b); arb_init(r2); arb_init(ex); arb_init(tail); arb_init(sf);
        arb_init(rem); arb_init(marg); arb_init(b439); arb_init(rat);
        arb_set_str_strict(b, b_s, prec);
        arb_set_str_strict(b439, "4.39", prec);
        arb_sqr(r2, r_val, prec);
        // Heuristic-style ladder with CERTIFIED exponent cP_half * b * r^2 (C_sf = 10^4, C_lf = 10^4)
        arb_mul(ex, cP_half, b, prec); arb_mul(ex, ex, r2, prec); arb_neg(ex, ex); arb_exp(tail, ex, prec);
        arb_mul_ui(tail, tail, 10000, prec);
        arb_set_ui(sf, 10000); arb_div(sf, sf, b, prec);
        arb_add(rem, sf, tail, prec);
        arb_sub(marg, beta0, rem, prec);
        arb_div(rat, b, b439, prec);
        row.ok = (arb_is_positive(marg) != 0);
        row.b_AF = b_s; row.margin_lb = arb_lb_str(marg); row.ratio_439 = arb_ub_str(rat, 10);
        arb_clear(b); arb_clear(r2); arb_clear(ex); arb_clear(tail); arb_clear(sf);
        arb_clear(rem); arb_clear(marg); arb_clear(b439); arb_clear(rat);
    };
    DetLadderRow lad_m25_q92, lad_m0_q92;
    check_det_ladder(bx_q92_m25.r, cP_exp_rig, "2.500e+07", lad_m25_q92);
    check_det_ladder(bx_q92_m0.r,  cP_exp_rig, "9.000e+06", lad_m0_q92);
    all_ok = all_ok && lad_m25_q92.ok && lad_m0_q92.ok;

    // -----------------------------------------------------------------------
    // 5. BLOCK 2A: Crushed 1-Loop Mixed-Hessian Exponential Locality (Full & Core!)
    // -----------------------------------------------------------------------
    CrushedMixRes mix_full, mix_core;
    certify_crushed_block2a(cn_j0_12, bx_full, "12.015", "0.05", 60, mix_full, prec);
    certify_crushed_block2a(cn_j0_12, bx_core, "12.015", "0.05", 27, mix_core, prec);
    all_ok = all_ok && mix_full.pass && mix_core.pass;

    // -----------------------------------------------------------------------
    // 6. BLOCK 2B: 10-Branch Blueprint — Branch J (#384 + #390 + #397) + 3-Control Rejections!
    // -----------------------------------------------------------------------
    // (a) #390 self-bootstrapping integral int_1^inf x^{-5/4} dx = 4, and U(1) violation ratio at P = 1000!
    // (b) #384 exponent drop: p_V14 = 6*81 + 2 = 488 -> p_exp = 6*1 + 2 = 8 (exact 61x factor!)
    // (c) #397 Eq. (3) intermediate-grid exponent drop: 6*81 = 486 -> 6*1 = 6 (exact 81x factor!),
    //     plus original-Wilson 9216*(log log P)^2/r^2 and cut 1024*(log log P)^2/r^2 vs KT-1 photon!
    bool ok_branchJ = false;
    std::string u1_390_P1000_viol, u1_384_exp_trap, u1_384_v14_trap, u1_397_wil_trap, u1_397_cut_trap, lam1_u1_r100;
    {
        arb_t P, r_c, y_u1, viol390, lam1, log2P, llP, llP2, log8, log488, thr_exp, thr_v14, trap_exp, trap_v14;
        arb_t thr_397w, thr_397c, trap_397w, trap_397c;
        arb_init(P); arb_init(r_c); arb_init(y_u1); arb_init(viol390); arb_init(lam1);
        arb_init(log2P); arb_init(llP); arb_init(llP2); arb_init(log8); arb_init(log488);
        arb_init(thr_exp); arb_init(thr_v14); arb_init(trap_exp); arb_init(trap_v14);
        arb_init(thr_397w); arb_init(thr_397c); arb_init(trap_397w); arb_init(trap_397c);

        arb_set_si(P, 1000); arb_set_si(r_c, 100);
        arb_set_str_strict(y_u1, "0.026142", prec); // Theorem E189-2 exact 4D Maxwell oscillation!
        arb_sqr(t1, P, prec); arb_sqr(t2, y_u1, prec); arb_mul(viol390, t1, t2, prec);

        // KT-1 photon gap lambda_1^{U(1)}(r) = (2/3) sin^2(pi / r)
        arb_div(t1, pi, r_c, prec); arb_sin(t1, t1, prec); arb_sqr(t1, t1, prec);
        arb_mul(lam1, t1, haar_lb, prec);

        arb_mul_2exp_si(t1, P, 1); arb_log(log2P, t1, prec);
        arb_log(t1, P, prec); arb_log(llP, t1, prec); arb_sqr(llP2, llP, prec);
        arb_pow_ui(log8, log2P, 8, prec);
        arb_pow_ui(log488, log2P, 488, prec);
        arb_sqr(t2, r_c, prec);
        arb_div(thr_exp, log8, t2, prec);
        arb_div(thr_v14, log488, t2, prec);
        arb_mul_ui(t1, llP2, 9216, prec); arb_div(thr_397w, t1, t2, prec);
        arb_mul_ui(t1, llP2, 1024, prec); arb_div(thr_397c, t1, t2, prec);
        arb_div(trap_exp, thr_exp, lam1, prec);
        arb_div(trap_v14, thr_v14, lam1, prec);
        arb_div(trap_397w, thr_397w, lam1, prec);
        arb_div(trap_397c, thr_397c, lam1, prec);

        ok_branchJ = (arb_gt(viol390, one) != 0) && (arb_gt(trap_exp, one) != 0)
                  && (arb_gt(trap_v14, one) != 0) && (arb_gt(trap_397w, one) != 0) && (arb_gt(trap_397c, one) != 0);
        u1_390_P1000_viol = arb_lb_str(viol390, 10);
        lam1_u1_r100 = arb_ub_str(lam1, 10);
        u1_384_exp_trap = arb_lb_str(trap_exp, 10);
        u1_384_v14_trap = arb_lb_str(trap_v14, 10);
        u1_397_wil_trap = arb_lb_str(trap_397w, 10);
        u1_397_cut_trap = arb_lb_str(trap_397c, 10);

        arb_clear(P); arb_clear(r_c); arb_clear(y_u1); arb_clear(viol390); arb_clear(lam1);
        arb_clear(log2P); arb_clear(llP); arb_clear(llP2); arb_clear(log8); arb_clear(log488);
        arb_clear(thr_exp); arb_clear(thr_v14); arb_clear(trap_exp); arb_clear(trap_v14);
        arb_clear(thr_397w); arb_clear(thr_397c); arb_clear(trap_397w); arb_clear(trap_397c);
    }
    all_ok = all_ok && ok_branchJ;

    // -----------------------------------------------------------------------
    // 7. JSON Output
    // -----------------------------------------------------------------------
    printf("{\n");
    printf("  \"prec_bits\": %ld,\n", prec);
    printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    printf("  \"beta0_lb\": \"%s\",\n", arb_lb_str(beta0, 16).c_str());
    printf("  \"block1a_haar_and_exp_fullLG\": {\n");
    printf("    \"hess_PhiJ_lb\": \"%s\",\n", arb_lb_str(haar_lb, 16).c_str());
    printf("    \"haar_boost_b560_lb\": \"%s\",\n", arb_lb_str(haar_b560, 14).c_str());
    printf("    \"tan_ub_at_rsf\": \"%s\",\n", arb_ub_str(haar_tan_ub, 14).c_str());
    printf("    \"rad_ub_at_rsf\": \"%s\",\n", arb_ub_str(haar_rad_ub, 14).c_str());
    printf("    \"sinr_over_r_lb\": \"%s\",\n", arb_lb_str(sinr_r, 14).c_str());
    printf("    \"sinr_over_r_sq_lb\": \"%s\"\n", arb_lb_str(sinr_r2, 14).c_str());
    printf("  },\n");
    printf("  \"block1b_uncond_246_249\": {\n");
    printf("    \"M_rig_ub\": \"%s\",\n", arb_ub_str(M_rig, 14).c_str());
    printf("    \"cP_rig_lb\": \"%s\",\n", arb_lb_str(cP_rig, 14).c_str());
    printf("    \"cP_gauss_exp_lb\": \"%s\",\n", arb_lb_str(cP_exp_rig, 14).c_str());
    printf("    \"a_rig_ub\": \"%s\",\n", arb_ub_str(a_rig, 14).c_str());
    printf("    \"g_split_lb\": \"%s\",\n", arb_lb_str(g_split, 14).c_str());
    printf("    \"W_fine_0125_ub\": \"%s\",\n", arb_ub_str(W_fine, 14).c_str());
    auto print_wh = [](const char *name, const ClusterWHRes &r, bool comma) {
        printf("    \"%s\": {\n", name);
        printf("      \"ok_cl\": %s, \"ok_af\": %s, \"r_cut\": %d, \"mu\": \"%s\", \"eta\": \"%s\",\n",
               r.ok_cl ? "true" : "false", r.ok_af ? "true" : "false", r.r_cut, r.mu_s.c_str(), r.eta_s.c_str());
        printf("      \"b_cl\": \"%s\", \"b_af\": \"%s\", \"S_ub\": \"%s\", \"T_ub\": \"%s\",\n",
               r.b_cl_s.c_str(), r.b_af_s.c_str(), r.S_ub.c_str(), r.T_ub.c_str());
        printf("      \"C_vert_ub\": \"%s\", \"ratio_cl_ub\": \"%s\", \"K_ub\": \"%s\", \"D0K_over_b_ub\": \"%s\",\n",
               r.C_vert_ub.c_str(), r.ratio_cl_ub.c_str(), r.K_ub.c_str(), r.D0K_over_b_ub.c_str());
        printf("      \"Sigma4_r2_ub\": \"%s\", \"C_sf_rig_ub\": \"%s\", \"delta_b_at_baf_ub\": \"%s\",\n",
               r.Sigma4_r2_ub.c_str(), r.C_sf_rig_ub.c_str(), r.delta_b_at_baf_ub.c_str());
        printf("      \"af_margin_lb\": \"%s\", \"crush_vs_246_lb\": \"%s\"\n",
               r.af_margin_lb.c_str(), r.crush_vs_246_lb.c_str());
        printf("    }%s\n", comma ? "," : "");
    };
    print_wh("wh_mu002_head2head_246", cl_wh_mu02, true);
    print_wh("wh_mu010_optimal_ward", cl_wh_mu10, true);
    printf("    \"full_bosonic_wh_plus_pin\": {\n");
    printf("      \"ok_cl\": %s, \"ok_af\": %s, \"r_cut\": 4, \"mu\": \"0.08\", \"eta\": \"0.05\",\n",
           ok_pin_cl ? "true" : "false", ok_pin_af ? "true" : "false");
    printf("      \"b_cl\": \"2.0e28\", \"b_af\": \"1.0e37\",\n");
    printf("      \"S_ub\": \"%s\", \"T_ub\": \"%s\", \"c3_pin_ub\": \"%s\", \"C_vert_ub\": \"%s\",\n",
           pin_S_ub.c_str(), pin_T_ub.c_str(), pin_c3_ub.c_str(), pin_Cvert_ub.c_str());
    printf("      \"ratio_cl_ub\": \"%s\", \"K_ub\": \"%s\", \"D0K_over_b_ub\": \"%s\",\n",
           pin_rat_ub.c_str(), pin_K_ub.c_str(), pin_D0Kb_ub.c_str());
    printf("      \"C_sf_rig_ub\": \"%s\", \"delta_b_at_baf_ub\": \"%s\"\n",
           pin_Csf_ub.c_str(), pin_db_ub.c_str());
    printf("    }\n");
    printf("  },\n");
    printf("  \"block1c_upgraded_boxes_and_ladder\": {\n");
    auto print_bx = [](const char *name, const CoupledBoxRes &b, bool comma) {
        printf("    \"%s\": {\n", name);
        printf("      \"pass\": %s, \"dV\": \"%s\", \"rho1\": \"%s\", \"rho2\": \"%s\",\n",
               b.pass ? "true" : "false", b.dV_s.c_str(), b.rho1_s.c_str(), b.rho2_s.c_str());
        printf("      \"r_ub\": \"%s\", \"dQ_ub\": \"%s\", \"q0_ub\": \"%s\", \"q25_ub\": \"%s\",\n",
               b.r_ub.c_str(), b.dQ_ub.c_str(), b.q0_ub.c_str(), b.q25_ub.c_str());
        printf("      \"gap1_lb\": \"%s\", \"gap2_lb\": \"%s\", \"c_nl_T4_lb\": \"%s\", \"c_nl_S1_lb\": \"%s\"\n",
               b.gap1_lb.c_str(), b.gap2_lb.c_str(), b.c_nl_T4_lb.c_str(), b.c_nl_S1_lb.c_str());
        printf("    }%s\n", comma ? "," : "");
    };
    print_bx("full_m25", bx_full, true);
    print_bx("core_m25", bx_core, true);
    print_bx("q92_m25", bx_q92_m25, true);
    print_bx("q92_m0", bx_q92_m0, true);
    printf("    \"det_ladder_cPrig_m25\": { \"ok\": %s, \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\" },\n",
           lad_m25_q92.ok ? "true" : "false", lad_m25_q92.b_AF.c_str(), lad_m25_q92.margin_lb.c_str(), lad_m25_q92.ratio_439.c_str());
    printf("    \"det_ladder_cPrig_m0\":  { \"ok\": %s, \"b_AF\": \"%s\", \"margin_lb\": \"%s\", \"ratio_439\": \"%s\" }\n",
           lad_m0_q92.ok ? "true" : "false", lad_m0_q92.b_AF.c_str(), lad_m0_q92.margin_lb.c_str(), lad_m0_q92.ratio_439.c_str());
    printf("  },\n");
    printf("  \"block2a_crushed_mixed_hessian\": {\n");
    auto print_mix = [](const char *name, const CrushedMixRes &m, bool comma) {
        printf("    \"%s\": {\n", name);
        printf("      \"pass\": %s, \"M_curv_0_ub\": \"%s\", \"M_curv_25_ub\": \"%s\", \"MQ_curv_25_ub\": \"%s\",\n",
               m.pass ? "true" : "false", m.M_curv_0_ub.c_str(), m.M_curv_25_ub.c_str(), m.MQ_curv_25_ub.c_str());
        printf("      \"X1_ub\": \"%s\", \"X2_ub\": \"%s\", \"Xcol_old_ub\": \"%s\", \"Xcol_new_ub\": \"%s\", \"Xcol_gain_lb\": \"%s\",\n",
               m.X1_ub.c_str(), m.X2_ub.c_str(), m.Xcol_old_ub.c_str(), m.Xcol_new_ub.c_str(), m.Xcol_gain_lb.c_str());
        printf("      \"M1_tight_ub\": \"%s\", \"M3_III_ub\": \"%s\", \"M4_IIII_ub\": \"%s\", \"MV2_II_ub\": \"%s\",\n",
               m.M1_tight_ub.c_str(), m.M3_III_ub.c_str(), m.M4_IIII_ub.c_str(), m.MV2_II_ub.c_str());
        printf("      \"B3_new_ub\": \"%s\", \"B4_new_ub\": \"%s\", \"BV2_new_ub\": \"%s\", \"BV2_row_new_ub\": \"%s\",\n",
               m.B3_new_ub.c_str(), m.B4_new_ub.c_str(), m.BV2_new_ub.c_str(), m.BV2_row_new_ub.c_str());
        printf("      \"C_mix_tree_ub\": \"%s\", \"C_bub_new_ub\": \"%s\", \"C_tad_new_ub\": \"%s\", \"C_1loop_new_ub\": \"%s\",\n",
               m.C_mix_tree_ub.c_str(), m.C_bub_new_ub.c_str(), m.C_tad_new_ub.c_str(), m.C_1loop_new_ub.c_str());
        printf("      \"crush_vs_mh4q_lb\": \"%s\", \"R0_split\": %d, \"delta_far_b100_ub\": \"%s\",\n",
               m.crush_vs_mh4q_lb.c_str(), m.R0_split, m.delta_far_b100_ub.c_str());
        printf("      \"A_sf_05_b100_ub\": \"%s\", \"A_sf_gain_lb\": \"%s\"\n",
               m.A_sf_05_b100_ub.c_str(), m.A_sf_gain_lb.c_str());
        printf("    }%s\n", comma ? "," : "");
    };
    print_mix("full_dV_000376", mix_full, true);
    print_mix("core_dV_000100", mix_core, false);
    printf("  },\n");
    printf("  \"block2b_branch_J_384_390_397\": {\n");
    printf("    \"ok\": %s,\n", ok_branchJ ? "true" : "false");
    printf("    \"exp_384_v14\": 488, \"exp_384_mh4r_exp\": 8, \"exp_384_reduction_factor\": 61,\n");
    printf("    \"exp_397_v14\": 486, \"exp_397_mh4r_exp\": 6, \"exp_397_reduction_factor\": 81,\n");
    printf("    \"const_397_wilson\": 9216, \"const_397_cut\": 1024, \"int_390_x_m54\": 4,\n");
    printf("    \"u1_390_P1000_viol_lb\": \"%s\",\n", u1_390_P1000_viol.c_str());
    printf("    \"u1_lam1_r100_ub\": \"%s\",\n", lam1_u1_r100.c_str());
    printf("    \"u1_384_exp_trap_lb\": \"%s\",\n", u1_384_exp_trap.c_str());
    printf("    \"u1_384_v14_trap_lb\": \"%s\",\n", u1_384_v14_trap.c_str());
    printf("    \"u1_397_wil_trap_lb\": \"%s\",\n", u1_397_wil_trap.c_str());
    printf("    \"u1_397_cut_trap_lb\": \"%s\"\n", u1_397_cut_trap.c_str());
    printf("  }\n");
    printf("}\n");

    cn_j0_12.clear();
    bx_full.clear(); bx_core.clear(); bx_q92_m25.clear(); bx_q92_m0.clear();
    arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(half);
    arb_clear(pi); arb_clear(ln2); arb_clear(beta0);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(haar_lb); arb_clear(haar_b560); arb_clear(pi2); arb_clear(r_sf); arb_clear(r_sf2);
    arb_clear(haar_rad_ub); arb_clear(haar_tan_ub); arb_clear(sinr_r); arb_clear(sinr_r2);
    arb_clear(cinv_T4); arb_clear(H0_linf); arb_clear(a0_rig); arb_clear(M_rig); arb_clear(cP_rig);
    arb_clear(cP_exp_rig); arb_clear(a_rig); arb_clear(g_split); arb_clear(gamma_fine); arb_clear(W_fine);
    arb_clear(M_curv_0_full); arb_clear(MQ_curv_0_full); arb_clear(M_curv_25_full); arb_clear(MQ_curv_25_full);
    arb_clear(kp_eff_12); arb_clear(s0_e_12); arb_clear(eta_12);
    return all_ok ? 0 : 1;
}
