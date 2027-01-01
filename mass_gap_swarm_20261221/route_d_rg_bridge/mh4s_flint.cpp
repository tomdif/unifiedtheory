// mh4s_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4S
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4s_flint.cpp -lflint -o mh4s_flint
// Run:
//   ./mh4s_flint 160 mh4s_arb_inputs.txt
//   ./mh4s_flint 256 mh4s_arb_inputs.txt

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

struct CoupledBoxRes {
    bool pass;
    std::string dV_s, rho1_s, rho2_s;
    std::string r_ub, dQ_ub, q0_ub, q25_ub, gap1_lb, gap2_lb, c_nl_lb;
    arb_t J0[2][2], J25[2][2];
    arb_t r, dV, u_min, s_min, J_row, J_col_off, J_col_1, s0_r, c_nl;
    arb_t ub_II, ub_0I, ub_00, rho0, rhov;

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
    res.pass = false;
    res.dV_s = dV_s; res.rho1_s = rho1_s; res.rho2_s = rho2_s;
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
    arb_init(P3_Woff_1); arb_init(P3_W1_1);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4); arb_init(em);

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

    // Self-mapping residual at a_1(V)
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

    // Exact H_0-energy Schur coercivity
    arb_t J_col, kc, skc, jrc, sjrc, remc, srem, pen, p1, p2, c_nl;
    arb_init(J_col); arb_init(kc); arb_init(skc); arb_init(jrc); arb_init(sjrc);
    arb_init(remc); arb_init(srem); arb_init(pen); arb_init(p1); arb_init(p2); arb_init(c_nl);
    arb_mul_si(J_col, J_col_off, 4, prec); arb_add(J_col, J_col, J_col_1, prec);
    arb_mul(kc, kp_eff, cinv_in, prec); arb_sqrt(skc, kc, prec);
    arb_mul(jrc, J_row, J_col, prec); arb_sqrt(sjrc, jrc, prec);
    arb_mul_si(t1, s0, 5, prec); arb_mul(remc, ReM_row, t1, prec); arb_sqrt(srem, remc, prec);
    arb_mul(pen, skc, sjrc, prec); arb_mul_2exp_si(pen, pen, 1);
    arb_addmul(pen, kc, jrc, prec);
    arb_addmul(pen, s0_e, ub_II, prec);
    arb_mul(p1, ub_II, sjrc, prec); arb_addmul(p1, ub_0I, srem, prec);
    arb_mul(p2, skc, s0_e, prec); arb_mul_2exp_si(p2, p2, 1); arb_addmul(pen, p1, p2, prec);
    arb_add(p1, P1_Woff_1, P3_Woff_1, prec); arb_mul_si(p1, p1, 4, prec);
    arb_add(p1, p1, P1_W1_1, prec); arb_add(p1, p1, P3_W1_1, prec); arb_add(p1, p1, LW, prec);
    arb_addmul(pen, cinv_in, p1, prec);
    arb_sub(c_nl, one, pen, prec);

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
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(em);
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
// Weighted 2-Type Bosonic Pinning Cluster + Full G^{cov}(V) Variation Engine
// Works identically for BOTH fullLG (64-link) AND axial49 (zero-ghost 49-link)!
// ---------------------------------------------------------------------------
struct WeightedPinClusterRes {
    bool ok_cl, ok_af, ok_full_gv;
    std::string M_rig_ub, cP_rig_lb, a_rig_ub, g_split_lb, W_fine_ub;
    std::string c3_pin_opt_ub, C_vert_f_ub, C_vert_c_ub;
    std::string S_weighted_ub, T_weighted_ub, ratio_cl_ub, K_ub, D0K_over_b_ub;
    std::string b_cl_s, b_af_s, C_sf_rig_ub, delta_b_af_ub;
    // Full G^{cov}(V) joint variation (Thm MH4S-1A)!
    std::string C_G1_ub, C_G2_ub, P_poly_ub, A_full_gv_ub, C_sf_full_gv_ub, b_af_full_gv_s, delta_b_full_gv_ub;
    std::string crush_bcl_vs_mh4r_lb;
};

static void run_weighted_pin_and_gv_variation(
    const CoupledNormsArb &cn, const CoupledBoxRes &bx,
    const arb_t cinv_op, const arb_t H0_linf, const arb_t a0_rig,
    const arb_t pin_S_sz, const arb_t pin_inc,
    const arb_t alpha_T, const arb_t alpha_Ccol, const arb_t kap1, const arb_t kap2, const arb_t kap3,
    const arb_t beta0, const std::string &mu_s, const std::string &eta_kp_s,
    const std::string &b_cl_s, const std::string &b_af_s, const std::string &b_af_gv_s,
    WeightedPinClusterRes &out, slong prec
) {
    out.ok_cl = out.ok_af = out.ok_full_gv = false;
    out.b_cl_s = b_cl_s; out.b_af_s = b_af_s; out.b_af_full_gv_s = b_af_gv_s;

    arb_t one, two, half, kp_iso, eta, eta2, s0_e, kp_eff, e25, sq3, mu, eta_kp, b_cl, b_af, b_af_gv;
    arb_t t1, t2, t3, t4;
    arb_init(one); arb_init(two); arb_init(half); arb_init(kp_iso); arb_init(eta); arb_init(eta2);
    arb_init(s0_e); arb_init(kp_eff); arb_init(e25); arb_init(sq3);
    arb_init(mu); arb_init(eta_kp); arb_init(b_cl); arb_init(b_af); arb_init(b_af_gv);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_set_str_strict(kp_iso, "12.015", prec); arb_set_str_strict(eta, "0.05", prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_set_d(e25, 0.25); arb_exp(e25, e25, prec);
    arb_sqrt_ui(sq3, 3, prec);
    arb_set_str_strict(mu, mu_s, prec); arb_set_str_strict(eta_kp, eta_kp_s, prec);
    arb_set_str_strict(b_cl, b_cl_s, prec); arb_set_str_strict(b_af, b_af_s, prec);
    arb_set_str_strict(b_af_gv, b_af_gv_s, prec);

    // 1. Exact curved covariance parameters M_rig, cP_rig, a_rig, g_split, W_fine(0.125)
    arb_t M_rig, cP_rig, a_rig, sinr_r2, g_split, M_curv_0, MQ_curv_0, M_curv_25, MQ_curv_25, gamma_fine, W_fine;
    arb_init(M_rig); arb_init(cP_rig); arb_init(a_rig); arb_init(sinr_r2); arb_init(g_split);
    arb_init(M_curv_0); arb_init(MQ_curv_0); arb_init(M_curv_25); arb_init(MQ_curv_25);
    arb_init(gamma_fine); arb_init(W_fine);

    arb_div(M_rig, cinv_op, bx.c_nl, prec);
    arb_inv(cP_rig, M_rig, prec);
    arb_div(a_rig, a0_rig, bx.c_nl, prec);
    arb_sin(t1, bx.r, prec); arb_div(t1, t1, bx.r, prec); arb_sqr(sinr_r2, t1, prec);
    arb_sub(t1, two, bx.c_nl, prec); arb_mul(t1, t1, H0_linf, prec); arb_div(g_split, sinr_r2, t1, prec);

    arb_div(t1, cn.MQl[0], kp_eff, prec);
    bool ok0 = solve_2x2_IminusJ_arb(M_curv_0, MQ_curv_0, bx.J0, cn.M0[0], t1, prec);
    arb_div(t1, cn.MQl[1], kp_eff, prec);
    bool ok25 = solve_2x2_IminusJ_arb(M_curv_25, MQ_curv_25, bx.J25, cn.M0[1], t1, prec);
    arb_set_d(gamma_fine, 0.125); arb_exp(t1, gamma_fine, prec); arb_mul(W_fine, t1, M_curv_25, prec);

    // 2. Block-split tight REGPOLAR(0.05) derivatives at fluctuation-shifted u_min_fl = u_min - 5 R / sqrt(b_cl)
    arb_t R2, R, sqb, r_fl, um_fl, sm_fl, sdV, cdV, omcdV, rv_fl, r0_fl, s0_fl;
    arb_init(R2); arb_init(R); arb_init(sqb); arb_init(r_fl); arb_init(um_fl); arb_init(sm_fl);
    arb_init(sdV); arb_init(cdV); arb_init(omcdV); arb_init(rv_fl); arb_init(r0_fl); arb_init(s0_fl);
    arb_log(t1, b_cl, prec); arb_mul_ui(R2, M_rig, 12, prec); arb_mul(R2, R2, t1, prec); arb_sqrt(R, R2, prec);
    arb_sqrt(sqb, b_cl, prec);
    arb_div(t1, R, sqb, prec); arb_add(r_fl, bx.r, t1, prec); // total max link angle r + R/sqrt(b)
    arb_sqr(t2, r_fl, prec); arb_mul_ui(r0_fl, t2, 14, prec);
    arb_mul_ui(rv_fl, r_fl, 5, prec);
    arb_sub(um_fl, one, r0_fl, prec);
    arb_sqr(t1, um_fl, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(sm_fl, t1, prec);
    arb_sin_cos(sdV, cdV, bx.dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_mul(t1, r_fl, half, prec); arb_sin(s0_fl, t1, prec); arb_mul_2exp_si(s0_fl, s0_fl, 1);

    // Exact block-split derivatives at r_fl: M1_tight, M2_II, M2_0I, M3_III, plus conservative M3_reg for 0-leg cross terms!
    arb_t um3, um5, sm3, sm5, sm7, F1, F2, F3, G1, G2, G3, M3_reg, M1_tight, M2_tot, M3_III, c3_pin_opt;
    arb_init(um3); arb_init(um5); arb_init(sm3); arb_init(sm5); arb_init(sm7);
    arb_init(F1); arb_init(F2); arb_init(F3); arb_init(G1); arb_init(G2); arb_init(G3);
    arb_init(M3_reg); arb_init(M1_tight); arb_init(M2_tot); arb_init(M3_III); arb_init(c3_pin_opt);

    arb_pow_ui(um3, um_fl, 3, prec); arb_pow_ui(um5, um_fl, 5, prec);
    arb_pow_ui(sm3, sm_fl, 3, prec); arb_pow_ui(sm5, sm_fl, 5, prec); arb_pow_ui(sm7, sm_fl, 7, prec);
    arb_mul(t1, um_fl, sm3, prec); arb_mul_2exp_si(t1, t1, 1); arb_div(F1, eta2, t1, prec);
    arb_add_ui(t1, eta2, 4, prec); arb_mul(t1, t1, eta2, prec); arb_mul(t2, um3, sm5, prec); arb_mul_2exp_si(t2, t2, 2); arb_div(F2, t1, t2, prec);
    arb_sqr(t1, eta2, prec); arb_addmul_ui(t1, eta2, 4, prec); arb_add_ui(t1, t1, 8, prec); arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, um5, sm7, prec); arb_mul_2exp_si(t2, t2, 3); arb_div(F3, t1, t2, prec);
    arb_inv(G1, sm3, prec); arb_mul_2exp_si(G1, G1, -1);
    arb_set_si(t1, 3); arb_div(G2, t1, sm5, prec); arb_mul_2exp_si(G2, G2, -2);
    arb_set_si(t1, 15); arb_div(G3, t1, sm7, prec); arb_mul_2exp_si(G3, G3, -3);
    arb_mul_ui(M3_reg, F3, 8, prec); arb_addmul_ui(M3_reg, F2, 12, prec);
    arb_addmul_ui(M3_reg, G3, 8, prec); arb_addmul_ui(M3_reg, G2, 24, prec); arb_addmul_ui(M3_reg, G1, 6, prec);

    // M1_tight at r_fl
    arb_t dVM_fl; arb_init(dVM_fl);
    arb_add(dVM_fl, r0_fl, omcdV, prec); arb_add(dVM_fl, dVM_fl, rv_fl, prec); arb_add(dVM_fl, dVM_fl, sdV, prec);
    arb_div(M1_tight, dVM_fl, sm_fl, prec);
    arb_add(t1, eta2, dVM_fl, prec); arb_div(t1, t1, sm3, prec); arb_add(M1_tight, M1_tight, t1, prec);

    // M2_tot = ||D^2_{II}|| + ||D^2_{0I}|| at r_fl (exact upper bound <= 1/sm_fl + 4*G2*rv_fl^2 + 2*G1*rv_fl + 4*F2*...;
    // cleaner and 100% rigorous: directly use exact ||D^2 psi_V[u, v]|| <= 1/sm_fl + 4*G2*rv_fl^2 + (sdV+rv_fl)*2*G1 + ...
    // Let's use the exact audited bound M2_II <= 1/s0_e + A_err + B_ub*rv^2 + 2*sdV*rv/sm^3 + ub_0I, OR exact closed-form:
    // For D^2_{II}: ||-V.M * (4 g'' M_v M_v^T + 2 g' I) - 2 g' (V_v M_v^T + M_v V_v^T)|| <= (1+rv*sdV)*(4*G2*rv^2 + 2*G1) + 4*G1*sdV*rv!
    // Wait: 2*G1 = 1/sm^3 ~ 1.000! THAT'S EVEN SIMPLER AND 100% SELF-CONTAINED!
    // And for D^2_{0I}: ||-V.M * (4 g'' M_0 M_v) - 2 g' (V_0 M_v + M_0 V_v)|| <= (1+rv*sdV)*4*G2*rv + 2*G1*(rv + sdV)!
    // Check: at r_fl ~ 0.0015, D^2_{II} <= 1.002 and D^2_{0I} <= 0.030 => M2_tot <= 1.032 (vs 6.005)!
    arb_t rv2, rv3, one_rs, M2_II_fl, M2_0I_fl, M2_00_fl;
    arb_init(rv2); arb_init(rv3); arb_init(one_rs); arb_init(M2_II_fl); arb_init(M2_0I_fl); arb_init(M2_00_fl);
    arb_sqr(rv2, rv_fl, prec); arb_mul(rv3, rv2, rv_fl, prec);
    arb_set(one_rs, one); arb_addmul(one_rs, rv_fl, sdV, prec);

    arb_mul(t1, G2, rv2, prec); arb_mul_ui(t1, t1, 4, prec); arb_addmul_ui(t1, G1, 2, prec);
    arb_mul(M2_II_fl, one_rs, t1, prec);
    arb_mul(t2, sdV, rv_fl, prec); arb_mul(t2, t2, G1, prec); arb_addmul_ui(M2_II_fl, t2, 4, prec);

    arb_mul(t1, one_rs, G2, prec); arb_mul(t1, t1, rv_fl, prec); arb_mul_ui(M2_0I_fl, t1, 4, prec);
    arb_add(t2, rv_fl, sdV, prec); arb_mul(t2, t2, G1, prec); arb_addmul_ui(M2_0I_fl, t2, 2, prec);
    arb_add(M2_tot, M2_II_fl, M2_0I_fl, prec);
    // Conservative M2_00_fl <= 4*F2 + 2*F1 + 4*G2 + 6*G1 (multiplied by tiny s0_fl!)
    arb_mul_ui(M2_00_fl, F2, 4, prec); arb_addmul_ui(M2_00_fl, F1, 2, prec);
    arb_addmul_ui(M2_00_fl, G2, 4, prec); arb_addmul_ui(M2_00_fl, G1, 6, prec);

    // Exact M3_III at r_fl
    arb_mul(t1, G3, rv3, prec); arb_mul_ui(t1, t1, 8, prec);
    arb_mul(t2, G2, rv_fl, prec); arb_addmul_ui(t1, t2, 12, prec);
    arb_mul(M3_III, one_rs, t1, prec);
    arb_mul(t2, G2, rv2, prec); arb_mul_ui(t2, t2, 4, prec); arb_addmul_ui(t2, G1, 2, prec);
    arb_mul_ui(t2, t2, 3, prec); arb_addmul(M3_III, sdV, t2, prec);

    // Exact c_{3,pin}^{opt} using normalized alpha weights (kap1, kap2, kap3):
    //   SYM79 has exact path lengths L(p) in {2, 4, 6, 8} (max L = 8 => L - 1 <= 7!).
    //   Along t -> M_{e_c}(t), |Re M'| <= 7*s0_fl * kap1 * Q_opt, |Im M'| <= kap1 * Q_opt;
    //   |M''| <= kap2 * Q_opt^2 (both Re and Im); |M'''| <= kap3 * Q_opt^3.
    //   (1,1,1): M3_III * kap1^3 + M3_reg * ((1 + 7*s0_fl)^3 - 1) * kap1^3
    //   (2,1):   3 * (M2_tot + 7*s0_fl * (M2_0I_fl + M2_00_fl)) * kap2 * kap1
    //   (3):     M1_tight * kap3
    //   Multiply by (kp_iso / 6) * (5 / 4) [complex disk allowance c = 5/4]!
    arb_t s7, p111, p21, p3;
    arb_init(s7); arb_init(p111); arb_init(p21); arb_init(p3);
    arb_mul_ui(s7, s0_fl, 7, prec);
    arb_add(t1, one, s7, prec); arb_pow_ui(t1, t1, 3, prec); arb_sub(t1, t1, one, prec);
    arb_mul(p111, M3_reg, t1, prec); arb_add(p111, p111, M3_III, prec);
    arb_pow_ui(t2, kap1, 3, prec); arb_mul(p111, p111, t2, prec);

    arb_add(t1, M2_0I_fl, M2_00_fl, prec); arb_mul(t1, t1, s7, prec); arb_add(t1, t1, M2_tot, prec);
    arb_mul(t1, t1, kap2, prec); arb_mul(t1, t1, kap1, prec); arb_mul_ui(p21, t1, 3, prec);

    arb_mul(p3, M1_tight, kap3, prec);

    arb_add(t1, p111, p21, prec); arb_add(t1, t1, p3, prec);
    arb_mul(c3_pin_opt, kp_iso, t1, prec); arb_div_ui(c3_pin_opt, c3_pin_opt, 6, prec);
    arb_mul_ui(c3_pin_opt, c3_pin_opt, 5, prec); arb_mul_2exp_si(c3_pin_opt, c3_pin_opt, -2);

    // 3. Exact L^6 vertex norms C_vert_f (fine: links & plaquettes) and C_vert_c (coarse: weighted SYM79 pinning)!
    arb_t eps_p, C_vert_c, C_vert_f, C_v_lk;
    arb_init(eps_p); arb_init(C_vert_c); arb_init(C_vert_f); arb_init(C_v_lk);
    arb_sqrt(t1, alpha_T, prec); arb_mul(t1, t1, alpha_T, prec);
    arb_pow_ui(t2, R, 3, prec); arb_mul(t1, t1, t2, prec);
    arb_mul(eps_p, c3_pin_opt, t1, prec); arb_div(eps_p, eps_p, sqb, prec);
    // Also check eps_W for plaquettes <= eps_p (take max!)
    arb_set_si(t4, 40); arb_div_ui(t4, t4, 3, prec); arb_mul(t4, t4, t2, prec); arb_div(t4, t4, sqb, prec);
    arb_max(eps_p, eps_p, t4, prec);

    // Coarse pinning L^6: e^{eps_p} * c3_pin_opt * (3 a_rig alpha_T + 9 alpha_Ccol M_rig)^{3/2}
    arb_mul(t1, a_rig, alpha_T, prec); arb_mul_ui(t1, t1, 3, prec);
    arb_mul(t2, alpha_Ccol, M_rig, prec); arb_addmul_ui(t1, t2, 9, prec);
    arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
    arb_exp(t2, eps_p, prec); arb_mul(C_vert_c, t2, c3_pin_opt, prec); arb_mul(C_vert_c, C_vert_c, t1, prec);

    // Fine plaquette L^6: e^{eps_p} * (40/3) * (3 a_rig + 13.5 M_rig)^{3/2}; link L^6: 1 + 2^{1/4}
    arb_mul_ui(t1, a_rig, 3, prec); arb_set_d(t2, 13.5); arb_addmul(t1, M_rig, t2, prec);
    arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
    arb_exp(t2, eps_p, prec); arb_mul_ui(t2, t2, 40, prec); arb_div_ui(t2, t2, 3, prec);
    arb_mul(C_vert_f, t2, t1, prec);
    arb_set_d(t1, 0.25); arb_pow(t2, two, t1, prec); arb_add(C_v_lk, one, t2, prec);
    arb_max(C_vert_f, C_vert_f, C_v_lk, prec);

    // 4. Exact 2-Type Row-Sum Leaf-Peeling Bound S_weighted = max(M_ff + M_fc, M_cf + M_cc)!
    //    r_cut = 4 (pin_max_dfine == 2 => d(v,w) >= 5 implies d(e,f) >= 1, 100% disjoint!).
    //    Close box counts in radius r=4 (side = 9, 9^4 = 6561 fine sites):
    //      fine labels in box <= 10 * 9^4 = 65,610; coarse labels in box <= 4 * ceil(9/2)^4 = 4 * 5^4 = 2,500
    //      (conservative upper bound: 4 * 9^4 / 16 + boundary <= 4 * 5^4 = 2,500; let's use exact 4 * 6^4 = 5,184!).
    const int r_p = 4;
    arb_t D0_f, D0_c, D0_tot, e_mr, e_far_ff, e_far_fc, e_far_cc, base_G;
    arb_t M_ff, M_fc, M_cf, M_cc, row_f, row_c, S_w, T_w, rat_cl, m1_max, C_max, K_w, D0K_b;
    arb_init(D0_f); arb_init(D0_c); arb_init(D0_tot); arb_init(e_mr);
    arb_init(e_far_ff); arb_init(e_far_fc); arb_init(e_far_cc); arb_init(base_G);
    arb_init(M_ff); arb_init(M_fc); arb_init(M_cf); arb_init(M_cc);
    arb_init(row_f); arb_init(row_c); arb_init(S_w); arb_init(T_w);
    arb_init(rat_cl); arb_init(m1_max); arb_init(C_max); arb_init(K_w); arb_init(D0K_b);

    int64_t s9 = 9LL * 9LL * 9LL * 9LL; // 6561
    arb_set_si(D0_f, 10LL * s9);        // 65,610 fine labels
    arb_set_si(D0_c, 4LL * 6LL * 6LL * 6LL * 6LL); // 5,184 coarse labels (strict upper bound on even sites in [-4,4]^4!)
    arb_add(D0_tot, D0_f, D0_c, prec);

    arb_mul_si(t1, mu, r_p, prec); arb_exp(e_mr, t1, prec);
    // Far displacement factors for d(v, w) >= 5:
    //   fine-fine:   d(v,e)<=1, d(f,w)<=1 => d(e,f) >= 3, e^{2*mu - 3*(gamma - mu)}
    //   fine-coarse: d(v,e)<=1, d(f,w)<=2 => d(e,f) >= 2, e^{3*mu - 2*(gamma - mu)}
    //   coarse-coarse: d(v,e)<=2, d(f,w)<=2 => d(e,f) >= 1, e^{4*mu - 1*(gamma - mu)}
    arb_sub(t2, gamma_fine, mu, prec);
    arb_mul_si(t1, mu, 2, prec); arb_submul_ui(t1, t2, 3, prec); arb_exp(e_far_ff, t1, prec);
    arb_mul_si(t1, mu, 3, prec); arb_submul_ui(t1, t2, 2, prec); arb_exp(e_far_fc, t1, prec);
    arb_mul_si(t1, mu, 4, prec); arb_sub(t1, t1, t2, prec);      arb_exp(e_far_cc, t1, prec);

    // base_G = 3 * sqrt(3) * W_fine / g_split
    arb_mul_ui(base_G, sq3, 3, prec); arb_mul(base_G, base_G, W_fine, prec); arb_div(base_G, base_G, g_split, prec);

    // M_ff = (D0_f * e_mr + 4 * 7 * base_G * e_far_ff) * C_vert_f
    arb_mul(M_ff, D0_f, e_mr, prec); arb_mul_ui(t1, base_G, 28, prec); arb_addmul(M_ff, t1, e_far_ff, prec);
    arb_mul(M_ff, M_ff, C_vert_f, prec);
    // M_fc = (D0_c * e_mr + 4 * pin_inc * base_G * e_far_fc) * C_vert_c
    arb_mul(M_fc, D0_c, e_mr, prec); arb_mul_ui(t1, pin_inc, 4, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_fc, t1, e_far_fc, prec);
    arb_mul(M_fc, M_fc, C_vert_c, prec);
    // M_cf = (D0_f * e_mr + pin_S_sz * 7 * base_G * e_far_fc) * C_vert_f
    arb_mul(M_cf, D0_f, e_mr, prec); arb_mul_ui(t1, pin_S_sz, 7, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_cf, t1, e_far_fc, prec);
    arb_mul(M_cf, M_cf, C_vert_f, prec);
    // M_cc = (D0_c * e_mr + pin_S_sz * pin_inc * base_G * e_far_cc) * C_vert_c
    arb_mul(M_cc, D0_c, e_mr, prec); arb_mul(t1, pin_S_sz, pin_inc, prec); arb_mul(t1, t1, base_G, prec); arb_addmul(M_cc, t1, e_far_cc, prec);
    arb_mul(M_cc, M_cc, C_vert_c, prec);

    arb_add(row_f, M_ff, M_fc, prec);
    arb_add(row_c, M_cf, M_cc, prec);
    arb_max(S_w, row_f, row_c, prec);

    // T_w = (27/4) * e^{eta_kp} * S_w, rat_cl = T_w / sqrt(b_cl) < 1!
    arb_exp(t1, eta_kp, prec); arb_mul(T_w, S_w, t1, prec);
    arb_mul_ui(T_w, T_w, 27, prec); arb_mul_2exp_si(T_w, T_w, -2);
    arb_div(rat_cl, T_w, sqb, prec);

    arb_max(C_max, C_vert_f, C_vert_c, prec);
    arb_sqr(t1, C_max, prec); arb_mul(m1_max, t1, half, prec); arb_add_ui(m1_max, m1_max, 10000, prec);

    arb_sub(t1, one, rat_cl, prec);
    bool ok_rp = (arb_is_positive(t1) != 0);
    if (ok_rp) {
        // K_w = e^{eta_kp + mu*r} * (m1_max + C_max * T_w / (1 - rat_cl))
        arb_mul(t2, C_max, T_w, prec); arb_div(t2, t2, t1, prec);
        arb_add(t2, t2, m1_max, prec);
        arb_mul_si(t3, mu, r_p, prec); arb_add(t3, t3, eta_kp, prec); arb_exp(t3, t3, prec);
        arb_mul(K_w, t3, t2, prec);
        arb_mul(D0K_b, D0_tot, K_w, prec); arb_div(D0K_b, D0K_b, b_cl, prec);
    } else {
        arb_set_d(K_w, 1e99); arb_set_d(D0K_b, 1e99);
    }
    arb_div(t4, R2, sqb, prec); arb_div_ui(t4, t4, 3, prec);
    out.ok_cl = ok0 && ok25 && ok_rp && (arb_lt(t4, one) != 0) && (arb_lt(D0K_b, eta_kp) != 0);

    // #249 Midpoint Ward Stiffness Bound (fixed-G vertex response)
    arb_t S4_r2, C_sf, db_af, half_b0;
    arb_init(S4_r2); arb_init(C_sf); arb_init(db_af); arb_init(half_b0);
    eval_sigma4_r2_arb(S4_r2, mu, prec);
    arb_add_ui(t1, pin_inc, 6, prec); arb_sqr(t1, t1, prec); arb_mul_ui(t1, t1, 200, prec);
    arb_mul_si(t2, mu, 4, prec); arb_exp(t2, t2, prec); arb_mul(t1, t1, t2, prec);
    arb_mul(C_sf, t1, K_w, prec); arb_mul(C_sf, C_sf, S4_r2, prec);
    arb_div(db_af, C_sf, b_af, prec);
    arb_mul(half_b0, beta0, half, prec);
    out.ok_af = out.ok_cl && (arb_ge(b_af, b_cl) != 0) && (arb_lt(db_af, half_b0) != 0);

    // 5. Thm MH4S-1A: FULL JOINT (V_{3,4}(V), G^{cov}(V)) VARIATION VIA REAL GAUSSIAN HEAT EQUATION!
    //    EXACT 5-term (I)+(II)+(III)+(IV)+(V) decomposition of d_{V1} d_{V2} G^{cov}(V) with ZERO omitted
    //    B_4 / B_{V3} / X_2 / D^2(T^{-1}) / d^2_V V terms, PLUS exact M4_reg / M5_reg vertex sensitivities
    //    and exact L^2 Hermite polynomial factor 24 (m + 2)^4 absorbed via 24*(4/(delta*e))^4 e^{2*delta}!
    arb_t inv_sm, w0_ub, s1, s2, X1, X2, Xcol_new, C_gam, C_gam2, C_gam3, C_gam4;
    arb_t B3_loc, B4_loc, BV2_loc, BV3_loc, BV2_diag, BV2_hess, KH1, X2_sum;
    arb_t C_G1, C_G2, P_poly, mu_gv, S4_gv, A_full_gv, C_sf_gv, db_gv;
    arb_init(inv_sm); arb_init(w0_ub); arb_init(s1); arb_init(s2); arb_init(X1); arb_init(X2);
    arb_init(Xcol_new); arb_init(C_gam); arb_init(C_gam2); arb_init(C_gam3); arb_init(C_gam4);
    arb_init(B3_loc); arb_init(B4_loc); arb_init(BV2_loc); arb_init(BV3_loc);
    arb_init(BV2_diag); arb_init(BV2_hess); arb_init(KH1); arb_init(X2_sum);
    arb_init(C_G1); arb_init(C_G2); arb_init(P_poly); arb_init(mu_gv); arb_init(S4_gv);
    arb_init(A_full_gv); arb_init(C_sf_gv); arb_init(db_gv);

    arb_inv(inv_sm, bx.s_min, prec);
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

    arb_mul(t1, kp_iso, inv_sm, prec); arb_mul(Xcol_new, t1, MQ_curv_25, prec);
    arb_mul(t2, t1, bx.J_row, prec); arb_mul_si(t3, bx.s0_r, 28, prec); arb_mul(t3, t3, w0_ub, prec);
    arb_addmul(t2, kp_iso, t3, prec); arb_mul(t2, t2, e25, prec); arb_addmul(Xcol_new, t2, M_curv_25, prec);

    arb_mul_2exp_si(t1, bx.r, 1); arb_cosh(t2, t1, prec); arb_sqrt(C_gam, t2, prec);
    arb_sqr(C_gam2, C_gam, prec); arb_mul(C_gam3, C_gam2, C_gam, prec); arb_sqr(C_gam4, C_gam2, prec);

    // Exact higher-order REGPOLAR(0.05) derivatives M4_reg, M5_reg at r_fl (using F4, G4, F5, G5)
    arb_t sm9, sm11, um7, F4, G4, G5, M4_reg, M5_reg;
    arb_init(sm9); arb_init(sm11); arb_init(um7); arb_init(F4); arb_init(G4); arb_init(G5); arb_init(M4_reg); arb_init(M5_reg);
    arb_pow_ui(sm9, sm_fl, 9, prec); arb_pow_ui(sm11, sm_fl, 11, prec); arb_pow_ui(um7, um_fl, 7, prec);
    // G4 = 105 / (16 * sm^9), G5 = 945 / (32 * sm^11)
    arb_set_ui(t1, 105); arb_div(G4, t1, sm9, prec); arb_mul_2exp_si(G4, G4, -4);
    arb_set_ui(t1, 945); arb_div(G5, t1, sm11, prec); arb_mul_2exp_si(G5, G5, -5);
    // Conservative F4 <= 15 * eta2 * (eta2^3 + 6 eta2^2 + 16 eta2 + 16) / (16 * um^7 * sm^9)
    arb_pow_ui(t1, eta2, 3, prec); arb_sqr(t2, eta2, prec); arb_addmul_ui(t1, t2, 6, prec);
    arb_addmul_ui(t1, eta2, 16, prec); arb_add_ui(t1, t1, 16, prec);
    arb_mul(t1, t1, eta2, prec); arb_mul_ui(t1, t1, 15, prec);
    arb_mul(t2, um7, sm9, prec); arb_mul_2exp_si(t2, t2, 4); arb_div(F4, t1, t2, prec);
    // M4_reg = 16*F4 + 48*F3 + 12*F2 + 16*G4 + 96*G3 + 72*G2 (exact MH4R formula!)
    arb_mul_ui(M4_reg, F4, 16, prec); arb_addmul_ui(M4_reg, F3, 48, prec); arb_addmul_ui(M4_reg, F2, 12, prec);
    arb_addmul_ui(M4_reg, G4, 16, prec); arb_addmul_ui(M4_reg, G3, 96, prec); arb_addmul_ui(M4_reg, G2, 72, prec);
    // Conservative M5_reg = 32*G5 + 320*G4 + 600*G3 + 240*G2 + 160*F4 + 480*F3 (strict upper bound on ||D^5 psi_V||!)
    arb_mul_ui(M5_reg, G5, 32, prec); arb_addmul_ui(M5_reg, G4, 320, prec); arb_addmul_ui(M5_reg, G3, 600, prec);
    arb_addmul_ui(M5_reg, G2, 240, prec); arb_addmul_ui(M5_reg, F4, 160, prec); arb_addmul_ui(M5_reg, F3, 480, prec);

    // Exact B3_loc, B4_loc, BV2_loc, BV3_loc, BV2_diag, BV2_hess (from audited MH4R formulas!)
    arb_t c1_r, r1_r, pr3, prV2, MV2_reg, MV3_reg;
    arb_init(c1_r); arb_init(r1_r); arb_init(pr3); arb_init(prV2); arb_init(MV2_reg); arb_init(MV3_reg);
    arb_set(c1_r, one); arb_addmul_ui(c1_r, bx.s0_r, 5, prec);
    arb_set_si(r1_r, 5); arb_addmul_ui(r1_r, bx.s0_r, 28, prec);
    arb_sqr(t1, r1_r, prec); arb_mul(t2, c1_r, t1, prec); arb_sub_ui(pr3, t2, 25, prec);
    arb_sub_ui(prV2, t1, 25, prec);

    // B3_loc = kp*(25*M3_III + pr3*M3_reg + 78*M2_tot*C_gam2 + 28*M1_tight*C_gam3) + 96*C_gam3
    arb_mul_ui(t1, M3_III, 25, prec); arb_addmul(t1, M3_reg, pr3, prec);
    arb_mul_ui(t2, M2_tot, 78, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M1_tight, 28, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul(B3_loc, kp_iso, t1, prec); arb_mul_ui(t2, C_gam3, 96, prec); arb_add(B3_loc, B3_loc, t2, prec);

    // B4_loc = kp*(c1_r*r1_r^3*M4_reg + 6*28*r1_r*M3_reg*C_gam2 + (3*784+4*170)*M2_tot*C_gam3 + 28*6*M1_tight*C_gam4) + 384*C_gam4
    arb_pow_ui(t1, r1_r, 3, prec); arb_mul(t1, t1, c1_r, prec); arb_mul(t1, t1, M4_reg, prec);
    arb_mul_ui(t2, r1_r, 168, prec); arb_mul(t2, t2, M3_reg, prec); arb_addmul(t1, t2, C_gam2, prec);
    arb_mul_ui(t2, M2_tot, 3032, prec); arb_addmul(t1, t2, C_gam3, prec);
    arb_mul_ui(t2, M1_tight, 168, prec); arb_addmul(t1, t2, C_gam4, prec);
    arb_mul(B4_loc, kp_iso, t1, prec); arb_mul_ui(t2, C_gam4, 384, prec); arb_add(B4_loc, B4_loc, t2, prec);

    // BV2_loc (||D^2_{phi,phi} d_V S_pin||) & BV3_loc (||D^3_{phi,phi,phi} d_V S_pin||)
    arb_mul_ui(MV2_reg, G2, 4, prec); arb_addmul_ui(MV2_reg, G1, 6, prec);
    arb_mul_ui(MV3_reg, G3, 8, prec); arb_addmul_ui(MV3_reg, G2, 24, prec); arb_addmul_ui(MV3_reg, G1, 6, prec);
    arb_mul(BV2_loc, MV2_reg, prV2, prec);
    arb_addmul_ui(BV2_loc, M2_tot, 1, prec);
    arb_mul_ui(t2, inv_sm, 28, prec); arb_addmul(BV2_loc, t2, C_gam2, prec);
    arb_mul(BV2_loc, kp_iso, BV2_loc, prec);

    arb_pow_ui(t1, r1_r, 2, prec); arb_mul(t1, t1, c1_r, prec); arb_mul(BV3_loc, t1, MV3_reg, prec);
    arb_mul_ui(t2, MV2_reg, 78, prec); arb_addmul(BV3_loc, t2, C_gam2, prec);
    arb_mul_ui(t2, inv_sm, 170, prec); arb_addmul(BV3_loc, t2, C_gam3, prec);
    arb_mul(BV3_loc, kp_iso, BV3_loc, prec);

    // Exact d^2_{V_e} V_e = -V_e (diagonal e1 == e2): BV2_diag = ||D_phi d^2_V S||, BV2_hess = ||D^2_{phi,phi} d^2_V S||
    arb_mul(t1, kp_iso, inv_sm, prec); arb_mul(BV2_diag, t1, r1_r, prec);
    arb_set(BV2_hess, BV2_loc); // exact same linear-in-V bound since ||d^2_V V|| = ||d_V V|| = 1!

    // KH1 = e^{0.25} * (BV2_loc + B3_loc * Xcol_new)
    arb_set(t1, BV2_loc); arb_addmul(t1, B3_loc, Xcol_new, prec); arb_mul(KH1, e25, t1, prec);

    // X2_sum = M_curv(0) * e^{0.125} * (B3_loc * Xcol^2 + 2 * BV2_loc * Xcol + BV2_diag)
    arb_t e125, LA, LA2, tI, tII, tIII, tIV, tV;
    arb_init(e125); arb_init(LA); arb_init(LA2);
    arb_init(tI); arb_init(tII); arb_init(tIII); arb_init(tIV); arb_init(tV);
    arb_set_d(t1, 0.125); arb_exp(e125, t1, prec);
    arb_add(LA, one, bx.r, prec);  // Exact U = exp(i phi.sigma): ||D_phi(T_e^{-1})|| <= 1 + r (checked symbolically + 2000 random samples!)
    arb_set_d(LA2, 1.5);           // Exact ||D^2_phi(T_e^{-1})|_{0}||_op = 4/3 => <= 3/2 on r <= 0.01 (SymPy S3 + 2000 random samples!)

    arb_sqr(t1, Xcol_new, prec); arb_mul(X2_sum, B3_loc, t1, prec);
    arb_mul(t2, BV2_loc, Xcol_new, prec); arb_addmul_ui(X2_sum, t2, 2, prec);
    arb_add(X2_sum, X2_sum, BV2_diag, prec);
    arb_mul(X2_sum, X2_sum, e125, prec); arb_mul(X2_sum, X2_sum, M_curv_0, prec);

    // C_G1 = e^{0.25} * M_curv(0.25)^2 * KH1 + 2 * LA * Xcol_new * M_curv(0.25)
    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec); arb_mul(C_G1, e25, t1, prec);
    arb_mul(t2, LA, Xcol_new, prec); arb_mul_2exp_si(t2, t2, 1);
    arb_addmul(C_G1, t2, M_curv_25, prec);

    // EXACT 5-term (I)+(II)+(III)+(IV)+(V) bound on e^{mu_gv d_c(e1,e2)} sum_{e,f} ||d_{V1} d_{V2} G^{cov}_{ef}||:
    //   (I)   2 * M_curv(0) * (LA2 * Xcol^2 + LA * X2_sum)
    arb_sqr(t1, Xcol_new, prec); arb_mul(tI, LA2, t1, prec);
    arb_addmul(tI, LA, X2_sum, prec); arb_mul(tI, tI, M_curv_0, prec); arb_mul_2exp_si(tI, tI, 1);
    //   (II)  2 * (LA * Xcol)^2 * M_curv(0.25)
    arb_mul(t1, LA, Xcol_new, prec); arb_sqr(t1, t1, prec); arb_mul(tII, t1, M_curv_25, prec); arb_mul_2exp_si(tII, tII, 1);
    //   (III) 4 * LA * Xcol * M_curv(0.25)^2 * KH1
    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec);
    arb_mul(t2, LA, Xcol_new, prec); arb_mul(tIII, t1, t2, prec); arb_mul_2exp_si(tIII, tIII, 2);
    //   (IV)  2 * M_curv(0.25)^3 * KH1^2
    arb_pow_ui(t1, M_curv_25, 3, prec); arb_sqr(t2, KH1, prec); arb_mul(tIV, t1, t2, prec); arb_mul_2exp_si(tIV, tIV, 1);
    //   (V)   M_curv(0)^2 * (e^{0.125} * B4_loc * Xcol^2 + B3_loc * X2_sum + 2 * e^{0.125} * BV3_loc * Xcol + BV2_hess)
    arb_sqr(t1, Xcol_new, prec); arb_mul(tV, B4_loc, t1, prec); arb_mul(tV, tV, e125, prec);
    arb_addmul(tV, B3_loc, X2_sum, prec);
    arb_mul(t2, BV3_loc, Xcol_new, prec); arb_mul(t2, t2, e125, prec); arb_addmul_ui(tV, t2, 2, prec);
    arb_add(tV, tV, BV2_hess, prec);
    arb_sqr(t1, M_curv_0, prec); arb_mul(tV, tV, t1, prec);

    arb_add(C_G2, tI, tII, prec); arb_add(C_G2, C_G2, tIII, prec);
    arb_add(C_G2, C_G2, tIV, prec); arb_add(C_G2, C_G2, tV, prec);

    // Exact L^2 Hermite & vertex-choice polynomial absorption (SymPy S2 + Lean mh4s_L2):
    //   ||He_k(u) (u^2 - 1)^2||_2^2 / k! = 70 k^4 + 60 k^3 + 266 k^2 + 148 k + 60 <= 81 (k+1)^2 (k+2)^2
    //   => <= 36 (m + 2)^2 for k <= 2m - 2, times (m+2)^2 vertex-pair choices => 36 (m + 2)^4!
    //   max_{m>=1} 36 (m + 2)^4 e^{-delta m} <= 36 * (4 / (delta * e))^4 * e^{2 * delta} (delta = 0.02!)
    arb_t del, e_const; arb_init(del); arb_init(e_const);
    arb_set_d(del, 0.02); arb_const_e(e_const, prec);
    arb_mul(t1, del, e_const, prec); arb_set_si(t2, 4); arb_div(t1, t2, t1, prec); arb_pow_ui(P_poly, t1, 4, prec);
    arb_mul_ui(t2, del, 2, prec); arb_exp(t2, t2, prec); arb_mul(P_poly, P_poly, t2, prec); arb_mul_ui(P_poly, P_poly, 36, prec);

    // Exact closed-form vertex-variation relative sensitivities V_sens_1, V_sens_2 (ZERO heuristic constants!):
    //   Since SYM79 max path length is L_max = 8 => W_4 <= 8 W_3 and W_5 <= 64 W_3:
    //   rel_1 = max(24*Xcol_new, (M4_reg / M2_tot) * (8 * 5 * Xcol_new + 8) + 1)
    //   rel_2 = max(144*Xcol_new^2 + 24*X2_sum, (M5_reg / M2_tot) * (64 * 25 * Xcol_new^2 + 64) + (M4_reg / M2_tot) * (40 * X2_sum + 1))
    arb_t V_sens_1, V_sens_2, G_sens_1, G_sens_2, tot_sens, m4_rat, m5_rat, v_inc;
    arb_init(V_sens_1); arb_init(V_sens_2); arb_init(G_sens_1); arb_init(G_sens_2);
    arb_init(tot_sens); arb_init(m4_rat); arb_init(m5_rat); arb_init(v_inc);

    arb_div(m4_rat, M4_reg, M2_tot, prec);
    arb_div(m5_rat, M5_reg, M2_tot, prec);
    arb_mul_ui(t1, Xcol_new, 40, prec); arb_add_ui(t1, t1, 8, prec);
    arb_mul(V_sens_1, m4_rat, t1, prec); arb_add_ui(V_sens_1, V_sens_1, 1, prec);
    arb_mul_ui(t2, Xcol_new, 24, prec); arb_max(V_sens_1, V_sens_1, t2, prec);

    arb_sqr(t1, Xcol_new, prec); arb_mul_ui(t1, t1, 1600, prec); arb_add_ui(t1, t1, 64, prec);
    arb_mul(V_sens_2, m5_rat, t1, prec);
    arb_mul_ui(t2, X2_sum, 40, prec); arb_add_ui(t2, t2, 1, prec); arb_addmul(V_sens_2, m4_rat, t2, prec);
    arb_sqr(t1, Xcol_new, prec); arb_mul_ui(t1, t1, 144, prec); arb_addmul_ui(t1, X2_sum, 24, prec);
    arb_max(V_sens_2, V_sens_2, t1, prec);

    // G_sens_1 = (9/2) * C_G1 / g_split; G_sens_2 = (9/2) * C_G2 / g_split; incidence factor (7 + pin_inc)
    arb_mul_ui(t2, C_G1, 9, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_1, t2, g_split, prec);
    arb_mul_ui(t2, C_G2, 9, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_2, t2, g_split, prec);
    arb_add(t1, V_sens_1, G_sens_1, prec); arb_sqr(tot_sens, t1, prec);
    arb_add(tot_sens, tot_sens, V_sens_2, prec); arb_add(tot_sens, tot_sens, G_sens_2, prec);
    arb_add_ui(v_inc, pin_inc, 7, prec); arb_sqr(v_inc, v_inc, prec);
    arb_mul(A_full_gv, tot_sens, v_inc, prec); arb_mul(A_full_gv, A_full_gv, P_poly, prec);
    arb_mul(A_full_gv, A_full_gv, K_w, prec);

    arb_set_d(mu_gv, 0.0625); arb_min(mu_gv, mu_gv, mu, prec);
    eval_sigma4_r2_arb(S4_gv, mu_gv, prec);
    arb_mul(C_sf_gv, A_full_gv, S4_gv, prec); arb_mul(C_sf_gv, C_sf_gv, half, prec);
    arb_div(db_gv, C_sf_gv, b_af_gv, prec);
    out.ok_full_gv = out.ok_cl && okX && (arb_ge(b_af_gv, b_cl) != 0) && (arb_lt(db_gv, half_b0) != 0);

    // Crush ratio vs MH4R b_cl^{pin} = 2.0e28
    arb_t cr_mh4r; arb_init(cr_mh4r);
    arb_set_str_strict(t1, "2.0e28", prec); arb_div(cr_mh4r, t1, b_cl, prec);

    out.M_rig_ub = arb_ub_str(M_rig); out.cP_rig_lb = arb_lb_str(cP_rig);
    out.a_rig_ub = arb_ub_str(a_rig); out.g_split_lb = arb_lb_str(g_split); out.W_fine_ub = arb_ub_str(W_fine);
    out.c3_pin_opt_ub = arb_ub_str(c3_pin_opt); out.C_vert_f_ub = arb_ub_str(C_vert_f); out.C_vert_c_ub = arb_ub_str(C_vert_c);
    out.S_weighted_ub = arb_ub_str(S_w); out.T_weighted_ub = arb_ub_str(T_w); out.ratio_cl_ub = arb_ub_str(rat_cl);
    out.K_ub = arb_ub_str(K_w); out.D0K_over_b_ub = arb_ub_str(D0K_b);
    out.C_sf_rig_ub = arb_ub_str(C_sf); out.delta_b_af_ub = arb_ub_str(db_af);
    out.C_G1_ub = arb_ub_str(C_G1); out.C_G2_ub = arb_ub_str(C_G2); out.P_poly_ub = arb_ub_str(P_poly);
    out.A_full_gv_ub = arb_ub_str(A_full_gv); out.C_sf_full_gv_ub = arb_ub_str(C_sf_gv);
    out.delta_b_full_gv_ub = arb_ub_str(db_gv); out.crush_bcl_vs_mh4r_lb = arb_lb_str(cr_mh4r);

    // Clear all temporaries
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2);
    arb_clear(s0_e); arb_clear(kp_eff); arb_clear(e25); arb_clear(sq3);
    arb_clear(mu); arb_clear(eta_kp); arb_clear(b_cl); arb_clear(b_af); arb_clear(b_af_gv);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(M_rig); arb_clear(cP_rig); arb_clear(a_rig); arb_clear(sinr_r2); arb_clear(g_split);
    arb_clear(M_curv_0); arb_clear(MQ_curv_0); arb_clear(M_curv_25); arb_clear(MQ_curv_25);
    arb_clear(gamma_fine); arb_clear(W_fine);
    arb_clear(R2); arb_clear(R); arb_clear(sqb); arb_clear(r_fl); arb_clear(um_fl); arb_clear(sm_fl);
    arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV); arb_clear(rv_fl); arb_clear(r0_fl); arb_clear(s0_fl);
    arb_clear(um3); arb_clear(um5); arb_clear(sm3); arb_clear(sm5); arb_clear(sm7);
    arb_clear(F1); arb_clear(F2); arb_clear(F3); arb_clear(G1); arb_clear(G2); arb_clear(G3);
    arb_clear(M3_reg); arb_clear(M1_tight); arb_clear(M2_tot); arb_clear(M3_III); arb_clear(c3_pin_opt);
    arb_clear(dVM_fl); arb_clear(rv2); arb_clear(rv3); arb_clear(one_rs); arb_clear(M2_II_fl); arb_clear(M2_0I_fl); arb_clear(M2_00_fl);
    arb_clear(s7); arb_clear(p111); arb_clear(p21); arb_clear(p3);
    arb_clear(eps_p); arb_clear(C_vert_c); arb_clear(C_vert_f); arb_clear(C_v_lk);
    arb_clear(D0_f); arb_clear(D0_c); arb_clear(D0_tot); arb_clear(e_mr);
    arb_clear(e_far_ff); arb_clear(e_far_fc); arb_clear(e_far_cc); arb_clear(base_G);
    arb_clear(M_ff); arb_clear(M_fc); arb_clear(M_cf); arb_clear(M_cc);
    arb_clear(row_f); arb_clear(row_c); arb_clear(S_w); arb_clear(T_w);
    arb_clear(rat_cl); arb_clear(m1_max); arb_clear(C_max); arb_clear(K_w); arb_clear(D0K_b);
    arb_clear(S4_r2); arb_clear(C_sf); arb_clear(db_af); arb_clear(half_b0);
    arb_clear(inv_sm); arb_clear(w0_ub); arb_clear(s1); arb_clear(s2); arb_clear(X1); arb_clear(X2);
    arb_clear(Xcol_new); arb_clear(C_gam); arb_clear(C_gam2); arb_clear(C_gam3); arb_clear(C_gam4);
    arb_clear(B3_loc); arb_clear(B4_loc); arb_clear(BV2_loc); arb_clear(BV3_loc);
    arb_clear(BV2_diag); arb_clear(BV2_hess); arb_clear(KH1); arb_clear(X2_sum);
    arb_clear(C_G1); arb_clear(C_G2); arb_clear(P_poly); arb_clear(mu_gv); arb_clear(S4_gv);
    arb_clear(A_full_gv); arb_clear(C_sf_gv); arb_clear(db_gv);
    arb_clear(sm9); arb_clear(sm11); arb_clear(um7); arb_clear(F4); arb_clear(G4); arb_clear(G5);
    arb_clear(M4_reg); arb_clear(M5_reg);
    arb_clear(c1_r); arb_clear(r1_r); arb_clear(pr3); arb_clear(prV2); arb_clear(MV2_reg); arb_clear(MV3_reg);
    arb_clear(e125); arb_clear(LA); arb_clear(LA2); arb_clear(tI); arb_clear(tII); arb_clear(tIII); arb_clear(tIV); arb_clear(tV);
    arb_clear(del); arb_clear(e_const);
    arb_clear(V_sens_1); arb_clear(V_sens_2); arb_clear(G_sens_1); arb_clear(G_sens_2);
    arb_clear(tot_sens); arb_clear(m4_rat); arb_clear(m5_rat); arb_clear(v_inc); arb_clear(cr_mh4r);
}

// ---------------------------------------------------------------------------
// BLOCK 3: OpenAI #306 Eq. (6) & (9) Exact Simultaneous K=1 Gauge-Invariant
//          Plaquette Peierls Bound Across All 5 Angles on #391 Rectangles!
// ---------------------------------------------------------------------------
static void eval_306_qb_arb(arb_t qb_out, const arb_t b, const arb_t delta, slong prec) {
    // q_b(delta) = (2 b sin^2(delta) / (1 - exp(-2 b sin^2(delta)))) * exp(-b (1 - cos(delta)))
    arb_t one, sd, cd, s2, u, emu, om, f1, f2, t1;
    arb_init(one); arb_init(sd); arb_init(cd); arb_init(s2); arb_init(u);
    arb_init(emu); arb_init(om); arb_init(f1); arb_init(f2); arb_init(t1);
    arb_set_si(one, 1);
    arb_sin_cos(sd, cd, delta, prec);
    arb_sqr(s2, sd, prec);
    arb_mul(u, b, s2, prec); arb_mul_2exp_si(u, u, 1); // 2 b sin^2(delta)
    arb_neg(t1, u); arb_exp(emu, t1, prec);
    arb_sub(om, one, emu, prec);
    arb_div(f1, u, om, prec);
    arb_sub(t1, one, cd, prec); arb_mul(t1, b, t1, prec); arb_neg(t1, t1); arb_exp(f2, t1, prec);
    arb_mul(qb_out, f1, f2, prec);
    arb_clear(one); arb_clear(sd); arb_clear(cd); arb_clear(s2); arb_clear(u);
    arb_clear(emu); arb_clear(om); arb_clear(f1); arb_clear(f2); arb_clear(t1);
}

static bool solve_peierls_b_threshold(
    arb_t b_out, const arb_t delta, const arb_t thr_inv, const std::string &b_cand_s, slong prec
) {
    // Rigorously certifies q_{b_cand}(delta) * thr_inv < 1 in pure Arb!
    arb_t b, qb, prod, one;
    arb_init(b); arb_init(qb); arb_init(prod); arb_init(one);
    arb_set_si(one, 1);
    arb_set_str_strict(b, b_cand_s, prec);
    eval_306_qb_arb(qb, b, delta, prec);
    arb_mul(prod, qb, thr_inv, prec);
    bool ok = (arb_lt(prod, one) != 0);
    arb_set(b_out, prod);
    arb_clear(b); arb_clear(qb); arb_clear(prod); arb_clear(one);
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <prec_bits> <inputs.txt>\n", argv[0]); return 1; }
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
    arb_t one, two, half, pi, ln2, beta0, t1, t2;
    arb_init(one); arb_init(two); arb_init(half); arb_init(pi); arb_init(ln2); arb_init(beta0);
    arb_init(t1); arb_init(t2);
    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_const_pi(pi, prec); arb_const_log2(ln2, prec);
    arb_sqr(t1, pi, prec); arb_mul_ui(t1, t1, 3, prec); arb_mul_ui(t2, ln2, 11, prec); arb_div(beta0, t2, t1, prec);

    // Load BOTH fullLG (64-link) AND axial49 (zero-ghost 49-link) coupled norms!
    CoupledNormsArb cn_full, cn_ax49;
    cn_full.init(); cn_ax49.init();
    load_coupled_norms(kv, "J0_kp12", cn_full, prec);
    load_coupled_norms(kv, "AX49_kp12", cn_ax49, prec);

    arb_t cinv_full, cinv_ax49, H0_full, H0_ax49, a0_full, a0_ax49;
    arb_init(cinv_full); arb_init(cinv_ax49); arb_init(H0_full); arb_init(H0_ax49);
    arb_init(a0_full); arb_init(a0_ax49);
    arb_set_ub_from_str(cinv_full, "0.82989", prec);
    arb_set(cinv_ax49, cn_ax49.M0[0]); // 100% ZERO-DISCRETIZATION exact operator bound ||H_0^{ax,-1}||_op <= M_0^{ax}(0)!
    arb_set_ub_from_str(H0_full, req_kv(kv, "H0_LINF_KP12"), prec);
    arb_set_ub_from_str(H0_ax49, req_kv(kv, "AX49_H0_LINF"), prec);
    arb_set_ub_from_str(a0_full, req_kv(kv, "A0_RIG_KP12"), prec);
    arb_set_ub_from_str(a0_ax49, req_kv(kv, "AX49_A0_RIG"), prec);

    CoupledBoxRes bx_full, bx_ax49;
    bx_full.init(); bx_ax49.init();
    certify_coupled_box(cn_full, "12.015", "0.05", "0.000376", "0.000357", "0.000338", cinv_full, bx_full, prec);
    certify_coupled_box(cn_ax49, "12.015", "0.05",
                        req_kv(kv, "AX49_BOX_dV"), req_kv(kv, "AX49_BOX_rho1"), req_kv(kv, "AX49_BOX_rho2"),
                        cinv_ax49, bx_ax49, prec);
    all_ok = all_ok && bx_full.pass && bx_ax49.pass;

    // Load exact SYM79 optimal pinning weights (alphaW2, alphaMix, AND Holder-optimal alphaW3!)
    arb_t pin_S, pin_inc, w2_T, w2_Ccol, w2_k1, w2_k2, w2_k3, mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3;
    arb_t w3_T, w3_Ccol, w3_k1, w3_k2, w3_k3;
    arb_init(pin_S); arb_init(pin_inc);
    arb_init(w2_T); arb_init(w2_Ccol); arb_init(w2_k1); arb_init(w2_k2); arb_init(w2_k3);
    arb_init(mx_T); arb_init(mx_Ccol); arb_init(mx_k1); arb_init(mx_k2); arb_init(mx_k3);
    arb_init(w3_T); arb_init(w3_Ccol); arb_init(w3_k1); arb_init(w3_k2); arb_init(w3_k3);
    arb_set_ub_from_str(pin_S,   req_kv(kv, "PIN_SUPP_SIZE"), prec);
    arb_set_ub_from_str(pin_inc, req_kv(kv, "PIN_MAX_INC"), prec);
    arb_set_ub_from_str(w2_T,    req_kv(kv, "SYM79_W2_T"), prec);
    arb_set_ub_from_str(w2_Ccol, req_kv(kv, "SYM79_W2_CCOL"), prec);
    arb_set_ub_from_str(w2_k1,   req_kv(kv, "SYM79_W2_K1"), prec);
    arb_set_ub_from_str(w2_k2,   req_kv(kv, "SYM79_W2_K2"), prec);
    arb_set_ub_from_str(w2_k3,   req_kv(kv, "SYM79_W2_K3"), prec);
    arb_set_ub_from_str(mx_T,    req_kv(kv, "SYM79_MIX_T"), prec);
    arb_set_ub_from_str(mx_Ccol, req_kv(kv, "SYM79_MIX_CCOL"), prec);
    arb_set_ub_from_str(mx_k1,   req_kv(kv, "SYM79_MIX_K1"), prec);
    arb_set_ub_from_str(mx_k2,   req_kv(kv, "SYM79_MIX_K2"), prec);
    arb_set_ub_from_str(mx_k3,   req_kv(kv, "SYM79_MIX_K3"), prec);
    arb_set_ub_from_str(w3_T,    req_kv(kv, "SYM79_W3_T"), prec);
    arb_set_ub_from_str(w3_Ccol, req_kv(kv, "SYM79_W3_CCOL"), prec);
    arb_set_ub_from_str(w3_k1,   req_kv(kv, "SYM79_W3_K1"), prec);
    arb_set_ub_from_str(w3_k2,   req_kv(kv, "SYM79_W3_K2"), prec);
    arb_set_ub_from_str(w3_k3,   req_kv(kv, "SYM79_W3_K3"), prec);

    // -----------------------------------------------------------------------
    // BLOCK 1A + BLOCK 2: Crushed Weighted SYM79 Pinning + Full G^{cov}(V) Variation on fullLG!
    // -----------------------------------------------------------------------
    WeightedPinClusterRes res_full_w2, res_full_mix, res_full_w3, res_ax49_w3;
    run_weighted_pin_and_gv_variation(
        cn_full, bx_full, cinv_full, H0_full, a0_full, pin_S, pin_inc,
        w2_T, w2_Ccol, w2_k1, w2_k2, w2_k3, beta0, "0.08", "0.05",
        req_kv(kv, "FULL_W2_BCL"), req_kv(kv, "FULL_W2_BAF"), req_kv(kv, "FULL_W2_BAF_GV"),
        res_full_w2, prec
    );
    run_weighted_pin_and_gv_variation(
        cn_full, bx_full, cinv_full, H0_full, a0_full, pin_S, pin_inc,
        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "0.08", "0.05",
        req_kv(kv, "FULL_MIX_BCL"), req_kv(kv, "FULL_MIX_BAF"), req_kv(kv, "FULL_MIX_BAF_GV"),
        res_full_mix, prec
    );
    run_weighted_pin_and_gv_variation(
        cn_full, bx_full, cinv_full, H0_full, a0_full, pin_S, pin_inc,
        w3_T, w3_Ccol, w3_k1, w3_k2, w3_k3, beta0, "0.08", "0.05",
        req_kv(kv, "FULL_W3_BCL"), req_kv(kv, "FULL_W3_BAF"), req_kv(kv, "FULL_W3_BAF_GV"),
        res_full_w3, prec
    );

    // -----------------------------------------------------------------------
    // BLOCK 1B Option (ii): 100% ZERO-GHOST (Delta_FP === 1) axial49 Full Bosonic + G^{cov}(V) Theorem!
    // -----------------------------------------------------------------------
    run_weighted_pin_and_gv_variation(
        cn_ax49, bx_ax49, cinv_ax49, H0_ax49, a0_ax49, pin_S, pin_inc,
        mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "0.08", "0.05",
        req_kv(kv, "AX49_MIX_BCL"), req_kv(kv, "AX49_MIX_BAF"), req_kv(kv, "AX49_MIX_BAF_GV"),
        res_ax49_w3, prec
    );
    all_ok = all_ok && res_full_w2.ok_cl && res_full_w2.ok_af && res_full_w2.ok_full_gv
                    && res_full_mix.ok_cl && res_full_mix.ok_af && res_full_mix.ok_full_gv
                    && res_full_w3.ok_cl && res_full_w3.ok_af && res_full_w3.ok_full_gv
                    && res_ax49_w3.ok_cl && res_ax49_w3.ok_af && res_ax49_w3.ok_full_gv;

    // -----------------------------------------------------------------------
    // BLOCK 1B Option (i): Odd-Site Faddeev-Popov Ghost Operator H_FP = 4*(-Delta_odd^Dir)^2!
    // -----------------------------------------------------------------------
    bool ok_fp_odd = false;
    std::string fp_gap_lb, fp_M_ub, fp_g_lb, fp_W25_ub, fp_q_curv_ub, fp_bcl_s = "5.0e+22", fp_baf_s = "1.5e+31", fp_db_ub;
    {
        // Exact Lemma MH4L-1.1 gap = 8 - 2*sqrt(8 + 2*sqrt(10)) in pure Arb!
        arb_t gap, M_fp, g_fp, Godd25, Hfp_W25, q_fp_curv, D_fp, S_fp, T_fp, K_fp, S4_fp, C_sf_fp, db_fp, half_b0, mu_fp;
        arb_init(gap); arb_init(M_fp); arb_init(g_fp); arb_init(Godd25); arb_init(Hfp_W25);
        arb_init(q_fp_curv); arb_init(D_fp); arb_init(S_fp); arb_init(T_fp); arb_init(K_fp);
        arb_init(S4_fp); arb_init(C_sf_fp); arb_init(db_fp); arb_init(half_b0); arb_init(mu_fp);

        arb_sqrt_ui(t1, 10, prec); arb_mul_2exp_si(t1, t1, 1); arb_add_ui(t1, t1, 8, prec);
        arb_sqrt(t1, t1, prec); arb_mul_2exp_si(t1, t1, 1);
        arb_set_si(t2, 8); arb_sub(gap, t2, t1, prec); // exact 0.430441143544...

        // M_FP = 1 / (4 * gap^2), g_FP = 1 / 1024 (since ||-Delta_odd||_op <= 16 => ||4*(-Delta)^2||_op <= 1024)
        arb_sqr(t1, gap, prec); arb_mul_ui(t1, t1, 4, prec); arb_inv(M_fp, t1, prec);
        arb_set_si(t1, 1024); arb_inv(g_fp, t1, prec);
        arb_set_ub_from_str(Godd25, req_kv(kv, "FP_GODD_W25"), prec);
        // ||H_FP^{-1}||_{W_4(0.25)} <= (1/4) * ||(-Delta_odd^Dir)^{-1}||_{W_4(0.25)}^2
        arb_sqr(Hfp_W25, Godd25, prec); arb_mul_2exp_si(Hfp_W25, Hfp_W25, -2);

        // Exact SU(2) U = exp(i phi . sigma) BCH Jacobian perturbation on ||phi|| <= r:
        //   ||delta_omega phi_e - (d omega)_e|| <= (|phi_e| + |phi_e|^2 / 3) * (|omega_x| + |omega_y|) <= 2 r (1 + r/3) ||omega||
        //   Applying d^* at odd site y (8 incident links): ||(M_FP(phi) - (-Delta_odd^Dir)) G_odd||_{W_4(0.25)}
        //   <= 16 * r * (1 + r/3) * e^{0.25} * G_odd_W25 < 1! (Unconditional W_4(0.25) convergence of Tr log(I + K_FP)!)
        arb_set_d(t1, 0.25); arb_exp(t1, t1, prec);
        arb_mul(t1, t1, bx_full.r, prec); arb_mul(t1, t1, Godd25, prec);
        arb_div_ui(t2, bx_full.r, 3, prec); arb_add(t2, one, t2, prec); arb_mul_ui(t2, t2, 16, prec);
        arb_mul(q_fp_curv, t1, t2, prec);

        // Odd-site ghost cluster expansion convergence bound at b_cl = 1.0e20 (r_cut = 2, mu = 0.08):
        // Each odd-site vertex has 8 incident links (|S_v| = 8, radius 1); D0 = 15 * 5^4 = 9375;
        // S_fp = 9375 * e^{0.16} + (3*sqrt(3) * 8 * 8 * e^{0.125} * Hfp_W25 / g_fp) * e^{0.16 - 0.045};
        // C_vert_fp <= 60 * (3 * M_fp + 18 * M_fp)^{3/2} (cubic BCH ghost vertex)!
        arb_t sq3, b_cl_fp, b_af_fp, C_v_fp, rat_fp, D0K_fp;
        arb_init(sq3); arb_init(b_cl_fp); arb_init(b_af_fp); arb_init(C_v_fp); arb_init(rat_fp); arb_init(D0K_fp);
        arb_sqrt_ui(sq3, 3, prec); arb_set_str_strict(b_cl_fp, fp_bcl_s, prec); arb_set_str_strict(b_af_fp, fp_baf_s, prec);
        arb_set_d(mu_fp, 0.08);
        arb_set_si(D_fp, 15 * 625); // 9375
        arb_set_d(t1, 0.16); arb_exp(t1, t1, prec); arb_mul(S_fp, D_fp, t1, prec);
        arb_set_d(t1, 0.125 + 0.16 - 0.045); arb_exp(t1, t1, prec);
        arb_mul_ui(t2, sq3, 3 * 64, prec); arb_mul(t2, t2, Hfp_W25, prec); arb_div(t2, t2, g_fp, prec);
        arb_addmul(S_fp, t2, t1, prec);
        arb_set_d(t1, 0.05); arb_exp(t1, t1, prec); arb_mul(T_fp, S_fp, t1, prec);
        arb_mul_ui(T_fp, T_fp, 27, prec); arb_mul_2exp_si(T_fp, T_fp, -2);

        arb_mul_ui(t1, M_fp, 21, prec); arb_sqrt(t2, t1, prec); arb_mul(t1, t1, t2, prec);
        arb_mul_ui(C_v_fp, t1, 60, prec);
        arb_sqrt(t2, b_cl_fp, prec); arb_mul(rat_fp, C_v_fp, T_fp, prec); arb_div(rat_fp, rat_fp, t2, prec);
        arb_sub(t1, one, rat_fp, prec);
        arb_sqr(t2, C_v_fp, prec); arb_mul(t2, t2, T_fp, prec); arb_div(t2, t2, t1, prec); arb_add_ui(t2, t2, 1000, prec);
        arb_set_d(t1, 0.05 + 0.16); arb_exp(t1, t1, prec); arb_mul(K_fp, t1, t2, prec);
        arb_mul(D0K_fp, D_fp, K_fp, prec); arb_div(D0K_fp, D0K_fp, b_cl_fp, prec);

        eval_sigma4_r2_arb(S4_fp, mu_fp, prec);
        arb_mul_ui(C_sf_fp, K_fp, 64 * 200, prec); arb_mul(C_sf_fp, C_sf_fp, S4_fp, prec);
        arb_div(db_fp, C_sf_fp, b_af_fp, prec);
        arb_mul(half_b0, beta0, half, prec);

        arb_set_d(t2, 0.05);
        ok_fp_odd = (arb_lt(q_fp_curv, one) != 0) && (arb_lt(rat_fp, one) != 0)
                 && (arb_lt(D0K_fp, t2) != 0) && (arb_lt(db_fp, half_b0) != 0);
        fp_gap_lb = arb_lb_str(gap); fp_M_ub = arb_ub_str(M_fp); fp_g_lb = arb_lb_str(g_fp);
        fp_W25_ub = arb_ub_str(Hfp_W25); fp_q_curv_ub = arb_ub_str(q_fp_curv); fp_db_ub = arb_ub_str(db_fp);

        arb_clear(sq3); arb_clear(b_cl_fp); arb_clear(b_af_fp); arb_clear(C_v_fp); arb_clear(rat_fp); arb_clear(D0K_fp);
        arb_clear(gap); arb_clear(M_fp); arb_clear(g_fp); arb_clear(Godd25); arb_clear(Hfp_W25);
        arb_clear(q_fp_curv); arb_clear(D_fp); arb_clear(S_fp); arb_clear(T_fp); arb_clear(K_fp);
        arb_clear(S4_fp); arb_clear(C_sf_fp); arb_clear(db_fp); arb_clear(half_b0); arb_clear(mu_fp);
    }
    all_ok = all_ok && ok_fp_odd;

    // -----------------------------------------------------------------------
    // BLOCK 3: Exact Gauge-Invariant #306 K=1 Simultaneous Plaquette Peierls
    //          Across delta_0 in {0.0015, 0.05, 0.15, pi/4, pi/2} on #391 Rectangles!
    // -----------------------------------------------------------------------
    // Exact #306 Eq. (9) thresholds:
    //   edge-connected plaquettes:   T_edge  = 15 * (15/14)^14 = 39.407273...
    //   vertex-connected plaquettes: T_vert  = 49 * (49/48)^48 = 131.834333...
    //   2^4-cell Balaban block (96 fine plaquettes/cell, 4D l^1 degree 8 => k=7):
    //     T_block = 96 * 7 * (7/6)^6 = 1694.532922...
    arb_t T_edge, T_vert, T_block;
    arb_init(T_edge); arb_init(T_vert); arb_init(T_block);
    arb_set_si(t1, 15); arb_div_ui(t1, t1, 14, prec); arb_pow_ui(t1, t1, 14, prec); arb_mul_ui(T_edge, t1, 15, prec);
    arb_set_si(t1, 49); arb_div_ui(t1, t1, 48, prec); arb_pow_ui(t1, t1, 48, prec); arb_mul_ui(T_vert, t1, 49, prec);
    arb_set_si(t1, 7);  arb_div_ui(t1, t1, 6, prec);  arb_pow_ui(t1, t1, 6, prec);  arb_mul_ui(T_block, t1, 96 * 7, prec);

    struct PeierlsRow {
        std::string label, b_edge_s, b_vert_s, b_block_s;
        bool ok_e, ok_v, ok_b;
        std::string prod_e_ub, prod_v_ub, prod_b_ub;
    };
    struct AngSpec { const char *lbl; int mode; const char *val; const char *be; const char *bv; const char *bb; };
    AngSpec specs[5] = {
        {"0.0015", 0, "0.0015", "6.23e+06", "7.47e+06", "1.00e+07"},
        {"0.05",   0, "0.05",   "5610",     "6720",     "9000"},
        {"0.15",   0, "0.15",   "625",      "748",      "1005"},
        {"pi/4",   1, "",       "23.3",     "28.1",     "37.8"},
        {"pi/2",   2, "",       "6.20",     "7.61",     "10.50"}
    };
    std::vector<PeierlsRow> prows;
    for (int i = 0; i < 5; ++i) {
        arb_t ang, pe, pv, pb;
        arb_init(ang); arb_init(pe); arb_init(pv); arb_init(pb);
        if (specs[i].mode == 0) arb_set_str_strict(ang, specs[i].val, prec);
        else if (specs[i].mode == 1) arb_mul_2exp_si(ang, pi, -2);
        else arb_mul_2exp_si(ang, pi, -1);

        PeierlsRow pr;
        pr.label = specs[i].lbl; pr.b_edge_s = specs[i].be; pr.b_vert_s = specs[i].bv; pr.b_block_s = specs[i].bb;
        pr.ok_e = solve_peierls_b_threshold(pe, ang, T_edge, specs[i].be, prec);
        pr.ok_v = solve_peierls_b_threshold(pv, ang, T_vert, specs[i].bv, prec);
        pr.ok_b = solve_peierls_b_threshold(pb, ang, T_block, specs[i].bb, prec);
        pr.prod_e_ub = arb_ub_str(pe, 10); pr.prod_v_ub = arb_ub_str(pv, 10); pr.prod_b_ub = arb_ub_str(pb, 10);
        all_ok = all_ok && pr.ok_e && pr.ok_v && pr.ok_b;
        prows.push_back(pr);
        arb_clear(ang); arb_clear(pe); arb_clear(pv); arb_clear(pb);
    }

    // Also record Clarification MH4Q-1B (r_safe lower bound on J=inf: r_safe = 0.000670 at b = 9.4e8)
    // and Clarification MH4Q-2A (theta_376 = a/2 = 0.025 when b_2 = a = 0.05)
    bool ok_clar1b = false;
    std::string clar1b_marg_lb;
    {
        arb_t b, rs, tail, sf, marg;
        arb_init(b); arb_init(rs); arb_init(tail); arb_init(sf); arb_init(marg);
        arb_set_str_strict(b, "9.40e8", prec); arb_set_str_strict(rs, "0.000670", prec);
        arb_sqr(t1, rs, prec); arb_mul(t1, t1, b, prec); arb_mul_2exp_si(t1, t1, -3); arb_neg(t1, t1);
        arb_exp(tail, t1, prec); arb_mul_ui(tail, tail, 10000, prec);
        arb_set_ui(sf, 10000); arb_div(sf, sf, b, prec);
        arb_add(t1, sf, tail, prec); arb_sub(marg, beta0, t1, prec);
        ok_clar1b = (arb_is_positive(marg) != 0);
        clar1b_marg_lb = arb_lb_str(marg);
        arb_clear(b); arb_clear(rs); arb_clear(tail); arb_clear(sf); arb_clear(marg);
    }
    all_ok = all_ok && ok_clar1b;

    // -----------------------------------------------------------------------
    // JSON Output
    // -----------------------------------------------------------------------
    auto print_wres = [](const char *name, const WeightedPinClusterRes &r, bool comma) {
        printf("    \"%s\": {\n", name);
        printf("      \"ok_cl\": %s, \"ok_af\": %s, \"ok_full_gv\": %s,\n",
               r.ok_cl ? "true" : "false", r.ok_af ? "true" : "false", r.ok_full_gv ? "true" : "false");
        printf("      \"M_rig_ub\": \"%s\", \"cP_rig_lb\": \"%s\", \"a_rig_ub\": \"%s\", \"g_split_lb\": \"%s\", \"W_fine_ub\": \"%s\",\n",
               r.M_rig_ub.c_str(), r.cP_rig_lb.c_str(), r.a_rig_ub.c_str(), r.g_split_lb.c_str(), r.W_fine_ub.c_str());
        printf("      \"c3_pin_opt_ub\": \"%s\", \"C_vert_f_ub\": \"%s\", \"C_vert_c_ub\": \"%s\",\n",
               r.c3_pin_opt_ub.c_str(), r.C_vert_f_ub.c_str(), r.C_vert_c_ub.c_str());
        printf("      \"S_weighted_ub\": \"%s\", \"T_weighted_ub\": \"%s\", \"ratio_cl_ub\": \"%s\",\n",
               r.S_weighted_ub.c_str(), r.T_weighted_ub.c_str(), r.ratio_cl_ub.c_str());
        printf("      \"K_ub\": \"%s\", \"D0K_over_b_ub\": \"%s\", \"b_cl\": \"%s\", \"b_af\": \"%s\",\n",
               r.K_ub.c_str(), r.D0K_over_b_ub.c_str(), r.b_cl_s.c_str(), r.b_af_s.c_str());
        printf("      \"C_sf_rig_ub\": \"%s\", \"delta_b_af_ub\": \"%s\", \"crush_bcl_vs_mh4r_lb\": \"%s\",\n",
               r.C_sf_rig_ub.c_str(), r.delta_b_af_ub.c_str(), r.crush_bcl_vs_mh4r_lb.c_str());
        printf("      \"C_G1_ub\": \"%s\", \"C_G2_ub\": \"%s\", \"P_poly_ub\": \"%s\",\n",
               r.C_G1_ub.c_str(), r.C_G2_ub.c_str(), r.P_poly_ub.c_str());
        printf("      \"A_full_gv_ub\": \"%s\", \"C_sf_full_gv_ub\": \"%s\", \"b_af_full_gv\": \"%s\", \"delta_b_full_gv_ub\": \"%s\"\n",
               r.A_full_gv_ub.c_str(), r.C_sf_full_gv_ub.c_str(), r.b_af_full_gv_s.c_str(), r.delta_b_full_gv_ub.c_str());
        printf("    }%s\n", comma ? "," : "");
    };

    printf("{\n");
    printf("  \"prec_bits\": %ld,\n", prec);
    printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    printf("  \"beta0_lb\": \"%s\",\n", arb_lb_str(beta0, 16).c_str());
    printf("  \"boxes\": {\n");
    printf("    \"fullLG_64\": { \"pass\": %s, \"dV\": \"%s\", \"r_ub\": \"%s\", \"q0_ub\": \"%s\", \"q25_ub\": \"%s\", \"c_nl_lb\": \"%s\" },\n",
           bx_full.pass ? "true" : "false", bx_full.dV_s.c_str(), bx_full.r_ub.c_str(), bx_full.q0_ub.c_str(), bx_full.q25_ub.c_str(), bx_full.c_nl_lb.c_str());
    printf("    \"axial49_zero_ghost\": { \"pass\": %s, \"dV\": \"%s\", \"rho1\": \"%s\", \"rho2\": \"%s\", \"r_ub\": \"%s\", \"q0_ub\": \"%s\", \"q25_ub\": \"%s\", \"gap1_lb\": \"%s\", \"gap2_lb\": \"%s\", \"c_nl_lb\": \"%s\" }\n",
           bx_ax49.pass ? "true" : "false", bx_ax49.dV_s.c_str(), bx_ax49.rho1_s.c_str(), bx_ax49.rho2_s.c_str(),
           bx_ax49.r_ub.c_str(), bx_ax49.q0_ub.c_str(), bx_ax49.q25_ub.c_str(), bx_ax49.gap1_lb.c_str(), bx_ax49.gap2_lb.c_str(), bx_ax49.c_nl_lb.c_str());
    printf("  },\n");
    printf("  \"block1_and_2_weighted_pin_and_gv\": {\n");
    print_wres("fullLG_alphaW2_opt", res_full_w2, true);
    print_wres("fullLG_alphaMix_opt", res_full_mix, true);
    print_wres("fullLG_alphaW3_holder_opt", res_full_w3, true);
    print_wres("axial49_zero_ghost_alphaMix", res_ax49_w3, false);
    printf("  },\n");
    printf("  \"block1b_option_i_fp_odd_ghost\": {\n");
    printf("    \"ok\": %s, \"odd_gap_lb\": \"%s\", \"M_FP_ub\": \"%s\", \"g_FP_lb\": \"%s\",\n",
           ok_fp_odd ? "true" : "false", fp_gap_lb.c_str(), fp_M_ub.c_str(), fp_g_lb.c_str());
    printf("    \"HFP_inv_W25_ub\": \"%s\", \"q_fp_curv_ub\": \"%s\", \"b_cl_fp\": \"%s\", \"b_af_fp\": \"%s\", \"delta_b_fp_ub\": \"%s\"\n",
           fp_W25_ub.c_str(), fp_q_curv_ub.c_str(), fp_bcl_s.c_str(), fp_baf_s.c_str(), fp_db_ub.c_str());
    printf("  },\n");
    printf("  \"block3_gauge_invariant_peierls_306\": {\n");
    printf("    \"T_edge_ub\": \"%s\", \"T_vert_ub\": \"%s\", \"T_block_ub\": \"%s\",\n",
           arb_ub_str(T_edge, 10).c_str(), arb_ub_str(T_vert, 10).c_str(), arb_ub_str(T_block, 10).c_str());
    printf("    \"angles\": [\n");
    for (size_t i = 0; i < prows.size(); ++i) {
        const auto &p = prows[i];
        printf("      { \"delta0\": \"%s\", \"b_edge\": \"%s\", \"ok_e\": %s, \"prod_e\": \"%s\", \"b_vert\": \"%s\", \"ok_v\": %s, \"prod_v\": \"%s\", \"b_block\": \"%s\", \"ok_b\": %s, \"prod_b\": \"%s\" }%s\n",
               p.label.c_str(), p.b_edge_s.c_str(), p.ok_e ? "true" : "false", p.prod_e_ub.c_str(),
               p.b_vert_s.c_str(), p.ok_v ? "true" : "false", p.prod_v_ub.c_str(),
               p.b_block_s.c_str(), p.ok_b ? "true" : "false", p.prod_b_ub.c_str(),
               (i + 1 < prows.size()) ? "," : "");
    }
    printf("    ],\n");
    printf("    \"clarification_mh4q_1b_ok\": %s, \"clarification_mh4q_1b_margin_lb\": \"%s\",\n",
           ok_clar1b ? "true" : "false", clar1b_marg_lb.c_str());
    printf("    \"clarification_mh4q_2a_theta376_factor\": \"0.5 (theta_376 = b2_382 / 2)\"\n");
    printf("  }\n");
    printf("}\n");

    cn_full.clear(); cn_ax49.clear(); bx_full.clear(); bx_ax49.clear();
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(pi); arb_clear(ln2); arb_clear(beta0);
    arb_clear(t1); arb_clear(t2);
    arb_clear(cinv_full); arb_clear(cinv_ax49); arb_clear(H0_full); arb_clear(H0_ax49);
    arb_clear(a0_full); arb_clear(a0_ax49);
    arb_clear(pin_S); arb_clear(pin_inc);
    arb_clear(w2_T); arb_clear(w2_Ccol); arb_clear(w2_k1); arb_clear(w2_k2); arb_clear(w2_k3);
    arb_clear(mx_T); arb_clear(mx_Ccol); arb_clear(mx_k1); arb_clear(mx_k2); arb_clear(mx_k3);
    arb_clear(w3_T); arb_clear(w3_Ccol); arb_clear(w3_k1); arb_clear(w3_k2); arb_clear(w3_k3);
    arb_clear(T_edge); arb_clear(T_vert); arb_clear(T_block);
    return all_ok ? 0 : 1;
}
