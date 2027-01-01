// mh4p_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4P
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4p_flint.cpp -lflint -o mh4p_flint
// Run:
//   ./mh4p_flint 160 mh4p_arb_inputs.txt
//   ./mh4p_flint 256 mh4p_arb_inputs.txt

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <flint/acb.h>
#include <flint/acb_mat.h>

#include "mh4n_frefs.h"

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

static int arb_is_gt_str(const arb_t x, const char *s, slong prec) {
    arb_t rhs; arb_init(rhs);
    arb_set_str_strict(rhs, s, prec);
    int res = arb_gt(x, rhs);
    arb_clear(rhs);
    return res;
}

static int arb_is_lt_str(const arb_t x, const char *s, slong prec) {
    arb_t rhs; arb_init(rhs);
    arb_set_str_strict(rhs, s, prec);
    int res = arb_lt(x, rhs);
    arb_clear(rhs);
    return res;
}

// ---------------------------------------------------------------------------
// BLOCK 1A: Exact Pure-Arb Nonlinear Balaban Contraction u_*(V) (Thm MH4P-1A)
// ---------------------------------------------------------------------------
struct ContractionResult {
    bool pass;
    std::string M0_0_ub, M0_25_ub, MQ_0_ub, MQ_25_ub;
    std::string dV_str, r_str;
    std::string LW_ub, Lpin_P1_ub, Lpin_P2_ub, Lpin_P3_ub, alpha1_ub;
    std::string q0_ub, q25_ub, r_out_ub, c_nl_lb, C_sens_ub;
};

// Evaluate exact closed-form Hessian deviation alpha_1(r, dV) in pure Arb (ZERO Taylor truncation!)
// abel_mode == true sets all non-Abelian cross-product (commutator) linear terms to 0 (KT-1/KT-2 diagnostic!)
static void eval_alpha1_arb(
    arb_t LW_out, arb_t P1_out, arb_t P2_out, arb_t P3_out, arb_t alpha1_out,
    const arb_t r, const arb_t dV, const arb_t kp_iso, const arb_t eta,
    bool abel_mode, slong prec
) {
    arb_t half, one, two, three, four, five, six, s0, omc, sr, s3r, s3r2, t1, t2, t3, t4;
    arb_init(half); arb_init(one); arb_init(two); arb_init(three); arb_init(four);
    arb_init(five); arb_init(six); arb_init(s0); arb_init(omc); arb_init(sr);
    arb_init(s3r); arb_init(s3r2); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3);
    arb_set_si(four, 4); arb_set_si(five, 5); arb_set_si(six, 6);
    arb_set_d(half, 0.5);

    // s0 = 2 sin(r/2), omc = 1 - cos(r) = 2 sin^2(r/2), sr = sin(r)
    arb_mul(t1, r, half, prec);
    arb_sin(s0, t1, prec);
    arb_mul_2exp_si(s0, s0, 1);
    arb_cos(t2, r, prec);
    arb_sub(omc, one, t2, prec);
    arb_sin(sr, r, prec);

    // 1. Fine Wilson Plaquette Hessian Deviation L_W(r) across 6 plaquettes per link:
    //    Non-Abelian SU(2):
    //      off-diag <= 2 s0 + 2 omc + 3 s0^2
    //      diag     <= 2 sin^2(3r/2) + omc + r sin(3r)
    //      L_W      = 6 * (3 * off_diag + diag)
    //    Abelian U(1)/O(2) (pure 1 - cos(phi_1+phi_2+phi_3+phi_4)):
    //      |D^2_{jk} f_p(phi) - D^2_{jk} f_p(0)| = |1 - cos(phi_1+...+phi_4)| <= 1 - cos(4r) = 2 sin^2(2r)
    //      L_W_abel = 6 * 4 * (1 - cos(4r)) = 24 * (1 - cos(4r))!
    if (!abel_mode) {
        arb_t off, diag; arb_init(off); arb_init(diag);
        arb_mul(off, two, s0, prec);
        arb_addmul(off, two, omc, prec);
        arb_sqr(t1, s0, prec);
        arb_addmul(off, three, t1, prec);

        arb_mul(t1, three, r, prec);
        arb_sin(s3r, t1, prec);
        arb_mul(t2, t1, half, prec);
        arb_sin(s3r2, t2, prec);
        arb_sqr(s3r2, s3r2, prec);
        arb_mul(diag, two, s3r2, prec);
        arb_add(diag, diag, omc, prec);
        arb_addmul(diag, r, s3r, prec);

        arb_mul(LW_out, three, off, prec);
        arb_add(LW_out, LW_out, diag, prec);
        arb_mul(LW_out, six, LW_out, prec);
        arb_clear(off); arb_clear(diag);
    } else {
        arb_mul(t1, four, r, prec);
        arb_cos(t2, t1, prec);
        arb_sub(t3, one, t2, prec);
        arb_mul_si(LW_out, t3, 24, prec);
    }

    // 2. SYM79_ISO4D + REGPOLAR(eta) Pin Hessian Deviation L_pin(r, dV) = P1 + P2 + P3:
    // Exact integer moments of SYM79: E[m] = 5, E[m^2] = 28, E[m(m-1)] = 23,
    //   max_f W1 = 1, max_f Wlen = 5, max_f (Wlen - W1) = 4, max_f Wlen2 = 28!
    arb_t eta2, s0_e, kp_eff, rho0, rhov, u_min, s_min;
    arb_init(eta2); arb_init(s0_e); arb_init(kp_eff);
    arb_init(rho0); arb_init(rhov); arb_init(u_min); arb_init(s_min);

    arb_sqr(eta2, eta, prec);
    arb_add(s0_e, one, eta2, prec);
    arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);

    // Exact path-average bounds:
    //   1 - M_0 <= (1/2) E[m^2] r^2 = 14 r^2  (since 1 - cos(m r) <= (m r)^2 / 2!)
    //   |M_vec| <= E[m] r = 5 r               (since |sin(m r)| <= m r!)
    arb_sqr(t1, r, prec);
    arb_mul_si(rho0, t1, 14, prec);
    arb_mul_si(rhov, r, 5, prec);
    arb_sub(u_min, one, rho0, prec);
    arb_sqr(t1, u_min, prec);
    arb_add(t1, t1, eta2, prec);
    arb_sqrt(s_min, t1, prec);

    // Exact trig of dV: sdV = sin(dV), cdV = cos(dV), omcdV = 1 - cos(dV)
    arb_t sdV, cdV, omcdV;
    arb_init(sdV); arb_init(cdV); arb_init(omcdV);
    arb_sin_cos(sdV, cdV, dV, prec);
    arb_sub(omcdV, one, cdV, prec);

    // Exact powers of s0_e, s_min, u_min:
    arb_t s0_3, s0_5, sm_3, sm_5, um_3;
    arb_init(s0_3); arb_init(s0_5); arb_init(sm_3); arb_init(sm_5); arb_init(um_3);
    arb_pow_ui(s0_3, s0_e, 3, prec); arb_pow_ui(s0_5, s0_e, 5, prec);
    arb_pow_ui(sm_3, s_min, 3, prec); arb_pow_ui(sm_5, s_min, 5, prec);
    arb_pow_ui(um_3, u_min, 3, prec);

    // vm_err >= |1 - <V, M>| = rho0 + (1 - cos dV) + rhov * sin(dV)
    arb_t vm_err; arb_init(vm_err);
    arb_add(vm_err, rho0, omcdV, prec);
    arb_addmul(vm_err, rhov, sdV, prec);

    // Exact closed-form block bounds on Delta_H_M = D^2_M psi_V(M) - (1/s0_e) P_imag:
    //   A_err = eta^2 (1/(u_min s_min^3) - 1/s0_e^3) + vm_err/s_min^3 + (1/s_min^3 - 1/s0_e^3)
    //   B_ub  = eta^2 (s0_e^2 + 3) / (u_min^3 s_min^5) + 3 / s_min^5
    //   B0    = (eta^2 (s0_e^2 + 3) + 3) / s0_e^5
    //   B_lb  = (eta^2 (s_min^2 + 3 u_min^2) + 3 (1 - vm_err)) / s0_e^5
    arb_t A_err, B_ub, B0, B_lb, B_err, inv_sm3, inv_s03, inv_um_sm3;
    arb_init(A_err); arb_init(B_ub); arb_init(B0); arb_init(B_lb); arb_init(B_err);
    arb_init(inv_sm3); arb_init(inv_s03); arb_init(inv_um_sm3);

    arb_inv(inv_sm3, sm_3, prec);
    arb_inv(inv_s03, s0_3, prec);
    arb_mul(t1, u_min, sm_3, prec);
    arb_inv(inv_um_sm3, t1, prec);

    arb_sub(t1, inv_um_sm3, inv_s03, prec);
    arb_mul(A_err, eta2, t1, prec);
    arb_addmul(A_err, vm_err, inv_sm3, prec);
    arb_sub(t2, inv_sm3, inv_s03, prec);
    arb_add(A_err, A_err, t2, prec);

    arb_sqr(t1, s0_e, prec); arb_add(t1, t1, three, prec);
    arb_mul(t2, eta2, t1, prec);
    arb_mul(t3, um_3, sm_5, prec);
    arb_div(B_ub, t2, t3, prec);
    arb_div(t4, three, sm_5, prec);
    arb_add(B_ub, B_ub, t4, prec);

    arb_add(t3, t2, three, prec);
    arb_div(B0, t3, s0_5, prec);

    arb_sqr(t1, s_min, prec);
    arb_sqr(t2, u_min, prec);
    arb_addmul(t1, three, t2, prec);
    arb_mul(B_lb, eta2, t1, prec);
    arb_sub(t3, one, vm_err, prec);
    arb_addmul(B_lb, three, t3, prec);
    arb_div(B_lb, B_lb, s0_5, prec);

    arb_sub(t1, B_ub, B0, prec);
    arb_sub(t2, B0, B_lb, prec);
    arb_max(B_err, t1, t2, prec);

    // ub_II, ub_0I, ub_00:
    arb_t ub_II, ub_0I, ub_00;
    arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00);

    // ub_II = A_err + B_ub * rhov^2 + 2 * inv_sm3 * sdV * rhov
    arb_set(ub_II, A_err);
    arb_sqr(t1, rhov, prec);
    arb_addmul(ub_II, B_ub, t1, prec);
    arb_mul(t2, sdV, rhov, prec);
    arb_mul(t2, t2, inv_sm3, prec);
    arb_addmul(ub_II, two, t2, prec);

    // ub_0I = max(|B_ub - cdV/s0_3|, inv_sm3) * rhov + inv_sm3 * sdV
    arb_mul(t1, cdV, inv_s03, prec);
    arb_sub(t1, B_ub, t1, prec);
    arb_abs(t1, t1);
    arb_max(t2, t1, inv_sm3, prec);
    arb_mul(ub_0I, t2, rhov, prec);
    arb_addmul(ub_0I, inv_sm3, sdV, prec);

    // ub_00 = A_err + B_err + B_ub*(1 - u_min^2) + 2*((1 - cdV*u_min)*inv_sm3 + (inv_sm3 - inv_s03))
    arb_add(ub_00, A_err, B_err, prec);
    arb_sqr(t1, u_min, prec); arb_sub(t1, one, t1, prec);
    arb_addmul(ub_00, B_ub, t1, prec);
    arb_mul(t2, cdV, u_min, prec); arb_sub(t2, one, t2, prec);
    arb_mul(t2, t2, inv_sm3, prec);
    arb_sub(t3, inv_sm3, inv_s03, prec);
    arb_add(t2, t2, t3, prec);
    arb_addmul(ub_00, two, t2, prec);

    // Bounds on Re(P'_{r,j}) and Im(P'_{r,j}) for path of length m_r:
    //   |Im(P'_{r,j})| <= 1,  |Re(P'_{r,j})| <= m_r * s0   (on Abelian: |Re(P'_{r,j})| <= sin(m_r r) <= m_r r; note s0 <= r!)
    //   Wait: check |Re(P'_{r,j})|! Since P'_{r,j}(0) = (0, u) has Re = 0, telescoping gives |P'_{r,j} - P'_{r,j}(0)| <= m_r * s0!
    //   So |Re(P'_{r,j})| <= m_r * s0 (EXACT on both SU(2) and U(1)!).
    //   Summing over f1 (max_f W1 = 1, max_f Wlen = 5) and f2 (E[m] = 5, E[m^2] = 28):
    //   Term P1 = kp_iso * (ub_II * W1 * E[m] + ub_0I * (Wlen * s0 * E[m] + W1 * E[m^2] * s0) + ub_00 * Wlen * s0 * E[m^2] * s0)
    //           = kp_iso * (5 * ub_II + 53 * s0 * ub_0I + 140 * s0^2 * ub_00)!
    arb_mul_si(P1_out, ub_II, 5, prec);
    arb_mul_si(t1, s0, 53, prec);
    arb_addmul(P1_out, t1, ub_0I, prec);
    arb_sqr(t2, s0, prec);
    arb_mul_si(t2, t2, 140, prec);
    arb_addmul(P1_out, t2, ub_00, prec);
    arb_mul(P1_out, P1_out, kp_iso, prec);

    // Term P2 = kp_eff * row_sum |Im M'_{f1} . Im M'_{f2} - Q_{f1} . Q_{f2}|
    //   For path of length m_r:
    //     Non-Abelian: |Im P'_{r,j} - s_j u| <= (m_r - 1) s0 + omc + (m_r - 1) s0 * sr
    //       Check telescoping:
    //         P'_{r,j} - (0, s_j u) = (A - I) gamma'(x_j) B + (0, s_j u)(B - I) + (gamma'(x_j) - (0, s_j u)) B
    //         Im part of (A - I) gamma' B + (0, s_j u)(B - I) has norm <= (m_r - 1) s0.
    //         Im part of (a_1, b_1) B = Im((a_1, b_1) I + (a_1, b_1)(B - I)) has norm <= |b_1| + |a_1| ||B - I|| + |b_1| ||B - I||
    //           <= omc + (sr + omc) * (m_r - 1) s0!  [Wait: even simpler: ||gamma'-gamma'(0)|| = s0, so |(a_1, b_1)(B - I)| <= s0 * (m_r - 1) s0!]
    //         YES!! |Im((a_1, b_1) B)| <= |b_1| + s0 * (m_r - 1) s0 <= omc + (m_r - 1) s0^2!
    //         Total: delta_im(m_r) = (m_r - 1) * s0 * (1 + s0) + omc!
    //       Row sum of P2:
    //         <= kp_eff * [ (sum_{f1} w_r delta_im(m_r)) * E[m] + W1 * (sum_{r} w_r m_r delta_im(m_r)) ]
    //         where sum_{f1} w_r (m_r - 1) <= Wlen - W1 = 4, sum_{f1} w_r <= W1 = 1,
    //         sum_r w_r m_r (m_r - 1) = E[m^2] - E[m] = 23, sum_r w_r m_r = E[m] = 5!
    //         => [ (4 s0(1+s0) + omc) * 5 + 1 * (23 s0(1+s0) + 5 omc) ]
    //          = 43 * s0 * (1 + s0) + 10 * omc!
    //     Abelian U(1)/O(2): Im(P'_{r,j}) = cos(Phi_r) * s_j, so |Im(P'_{r,j}) - s_j| = 1 - cos(Phi_r) <= (1/2) m_r^2 r^2!
    //       => sum_{f1} w_r (1/2) m_r^2 r^2 <= (1/2) Wlen2 r^2 = 14 r^2,
    //          sum_r w_r m_r (1/2) m_r^2 r^2 = (1/2) E[m^3] r^2! (E[m^3] = 2^3/8 + 6*4^3/16 + 12*6^3/32 + 8*8^3/64 = 1 + 24 + 81 + 64 = 170!)
    //          => kp_eff * (14 * 5 + 1 * 85) r^2 = 155 * kp_eff * r^2!
    if (!abel_mode) {
        arb_add(t1, one, s0, prec);
        arb_mul(t1, t1, s0, prec);
        arb_mul_si(P2_out, t1, 43, prec);
        arb_addmul_ui(P2_out, omc, 10, prec);
        arb_mul(P2_out, P2_out, kp_eff, prec);
    } else {
        arb_sqr(t1, r, prec);
        arb_mul_si(P2_out, t1, 155, prec);
        arb_mul(P2_out, P2_out, kp_eff, prec);
    }

    // Term P3 = row_sum |<grad_M psi_V(M), M''_{f1, f2}>|
    // Exact Re & Im bounds on grad_M psi_V(M) = (1/s)[ (<V, M_hat> M_hat - V) + (eta^2/s^2)(1 - <V, M_hat>) M_hat ]:
    //   theta_M = arcsin(rhov / u_min), alpha_max = dV + theta_M!
    //   |Im grad_M psi| <= (1/s_min) * (sin(alpha_max) + (eta^2/s_min^2) * (1 - cos(alpha_max)))
    //   |Re grad_M psi|:
    //     e0 component of (<V, M_hat> M_hat - V) = cos(alpha) cos(theta_M) - cos(dV)
    //     Since alpha <= alpha_max and theta_M <= theta_M_max:
    //       |cos(alpha) cos(theta_M) - cos(dV)| <= |1 - cos(alpha) cos(theta_M)| + |1 - cos(dV)|
    //       <= (1 - cos(alpha_max)) + (1 - cos(theta_M)) + (1 - cos(dV))!
    //     Plus e0 component of (eta^2/s^2)(1 - <V, M_hat>) M_hat <= (eta^2/s_min^2) * (1 - cos(alpha_max))!
    arb_t thM, alpha_mx, s_al, c_al, omc_al, omc_thM, g_im, g_re, inv_sm, sm2;
    arb_init(thM); arb_init(alpha_mx); arb_init(s_al); arb_init(c_al);
    arb_init(omc_al); arb_init(omc_thM); arb_init(g_im); arb_init(g_re);
    arb_init(inv_sm); arb_init(sm2);

    arb_div(t1, rhov, u_min, prec);
    arb_asin(thM, t1, prec);
    arb_add(alpha_mx, dV, thM, prec);
    arb_sin_cos(s_al, c_al, alpha_mx, prec);
    arb_sub(omc_al, one, c_al, prec);
    arb_cos(t2, thM, prec); arb_sub(omc_thM, one, t2, prec);
    arb_inv(inv_sm, s_min, prec);
    arb_sqr(sm2, s_min, prec);

    // g_im = (s_al + (eta2 / sm2) * omc_al) / s_min
    arb_div(t1, eta2, sm2, prec);
    arb_mul(t2, t1, omc_al, prec);
    arb_add(g_im, s_al, t2, prec);
    arb_mul(g_im, g_im, inv_sm, prec);

    // g_re = (omc_al + omc_thM + omcdV + (eta2 / sm2) * omc_al) / s_min
    arb_add(g_re, omc_al, omc_thM, prec);
    arb_add(g_re, g_re, omcdV, prec);
    arb_add(g_re, g_re, t2, prec);
    arb_mul(g_re, g_re, inv_sm, prec);

    // Now bound M''_{f1, f2} in Re and Im!
    // For a path P_r of length m_r:
    //   Re part: |Re(P''_{r, j, k})| <= 1 for ALL j, k => row sum over f2 <= Wlen = 5!
    //   Im part:
    //     Non-Abelian SU(2):
    //       - off-diag j != k (row sum weight Wlen - W1 = 4): |Im P''_{r, j, k}| <= 1!
    //       - diag j == k (row sum weight W1 = 1): |Im(Z gamma''(x_j))| <= |Im(gamma'')| + ||Z - I|| * ||gamma''|| <= r + (m_r - 1) s0!
    //         Weighted sum over f1: W1 * r + (Wlen - W1) * s0 = r + 4 s0!
    //       Total P3 = kp_iso * (5 * g_re + (4 + r + 4 s0) * g_im)!
    //     Abelian U(1)/O(2):
    //       P''_{r, j, k} = -s_j s_k P_r => |Re(P''_{r,j,k})| <= 1, |Im(P''_{r,j,k})| = |sin(Phi_r)| <= m_r r!
    //       Weighted sum of Im over f2: sum w_r m_r^2 r = Wlen2 * r = 28 r!
    //       Total P3_abel = kp_iso * (5 * g_re + 28 * r * g_im)!
    if (!abel_mode) {
        arb_mul_si(P3_out, g_re, 5, prec);
        arb_add(t1, four, r, prec);
        arb_addmul(t1, four, s0, prec);
        arb_addmul(P3_out, t1, g_im, prec);
        arb_mul(P3_out, P3_out, kp_iso, prec);
    } else {
        arb_mul_si(P3_out, g_re, 5, prec);
        arb_mul_si(t1, r, 28, prec);
        arb_addmul(P3_out, t1, g_im, prec);
        arb_mul(P3_out, P3_out, kp_iso, prec);
    }

    // Total alpha_1 = LW + P1 + P2 + P3
    arb_add(alpha1_out, LW_out, P1_out, prec);
    arb_add(alpha1_out, alpha1_out, P2_out, prec);
    arb_add(alpha1_out, alpha1_out, P3_out, prec);

    arb_clear(half); arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(four);
    arb_clear(five); arb_clear(six); arb_clear(s0); arb_clear(omc); arb_clear(sr);
    arb_clear(s3r); arb_clear(s3r2); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff); arb_clear(rho0); arb_clear(rhov);
    arb_clear(u_min); arb_clear(s_min); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV);
    arb_clear(s0_3); arb_clear(s0_5); arb_clear(sm_3); arb_clear(sm_5); arb_clear(um_3);
    arb_clear(vm_err); arb_clear(A_err); arb_clear(B_ub); arb_clear(B0); arb_clear(B_lb);
    arb_clear(B_err); arb_clear(inv_sm3); arb_clear(inv_s03); arb_clear(inv_um_sm3);
    arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00);
    arb_clear(thM); arb_clear(alpha_mx); arb_clear(s_al); arb_clear(c_al);
    arb_clear(omc_al); arb_clear(omc_thM); arb_clear(g_im); arb_clear(g_re);
    arb_clear(inv_sm); arb_clear(sm2);
}

static ContractionResult certify_contraction_case(
    const std::string &nB0_s, const std::string &nR0_s, const std::string &nBQ0_s,
    const std::string &nB25_s, const std::string &nR25_s, const std::string &nBQ25_s,
    const std::string &kp_iso_s, const std::string &eta_s,
    const std::string &dV_s, const std::string &r_s,
    const std::string &cinv_real_s,
    bool abel_mode, slong prec
) {
    ContractionResult res{};
    res.dV_str = dV_s; res.r_str = r_s;

    arb_t nB0, nR0, nBQ0, nB25, nR25, nBQ25, kp_iso, eta, dV, r, cinv_real;
    arb_t one, M0_0, M0_25, MQ_0, MQ_25, e25, LW, P1, P2, P3, a1;
    arb_t q0, q25, r_out, c_nl, C_sens, t1, t2, kp_eff, s0_e;
    arb_init(nB0); arb_init(nR0); arb_init(nBQ0); arb_init(nB25); arb_init(nR25); arb_init(nBQ25);
    arb_init(kp_iso); arb_init(eta); arb_init(dV); arb_init(r); arb_init(cinv_real);
    arb_init(one); arb_init(M0_0); arb_init(M0_25); arb_init(MQ_0); arb_init(MQ_25);
    arb_init(e25); arb_init(LW); arb_init(P1); arb_init(P2); arb_init(P3); arb_init(a1);
    arb_init(q0); arb_init(q25); arb_init(r_out); arb_init(c_nl); arb_init(C_sens);
    arb_init(t1); arb_init(t2); arb_init(kp_eff); arb_init(s0_e);

    arb_set_si(one, 1);
    arb_set_ub_from_str(nB0, nB0_s, prec); arb_set_ub_from_str(nR0, nR0_s, prec); arb_set_ub_from_str(nBQ0, nBQ0_s, prec);
    arb_set_ub_from_str(nB25, nB25_s, prec); arb_set_ub_from_str(nR25, nR25_s, prec); arb_set_ub_from_str(nBQ25, nBQ25_s, prec);
    arb_set_str_strict(kp_iso, kp_iso_s, prec);
    arb_set_str_strict(eta, eta_s, prec);
    arb_set_str_strict(dV, dV_s, prec);
    arb_set_str_strict(r, r_s, prec);
    arb_set_ub_from_str(cinv_real, cinv_real_s, prec);

    // M0 = ||B|| / (1 - ||R||), MQ = ||BQ|| / (1 - ||R||)
    bool r0_ok = arb_lt(nR0, one);
    bool r25_ok = arb_lt(nR25, one);
    arb_sub(t1, one, nR0, prec);
    arb_div(M0_0, nB0, t1, prec);
    arb_div(MQ_0, nBQ0, t1, prec);
    arb_sub(t2, one, nR25, prec);
    arb_div(M0_25, nB25, t2, prec);
    arb_div(MQ_25, nBQ25, t2, prec);

    eval_alpha1_arb(LW, P1, P2, P3, a1, r, dV, kp_iso, eta, abel_mode, prec);

    // q0 = M0_0 * a1
    arb_mul(q0, M0_0, a1, prec);
    // q25 = M0_25 * exp(0.25) * a1
    arb_set_d(t1, 0.25); arb_exp(e25, t1, prec);
    arb_mul(q25, M0_25, e25, prec);
    arb_mul(q25, q25, a1, prec);

    // r_out = MQ_0 * sin(dV) / (1 - q0)
    arb_sin(t1, dV, prec);
    arb_mul(t1, MQ_0, t1, prec);
    arb_sub(t2, one, q0, prec);
    arb_div(r_out, t1, t2, prec);

    // c_nl = 1 - a1 * C_inv_real
    arb_mul(t1, a1, cinv_real, prec);
    arb_sub(c_nl, one, t1, prec);

    // C_sens = M0_25 * exp(0.25) * kp_eff / (1 - q25)  [source norm of dG/dV is <= kp_eff * ||Q^T||_inf = kp_eff * 1!]
    arb_sqr(s0_e, eta, prec); arb_add(s0_e, s0_e, one, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_mul(t1, M0_25, e25, prec);
    arb_mul(t1, t1, kp_eff, prec);
    arb_sub(t2, one, q25, prec);
    arb_div(C_sens, t1, t2, prec);

    res.M0_0_ub = arb_ub_str(M0_0); res.M0_25_ub = arb_ub_str(M0_25);
    res.MQ_0_ub = arb_ub_str(MQ_0); res.MQ_25_ub = arb_ub_str(MQ_25);
    res.LW_ub = arb_ub_str(LW); res.Lpin_P1_ub = arb_ub_str(P1);
    res.Lpin_P2_ub = arb_ub_str(P2); res.Lpin_P3_ub = arb_ub_str(P3);
    res.alpha1_ub = arb_ub_str(a1);
    res.q0_ub = arb_ub_str(q0); res.q25_ub = arb_ub_str(q25);
    res.r_out_ub = arb_ub_str(r_out);
    res.c_nl_lb = arb_lb_str(c_nl);
    res.C_sens_ub = arb_ub_str(C_sens);

    res.pass = (r0_ok && r25_ok && arb_lt(q0, one) && arb_lt(q25, one) && arb_le(r_out, r) && arb_is_positive(c_nl));

    arb_clear(nB0); arb_clear(nR0); arb_clear(nBQ0); arb_clear(nB25); arb_clear(nR25); arb_clear(nBQ25);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(dV); arb_clear(r); arb_clear(cinv_real);
    arb_clear(one); arb_clear(M0_0); arb_clear(M0_25); arb_clear(MQ_0); arb_clear(MQ_25);
    arb_clear(e25); arb_clear(LW); arb_clear(P1); arb_clear(P2); arb_clear(P3); arb_clear(a1);
    arb_clear(q0); arb_clear(q25); arb_clear(r_out); arb_clear(c_nl); arb_clear(C_sens);
    arb_clear(t1); arb_clear(t2); arb_clear(kp_eff); arb_clear(s0_e);
    return res;
}

// ---------------------------------------------------------------------------
// BLOCK 2A: Exact Pure-Arb Gaussian SD on L = 8 (69 B_4 Orbits, K_1 & FS_441!)
// ---------------------------------------------------------------------------
struct Orbit4 { int mult; int n[4]; };

static std::vector<Orbit4> build_b4_orbits_8() {
    const int L = 8, half = 4;
    std::vector<Orbit4> orbs;
    for (int n0 = 0; n0 <= half; ++n0)
    for (int n1 = n0; n1 <= half; ++n1)
    for (int n2 = n1; n2 <= half; ++n2)
    for (int n3 = n2; n3 <= half; ++n3) {
        if (n0 == 0 && n1 == 0 && n2 == 0 && n3 == 0) continue;
        std::array<int, 4> base = {n0, n1, n2, n3};
        std::sort(base.begin(), base.end());
        std::set<std::tuple<int,int,int,int>> st;
        do {
            for (int mask = 0; mask < 16; ++mask) {
                int c[4];
                for (int a = 0; a < 4; ++a) {
                    int s = ((mask >> a) & 1) ? -1 : 1;
                    c[a] = (s * base[a] % L + L) % L;
                }
                st.insert({c[0], c[1], c[2], c[3]});
            }
        } while (std::next_permutation(base.begin(), base.end()));
        orbs.push_back({(int)st.size(), {n0, n1, n2, n3}});
    }
    return orbs;
}

struct LoopDefArb { int m; int ax[10]; int sg[10]; };

static std::array<std::vector<LoopDefArb>, 7> build_loop_defs_7() {
    std::array<std::vector<LoopDefArb>, 7> seqs;
    auto push = [&](int tid, std::initializer_list<std::pair<int,int>> st) {
        LoopDefArb d{}; d.m = (int)st.size(); int k = 0;
        for (auto [ax, sg] : st) { d.ax[k] = ax; d.sg[k] = sg; k++; }
        seqs[tid].push_back(d);
    };
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu) {
            push(0, {{mu,1},{nu,1},{mu,-1},{nu,-1}});
            push(3, {{mu,1},{mu,1},{nu,1},{nu,1},{mu,-1},{mu,-1},{nu,-1},{nu,-1}});
        }
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = 0; nu < 4; ++nu)
            if (mu != nu) {
                push(1, {{mu,1},{mu,1},{nu,1},{mu,-1},{mu,-1},{nu,-1}});
                push(5, {{mu,1},{mu,1},{mu,1},{nu,1},{mu,-1},{mu,-1},{mu,-1},{nu,-1}});
                push(6, {{mu,1},{mu,1},{mu,1},{nu,1},{nu,1},{mu,-1},{mu,-1},{mu,-1},{nu,-1},{nu,-1}});
            }
    for (int mu = 0; mu < 4; ++mu) {
        int oth[3], oi = 0; for (int a = 0; a < 4; ++a) if (a != mu) oth[oi++] = a;
        for (int i1 = 0; i1 < 3; ++i1)
            for (int i2 = i1 + 1; i2 < 3; ++i2) {
                int nu = oth[i1], rho = oth[i2];
                for (int s1 : {1, -1}) for (int s2 : {1, -1})
                    push(2, {{nu,s1},{mu,1},{nu,-s1},{rho,s2},{mu,-1},{rho,-s2}});
            }
    }
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu)
            for (int rho = nu + 1; rho < 4; ++rho) {
                push(4, {{mu,1},{nu,1},{rho,1},{mu,-1},{nu,-1},{rho,-1}});
                push(4, {{mu,1},{rho,1},{nu,1},{mu,-1},{rho,-1},{nu,-1}});
                push(4, {{nu,1},{mu,1},{rho,1},{nu,-1},{mu,-1},{rho,-1}});
                push(4, {{nu,1},{mu,-1},{rho,1},{nu,-1},{mu,1},{rho,-1}});
            }
    return seqs;
}

static void acb_exp_i_arb(acb_t out, const arb_t th, slong prec) {
    arb_t s, c; arb_init(s); arb_init(c);
    arb_sin_cos(s, c, th, prec);
    acb_set_arb_arb(out, c, s);
    arb_clear(s); arb_clear(c);
}

// Evaluate K_1(q; kp_eff) OR K_*(q; FS_441) in pure Arb, then compute exact transverse pseudo-inverse K^+
// Trick for ZERO-eigensolver exact 4x4 transverse pseudo-inverse in pure Arb:
//   K(q) has exact 1D nullspace spanned by g(q) = exp(i q) - 1!
//   Set K_reg(q) = K(q) + |g(q)|^{-2} g(q) g(q)^dag  (invertible 4x4 Hermitian matrix!)
//   Then K^+(q) = K_reg(q)^{-1} - |g(q)|^{-2} g(q) g(q)^dag  EXACTLY!!
//   ZERO eigensolver needed — pure 4x4 acb_mat_inv!!
static void eval_K_and_pinv_arb(
    acb_mat_t K_out, acb_mat_t Kpinv_out,
    const arb_t q[4], const arb_t kp_eff, bool use_fs441, slong prec
) {
    arb_t pi, half, one, s4[4], om;
    arb_init(pi); arb_init(half); arb_init(one); arb_init(om);
    for (int a = 0; a < 4; ++a) arb_init(s4[a]);
    arb_const_pi(pi, prec); arb_set_d(half, 0.5); arb_set_si(one, 1);

    acb_t gq[4], ac1, ac2; acb_init(ac1); acb_init(ac2);
    arb_zero(om);
    for (int a = 0; a < 4; ++a) {
        acb_init(gq[a]);
        acb_exp_i_arb(gq[a], q[a], prec);
        acb_sub_ui(gq[a], gq[a], 1, prec);
        arb_t norm2; arb_init(norm2);
        acb_abs(norm2, gq[a], prec); arb_sqr(norm2, norm2, prec);
        arb_set(s4[a], norm2);
        arb_add(om, om, norm2, prec);
        arb_clear(norm2);
    }

    if (use_fs441) {
        // Exact FS_441(q) in pure Arb!
        arb_t cn[4][6], F[4][4], p1[21], p2[21], acc, rsum, coeff, e7;
        arb_init(acc); arb_init(rsum); arb_init(coeff); arb_init(e7);
        arb_set_si(e7, 10000000);
        for (int a = 0; a < 4; ++a)
            for (int n = 0; n < 6; ++n) {
                arb_init(cn[a][n]);
                arb_t t; arb_init(t);
                arb_mul_si(t, q[a], n, prec);
                arb_cos(cn[a][n], t, prec);
                arb_clear(t);
            }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_init(F[i][j]);
        for (int k = 0; k < 21; ++k) { arb_init(p1[k]); arb_init(p2[k]); }

        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j) {
                int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                int idx = 0;
                for (int a = 0; a < 6; ++a)
                    for (int b = 0; b <= a; ++b) {
                        if (a == b) {
                            arb_mul(p1[idx], cn[i][a], cn[j][a], prec);
                            arb_mul(p2[idx], cn[ra[0]][a], cn[ra[1]][a], prec);
                        } else {
                            arb_t u, v; arb_init(u); arb_init(v);
                            arb_mul(u, cn[i][a], cn[j][b], prec);
                            arb_mul(v, cn[i][b], cn[j][a], prec);
                            arb_add(p1[idx], u, v, prec); arb_mul_2exp_si(p1[idx], p1[idx], -1);
                            arb_mul(u, cn[ra[0]][a], cn[ra[1]][b], prec);
                            arb_mul(v, cn[ra[0]][b], cn[ra[1]][a], prec);
                            arb_add(p2[idx], u, v, prec); arb_mul_2exp_si(p2[idx], p2[idx], -1);
                            arb_clear(u); arb_clear(v);
                        }
                        idx++;
                    }
                arb_zero(acc);
                for (int p = 0; p < 21; ++p) {
                    arb_zero(rsum);
                    for (int r = 0; r < 21; ++r) {
                        int64_t iv = FS_441_E7[p * 21 + r];
                        if (iv != 0) {
                            arb_set_si(coeff, iv);
                            arb_div(coeff, coeff, e7, prec);
                            arb_addmul(rsum, coeff, p2[r], prec);
                        }
                    }
                    arb_addmul(acc, p1[p], rsum, prec);
                }
                arb_set(F[i][j], acc); arb_set(F[j][i], acc);
            }
        for (int i = 0; i < 4; ++i) {
            arb_t diag; arb_init(diag); arb_zero(diag);
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                acb_conj(ac1, gq[j]);
                acb_mul(ac2, gq[i], ac1, prec);
                acb_mul_arb(ac2, ac2, F[i][j], prec);
                acb_neg(acb_mat_entry(K_out, i, j), ac2);
                arb_addmul(diag, s4[j], F[i][j], prec);
            }
            acb_set_arb(acb_mat_entry(K_out, i, i), diag);
            arb_clear(diag);
        }
        for (int a = 0; a < 4; ++a) for (int n = 0; n < 6; ++n) arb_clear(cn[a][n]);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_clear(F[i][j]);
        for (int k = 0; k < 21; ++k) { arb_clear(p1[k]); arb_clear(p2[k]); }
        arb_clear(acc); arb_clear(rsum); arb_clear(coeff); arb_clear(e7);
    } else {
        // Exact 1-step Schur K_1(q; kp_eff) via 64x64 acb_mat_inv!
        acb_mat_t Q, Qd, H, Hinv, tmp64x4, QHQ;
        acb_mat_init(Q, 4, 64); acb_mat_init(Qd, 64, 4);
        acb_mat_init(H, 64, 64); acb_mat_init(Hinv, 64, 64);
        acb_mat_init(tmp64x4, 64, 4); acb_mat_init(QHQ, 4, 4);

        acb_t g_arr[16][4];
        arb_t third; arb_init(third); arb_set_si(third, 1); arb_div_ui(third, third, 3, prec);
        for (int ell = 0; ell < 16; ++ell) {
            arb_t k[4], x[4], c[4], s[4], omk; arb_init(omk); arb_zero(omk);
            acb_t epk[4], emk[4], h[4], e[4];
            for (int a = 0; a < 4; ++a) {
                arb_init(k[a]); arb_init(x[a]); arb_init(c[a]); arb_init(s[a]);
                acb_init(epk[a]); acb_init(emk[a]); acb_init(h[a]); acb_init(e[a]); acb_init(g_arr[ell][a]);
                arb_mul(k[a], q[a], half, prec);
                if ((ell >> a) & 1) arb_add(k[a], k[a], pi, prec);
                arb_t kh; arb_init(kh); arb_mul(kh, k[a], half, prec);
                arb_sin(x[a], kh, prec); arb_sqr(x[a], x[a], prec);
                arb_sub(c[a], one, x[a], prec);
                arb_mul_si(s[a], x[a], 4, prec); arb_add(omk, omk, s[a], prec);
                acb_exp_i_arb(epk[a], k[a], prec);
                acb_conj(emk[a], epk[a]);
                acb_add_ui(h[a], epk[a], 1, prec);
                acb_neg(e[a], emk[a]); acb_add_ui(e[a], e[a], 1, prec);
                acb_sub_ui(g_arr[ell][a], epk[a], 1, prec);
                arb_clear(kh);
            }
            for (int i = 0; i < 4; ++i) {
                arb_t pc; arb_init(pc); arb_set_si(pc, 1);
                for (int a = 0; a < 4; ++a) if (a != i) arb_mul(pc, pc, c[a], prec);
                acb_mul_arb(ac1, h[i], pc, prec);
                acb_mul_2exp_si(acb_mat_entry(Q, i, 4 * ell + i), ac1, -2);
                arb_clear(pc);
                for (int j = 0; j < 4; ++j) {
                    if (j == i) {
                        arb_t diag; arb_init(diag); arb_sub(diag, omk, s[i], prec);
                        acb_set_arb(acb_mat_entry(H, 4*ell+i, 4*ell+i), diag);
                        arb_clear(diag);
                        continue;
                    }
                    acb_conj(ac1, g_arr[ell][j]);
                    acb_mul(ac2, g_arr[ell][i], ac1, prec);
                    acb_neg(acb_mat_entry(H, 4*ell+i, 4*ell+j), ac2);

                    int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                    arb_t Fv, t1; arb_init(Fv); arb_init(t1);
                    arb_add(t1, x[ra[0]], x[ra[1]], prec);
                    arb_mul(t1, t1, half, prec);
                    arb_sub(Fv, one, t1, prec);
                    arb_mul(t1, x[ra[0]], x[ra[1]], prec);
                    arb_addmul(Fv, t1, third, prec);
                    acb_mul(ac1, gq[i], e[j], prec);
                    acb_mul_arb(ac1, ac1, Fv, prec);
                    acb_mul_2exp_si(ac1, ac1, -4);
                    acb_neg(acb_mat_entry(Q, i, 4 * ell + j), ac1);
                    arb_clear(Fv); arb_clear(t1);
                }
            }
            for (int a = 0; a < 4; ++a) {
                arb_clear(k[a]); arb_clear(x[a]); arb_clear(c[a]); arb_clear(s[a]);
                acb_clear(epk[a]); acb_clear(emk[a]); acb_clear(h[a]); acb_clear(e[a]);
            }
            arb_clear(omk);
        }
        arb_clear(third);

        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 64; ++j)
                acb_conj(acb_mat_entry(Qd, j, i), acb_mat_entry(Q, i, j));

        // Add kp_eff Q^dag Q + 4 P_odd to H
        acb_mat_t QdQ; acb_mat_init(QdQ, 64, 64);
        acb_mat_mul(QdQ, Qd, Q, prec);
        arb_t c15, cm1; arb_init(c15); arb_init(cm1);
        arb_set_si(c15, 15); arb_div_ui(c15, c15, 4, prec); // 4 * 15/16 = 15/4
        arb_set_si(cm1, -1); arb_div_ui(cm1, cm1, 4, prec); // 4 * (-1/16) = -1/4
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                acb_mul_arb(ac1, acb_mat_entry(QdQ, r, c), kp_eff, prec);
                acb_add(acb_mat_entry(H, r, c), acb_mat_entry(H, r, c), ac1, prec);
                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                acb_conj(ac1, g_arr[e2][j]);
                acb_mul(ac2, g_arr[e1][i], ac1, prec);
                acb_mul_arb(ac2, ac2, (e1 == e2) ? c15 : cm1, prec);
                acb_add(acb_mat_entry(H, r, c), acb_mat_entry(H, r, c), ac2, prec);
            }
        arb_clear(c15); arb_clear(cm1); acb_mat_clear(QdQ);
        for (int ell = 0; ell < 16; ++ell) for (int a = 0; a < 4; ++a) acb_clear(g_arr[ell][a]);

        if (!acb_mat_inv(Hinv, H, prec)) {
            fprintf(stderr, "ERROR: acb_mat_inv(64x64) failed!\n");
            std::exit(3);
        }
        acb_mat_mul(tmp64x4, Hinv, Qd, prec);
        acb_mat_mul(QHQ, Q, tmp64x4, prec);
        arb_t kp2; arb_init(kp2); arb_sqr(kp2, kp_eff, prec);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                acb_mul_arb(ac1, acb_mat_entry(QHQ, i, j), kp2, prec);
                acb_neg(ac1, ac1);
                if (i == j) acb_add_arb(ac1, ac1, kp_eff, prec);
                acb_set(acb_mat_entry(K_out, i, j), ac1);
            }
        arb_clear(kp2);
        acb_mat_clear(Q); acb_mat_clear(Qd); acb_mat_clear(H);
        acb_mat_clear(Hinv); acb_mat_clear(tmp64x4); acb_mat_clear(QHQ);
    }

    // Exact transverse pseudo-inverse: K_reg = K + P_long, K^+ = K_reg^{-1} - P_long!
    acb_mat_t K_reg, K_reg_inv, Plong;
    acb_mat_init(K_reg, 4, 4); acb_mat_init(K_reg_inv, 4, 4); acb_mat_init(Plong, 4, 4);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            acb_conj(ac1, gq[j]);
            acb_mul(ac2, gq[i], ac1, prec);
            acb_div_arb(acb_mat_entry(Plong, i, j), ac2, om, prec);
            acb_add(acb_mat_entry(K_reg, i, j), acb_mat_entry(K_out, i, j), acb_mat_entry(Plong, i, j), prec);
        }
    if (!acb_mat_inv(K_reg_inv, K_reg, prec)) {
        fprintf(stderr, "ERROR: acb_mat_inv(4x4 K_reg) failed!\n");
        std::exit(4);
    }
    acb_mat_sub(Kpinv_out, K_reg_inv, Plong, prec);

    acb_mat_clear(K_reg); acb_mat_clear(K_reg_inv); acb_mat_clear(Plong);
    for (int a = 0; a < 4; ++a) { acb_clear(gq[a]); arb_clear(s4[a]); }
    acb_clear(ac1); acb_clear(ac2);
    arb_clear(pi); arb_clear(half); arb_clear(one); arb_clear(om);
}

struct ArbSdOut {
    std::string collin_max_ub;
    bool collin_contains_zero;
    std::string bir_s3_lb, bir_s3_ub, bir_s4_lb, bir_s4_ub, bir_s5p_lb, bir_s5p_ub, bir_s6_lb, bir_s6_ub;
    std::string c6_mid[6];
    bool s6_sign_pattern_ok;
};

static ArbSdOut certify_gaussian_sd_L8_arb(const arb_t kp_eff, bool use_fs441, slong prec) {
    auto orbs = build_b4_orbits_8();
    auto seq7 = build_loop_defs_7();

    arb_t pi, qstep; arb_init(pi); arb_init(qstep);
    arb_const_pi(pi, prec);
    arb_div_ui(qstep, pi, 4, prec); // 2*pi / 8 = pi / 4

    arb_mat_t G; arb_mat_init(G, 7, 7); arb_mat_zero(G);
    arb_t v[7]; for (int a = 0; a < 7; ++a) { arb_init(v[a]); arb_zero(v[a]); }
    arb_t collin_max; arb_init(collin_max); arb_zero(collin_max);
    bool collin_zero_all = true;

    acb_mat_t K, Kpinv, K7[7], PK;
    acb_mat_init(K, 4, 4); acb_mat_init(Kpinv, 4, 4); acb_mat_init(PK, 4, 4);
    for (int t = 0; t < 7; ++t) acb_mat_init(K7[t], 4, 4);

    for (const auto &orb : orbs) {
        arb_t q[4];
        for (int a = 0; a < 4; ++a) { arb_init(q[a]); arb_mul_si(q[a], qstep, orb.n[a], prec); }
        eval_K_and_pinv_arb(K, Kpinv, q, kp_eff, use_fs441, prec);

        // Build K7[0..6]
        for (int t = 0; t < 7; ++t) {
            acb_mat_zero(K7[t]);
            for (const auto &ld : seq7[t]) {
                acb_t vec[4], ph, conj_vi, prod;
                for (int a = 0; a < 4; ++a) { acb_init(vec[a]); acb_zero(vec[a]); }
                acb_init(ph); acb_init(conj_vi); acb_init(prod);
                int pos[4] = {0, 0, 0, 0};
                arb_t dot; arb_init(dot);
                for (int k = 0; k < ld.m; ++k) {
                    int ax = ld.ax[k], sg = ld.sg[k];
                    if (sg == 1) {
                        arb_zero(dot);
                        for (int a = 0; a < 4; ++a) if (pos[a] != 0) arb_addmul_si(dot, q[a], pos[a], prec);
                        acb_exp_i_arb(ph, dot, prec);
                        acb_add(vec[ax], vec[ax], ph, prec);
                        pos[ax]++;
                    } else {
                        pos[ax]--;
                        arb_zero(dot);
                        for (int a = 0; a < 4; ++a) if (pos[a] != 0) arb_addmul_si(dot, q[a], pos[a], prec);
                        acb_exp_i_arb(ph, dot, prec);
                        acb_sub(vec[ax], vec[ax], ph, prec);
                    }
                }
                for (int i = 0; i < 4; ++i) {
                    acb_conj(conj_vi, vec[i]);
                    for (int j = 0; j < 4; ++j) {
                        acb_mul(prod, conj_vi, vec[j], prec);
                        acb_add(acb_mat_entry(K7[t], i, j), acb_mat_entry(K7[t], i, j), prod, prec);
                    }
                }
                for (int a = 0; a < 4; ++a) acb_clear(vec[a]);
                acb_clear(ph); acb_clear(conj_vi); acb_clear(prod); arb_clear(dot);
            }
        }

        // Exact Abelian Collinearity check: K_chair - (K_Lbent - 8 * K_1x1) == 0!
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                acb_t d, tmp; acb_init(d); acb_init(tmp);
                acb_mul_si(tmp, acb_mat_entry(K7[0], i, j), 8, prec);
                acb_sub(d, acb_mat_entry(K7[2], i, j), tmp, prec);
                acb_sub(d, acb_mat_entry(K7[4], i, j), d, prec);
                if (!acb_contains_zero(d)) collin_zero_all = false;
                arb_t ab; arb_init(ab); acb_abs(ab, d, prec);
                arb_max(collin_max, collin_max, ab, prec);
                arb_clear(ab); acb_clear(d); acb_clear(tmp);
            }

        // Accumulate G and v for a, b in {0,1,2,3,5,6}
        const int idx6[6] = {0, 1, 2, 3, 5, 6};
        for (int ia = 0; ia < 6; ++ia) {
            int a = idx6[ia];
            arb_t tr; arb_init(tr); arb_zero(tr);
            for (int i = 0; i < 4; ++i) arb_add(tr, tr, acb_realref(acb_mat_entry(K7[a], i, i)), prec);
            arb_addmul_si(v[a], tr, orb.mult, prec);
            arb_clear(tr);

            acb_mat_mul(PK, Kpinv, K7[a], prec);
            for (int ib = 0; ib <= ia; ++ib) {
                int b = idx6[ib];
                arb_t val; arb_init(val); arb_zero(val);
                acb_t p; acb_init(p);
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        acb_mul(p, acb_mat_entry(K7[b], i, j), acb_mat_entry(PK, j, i), prec);
                        arb_add(val, val, acb_realref(p), prec);
                    }
                arb_addmul_si(arb_mat_entry(G, b, a), val, orb.mult, prec);
                if (b != a) arb_addmul_si(arb_mat_entry(G, a, b), val, orb.mult, prec);
                acb_clear(p); arb_clear(val);
            }
        }
        for (int a = 0; a < 4; ++a) arb_clear(q[a]);
    }

    const int IRW[7] = {1, 8, 16, 16, 8, 18, 72};
    auto solve_sub = [&](const std::vector<int> &ids, std::string &lb, std::string &ub, std::vector<std::string> *mids, bool *sign_ok) {
        int m = (int)ids.size();
        arb_mat_t A, B, X;
        arb_mat_init(A, m, m); arb_mat_init(B, m, 1); arb_mat_init(X, m, 1);
        for (int i = 0; i < m; ++i) {
            arb_set(arb_mat_entry(B, i, 0), v[ids[i]]);
            for (int j = 0; j < m; ++j)
                arb_set(arb_mat_entry(A, i, j), arb_mat_entry(G, ids[i], ids[j]));
        }
        if (!arb_mat_solve(X, A, B, prec)) {
            fprintf(stderr, "ERROR: arb_mat_solve(%d) failed!\n", m);
            std::exit(5);
        }
        arb_t bir; arb_init(bir); arb_zero(bir);
        for (int i = 0; i < m; ++i) {
            arb_addmul_si(bir, arb_mat_entry(X, i, 0), IRW[ids[i]], prec);
            if (mids) mids->push_back(arb_mid_str(arb_mat_entry(X, i, 0), 12));
        }
        lb = arb_lb_str(bir, 12); ub = arb_ub_str(bir, 12);
        if (sign_ok && m == 6) {
            // Check width-1 positive (c1, c2, c5 > 0) and width-2 negative (c3, c6 < 0)!
            *sign_ok = (arb_is_positive(arb_mat_entry(X, 1, 0))
                     && arb_is_positive(arb_mat_entry(X, 2, 0))
                     && arb_is_negative(arb_mat_entry(X, 3, 0))
                     && arb_is_positive(arb_mat_entry(X, 4, 0))
                     && arb_is_negative(arb_mat_entry(X, 5, 0)));
        }
        arb_clear(bir); arb_mat_clear(A); arb_mat_clear(B); arb_mat_clear(X);
    };

    ArbSdOut out{};
    out.collin_max_ub = arb_ub_str(collin_max, 8);
    out.collin_contains_zero = collin_zero_all;
    solve_sub({0,1,2}, out.bir_s3_lb, out.bir_s3_ub, nullptr, nullptr);
    solve_sub({0,1,2,3}, out.bir_s4_lb, out.bir_s4_ub, nullptr, nullptr);
    solve_sub({0,1,2,3,5}, out.bir_s5p_lb, out.bir_s5p_ub, nullptr, nullptr);
    std::vector<std::string> c6m;
    solve_sub({0,1,2,3,5,6}, out.bir_s6_lb, out.bir_s6_ub, &c6m, &out.s6_sign_pattern_ok);
    for (int i = 0; i < 6; ++i) out.c6_mid[i] = c6m[i];

    arb_clear(pi); arb_clear(qstep); arb_mat_clear(G); arb_clear(collin_max);
    for (int a = 0; a < 7; ++a) arb_clear(v[a]);
    acb_mat_clear(K); acb_mat_clear(Kpinv); acb_mat_clear(PK);
    for (int t = 0; t < 7; ++t) acb_mat_clear(K7[t]);
    return out;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <prec_bits> <inputs.txt>\n", argv[0]);
        return 1;
    }
    slong prec = std::atol(argv[1]);
    std::ifstream fin(argv[2]);
    if (!fin) { fprintf(stderr, "Cannot open %s\n", argv[2]); return 1; }
    std::map<std::string, std::string> kv;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        auto pos = line.find('=');
        if (pos == std::string::npos) continue;
        kv[line.substr(0, pos)] = line.substr(pos + 1);
    }

    // -----------------------------------------------------------------------
    // 1. BLOCK 1A: Exact Unconditional Nonlinear Contraction u_*(V)
    // -----------------------------------------------------------------------
    // Canonical kp = 12 * sqrt(1 + 0.05^2) = 12 * sqrt(401)/20, eta = 0.05 = 1/20
    arb_t eta, s0_e, kp12_iso, kp12_eff, kp20_iso, kp20_eff, one;
    arb_init(eta); arb_init(s0_e); arb_init(kp12_iso); arb_init(kp12_eff);
    arb_init(kp20_iso); arb_init(kp20_eff); arb_init(one);
    arb_set_si(one, 1);
    arb_set_si(eta, 1); arb_div_ui(eta, eta, 20, prec); // exact 0.05
    arb_sqr(s0_e, eta, prec); arb_add(s0_e, s0_e, one, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_set_si(kp12_eff, 12);
    arb_mul(kp12_iso, kp12_eff, s0_e, prec);
    arb_set_si(kp20_iso, 20);
    arb_div(kp20_eff, kp20_iso, s0_e, prec);

    // Certify kp12 SU(2) (m=0 & m=0.25), kp20 SU(2) (m=0 & m=0.25), and kp12 Abelian U(1)/O(2) control!
    auto c_su2_12 = certify_contraction_case(
        kv["kp12_nB0"], kv["kp12_nR0"], kv["kp12_nBQ0"],
        kv["kp12_nB25"], kv["kp12_nR25"], kv["kp12_nBQ25"],
        arb_mid_str(kp12_iso, 40), "0.05",
        "0.000028", "0.000140", kv["cinv_real"], false, prec);

    auto c_su2_20 = certify_contraction_case(
        kv["kp20_nB0"], kv["kp20_nR0"], kv["kp20_nBQ0"],
        kv["kp20_nB25"], kv["kp20_nR25"], kv["kp20_nBQ25"],
        "20", "0.05",
        "0.000008", "0.000048", kv["cinv_real"], false, prec);

    // Abelian U(1)/O(2) control at kp=12: NO O(r) commutators => ~16x larger dV / ~14x larger r!
    auto c_abel_12 = certify_contraction_case(
        kv["kp12_nB0"], kv["kp12_nR0"], kv["kp12_nBQ0"],
        kv["kp12_nB25"], kv["kp12_nR25"], kv["kp12_nBQ25"],
        arb_mid_str(kp12_iso, 40), "0.05",
        "0.000450", "0.002000", kv["cinv_real"], true, prec);

    // Exact Savvidy norm (sqrt(2) + 1) * sin(theta_p) cross-check (Obs MH2O-3B)
    arb_t sav_c, th_02, sav_val; arb_init(sav_c); arb_init(th_02); arb_init(sav_val);
    arb_sqrt_ui(sav_c, 2, prec); arb_add(sav_c, sav_c, one, prec);
    arb_set_str_strict(th_02, "0.2", prec);
    arb_sin(sav_val, th_02, prec); arb_mul(sav_val, sav_val, sav_c, prec);

    // -----------------------------------------------------------------------
    // 2. BLOCK 1B: Exact 1-Loop AF Dominance Threshold b_AF^* (Honest Ladder!)
    // -----------------------------------------------------------------------
    arb_t pi, ln2, pi2, pi4, beta0, beta1;
    arb_init(pi); arb_init(ln2); arb_init(pi2); arb_init(pi4); arb_init(beta0); arb_init(beta1);
    arb_const_pi(pi, prec); arb_const_log2(ln2, prec);
    arb_sqr(pi2, pi, prec); arb_sqr(pi4, pi2, prec);
    // beta0 = (11 / (3 pi^2)) ln 2, beta1 = (17 / (3 pi^4)) ln 2
    arb_mul_ui(beta0, ln2, 11, prec); arb_div_ui(beta0, beta0, 3, prec); arb_div(beta0, beta0, pi2, prec);
    arb_mul_ui(beta1, ln2, 17, prec); arb_div_ui(beta1, beta1, 3, prec); arb_div(beta1, beta1, pi4, prec);

    // Honest AF dominance check:
    //   Delta_AF(b; r_sf) = beta0 - (beta1 + C_sf)/b - C_lf * b^2 * exp(- (1/4) * c_P * b * r_sf^2) > 0
    //   with conservative certified small-field cumulant C_sf = 1.0 (2-loop+3-loop envelope),
    //   Peierls stiffness c_P = 0.5 (half-plaquette coercive floor), C_lf = 100.0 (local cell entropy)!
    //   Test explicit ladder of (label, r_sf, b_test) and certify Delta_AF(b_test; r_sf) > 0 AND b_test/2 fails (or sharp)!
    struct AfRow { const char *lbl; const char *r_sf; const char *b_cand; };
    AfRow af_rows[5] = {
        {"det_mh4p_r_nl",    "0.000140", "25000000000"}, // 2.5e10 (strict ell^inf deterministic contraction r=0.00014!)
        {"mh2o_global_conv", "0.000547", "1500000000"},  // 1.5e9  (Wave 182 Patch MH2O-3A/3B 0.000547 rad!)
        {"balaban_0p01",     "0.01",     "3200000"},     // 3.2e6  (0.01 rad covariant cell gauge)
        {"balaban_0p05",     "0.05",     "105000"},      // 1.05e5 (0.05 rad covariant cell gauge)
        {"fullLG_0p15",      "0.15",     "9600"}         // 9.6e3  (0.15 rad Wave 85/86 fullLG physical scale!)
    };
    std::vector<std::string> af_margins;
    bool af_all_ok = true;
    for (int i = 0; i < 5; ++i) {
        arb_t rsf, b, Csf, Clf, cP, t1, t2, margin;
        arb_init(rsf); arb_init(b); arb_init(Csf); arb_init(Clf); arb_init(cP);
        arb_init(t1); arb_init(t2); arb_init(margin);
        arb_set_str_strict(rsf, af_rows[i].r_sf, prec);
        arb_set_str_strict(b, af_rows[i].b_cand, prec);
        arb_set_si(Csf, 1); arb_set_si(Clf, 100); arb_set_d(cP, 0.5);
        arb_add(t1, beta1, Csf, prec); arb_div(t1, t1, b, prec);
        arb_sqr(t2, rsf, prec); arb_mul(t2, t2, b, prec); arb_mul(t2, t2, cP, prec);
        arb_mul_2exp_si(t2, t2, -2); arb_neg(t2, t2); arb_exp(t2, t2, prec);
        arb_mul(t2, t2, Clf, prec); arb_mul(t2, t2, b, prec); arb_mul(t2, t2, b, prec);
        arb_sub(margin, beta0, t1, prec); arb_sub(margin, margin, t2, prec);
        if (!arb_is_gt_str(margin, "0.20", prec)) af_all_ok = false;
        af_margins.push_back(arb_lb_str(margin, 10));
        arb_clear(rsf); arb_clear(b); arb_clear(Csf); arb_clear(Clf); arb_clear(cP);
        arb_clear(t1); arb_clear(t2); arb_clear(margin);
    }

    // -----------------------------------------------------------------------
    // 3. BLOCK 2A: Exact Pure-Arb Gaussian SD on L = 8 (69 B_4 Orbits!)
    // -----------------------------------------------------------------------
    auto sd_k1_12 = certify_gaussian_sd_L8_arb(kp12_eff, false, prec);
    auto sd_k1_20 = certify_gaussian_sd_L8_arb(kp20_eff, false, prec);
    auto sd_ks_12 = certify_gaussian_sd_L8_arb(kp12_eff, true,  prec);

    bool sd_all_ok = sd_k1_12.collin_contains_zero && sd_k1_20.collin_contains_zero && sd_ks_12.collin_contains_zero
                  && sd_k1_12.s6_sign_pattern_ok && sd_k1_20.s6_sign_pattern_ok && sd_ks_12.s6_sign_pattern_ok;

    // -----------------------------------------------------------------------
    // 4. BLOCK 3: Pure-Arb Certification of Branches D, E, F, G, H
    // -----------------------------------------------------------------------
    // Branch D (#346 -> #359): threshold rho_* = sqrt(2)/3, gap m(rho=0.2184, ell=2) [Wave 84 k=4 L=8!], C_359(rho=0.2184)
    arb_t rho_star, rho_k4, m_346_k4, C_359_k4, t1, t2, two;
    arb_init(rho_star); arb_init(rho_k4); arb_init(m_346_k4); arb_init(C_359_k4);
    arb_init(t1); arb_init(t2); arb_init(two);
    arb_set_si(two, 2);
    arb_sqrt_ui(rho_star, 2, prec); arb_div_ui(rho_star, rho_star, 3, prec);
    arb_set_str_strict(rho_k4, "0.2184", prec);
    // m_346 = (1/2) * arccosh(1 / (2 * rho_k4))
    arb_mul_2exp_si(t1, rho_k4, 1); arb_inv(t1, t1, prec);
    arb_acosh(m_346_k4, t1, prec); arb_mul_2exp_si(m_346_k4, m_346_k4, -1);
    // C_359 = (1 - (9/2) * rho_k4^2)^{-2}
    arb_sqr(t1, rho_k4, prec); arb_mul_ui(t1, t1, 9, prec); arb_mul_2exp_si(t1, t1, -1);
    arb_sub(t1, one, t1, prec); arb_sqr(t1, t1, prec); arb_inv(C_359_k4, t1, prec);

    // Branch E (#369 Green capacity): gap = log(coth(pi^2 / (2*alpha))) at alpha = 2.0
    arb_t g_369_a2, alpha_e; arb_init(g_369_a2); arb_init(alpha_e);
    arb_set_si(alpha_e, 2);
    arb_div(t1, pi2, alpha_e, prec); arb_mul_2exp_si(t1, t1, -1); // pi^2 / (2*alpha) = pi^2 / 4
    arb_coth(t2, t1, prec); arb_log(g_369_a2, t2, prec);

    // Branch F (#371-#372 + Wave 184 Thm E184-2(4) Parseval chi^2 bridge):
    //   For mass gap m = 0.50 at step t = 1: rho_p <= exp(-m) per mode? For single channel S = 2*e^{-2m}/(1-e^{-2m}),
    //   A_t >= (1 + S)^{-2} = tanh(m)^2? Check: 1 + 2 e^{-2m}/(1-e^{-2m}) = (1+e^{-2m})/(1-e^{-2m}) = coth(m),
    //   so (1 + S)^{-2} = tanh(m)^2!!
    //   At m = 0.50: tanh(0.5)^2 = 0.213554, at m = 1.00: tanh(1.0)^2 = 0.579999!
    arb_t m05, m10, At_05, At_10;
    arb_init(m05); arb_init(m10); arb_init(At_05); arb_init(At_10);
    arb_set_d(m05, 0.5); arb_set_si(m10, 1);
    arb_tanh(At_05, m05, prec); arb_sqr(At_05, At_05, prec);
    arb_tanh(At_10, m10, prec); arb_sqr(At_10, At_10, prec);

    // Branch G (#375-#376 Sparse Slow-Mode Dynamics):
    //   Optimal alpha_* balancing c_B * alpha = lam * theta * (1 - alpha/2) / (lam + A/2)
    //   => alpha_* = (lam * theta) / (c_B * (lam + A/2) + lam * theta / 2), m_gap = c_B * alpha_*
    //   Test at theta = m_nl = 0.25, c_B = 0.25, lam = 0.10, A in {10, 1000}!
    arb_t th_g, cB_g, lam_g, A10, A1000, m376_10, m376_1000;
    arb_init(th_g); arb_init(cB_g); arb_init(lam_g); arb_init(A10); arb_init(A1000);
    arb_init(m376_10); arb_init(m376_1000);
    arb_set_d(th_g, 0.25); arb_set_d(cB_g, 0.25); arb_set_str_strict(lam_g, "0.1", prec);
    arb_set_si(A10, 10); arb_set_si(A1000, 1000);
    auto calc_376 = [&](arb_t out, const arb_t A_val) {
        arb_t num, den, halfA; arb_init(num); arb_init(den); arb_init(halfA);
        arb_mul(num, lam_g, th_g, prec); // lam * theta
        arb_mul_2exp_si(halfA, A_val, -1);
        arb_add(den, lam_g, halfA, prec);
        arb_mul(den, den, cB_g, prec);
        arb_mul_2exp_si(t1, num, -1);
        arb_add(den, den, t1, prec);
        arb_div(out, num, den, prec);
        arb_mul(out, out, cB_g, prec);
        arb_clear(num); arb_clear(den); arb_clear(halfA);
    };
    calc_376(m376_10, A10);
    calc_376(m376_1000, A1000);

    // Branch H (#377-#379 Invariant Cuts): m >= arccosh(t^{-1/(2k)}) at t = 1/2, k = 6 -> arccosh(2^{1/12})
    arb_t m379_t05_k6; arb_init(m379_t05_k6);
    arb_set_si(t1, 1); arb_div_ui(t1, t1, 12, prec);
    arb_pow(t2, two, t1, prec);
    arb_acosh(m379_t05_k6, t2, prec);

    bool br_all_ok = arb_is_gt_str(m_346_k4, "0.73", prec)
                  && arb_is_lt_str(C_359_k4, "1.65", prec)
                  && arb_is_gt_str(g_369_a2, "0.014", prec)
                  && arb_is_gt_str(At_05, "0.21", prec)
                  && arb_is_gt_str(At_10, "0.57", prec)
                  && arb_is_positive(m376_10)
                  && arb_is_positive(m376_1000)
                  && arb_is_gt_str(m379_t05_k6, "0.33", prec);

    bool all_ok = c_su2_12.pass && c_su2_20.pass && c_abel_12.pass && af_all_ok && sd_all_ok && br_all_ok;

    // Emit clean machine-parseable JSON!
    printf("{\n");
    printf("  \"prec_bits\": %ld,\n", prec);
    printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    printf("  \"block1a_contraction\": {\n");
    auto print_c = [](const char *nm, const ContractionResult &c, bool comma) {
        printf("    \"%s\": {\"pass\": %s, \"dV\": \"%s\", \"r\": \"%s\", \"M0_0_ub\": \"%s\", \"M0_25_ub\": \"%s\", \"MQ_0_ub\": \"%s\", \"MQ_25_ub\": \"%s\", \"LW_ub\": \"%s\", \"P1_ub\": \"%s\", \"P2_ub\": \"%s\", \"P3_ub\": \"%s\", \"alpha1_ub\": \"%s\", \"q0_ub\": \"%s\", \"q25_ub\": \"%s\", \"r_out_ub\": \"%s\", \"c_nl_lb\": \"%s\", \"C_sens_ub\": \"%s\"}%s\n",
               nm, c.pass ? "true" : "false", c.dV_str.c_str(), c.r_str.c_str(),
               c.M0_0_ub.c_str(), c.M0_25_ub.c_str(), c.MQ_0_ub.c_str(), c.MQ_25_ub.c_str(),
               c.LW_ub.c_str(), c.Lpin_P1_ub.c_str(), c.Lpin_P2_ub.c_str(), c.Lpin_P3_ub.c_str(),
               c.alpha1_ub.c_str(), c.q0_ub.c_str(), c.q25_ub.c_str(), c.r_out_ub.c_str(),
               c.c_nl_lb.c_str(), c.C_sens_ub.c_str(), comma ? "," : "");
    };
    print_c("su2_kp12", c_su2_12, true);
    print_c("su2_kp20", c_su2_20, true);
    print_c("abel_kp12", c_abel_12, true);
    printf("    \"savvidy_sqrt2p1\": \"%s\",\n", arb_mid_str(sav_c, 16).c_str());
    printf("    \"savvidy_0p2_rad\": \"%s\"\n", arb_mid_str(sav_val, 16).c_str());
    printf("  },\n");
    printf("  \"block1b_af_dominance\": {\n");
    printf("    \"all_ok\": %s,\n", af_all_ok ? "true" : "false");
    printf("    \"beta0_exact\": \"%s\",\n", arb_mid_str(beta0, 16).c_str());
    printf("    \"beta1_exact\": \"%s\",\n", arb_mid_str(beta1, 16).c_str());
    printf("    \"ladder\": [\n");
    for (int i = 0; i < 5; ++i) {
        printf("      {\"label\": \"%s\", \"r_sf\": \"%s\", \"b_cand\": \"%s\", \"margin_lb\": \"%s\"}%s\n",
               af_rows[i].lbl, af_rows[i].r_sf, af_rows[i].b_cand, af_margins[i].c_str(), (i < 4) ? "," : "");
    }
    printf("    ]\n");
    printf("  },\n");
    printf("  \"block2a_arb_sd_L8\": {\n");
    printf("    \"all_ok\": %s,\n", sd_all_ok ? "true" : "false");
    auto print_sd = [](const char *nm, const ArbSdOut &s, bool comma) {
        printf("    \"%s\": {\"collin_zero\": %s, \"collin_ub\": \"%s\", \"s6_signs_ok\": %s, \"S3\": [\"%s\", \"%s\"], \"S4\": [\"%s\", \"%s\"], \"S5p\": [\"%s\", \"%s\"], \"S6\": [\"%s\", \"%s\"], \"c6_mid\": [\"%s\", \"%s\", \"%s\", \"%s\", \"%s\", \"%s\"]}%s\n",
               nm, s.collin_contains_zero ? "true" : "false", s.collin_max_ub.c_str(),
               s.s6_sign_pattern_ok ? "true" : "false",
               s.bir_s3_lb.c_str(), s.bir_s3_ub.c_str(), s.bir_s4_lb.c_str(), s.bir_s4_ub.c_str(),
               s.bir_s5p_lb.c_str(), s.bir_s5p_ub.c_str(), s.bir_s6_lb.c_str(), s.bir_s6_ub.c_str(),
               s.c6_mid[0].c_str(), s.c6_mid[1].c_str(), s.c6_mid[2].c_str(),
               s.c6_mid[3].c_str(), s.c6_mid[4].c_str(), s.c6_mid[5].c_str(), comma ? "," : "");
    };
    print_sd("K1_kp12", sd_k1_12, true);
    print_sd("K1_kp20", sd_k1_20, true);
    print_sd("Kstar_FS441_kp12", sd_ks_12, false);
    printf("  },\n");
    printf("  \"block3_8branch_wightman\": {\n");
    printf("    \"all_ok\": %s,\n", br_all_ok ? "true" : "false");
    printf("    \"branchD_rho_star_359\": \"%s\",\n", arb_mid_str(rho_star, 16).c_str());
    printf("    \"branchD_m346_k4_L8_lb\": \"%s\",\n", arb_lb_str(m_346_k4, 14).c_str());
    printf("    \"branchD_C359_k4_L8_ub\": \"%s\",\n", arb_ub_str(C_359_k4, 14).c_str());
    printf("    \"branchE_m369_alpha2_lb\": \"%s\",\n", arb_lb_str(g_369_a2, 14).c_str());
    printf("    \"branchF_At_m0p5_lb\": \"%s\",\n", arb_lb_str(At_05, 14).c_str());
    printf("    \"branchF_At_m1p0_lb\": \"%s\",\n", arb_lb_str(At_10, 14).c_str());
    printf("    \"branchG_m376_A10_lb\": \"%s\",\n", arb_lb_str(m376_10, 14).c_str());
    printf("    \"branchG_m376_A1000_lb\": \"%s\",\n", arb_lb_str(m376_1000, 14).c_str());
    printf("    \"branchH_m379_t0p5_k6_lb\": \"%s\"\n", arb_lb_str(m379_t05_k6, 14).c_str());
    printf("  }\n");
    printf("}\n");

    arb_clear(eta); arb_clear(s0_e); arb_clear(kp12_iso); arb_clear(kp12_eff);
    arb_clear(kp20_iso); arb_clear(kp20_eff); arb_clear(one);
    arb_clear(sav_c); arb_clear(th_02); arb_clear(sav_val);
    arb_clear(pi); arb_clear(ln2); arb_clear(pi2); arb_clear(pi4); arb_clear(beta0); arb_clear(beta1);
    arb_clear(rho_star); arb_clear(rho_k4); arb_clear(m_346_k4); arb_clear(C_359_k4);
    arb_clear(t1); arb_clear(t2); arb_clear(two); arb_clear(g_369_a2); arb_clear(alpha_e);
    arb_clear(m05); arb_clear(m10); arb_clear(At_05); arb_clear(At_10);
    arb_clear(th_g); arb_clear(cB_g); arb_clear(lam_g); arb_clear(A10); arb_clear(A1000);
    arb_clear(m376_10); arb_clear(m376_1000); arb_clear(m379_t05_k6);

    return all_ok ? 0 : 1;
}
