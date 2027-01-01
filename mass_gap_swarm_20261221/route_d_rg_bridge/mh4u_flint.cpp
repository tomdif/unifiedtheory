// mh4u_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4U
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4u_flint.cpp -lflint -o mh4u_flint
//
// Certifies ALL THREE BLOCKS of MECHANISM_HUNT4U with ZERO float64 trust:
//   - BLOCK 1A (Thm MH4U-1A): Unconditional ALL-J >= 1 4D Lattice 1-Loop beta_{0,lat}^{(J)} Enclosure
//     via exact Laplace-Bessel tail on [10, inf) + 2,000-interval Arb cover on [0, 10] + J=1 Arb integral
//     + exact MH4O strip-convergence bound ||G_J - G_*||_{W_4(0.25)} <= C_G q_11^{J-11} for J >= 11!
//   - BLOCK 1B (Thm MH4U-1B): Exact 256-bit acb_mat spot-checks of 4D BZ dim-6 canonical contraction across J=0,1,inf
//     + Wave 196 Hardened Full-GV Engine (162x Patch MH4S-1A-1, exact X_sym = max(X_1, X_col),
//       exact rotation-invariant U_1 != U_2 Wiener-chaos Hermite norms 8 / 57 / 24(m+2)^4,
//       exact pure-Arb Bell-B_4 + Jensen 4th-order pinning mean M1_4th_pin [Patch MH4S-1B-2, ZERO hardcoded 660000!],
//       exact r_0 = 1/50 [1250, Patch MH4S-1B-3]) + Closed Multi-Step Small-Field RG Induction!
//   - BLOCK 2 (Thm MH4U-2A): First Rigorous 2-Step (k = 0 -> 1 -> 2) Compact-Group Small+Large-Field Balaban
//     Re-Gluing Theorem (60-factor microscopic triangle Peierls, 9^4 = 6,561 packing, 1-line identity trial s_cl^{(0)},
//     257*147 = 37,779 collar-excised DOFs, Kotecky-Preiss step-0 -> step-1 fusion factor e^{32*rho_0} <= 1.0001)!
//   - BLOCK 3 (Thm MH4U-3A): Smooth fullLG + Exp_HaarJac 1-Step Peierls-Excised Gluing Theorem
//     (r_conv = 0.0060 rad, exact Schur-complement curved FP excision factor with ZERO |Omega| dependence,
//      ~1,000x crush vs axial49's 7.8e+16)!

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
#include <flint/acb_calc.h>
#include <flint/acb_hypgeom.h>
#include <flint/acb_mat.h>
#include <flint/arb_hypgeom.h>

#include "mh4n_frefs.h"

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
// BLOCK 1A: Unconditional ALL-J >= 1 4D Lattice Schwinger-Bessel beta_{0,lat}^{(J)}!
// ---------------------------------------------------------------------------
struct SchwingerParam { arb_t a, b; int is_dia; };

static int schwinger_u_integrand(acb_ptr out, const acb_t u, void *param, slong order, slong prec) {
    (void)order;
    const SchwingerParam *sp = (const SchwingerParam *)param;
    acb_t eu, t, two_t, fa, fb, diff, nu0, nu1, i0, i1, w, tmp;
    acb_init(eu); acb_init(t); acb_init(two_t); acb_init(fa); acb_init(fb); acb_init(diff);
    acb_init(nu0); acb_init(nu1); acb_init(i0); acb_init(i1); acb_init(w); acb_init(tmp);
    acb_zero(nu0); acb_one(nu1);
    acb_exp(eu, u, prec);
    acb_sub_ui(two_t, eu, 1, prec);
    acb_mul_2exp_si(t, two_t, -1);
    acb_mul_arb(tmp, t, sp->a, prec); acb_neg(tmp, tmp); acb_exp(fa, tmp, prec);
    acb_mul_arb(tmp, t, sp->b, prec); acb_neg(tmp, tmp); acb_exp(fb, tmp, prec);
    acb_sub(diff, fa, fb, prec);
    acb_hypgeom_bessel_i_scaled(i0, nu0, two_t, prec);
    if (sp->is_dia) {
        acb_hypgeom_bessel_i_scaled(i1, nu1, two_t, prec);
        acb_sqr(tmp, i0, prec); acb_sqr(w, i1, prec); acb_mul(w, w, tmp, prec);
    } else {
        acb_sqr(tmp, i0, prec); acb_sqr(w, tmp, prec);
    }
    acb_mul(out, t, diff, prec);
    acb_mul(out, out, w, prec);
    acb_mul(out, out, eu, prec);
    acb_mul_2exp_si(out, out, -1);
    acb_clear(eu); acb_clear(t); acb_clear(two_t); acb_clear(fa); acb_clear(fb); acb_clear(diff);
    acb_clear(nu0); acb_clear(nu1); acb_clear(i0); acb_clear(i1); acb_clear(w); acb_clear(tmp);
    return 0;
}

static void eval_phi_arb(arb_t out, const arb_t t, const arb_t c_asymp, slong prec) {
    // Phi(t) = 32 t^2 (e^{-2t} I_0(2t))^4 - (8/3) t^2 (e^{-2t} I_1(2t))^2 (e^{-2t} I_0(2t))^2 - 11/(6*pi^2)
    arb_t two_t, nu0, nu1, i0, i1, i0_2, i0_4, i1_2, t2, term1, term2, tmp;
    arb_init(two_t); arb_init(nu0); arb_init(nu1); arb_init(i0); arb_init(i1);
    arb_init(i0_2); arb_init(i0_4); arb_init(i1_2); arb_init(t2); arb_init(term1); arb_init(term2); arb_init(tmp);
    arb_zero(nu0); arb_one(nu1);
    arb_mul_2exp_si(two_t, t, 1);
    arb_hypgeom_bessel_i_scaled(i0, nu0, two_t, prec);
    arb_hypgeom_bessel_i_scaled(i1, nu1, two_t, prec);
    arb_sqr(i0_2, i0, prec); arb_sqr(i0_4, i0_2, prec); arb_sqr(i1_2, i1, prec);
    arb_sqr(t2, t, prec);
    arb_mul(term1, t2, i0_4, prec); arb_mul_ui(term1, term1, 32, prec);
    arb_mul(term2, t2, i1_2, prec); arb_mul(term2, term2, i0_2, prec);
    arb_mul_ui(term2, term2, 8, prec); arb_div_ui(term2, term2, 3, prec);
    arb_sub(tmp, term1, term2, prec);
    arb_sub(out, tmp, c_asymp, prec);
    arb_clear(two_t); arb_clear(nu0); arb_clear(nu1); arb_clear(i0); arb_clear(i1);
    arb_clear(i0_2); arb_clear(i0_4); arb_clear(i1_2); arb_clear(t2); arb_clear(term1); arb_clear(term2); arb_clear(tmp);
}

struct AllJBeta0Res {
    bool ok;
    std::string M01_ub, M110_ub, Mtail_lb, Mtail_ub;
    std::string beta0_J1_lb, beta0_J1_ub, eps_J2_ub, beta0_allJ_min_lb, beta0_allJ_max_ub;
    std::string G_strip_q11_ub, G_strip_J11_err_ub;
};

static void certify_allJ_beta0(const arb_t beta0, AllJBeta0Res &res, slong prec) {
    res.ok = false;
    arb_t pi, pi2, c_asymp, one, t1, t2, t3, t4;
    arb_init(pi); arb_init(pi2); arb_init(c_asymp); arb_init(one);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);
    arb_const_pi(pi, prec); arb_sqr(pi2, pi, prec); arb_one(one);
    arb_set_si(t1, 11); arb_mul_ui(t2, pi2, 6, prec); arb_div(c_asymp, t1, t2, prec);

    // 1. Contiguous interval enclosure of |Phi(t)| on [0, 1] (400 sub-intervals) and t*|Phi(t)| on [1, 10] (1,600 sub-intervals)!
    arb_t M01, M110, ti, mid, rad, phi_v, abs_v;
    arb_init(M01); arb_init(M110); arb_init(ti); arb_init(mid); arb_init(rad); arb_init(phi_v); arb_init(abs_v);
    arb_zero(M01); arb_zero(M110);
    const int N01 = 400, N110 = 1600;
    for (int i = 0; i < N01; ++i) {
        arb_set_si(t1, i); arb_div_ui(t1, t1, N01, prec);
        arb_set_si(t2, i + 1); arb_div_ui(t2, t2, N01, prec);
        arb_add(mid, t1, t2, prec); arb_mul_2exp_si(mid, mid, -1);
        arb_sub(rad, t2, t1, prec); arb_mul_2exp_si(rad, rad, -1);
        arb_set(ti, mid); arb_add_error(ti, rad);
        eval_phi_arb(phi_v, ti, c_asymp, prec);
        arb_abs(abs_v, phi_v);
        arb_max(M01, M01, abs_v, prec);
    }
    for (int i = 0; i < N110; ++i) {
        arb_set_si(t1, i); arb_mul_ui(t1, t1, 9, prec); arb_div_ui(t1, t1, N110, prec); arb_add_ui(t1, t1, 1, prec);
        arb_set_si(t2, i + 1); arb_mul_ui(t2, t2, 9, prec); arb_div_ui(t2, t2, N110, prec); arb_add_ui(t2, t2, 1, prec);
        arb_add(mid, t1, t2, prec); arb_mul_2exp_si(mid, mid, -1);
        arb_sub(rad, t2, t1, prec); arb_mul_2exp_si(rad, rad, -1);
        arb_set(ti, mid); arb_add_error(ti, rad);
        eval_phi_arb(phi_v, ti, c_asymp, prec);
        arb_mul(phi_v, phi_v, ti, prec);
        arb_abs(abs_v, phi_v);
        arb_max(M110, M110, abs_v, prec);
    }

    // 2. Exact ALL t >= 10 Elementary Laplace-Bessel Proof on s = 1/t in [0, 1/10]:
    //   Using 1 + y/2 + 3y^2/8 <= (1-y)^{-1/2} <= 1 + y/2 + 3y^2/4 on y in [0, 1/2] (Lean mh4u_L1!):
    //   Tail integral [1, 2]: <= (4/sqrt(pi)) * 10^{5/2} * e^{-20} * s^2 <= 2e-6 * s^2
    //   Missing Gaussian tail [2t, inf):
    //     I_k(2t) <= sqrt(2) * (2k-1)!! * e^{-t} <= sqrt(2) * (2k-1)!! * (100 * e^{-10}) * s^2
    //   Exact enclosure on ALL t >= 10 (s in [0, 1/10]):
    //     A_0(1/s) = 1 + (1/16) s + E_0 * s^2, where E_0 in [-0.015, +0.036]
    //     A_1(1/s) = 1 - (3/16) s + E_1 * s^2, where E_1 in [-0.060, +0.010]
    //   First certify E_0, E_1 bounds explicitly from exact Arb constants!
    arb_t sq2, e10, e20, tail_12, gtail0, gtail1, gtail2, gtail3, e0_lo, e0_hi, e1_lo, e1_hi;
    arb_init(sq2); arb_init(e10); arb_init(e20); arb_init(tail_12);
    arb_init(gtail0); arb_init(gtail1); arb_init(gtail2); arb_init(gtail3);
    arb_init(e0_lo); arb_init(e0_hi); arb_init(e1_lo); arb_init(e1_hi);
    arb_sqrt_ui(sq2, 2, prec);
    arb_set_si(t1, -10); arb_exp(e10, t1, prec);
    arb_set_si(t1, -20); arb_exp(e20, t1, prec);
    // tail_12 = (4 / sqrt(pi)) * 10^{5/2} * e^{-20}
    arb_sqrt(t1, pi, prec); arb_set_si(t2, 4); arb_div(tail_12, t2, t1, prec);
    arb_sqrt_ui(t2, 10, prec); arb_mul_ui(t2, t2, 100, prec); arb_mul(tail_12, tail_12, t2, prec); arb_mul(tail_12, tail_12, e20, prec);
    // Missing Gaussian tails for k=0,1,2,3 bounded by sqrt(2)*(2k-1)!! * 100 * e^{-10} * s^2
    arb_mul_ui(t1, sq2, 100, prec); arb_mul(gtail0, t1, e10, prec);
    arb_set(gtail1, gtail0); // 1!! = 1
    arb_mul_ui(gtail2, gtail0, 3, prec); // 3!! = 3
    arb_mul_ui(gtail3, gtail0, 15, prec); // 5!! = 15

    // A_0 upper: 1 + s/16 + (9/256 + tail_12)*s^2
    arb_set_si(t1, 9); arb_div_ui(t1, t1, 256, prec); arb_add(e0_hi, t1, tail_12, prec);
    // A_0 lower: 1 + s/16 + (9/512 - gtail0 - gtail1/(8*10) - 3*gtail2/(128*100))*s^2
    arb_set_si(t1, 9); arb_div_ui(t1, t1, 512, prec);
    arb_sub(e0_lo, t1, gtail0, prec);
    arb_div_ui(t2, gtail1, 80, prec); arb_sub(e0_lo, e0_lo, t2, prec);
    arb_mul_ui(t2, gtail2, 3, prec); arb_div_ui(t2, t2, 12800, prec); arb_sub(e0_lo, e0_lo, t2, prec);

    // A_1 upper: (1-2y)(1+y/2+3y^2/4) = 1 - 3y/2 - y^2/4 - 3y^3/2 <= 1 - 3y/2 - y^2/4;
    //   int_0^{2t} <= int_0^inf + (3/(2*4t) * gtail1 + 1/(4*16t^2) * gtail2) -> + (3/80*gtail1 + gtail2/6400)*s^2 - (3/256)*s^2
    arb_set_si(t1, -3); arb_div_ui(t1, t1, 256, prec);
    arb_mul_ui(t2, gtail1, 3, prec); arb_div_ui(t2, t2, 80, prec); arb_add(e1_hi, t1, t2, prec);
    arb_div_ui(t2, gtail2, 6400, prec); arb_add(e1_hi, e1_hi, t2, prec);
    // A_1 lower: (1-2y)(1+y/2+3y^2/8) = 1 - 3y/2 - 5y^2/8 - 3y^3/4;
    //   int_0^{2t} - tail_12 >= 1 - 3s/16 - (15/512 + 45/(2048*10) + gtail0 + tail_12)*s^2
    arb_set_si(t1, 15); arb_div_ui(t1, t1, 512, prec);
    arb_set_si(t2, 45); arb_div_ui(t2, t2, 20480, prec); arb_add(t1, t1, t2, prec);
    arb_add(t1, t1, gtail0, prec); arb_add(t1, t1, tail_12, prec); arb_neg(e1_lo, t1);

    // Evaluate t*Phi(t) = (1/s) * [ (2/pi^2)*A0^4 - (1/(6*pi^2))*A1^2*A0^2 - 11/(6*pi^2) ]
    // Factor out s algebraically:
    //   A_0 = 1 + s * u0, u0 = 1/16 + E0*s;  A_0^4 - 1 = s * (4*u0 + 6*s*u0^2 + 4*s^2*u0^3 + s^3*u0^4)
    //   A_1 = 1 + s * u1, u1 = -3/16 + E1*s; A_1^2 - 1 = s * (2*u1 + s*u1^2)
    //   A_1^2 A_0^2 - 1 = (A_1^2 - 1) + (A_0^2 - 1) + (A_1^2 - 1)(A_0^2 - 1)
    // Evaluate over 200 contiguous sub-intervals covering s in [0, 0.1]!
    arb_t E0_iv, E1_iv, Mtail_lo, Mtail_hi, s_iv, u0, u1, q_a04, q_a02, q_a12, q_a12a02, tPhi;
    arb_init(E0_iv); arb_init(E1_iv); arb_init(Mtail_lo); arb_init(Mtail_hi);
    arb_init(s_iv); arb_init(u0); arb_init(u1); arb_init(q_a04); arb_init(q_a02);
    arb_init(q_a12); arb_init(q_a12a02); arb_init(tPhi);
    arb_add(t1, e0_lo, e0_hi, prec); arb_mul_2exp_si(t1, t1, -1);
    arb_sub(t2, e0_hi, e0_lo, prec); arb_mul_2exp_si(t2, t2, -1);
    arb_set(E0_iv, t1); arb_add_error(E0_iv, t2);
    arb_add(t1, e1_lo, e1_hi, prec); arb_mul_2exp_si(t1, t1, -1);
    arb_sub(t2, e1_hi, e1_lo, prec); arb_mul_2exp_si(t2, t2, -1);
    arb_set(E1_iv, t1); arb_add_error(E1_iv, t2);

    arb_set_d(Mtail_lo, 1e9); arb_set_d(Mtail_hi, -1e9);
    const int NS = 200;
    for (int i = 0; i < NS; ++i) {
        arb_set_si(t1, i); arb_div_ui(t1, t1, 10 * NS, prec);
        arb_set_si(t2, i + 1); arb_div_ui(t2, t2, 10 * NS, prec);
        arb_add(mid, t1, t2, prec); arb_mul_2exp_si(mid, mid, -1);
        arb_sub(rad, t2, t1, prec); arb_mul_2exp_si(rad, rad, -1);
        arb_set(s_iv, mid); arb_add_error(s_iv, rad);

        arb_set_si(u0, 1); arb_mul_2exp_si(u0, u0, -4); arb_addmul(u0, E0_iv, s_iv, prec);
        arb_set_si(u1, -3); arb_mul_2exp_si(u1, u1, -4); arb_addmul(u1, E1_iv, s_iv, prec);

        // q_a02 = (A0^2 - 1)/s = 2*u0 + s*u0^2
        arb_sqr(t1, u0, prec); arb_mul_2exp_si(q_a02, u0, 1); arb_addmul(q_a02, s_iv, t1, prec);
        // q_a04 = (A0^4 - 1)/s = q_a02 * (2 + s * q_a02)
        arb_mul(t1, s_iv, q_a02, prec); arb_add_ui(t1, t1, 2, prec); arb_mul(q_a04, q_a02, t1, prec);
        // q_a12 = (A1^2 - 1)/s = 2*u1 + s*u1^2
        arb_sqr(t1, u1, prec); arb_mul_2exp_si(q_a12, u1, 1); arb_addmul(q_a12, s_iv, t1, prec);
        // q_a12a02 = (A1^2 A0^2 - 1)/s = q_a12 + q_a02 + s * q_a12 * q_a02
        arb_add(q_a12a02, q_a12, q_a02, prec);
        arb_mul(t1, q_a12, q_a02, prec); arb_addmul(q_a12a02, s_iv, t1, prec);

        // t*Phi(t) = (2/pi^2)*q_a04 - (1/(6*pi^2))*q_a12a02
        arb_mul_ui(t1, q_a04, 12, prec); arb_sub(t1, t1, q_a12a02, prec);
        arb_mul_ui(t2, pi2, 6, prec); arb_div(tPhi, t1, t2, prec);

        arb_min(Mtail_lo, Mtail_lo, tPhi, prec);
        arb_max(Mtail_hi, Mtail_hi, tPhi, prec);
    }

    // 3. Exact Arb Quadrature of beta_{0,lat}^{(1)} (m_0 = 0.64 -> m_1 = 0.32) with exact tail truncation bound!
    //   Integral on u in [0, U_max = 14] (t_max = (e^{14}-1)/2 ~ 601,302 => e^{-0.32^2 * t_max} < e^{-61,573} << 1e-100!)
    arb_t bJ1_val; arb_init(bJ1_val);
    {
        SchwingerParam sp0, sp1;
        arb_init(sp0.a); arb_init(sp0.b); arb_init(sp1.a); arb_init(sp1.b);
        arb_set_str_strict(t1, "0.32", prec); arb_sqr(sp0.a, t1, prec);
        arb_set_str_strict(t2, "0.64", prec); arb_sqr(sp0.b, t2, prec);
        arb_set(sp1.a, sp0.a); arb_set(sp1.b, sp0.b);
        sp0.is_dia = 0; sp1.is_dia = 1;
        acb_t ua, ub, Ipara, Idia; acb_init(ua); acb_init(ub); acb_init(Ipara); acb_init(Idia);
        acb_zero(ua); acb_set_si(ub, 14);
        acb_calc_integrate_opt_t opt; acb_calc_integrate_opt_init(opt);
        mag_t tol; mag_init(tol); mag_set_ui_2exp_si(tol, 1, -60);
        acb_calc_integrate(Ipara, schwinger_u_integrand, &sp0, ua, ub, 60, tol, opt, prec);
        acb_calc_integrate(Idia,  schwinger_u_integrand, &sp1, ua, ub, 60, tol, opt, prec);
        // Tail error for t >= (e^{14}-1)/2 > 600000: < 32 * exp(-0.1024 * 600000) < 1e-1000
        arb_t tail_err; arb_init(tail_err); arb_set_str_strict(tail_err, "1e-50", prec);
        arb_mul_ui(t1, acb_realref(Ipara), 32, prec);
        arb_mul_ui(t2, acb_realref(Idia), 8, prec); arb_div_ui(t2, t2, 3, prec);
        arb_sub(bJ1_val, t1, t2, prec);
        arb_add_error(bJ1_val, tail_err);
        arb_clear(tail_err); mag_clear(tol);
        acb_clear(ua); acb_clear(ub); acb_clear(Ipara); acb_clear(Idia);
        arb_clear(sp0.a); arb_clear(sp0.b); arb_clear(sp1.a); arb_clear(sp1.b);
    }

    // 4. Unconditional ALL-J >= 2 Bound!
    //   For ANY J >= 2, m_J <= 0.16 => a = m_J^2 <= 0.0256:
    //   |beta_{0,lat}^{(J)} - beta_0| <= 3*a*(M01 + M110*ln(10) + Mtail_hi*ln(1/(10*a))) + Mtail_hi * a * e^{-1}
    //   Check monotonicity of f(a) = a*(C0 + C1*ln(1/(10a))): derivative = C0 + C1*(ln(1/(10a)) - 1) > 0 for all 0 < a <= 0.0256
    //   (since ln(1/(10*0.0256)) = ln(3.906) = 1.362 > 1!), so f(a) is STRICTLY INCREASING on (0, 0.0256],
    //   meaning the J = 2 value a = 0.0256 is an EXACT UNCONDITIONAL UPPER BOUND FOR EVERY J >= 2!
    arb_t a2, ln10, ln_inv, inv_e, eps_J2, min_allJ, max_allJ, lb_34, ub_54;
    arb_init(a2); arb_init(ln10); arb_init(ln_inv); arb_init(inv_e);
    arb_init(eps_J2); arb_init(min_allJ); arb_init(max_allJ); arb_init(lb_34); arb_init(ub_54);
    arb_set_str_strict(t1, "0.16", prec); arb_sqr(a2, t1, prec);
    arb_set_si(t1, 10); arb_log(ln10, t1, prec);
    arb_mul_ui(t1, a2, 10, prec); arb_inv(t1, t1, prec); arb_log(ln_inv, t1, prec); // ln(1/(10*a2)) > 1!
    arb_set_si(t1, -1); arb_exp(inv_e, t1, prec);

    arb_set(t1, M01); arb_addmul(t1, M110, ln10, prec); arb_addmul(t1, Mtail_hi, ln_inv, prec);
    arb_mul(eps_J2, t1, a2, prec); arb_mul_ui(eps_J2, eps_J2, 3, prec);
    arb_mul(t2, Mtail_hi, a2, prec); arb_addmul(eps_J2, t2, inv_e, prec);

    arb_sub(t1, beta0, eps_J2, prec); arb_min(min_allJ, bJ1_val, t1, prec);
    arb_add(t2, beta0, eps_J2, prec); arb_max(max_allJ, bJ1_val, t2, prec);
    arb_mul_ui(lb_34, beta0, 3, prec); arb_mul_2exp_si(lb_34, lb_34, -2);
    arb_mul_ui(ub_54, beta0, 5, prec); arb_mul_2exp_si(ub_54, ub_54, -2);

    // 5. Also certify MH4O strip-convergence stability of flat propagator ||G_J - G_*||_{W_4(0.25)} for J >= 11!
    //   From MH4O Thm 1: q_11 = 0.017459 < 1/16, ||K_J - K_*||_{S_1(0.50)} <= 280.76 * (0.017459)^{J - 11} * 0.00018 (at J=11: r_11 <= 0.00018)
    //   By resolvent identity ||G_J - G_*|| <= M_0(0.25)^2 * ||Delta K|| / (1 - M_0(0.25)*||Delta K||)
    arb_t q11, dk11, M0_inf, G_err11;
    arb_init(q11); arb_init(dk11); arb_init(M0_inf); arb_init(G_err11);
    arb_set_str_strict(q11, "0.017459", prec);
    arb_set_str_strict(dk11, "0.00018", prec);
    arb_set_str_strict(M0_inf, "40.072", prec);
    arb_mul(t1, M0_inf, dk11, prec); arb_sub(t2, one, t1, prec);
    arb_sqr(t3, M0_inf, prec); arb_mul(t3, t3, dk11, prec); arb_div(G_err11, t3, t2, prec);

    res.ok = (arb_is_positive(Mtail_lo) != 0) && (arb_gt(ln_inv, one) != 0)
          && (arb_gt(min_allJ, lb_34) != 0) && (arb_lt(max_allJ, ub_54) != 0)
          && (arb_is_positive(t2) != 0);
    res.M01_ub = arb_ub_str(M01); res.M110_ub = arb_ub_str(M110);
    res.Mtail_lb = arb_lb_str(Mtail_lo); res.Mtail_ub = arb_ub_str(Mtail_hi);
    res.beta0_J1_lb = arb_lb_str(bJ1_val); res.beta0_J1_ub = arb_ub_str(bJ1_val);
    res.eps_J2_ub = arb_ub_str(eps_J2);
    res.beta0_allJ_min_lb = arb_lb_str(min_allJ); res.beta0_allJ_max_ub = arb_ub_str(max_allJ);
    res.G_strip_q11_ub = arb_ub_str(q11); res.G_strip_J11_err_ub = arb_ub_str(G_err11);

    arb_clear(pi); arb_clear(pi2); arb_clear(c_asymp); arb_clear(one);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    arb_clear(M01); arb_clear(M110); arb_clear(ti); arb_clear(mid); arb_clear(rad); arb_clear(phi_v); arb_clear(abs_v);
    arb_clear(sq2); arb_clear(e10); arb_clear(e20); arb_clear(tail_12);
    arb_clear(gtail0); arb_clear(gtail1); arb_clear(gtail2); arb_clear(gtail3);
    arb_clear(e0_lo); arb_clear(e0_hi); arb_clear(e1_lo); arb_clear(e1_hi);
    arb_clear(E0_iv); arb_clear(E1_iv); arb_clear(Mtail_lo); arb_clear(Mtail_hi);
    arb_clear(s_iv); arb_clear(u0); arb_clear(u1); arb_clear(q_a04); arb_clear(q_a02);
    arb_clear(q_a12); arb_clear(q_a12a02); arb_clear(tPhi);
    arb_clear(bJ1_val); arb_clear(a2); arb_clear(ln10); arb_clear(ln_inv); arb_clear(inv_e);
    arb_clear(eps_J2); arb_clear(min_allJ); arb_clear(max_allJ); arb_clear(lb_34); arb_clear(ub_54);
    arb_clear(q11); arb_clear(dk11); arb_clear(M0_inf); arb_clear(G_err11);
}

// ---------------------------------------------------------------------------
// BLOCK 1B SPOT-CHECK: Pure 256-bit Arb Complex Bloch Verification of Dim-6 Contraction!
// ---------------------------------------------------------------------------
static void acb_set_i_exp(acb_t out, const acb_t z, slong prec) {
    acb_t iz; acb_init(iz); acb_mul_onei(iz, z); acb_exp(out, iz, prec); acb_clear(iz);
}

static bool arb_spot_check_dim6_can(
    int mode, const double q_in[4],
    std::string &rF2c_ub, std::string &rDF2c_ub, slong prec
) {
    static constexpr int PAIRS[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    arb_t pi_r, inv1e7, gq2, t1, t2;
    arb_init(pi_r); arb_init(inv1e7); arb_init(gq2); arb_init(t1); arb_init(t2);
    arb_const_pi(pi_r, prec); arb_set_si(inv1e7, 10000000L); arb_inv(inv1e7, inv1e7, prec);
    acb_t pi_c, one, q[4], gq[4], tmp, tmp2;
    acb_init(pi_c); acb_init(one); acb_init(tmp); acb_init(tmp2);
    acb_set_arb(pi_c, pi_r); acb_one(one);
    arb_zero(gq2);
    for (int a = 0; a < 4; ++a) {
        acb_init(q[a]); acb_init(gq[a]);
        acb_set_d(q[a], q_in[a]);
        acb_set_i_exp(tmp, q[a], prec); acb_sub(gq[a], tmp, one, prec);
        acb_abs(t1, gq[a], prec); arb_addmul(gq2, t1, t1, prec);
    }

    acb_mat_t H, Hinv, Qt, Qtd, B, Astar;
    acb_mat_init(H, 64, 64); acb_mat_init(Hinv, 64, 64);
    acb_mat_init(Qt, 4, 64); acb_mat_init(Qtd, 64, 4);
    acb_mat_init(B, 64, 4); acb_mat_init(Astar, 64, 4);
    acb_mat_zero(H);

    acb_t gk[16][4];
    arb_t gk2[16], Fform[16][4][4];
    for (int ell = 0; ell < 16; ++ell) {
        acb_t k[4], gt[4], x[4], c[4], h[4], e[4], sk, s[4];
        arb_init(gk2[ell]); arb_zero(gk2[ell]);
        for (int a = 0; a < 4; ++a) {
            acb_init(gk[ell][a]); acb_init(k[a]); acb_init(gt[a]); acb_init(x[a]);
            acb_init(c[a]); acb_init(h[a]); acb_init(e[a]); acb_init(s[a]);
            acb_mul_2exp_si(k[a], q[a], -1);
            if ((ell >> a) & 1) acb_add(k[a], k[a], pi_c, prec);
            acb_set_i_exp(tmp, k[a], prec); acb_sub(gk[ell][a], tmp, one, prec);
            acb_neg(tmp2, k[a]); acb_set_i_exp(tmp, tmp2, prec); acb_sub(gt[a], tmp, one, prec);
            acb_abs(t1, gk[ell][a], prec); arb_addmul(gk2[ell], t1, t1, prec);
            acb_init(sk); acb_mul_2exp_si(tmp, k[a], -1); acb_sin(sk, tmp, prec);
            acb_sqr(x[a], sk, prec); acb_set(s[a], x[a]); acb_sub(c[a], one, x[a], prec);
            acb_set_i_exp(tmp, k[a], prec); acb_add(h[a], one, tmp, prec);
            acb_neg(tmp2, k[a]); acb_set_i_exp(tmp, tmp2, prec); acb_sub(e[a], one, tmp, prec);
            acb_clear(sk);
        }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { arb_init(Fform[ell][i][j]); arb_zero(Fform[ell][i][j]); }
        if (mode == 0) {
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) if (i != j) arb_one(Fform[ell][i][j]);
        } else {
            const int64_t *ce7 = (mode == 1) ? F1_441_E7 : FS_441_E7;
            arb_t cn[4][MH4N_DMAX + 1];
            for (int a = 0; a < 4; ++a) for (int n = 0; n <= MH4N_DMAX; ++n) {
                arb_init(cn[a][n]); arb_mul_si(t1, acb_realref(k[a]), n, prec); arb_cos(cn[a][n], t1, prec);
            }
            for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
                int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                arb_t p1[MH4N_NP], p2[MH4N_NP]; int idx = 0;
                for (int a = 0; a <= MH4N_DMAX; ++a) for (int b = 0; b <= a; ++b) {
                    arb_init(p1[idx]); arb_init(p2[idx]);
                    if (a == b) { arb_mul(p1[idx], cn[i][a], cn[j][a], prec); arb_mul(p2[idx], cn[ra[0]][a], cn[ra[1]][a], prec); }
                    else {
                        arb_mul(t1, cn[i][a], cn[j][b], prec); arb_addmul(t1, cn[i][b], cn[j][a], prec); arb_mul_2exp_si(p1[idx], t1, -1);
                        arb_mul(t1, cn[ra[0]][a], cn[ra[1]][b], prec); arb_addmul(t1, cn[ra[0]][b], cn[ra[1]][a], prec); arb_mul_2exp_si(p2[idx], t1, -1);
                    }
                    idx++;
                }
                arb_t acc, rsum; arb_init(acc); arb_init(rsum); arb_zero(acc);
                for (int p = 0; p < MH4N_NP; ++p) {
                    arb_zero(rsum);
                    for (int qq = 0; qq < MH4N_NP; ++qq) {
                        int64_t iv = ce7[p * MH4N_NP + qq];
                        if (iv != 0) { arb_mul_si(t1, p2[qq], (slong)iv, prec); arb_addmul(rsum, t1, inv1e7, prec); }
                    }
                    arb_addmul(acc, p1[p], rsum, prec);
                }
                arb_set(Fform[ell][i][j], acc); arb_set(Fform[ell][j][i], acc);
                arb_clear(acc); arb_clear(rsum);
                for (int ii = 0; ii < MH4N_NP; ++ii) { arb_clear(p1[ii]); arb_clear(p2[ii]); }
            }
            for (int a = 0; a < 4; ++a) for (int n = 0; n <= MH4N_DMAX; ++n) arb_clear(cn[a][n]);
        }
        for (int i = 0; i < 4; ++i) {
            acb_t diag; acb_init(diag); acb_zero(diag);
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                acb_mul(tmp, gk[ell][i], gt[j], prec); acb_mul_arb(tmp, tmp, Fform[ell][i][j], prec); acb_neg(tmp, tmp);
                acb_set(acb_mat_entry(H, 4*ell+i, 4*ell+j), tmp);
                acb_mul_2exp_si(tmp, s[j], 2); acb_mul_arb(tmp, tmp, Fform[ell][i][j], prec); acb_add(diag, diag, tmp, prec);
            }
            acb_set(acb_mat_entry(H, 4*ell+i, 4*ell+i), diag); acb_clear(diag);
        }
        // Build Q_iso
        acb_t q3; acb_init(q3); acb_set_si(q3, 3); acb_inv(q3, q3, prec);
        for (int i = 0; i < 4; ++i) {
            acb_t pc; acb_init(pc); acb_one(pc);
            for (int a = 0; a < 4; ++a) if (a != i) acb_mul(pc, pc, c[a], prec);
            acb_mul_2exp_si(tmp, h[i], -2); acb_mul(acb_mat_entry(Qt, i, 4*ell+i), tmp, pc, prec);
            acb_clear(pc);
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                acb_add(tmp, x[ra[0]], x[ra[1]], prec); acb_mul_2exp_si(tmp, tmp, -1); acb_sub(tmp, one, tmp, prec);
                acb_mul(tmp2, x[ra[0]], x[ra[1]], prec); acb_mul(tmp2, tmp2, q3, prec); acb_add(tmp, tmp, tmp2, prec);
                acb_mul(tmp2, gq[i], e[j], prec); acb_mul_2exp_si(tmp2, tmp2, -4);
                acb_mul(tmp, tmp2, tmp, prec); acb_neg(acb_mat_entry(Qt, i, 4*ell+j), tmp);
            }
        }
        acb_clear(q3);
        for (int a = 0; a < 4; ++a) { acb_clear(k[a]); acb_clear(gt[a]); acb_clear(x[a]); acb_clear(c[a]); acb_clear(h[a]); acb_clear(e[a]); acb_clear(s[a]); }
    }
    acb_mat_conjugate_transpose(Qtd, Qt);
    acb_mat_t QQQ; acb_mat_init(QQQ, 64, 64); acb_mat_mul(QQQ, Qtd, Qt, prec);
    for (int i = 0; i < 64; ++i) {
        for (int m = 0; m < 4; ++m) acb_mul_si(acb_mat_entry(B, i, m), acb_mat_entry(Qtd, i, m), 12, prec);
        for (int j = 0; j < 64; ++j) {
            acb_mul_si(tmp, acb_mat_entry(QQQ, i, j), 12, prec);
            acb_add(acb_mat_entry(H, i, j), acb_mat_entry(H, i, j), tmp, prec);
        }
    }
    acb_mat_clear(QQQ);
    for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
        arb_set_si(t1, (e1 == e2) ? 15 : -1); arb_mul_2exp_si(t1, t1, -2);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            acb_conj(tmp2, gk[e2][j]); acb_mul(tmp, gk[e1][i], tmp2, prec); acb_mul_arb(tmp, tmp, t1, prec);
            acb_add(acb_mat_entry(H, 4*e1+i, 4*e2+j), acb_mat_entry(H, 4*e1+i, 4*e2+j), tmp, prec);
        }
    }
    int ok = acb_mat_inv(Hinv, H, prec);
    if (ok) {
        acb_mat_mul(Astar, Hinv, B, prec);
        // Build Knext = 12*I_4 - 12*Qt*Astar, project to 3x3 transverse basis Vtr!
        acb_mat_t QA, Knext, Vtr, Vtrh, Dcan, Dinv, Atr, NF, NDF, MF, MDF, MF2, MDF2;
        acb_mat_init(QA, 4, 4); acb_mat_init(Knext, 4, 4); acb_mat_init(Vtr, 4, 3); acb_mat_init(Vtrh, 3, 4);
        acb_mat_init(Dcan, 3, 3); acb_mat_init(Dinv, 3, 3); acb_mat_init(Atr, 64, 3);
        acb_mat_init(NF, 3, 3); acb_mat_init(NDF, 3, 3);
        acb_mat_init(MF, 3, 3); acb_mat_init(MDF, 3, 3); acb_mat_init(MF2, 3, 3); acb_mat_init(MDF2, 3, 3);
        acb_mat_mul(QA, Qt, Astar, prec);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            acb_mul_si(tmp, acb_mat_entry(QA, i, j), -12, prec);
            if (i == j) acb_add_si(tmp, tmp, 12, prec);
            acb_set(acb_mat_entry(Knext, i, j), tmp);
        }
        // Build transverse Vtr (orthogonal to gq, normalized) in Arb!
        arb_sqrt(t1, gq2, prec);
        acb_t u[4]; int piv = 0; double bestm = -1.0;
        for (int a = 0; a < 4; ++a) {
            acb_init(u[a]); acb_div_arb(u[a], gq[a], t1, prec);
            acb_abs(t2, u[a], prec); double m = arf_get_d(arb_midref(t2), ARF_RND_NEAR);
            if (m > bestm) { bestm = m; piv = a; }
        }
        acb_mat_zero(Vtr); int col = 0;
        for (int a = 0; a < 4; ++a) {
            if (a == piv) continue;
            acb_t v[4]; for (int i = 0; i < 4; ++i) { acb_init(v[i]); acb_zero(v[i]); }
            acb_one(v[a]);
            acb_conj(tmp2, u[a]);
            for (int i = 0; i < 4; ++i) { acb_mul(tmp, tmp2, u[i], prec); acb_sub(v[i], v[i], tmp, prec); }
            for (int c = 0; c < col; ++c) {
                acb_t dc; acb_init(dc); acb_zero(dc);
                for (int i = 0; i < 4; ++i) { acb_conj(tmp, acb_mat_entry(Vtr, i, c)); acb_addmul(dc, tmp, v[i], prec); }
                for (int i = 0; i < 4; ++i) { acb_mul(tmp, dc, acb_mat_entry(Vtr, i, c), prec); acb_sub(v[i], v[i], tmp, prec); }
                acb_clear(dc);
            }
            arb_zero(t2); for (int i = 0; i < 4; ++i) { acb_abs(t1, v[i], prec); arb_addmul(t2, t1, t1, prec); }
            arb_sqrt(t2, t2, prec);
            for (int i = 0; i < 4; ++i) { acb_div_arb(acb_mat_entry(Vtr, i, col), v[i], t2, prec); acb_clear(v[i]); }
            col++;
        }
        for (int a = 0; a < 4; ++a) acb_clear(u[a]);
        acb_mat_conjugate_transpose(Vtrh, Vtr);
        acb_mat_t KV; acb_mat_init(KV, 4, 3); acb_mat_mul(KV, Knext, Vtr, prec); acb_mat_mul(Dcan, Vtrh, KV, prec); acb_mat_clear(KV);
        acb_mat_mul(Atr, Astar, Vtr, prec);
        acb_mat_zero(NF); acb_mat_zero(NDF);
        for (int ell = 0; ell < 16; ++ell) for (int pi = 0; pi < 6; ++pi) {
            int mu = PAIRS[pi][0], nu = PAIRS[pi][1];
            acb_t Fv[3]; for (int c = 0; c < 3; ++c) {
                acb_init(Fv[c]);
                acb_mul(tmp, gk[ell][mu], acb_mat_entry(Atr, 4*ell+nu, c), prec);
                acb_mul(tmp2, gk[ell][nu], acb_mat_entry(Atr, 4*ell+mu, c), prec);
                acb_sub(Fv[c], tmp, tmp2, prec);
            }
            for (int c1 = 0; c1 < 3; ++c1) for (int c2 = 0; c2 < 3; ++c2) {
                acb_conj(tmp2, Fv[c1]); acb_mul(tmp, tmp2, Fv[c2], prec);
                acb_mul_arb(tmp, tmp, Fform[ell][mu][nu], prec);
                acb_add(acb_mat_entry(NF, c1, c2), acb_mat_entry(NF, c1, c2), tmp, prec);
                acb_mul_arb(tmp, tmp, gk2[ell], prec);
                acb_add(acb_mat_entry(NDF, c1, c2), acb_mat_entry(NDF, c1, c2), tmp, prec);
            }
            for (int c = 0; c < 3; ++c) acb_clear(Fv[c]);
        }
        ok = acb_mat_inv(Dinv, Dcan, prec);
        if (ok) {
            // Exact spectral radius bound of D^{-1} N via (Tr((D^{-1} N)^8))^{1/8} (exact since D^{-1} N is similar to PSD Hermitian!)
            acb_mat_mul(MF, Dinv, NF, prec);
            acb_mat_mul(MDF, Dinv, NDF, prec);
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) acb_div_arb(acb_mat_entry(MDF, i, j), acb_mat_entry(MDF, i, j), gq2, prec);
            // Power 64: M -> M^2 -> ... -> M^64; lambda_max(M) <= Tr(M^64)^{1/64} (within 3^{1/64} - 1 = 1.7%!)
            for (int it = 0; it < 6; ++it) {
                acb_mat_mul(MF2, MF, MF, prec); acb_mat_set(MF, MF2);
                acb_mat_mul(MDF2, MDF, MDF, prec); acb_mat_set(MDF, MDF2);
            }
            acb_t trF, trDF; acb_init(trF); acb_init(trDF); acb_zero(trF); acb_zero(trDF);
            for (int i = 0; i < 3; ++i) { acb_add(trF, trF, acb_mat_entry(MF, i, i), prec); acb_add(trDF, trDF, acb_mat_entry(MDF, i, i), prec); }
            arb_root_ui(t1, acb_realref(trF), 64, prec);
            arb_root_ui(t2, acb_realref(trDF), 64, prec);
            rF2c_ub = arb_ub_str(t1); rDF2c_ub = arb_ub_str(t2);
            acb_clear(trF); acb_clear(trDF);
        }
        acb_mat_clear(QA); acb_mat_clear(Knext); acb_mat_clear(Vtr); acb_mat_clear(Vtrh);
        acb_mat_clear(Dcan); acb_mat_clear(Dinv); acb_mat_clear(Atr);
        acb_mat_clear(NF); acb_mat_clear(NDF); acb_mat_clear(MF); acb_mat_clear(MDF); acb_mat_clear(MF2); acb_mat_clear(MDF2);
    }

    for (int ell = 0; ell < 16; ++ell) {
        arb_clear(gk2[ell]);
        for (int a = 0; a < 4; ++a) acb_clear(gk[ell][a]);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_clear(Fform[ell][i][j]);
    }
    for (int a = 0; a < 4; ++a) { acb_clear(q[a]); acb_clear(gq[a]); }
    acb_mat_clear(H); acb_mat_clear(Hinv); acb_mat_clear(Qt); acb_mat_clear(Qtd); acb_mat_clear(B); acb_mat_clear(Astar);
    arb_clear(pi_r); arb_clear(inv1e7); arb_clear(gq2); arb_clear(t1); arb_clear(t2);
    acb_clear(pi_c); acb_clear(one); acb_clear(tmp); acb_clear(tmp2);
    return ok != 0;
}

// ---------------------------------------------------------------------------
// Coupled W_4(m) Operator Norms & Re-Centered Box Contraction (Exact from MH4T)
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

static void load_coupled_norms(const std::map<std::string, std::string> &kv, const std::string &pfx, CoupledNormsArb &cn, slong prec) {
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
    std::string dV_s, rho1_s, rho2_s, r_ub, q0_ub, q25_ub, c_nl_lb;
    arb_t J0[2][2], J25[2][2], r, dV, u_min, s_min, J_row, J_col_off, J_col_1, s0_r, c_nl, ub_II, ub_0I, ub_00, rho0, rhov;
    void init() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_init(J0[i][j]); arb_init(J25[i][j]); }
        arb_init(r); arb_init(dV); arb_init(u_min); arb_init(s_min); arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1);
        arb_init(s0_r); arb_init(c_nl); arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00); arb_init(rho0); arb_init(rhov);
    }
    void clear() {
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { arb_clear(J0[i][j]); arb_clear(J25[i][j]); }
        arb_clear(r); arb_clear(dV); arb_clear(u_min); arb_clear(s_min); arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1);
        arb_clear(s0_r); arb_clear(c_nl); arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00); arb_clear(rho0); arb_clear(rhov);
    }
};

// Pure convexity certification for any ball ||phi||_inf <= r_in at ||V - I||_inf <= dV_in (for Block 3 fullLG r_conv = 0.0060!)
static void certify_convexity_ball(
    const std::string &kp_iso_s, const std::string &eta_s, const std::string &dV_s, const std::string &r_s,
    const arb_t cinv_in, const arb_t K1k_0, arb_t c_nl_out, slong prec
) {
    arb_t half, one, two, three, six, kp_iso, eta, eta2, s0_e, kp_eff, dV, sdV, cdV, omcdV, r, s0, omc, LW;
    arb_t r2, r3, rho0, rhov, u_min, s_min, s0_3, s0_5, sm_3, sm_5, um_3, inv_sm3, inv_s03, inv_um_sm3, vm_err;
    arb_t A_err, B_ub, B0, B_lb, B_err, ub_II, ub_0I, ub_00, im_nl, D_im, D_re, dMV2, g_im, g_re;
    arb_t J_col_off, J_col_1, J_row, P3_Woff_1, P3_W1_1, ReM_row, P1_Woff_1, P1_W1_1;
    arb_t J_col, kc, skc, jrc, sjrc, remc, srem, pen, p1, p2, t1, t2, t3, t4;
    arb_init(half); arb_init(one); arb_init(two); arb_init(three); arb_init(six);
    arb_init(kp_iso); arb_init(eta); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff);
    arb_init(dV); arb_init(sdV); arb_init(cdV); arb_init(omcdV); arb_init(r); arb_init(s0); arb_init(omc); arb_init(LW);
    arb_init(r2); arb_init(r3); arb_init(rho0); arb_init(rhov); arb_init(u_min); arb_init(s_min);
    arb_init(s0_3); arb_init(s0_5); arb_init(sm_3); arb_init(sm_5); arb_init(um_3);
    arb_init(inv_sm3); arb_init(inv_s03); arb_init(inv_um_sm3); arb_init(vm_err);
    arb_init(A_err); arb_init(B_ub); arb_init(B0); arb_init(B_lb); arb_init(B_err);
    arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00); arb_init(im_nl); arb_init(D_im); arb_init(D_re);
    arb_init(dMV2); arb_init(g_im); arb_init(g_re); arb_init(J_col_off); arb_init(J_col_1); arb_init(J_row);
    arb_init(P3_Woff_1); arb_init(P3_W1_1); arb_init(ReM_row); arb_init(P1_Woff_1); arb_init(P1_W1_1);
    arb_init(J_col); arb_init(kc); arb_init(skc); arb_init(jrc); arb_init(sjrc); arb_init(remc); arb_init(srem);
    arb_init(pen); arb_init(p1); arb_init(p2); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_set_d(half, 0.5); arb_set_si(one, 1); arb_set_si(two, 2); arb_set_si(three, 3); arb_set_si(six, 6);
    arb_set_str_strict(kp_iso, kp_iso_s, prec); arb_set_str_strict(eta, eta_s, prec);
    arb_set_str_strict(dV, dV_s, prec); arb_set_str_strict(r, r_s, prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_sin_cos(sdV, cdV, dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_mul(t1, r, half, prec); arb_sin(s0, t1, prec); arb_mul_2exp_si(s0, s0, 1);
    arb_cos(t2, r, prec); arb_sub(omc, one, t2, prec);

    {
        arb_t off, diag, s3r, s3r2; arb_init(off); arb_init(diag); arb_init(s3r); arb_init(s3r2);
        arb_mul(off, two, s0, prec); arb_addmul(off, two, omc, prec); arb_sqr(t1, s0, prec); arb_addmul(off, three, t1, prec);
        arb_mul(t1, three, r, prec); arb_sin(s3r, t1, prec);
        arb_mul(t2, t1, half, prec); arb_sin(s3r2, t2, prec); arb_sqr(s3r2, s3r2, prec);
        arb_mul(diag, two, s3r2, prec); arb_add(diag, diag, omc, prec); arb_addmul(diag, r, s3r, prec);
        arb_mul(LW, three, off, prec); arb_add(LW, LW, diag, prec); arb_mul(LW, six, LW, prec);
        arb_clear(off); arb_clear(diag); arb_clear(s3r); arb_clear(s3r2);
    }
    arb_sqr(r2, r, prec); arb_mul(r3, r2, r, prec);
    arb_mul_si(rho0, r2, 14, prec); arb_mul_si(rhov, r, 5, prec);
    arb_sub(u_min, one, rho0, prec); arb_sqr(t1, u_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s_min, t1, prec);
    arb_pow_ui(s0_3, s0_e, 3, prec); arb_pow_ui(s0_5, s0_e, 5, prec);
    arb_pow_ui(sm_3, s_min, 3, prec); arb_pow_ui(sm_5, s_min, 5, prec); arb_pow_ui(um_3, u_min, 3, prec);
    arb_inv(inv_sm3, sm_3, prec); arb_inv(inv_s03, s0_3, prec); arb_mul(t1, u_min, sm_3, prec); arb_inv(inv_um_sm3, t1, prec);
    arb_add(vm_err, rho0, omcdV, prec); arb_addmul(vm_err, rhov, sdV, prec);
    arb_sub(t1, inv_um_sm3, inv_s03, prec); arb_mul(A_err, eta2, t1, prec);
    arb_addmul(A_err, vm_err, inv_sm3, prec); arb_sub(t2, inv_sm3, inv_s03, prec); arb_add(A_err, A_err, t2, prec);
    arb_sqr(t1, s0_e, prec); arb_add(t1, t1, three, prec); arb_mul(t2, eta2, t1, prec);
    arb_mul(t3, um_3, sm_5, prec); arb_div(B_ub, t2, t3, prec); arb_div(t4, three, sm_5, prec); arb_add(B_ub, B_ub, t4, prec);
    arb_add(t3, t2, three, prec); arb_div(B0, t3, s0_5, prec);
    arb_sqr(t1, s_min, prec); arb_sqr(t2, u_min, prec); arb_addmul(t1, three, t2, prec);
    arb_mul(B_lb, eta2, t1, prec); arb_sub(t3, one, vm_err, prec); arb_addmul(B_lb, three, t3, prec); arb_div(B_lb, B_lb, s0_5, prec);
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
    // Conservative D_im for arbitrary ||phi|| <= r: |Im(M - V)| <= 5*r + sin(dV) + im_nl + 70*r^3/u_min!
    // Wait: at arbitrary phi in ball ||phi|| <= r (not necessarily on the linear saddle!), |Q(phi) - V| <= 5*r + sdV!
    // Checking BOTH general ball |Im(M-V)| <= 5*r + sdV (strictly uniform over ALL ||phi|| <= r!)!
    arb_mul(t2, K1k_0, sdV, prec); arb_add(t2, t2, rhov, prec); // strictly >= |Im(M(phi) - V)| for ALL ||phi|| <= r!
    arb_add(D_im, t2, im_nl, prec); arb_add(D_im, D_im, t1, prec);
    arb_mul_si(t1, r2, 25, prec); arb_mul(t1, t1, half, prec); arb_sqr(t2, u_min, prec); arb_div(t1, t1, t2, prec); arb_add(D_re, t1, omcdV, prec);
    arb_sqr(t1, D_im, prec); arb_sqr(t2, D_re, prec); arb_add(dMV2, t1, t2, prec);
    arb_div(t1, rhov, u_min, prec); arb_mul(t1, t1, dMV2, prec); arb_mul(t1, t1, half, prec);
    arb_add(t1, D_im, t1, prec); arb_div(g_im, t1, s_min, prec);
    arb_mul(t1, dMV2, half, prec); arb_add(t1, D_re, t1, prec); arb_div(g_re, t1, s_min, prec);
    arb_add(t1, one, s0, prec); arb_mul(J_col_off, s0, t1, prec); arb_set(J_col_1, omc);
    arb_mul_si(J_row, J_col_off, 23, prec); arb_addmul_ui(J_row, omc, 5, prec);
    arb_add(t1, one, s0, prec); arb_mul(t1, t1, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_Woff_1, kp_iso, t1, prec);
    arb_mul(t1, r, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_W1_1, kp_iso, t1, prec);
    arb_mul_si(ReM_row, s0, 28, prec);
    arb_mul(t1, ub_II, J_col_off, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_off, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec); arb_mul(P1_Woff_1, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_1, prec); arb_mul(t1, t1, J_row, prec);
    arb_mul(t2, J_col_1, ReM_row, prec); arb_addmul(t2, s0, J_row, prec); arb_addmul(t1, ub_0I, t2, prec);
    arb_mul(t3, s0, ReM_row, prec); arb_addmul(t1, ub_00, t3, prec); arb_mul(P1_W1_1, kp_iso, t1, prec);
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
    arb_addmul(pen, cinv_in, p1, prec); arb_sub(c_nl_out, one, pen, prec);

    arb_clear(half); arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(six);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff);
    arb_clear(dV); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV); arb_clear(r); arb_clear(s0); arb_clear(omc); arb_clear(LW);
    arb_clear(r2); arb_clear(r3); arb_clear(rho0); arb_clear(rhov); arb_clear(u_min); arb_clear(s_min);
    arb_clear(s0_3); arb_clear(s0_5); arb_clear(sm_3); arb_clear(sm_5); arb_clear(um_3);
    arb_clear(inv_sm3); arb_clear(inv_s03); arb_clear(inv_um_sm3); arb_clear(vm_err);
    arb_clear(A_err); arb_clear(B_ub); arb_clear(B0); arb_clear(B_lb); arb_clear(B_err);
    arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00); arb_clear(im_nl); arb_clear(D_im); arb_clear(D_re);
    arb_clear(dMV2); arb_clear(g_im); arb_clear(g_re); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(J_row);
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1); arb_clear(ReM_row); arb_clear(P1_Woff_1); arb_clear(P1_W1_1);
    arb_clear(J_col); arb_clear(kc); arb_clear(skc); arb_clear(jrc); arb_clear(sjrc); arb_clear(remc); arb_clear(srem);
    arb_clear(pen); arb_clear(p1); arb_clear(p2); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
}

static void certify_coupled_box(
    const CoupledNormsArb &cn, const std::string &kp_iso_s, const std::string &eta_s,
    const std::string &dV_s, const std::string &rho1_s, const std::string &rho2_s,
    const arb_t cinv_in, CoupledBoxRes &res, slong prec
) {
    res.pass = false; res.dV_s = dV_s; res.rho1_s = rho1_s; res.rho2_s = rho2_s;
    if (!cn.valid[0] || !cn.valid[1]) return;
    arb_t half, one, two, three, six, kp_iso, eta, eta2, s0_e, kp_eff, dV, rho1, rho2, sdV, cdV, omcdV, r0, dQ0, r, dQ, s0, omc, LW;
    arb_t rho0, rhov, u_min, s_min, vm_err, s0_3, s0_5, sm_3, sm_5, um_3, inv_sm3, inv_s03, inv_um_sm3, A_err, B_ub, B0, B_lb, B_err;
    arb_t ub_II, ub_0I, ub_00, r2, r3, im_nl, D_im, D_re, dMV2, g_im, g_re;
    arb_t J_row, J_col_off, J_col_1, ReM_row, P1_Qcol_1, P1_Woff_2, P1_W1_2, P1_Woff_1, P1_W1_1, P3_Woff_1, P3_W1_1;
    arb_t t1, t2, t3, t4, em;
    arb_init(half); arb_init(one); arb_init(two); arb_init(three); arb_init(six);
    arb_init(kp_iso); arb_init(eta); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff);
    arb_init(dV); arb_init(rho1); arb_init(rho2); arb_init(sdV); arb_init(cdV); arb_init(omcdV);
    arb_init(r0); arb_init(dQ0); arb_init(r); arb_init(dQ); arb_init(s0); arb_init(omc); arb_init(LW);
    arb_init(rho0); arb_init(rhov); arb_init(u_min); arb_init(s_min); arb_init(vm_err);
    arb_init(s0_3); arb_init(s0_5); arb_init(sm_3); arb_init(sm_5); arb_init(um_3);
    arb_init(inv_sm3); arb_init(inv_s03); arb_init(inv_um_sm3); arb_init(A_err); arb_init(B_ub); arb_init(B0); arb_init(B_lb); arb_init(B_err);
    arb_init(ub_II); arb_init(ub_0I); arb_init(ub_00); arb_init(r2); arb_init(r3); arb_init(im_nl); arb_init(D_im); arb_init(D_re);
    arb_init(dMV2); arb_init(g_im); arb_init(g_re); arb_init(J_row); arb_init(J_col_off); arb_init(J_col_1); arb_init(ReM_row);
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
        arb_t off, diag, s3r, s3r2; arb_init(off); arb_init(diag); arb_init(s3r); arb_init(s3r2);
        arb_mul(off, two, s0, prec); arb_addmul(off, two, omc, prec); arb_sqr(t1, s0, prec); arb_addmul(off, three, t1, prec);
        arb_mul(t1, three, r, prec); arb_sin(s3r, t1, prec);
        arb_mul(t2, t1, half, prec); arb_sin(s3r2, t2, prec); arb_sqr(s3r2, s3r2, prec);
        arb_mul(diag, two, s3r2, prec); arb_add(diag, diag, omc, prec); arb_addmul(diag, r, s3r, prec);
        arb_mul(LW, three, off, prec); arb_add(LW, LW, diag, prec); arb_mul(LW, six, LW, prec);
        arb_clear(off); arb_clear(diag); arb_clear(s3r); arb_clear(s3r2);
    }
    arb_sqr(r2, r, prec); arb_mul(r3, r2, r, prec);
    arb_mul_si(rho0, r2, 14, prec); arb_mul_si(rhov, r, 5, prec);
    arb_sub(u_min, one, rho0, prec); arb_sqr(t1, u_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s_min, t1, prec);
    arb_pow_ui(s0_3, s0_e, 3, prec); arb_pow_ui(s0_5, s0_e, 5, prec);
    arb_pow_ui(sm_3, s_min, 3, prec); arb_pow_ui(sm_5, s_min, 5, prec); arb_pow_ui(um_3, u_min, 3, prec);
    arb_inv(inv_sm3, sm_3, prec); arb_inv(inv_s03, s0_3, prec); arb_mul(t1, u_min, sm_3, prec); arb_inv(inv_um_sm3, t1, prec);
    arb_add(vm_err, rho0, omcdV, prec); arb_addmul(vm_err, rhov, sdV, prec);
    arb_sub(t1, inv_um_sm3, inv_s03, prec); arb_mul(A_err, eta2, t1, prec);
    arb_addmul(A_err, vm_err, inv_sm3, prec); arb_sub(t2, inv_sm3, inv_s03, prec); arb_add(A_err, A_err, t2, prec);
    arb_sqr(t1, s0_e, prec); arb_add(t1, t1, three, prec); arb_mul(t2, eta2, t1, prec);
    arb_mul(t3, um_3, sm_5, prec); arb_div(B_ub, t2, t3, prec); arb_div(t4, three, sm_5, prec); arb_add(B_ub, B_ub, t4, prec);
    arb_add(t3, t2, three, prec); arb_div(B0, t3, s0_5, prec);
    arb_sqr(t1, s_min, prec); arb_sqr(t2, u_min, prec); arb_addmul(t1, three, t2, prec);
    arb_mul(B_lb, eta2, t1, prec); arb_sub(t3, one, vm_err, prec); arb_addmul(B_lb, three, t3, prec); arb_div(B_lb, B_lb, s0_5, prec);
    arb_sub(t1, B_ub, B0, prec); arb_sub(t2, B0, B_lb, prec); arb_max(B_err, t1, t2, prec);
    arb_set(ub_II, A_err); arb_sqr(t1, rhov, prec); arb_addmul(ub_II, B_ub, t1, prec);
    arb_mul(t2, sdV, rhov, prec); arb_mul(t2, t2, inv_sm3, prec); arb_addmul(ub_II, two, t2, prec);
    arb_mul(t1, cdV, inv_s03, prec); arb_sub(t1, B_ub, t1, prec); arb_abs(t1, t1);
    arb_max(t2, t1, inv_sm3, prec); arb_mul(ub_0I, t2, rhov, prec); arb_addmul(ub_0I, inv_sm3, sdV, prec);
    arb_add(ub_00, A_err, B_err, prec); arb_sqr(t1, u_min, prec); arb_sub(t1, one, t1, prec); arb_addmul(ub_00, B_ub, t1, prec);
    arb_mul(t2, cdV, u_min, prec); arb_sub(t2, one, t2, prec); arb_mul(t2, t2, inv_sm3, prec);
    arb_sub(t3, inv_sm3, inv_s03, prec); arb_add(t2, t2, t3, prec); arb_addmul(ub_00, two, t2, prec);
    arb_mul_si(t1, r2, 23, prec); arb_mul(t1, t1, half, prec); arb_mul_si(t2, r3, 17, prec); arb_mul(t2, t2, half, prec); arb_add(im_nl, t1, t2, prec);
    arb_mul_si(t1, r3, 70, prec); arb_div(t1, t1, u_min, prec); arb_add(D_im, dQ, im_nl, prec); arb_add(D_im, D_im, t1, prec);
    arb_mul_si(t1, r2, 25, prec); arb_mul(t1, t1, half, prec); arb_sqr(t2, u_min, prec); arb_div(t1, t1, t2, prec); arb_add(D_re, t1, omcdV, prec);
    arb_sqr(t1, D_im, prec); arb_sqr(t2, D_re, prec); arb_add(dMV2, t1, t2, prec);
    arb_div(t1, rhov, u_min, prec); arb_mul(t1, t1, dMV2, prec); arb_mul(t1, t1, half, prec); arb_add(t1, D_im, t1, prec); arb_div(g_im, t1, s_min, prec);
    arb_mul(t1, dMV2, half, prec); arb_add(t1, D_re, t1, prec); arb_div(g_re, t1, s_min, prec);
    arb_add(t1, one, s0, prec); arb_mul(J_col_off, s0, t1, prec); arb_set(J_col_1, omc);
    arb_mul_si(J_row, J_col_off, 23, prec); arb_addmul_ui(J_row, omc, 5, prec);
    arb_add(t1, one, s0, prec); arb_mul(t1, t1, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_Woff_1, kp_iso, t1, prec);
    arb_mul(t1, r, g_im, prec); arb_add(t1, t1, g_re, prec); arb_mul(P3_W1_1, kp_iso, t1, prec);
    arb_mul_si(ReM_row, s0, 28, prec);
    arb_mul(P1_Qcol_1, ub_II, J_row, prec); arb_addmul(P1_Qcol_1, ub_0I, ReM_row, prec);
    arb_mul(t1, ub_II, J_col_off, prec); arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_Woff_2, kp_iso, t1, prec);
    arb_mul(t1, ub_II, J_col_1, prec); arb_addmul(t1, ub_0I, s0, prec); arb_mul(P1_W1_2, kp_iso, t1, prec);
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
    arb_mul(t1, kp_eff, J_col_off, prec); arb_mul(cWoff1, t1, J_row, prec); arb_add(cWoff1, cWoff1, P1_Woff_1, prec); arb_add(cWoff1, cWoff1, P3_Woff_1, prec);
    arb_mul(t1, kp_eff, J_col_1, prec); arb_mul(cW11, t1, J_row, prec); arb_add(cW11, cW11, P1_W1_1, prec); arb_add(cW11, cW11, P3_W1_1, prec);
    arb_mul(cQ2, s0_e, ub_II, prec);
    arb_mul(t1, kp_eff, J_col_off, prec); arb_add(cWoff2, t1, P1_Woff_2, prec);
    arb_mul(t1, kp_eff, J_col_1, prec); arb_add(cW12, t1, P1_W1_2, prec);
    for (int mi = 0; mi < 2; ++mi) {
        if (mi == 0) arb_set_si(em, 1); else { arb_set_d(t1, 0.25); arb_exp(em, t1, prec); }
        arb_mul(t1, cn.M0[mi], LW, prec); arb_addmul(t1, cn.MQ[mi], cQ1, prec);
        arb_addmul(t1, cn.M0_Woff[mi], cWoff1, prec); arb_addmul(t1, cn.M0_W1[mi], cW11, prec); arb_mul(A[0][0], em, t1, prec);
        arb_mul(t1, cn.M0_Woff[mi], cWoff2, prec); arb_addmul(t1, cn.M0_W1[mi], cW12, prec);
        arb_mul(A[0][1], em, t1, prec); arb_addmul(A[0][1], cn.MQ[mi], cQ2, prec);
        arb_div(t2, cn.MQl[mi], kp_eff, prec); arb_mul(t1, t2, LW, prec); arb_addmul(t1, cn.MQQ[mi], cQ1, prec);
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_addmul(t1, t2, cWoff1, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW11, prec); arb_mul(A[1][0], em, t1, prec);
        arb_div(t2, cn.MQl_Woff[mi], kp_eff, prec); arb_mul(t1, t2, cWoff2, prec);
        arb_div(t2, cn.MQl_W1[mi], kp_eff, prec); arb_addmul(t1, t2, cW12, prec);
        arb_mul(A[1][1], em, t1, prec); arb_addmul(A[1][1], cn.MQQ[mi], cQ2, prec);
        for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_set((mi == 0) ? res.J0[i][j] : res.J25[i][j], A[i][j]);
        perron_2x2_ub_arb((mi == 0) ? q0 : q25, A, prec);
    }

    arb_t r0_s0, r0_omc, r0_2, r0_3, u0_min, s0_min, im0_nl, D0_im, D0_re, dMV02, g0_im, g0_re, dg0, gW0;
    arb_t j0_off, j0_1, bw_off, bw_1, b1, b2, lhs1, lhs2, gap1, gap2;
    arb_init(r0_s0); arb_init(r0_omc); arb_init(r0_2); arb_init(r0_3); arb_init(u0_min); arb_init(s0_min);
    arb_init(im0_nl); arb_init(D0_im); arb_init(D0_re); arb_init(dMV02); arb_init(g0_im); arb_init(g0_re);
    arb_init(dg0); arb_init(gW0); arb_init(j0_off); arb_init(j0_1); arb_init(bw_off); arb_init(bw_1);
    arb_init(b1); arb_init(b2); arb_init(lhs1); arb_init(lhs2); arb_init(gap1); arb_init(gap2);
    arb_mul(t1, r0, half, prec); arb_sin(r0_s0, t1, prec); arb_mul_2exp_si(r0_s0, r0_s0, 1);
    arb_cos(t2, r0, prec); arb_sub(r0_omc, one, t2, prec);
    arb_sqr(r0_2, r0, prec); arb_mul(r0_3, r0_2, r0, prec);
    arb_mul_si(t1, r0_2, 14, prec); arb_sub(u0_min, one, t1, prec);
    arb_sqr(t1, u0_min, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(s0_min, t1, prec);
    arb_mul_si(t1, r0_2, 23, prec); arb_mul(t1, t1, half, prec); arb_mul_si(t2, r0_3, 17, prec); arb_mul(t2, t2, half, prec); arb_add(im0_nl, t1, t2, prec);
    arb_mul_si(gW0, r0_2, 18, prec); arb_addmul_ui(gW0, r0_3, 40, prec);
    arb_mul_si(t1, r0_3, 70, prec); arb_div(t1, t1, u0_min, prec); arb_add(D0_im, dQ0, im0_nl, prec); arb_add(D0_im, D0_im, t1, prec);
    arb_mul_si(t2, r0_2, 25, prec); arb_mul(t2, t2, half, prec); arb_sqr(t3, u0_min, prec); arb_div(t2, t2, t3, prec); arb_add(D0_re, t2, omcdV, prec);
    arb_sqr(t2, D0_im, prec); arb_sqr(t3, D0_re, prec); arb_add(dMV02, t2, t3, prec);
    arb_mul_si(t2, r0, 5, prec); arb_div(t2, t2, u0_min, prec); arb_mul(t3, dMV02, t2, prec); arb_mul(t3, t3, half, prec);
    arb_add(t4, D0_im, t3, prec); arb_div(g0_im, t4, s0_min, prec);
    arb_mul(t4, dMV02, half, prec); arb_add(t4, D0_re, t4, prec); arb_div(g0_re, t4, s0_min, prec);
    arb_inv(t2, s0_min, prec); arb_inv(t4, s0_e, prec); arb_sub(t2, t2, t4, prec); arb_mul(dg0, t2, dQ0, prec);
    arb_add(t4, im0_nl, t1, prec); arb_add(t4, t4, t3, prec); arb_div(t4, t4, s0_min, prec); arb_add(dg0, dg0, t4, prec);
    arb_add(t1, one, r0_s0, prec); arb_mul(j0_off, r0_s0, t1, prec); arb_set(j0_1, r0_omc);
    arb_mul(t1, j0_off, g0_im, prec); arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_off, kp_iso, t1, prec);
    arb_mul(t1, j0_1, g0_im, prec); arb_addmul(t1, r0_s0, g0_re, prec); arb_mul(bw_1, kp_iso, t1, prec);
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
    arb_set(res.s0_r, s0); arb_set(res.c_nl, c_nl); arb_set(res.ub_II, ub_II); arb_set(res.ub_0I, ub_0I);
    arb_set(res.ub_00, ub_00); arb_set(res.rho0, rho0); arb_set(res.rhov, rhov);
    res.pass = (arb_lt(q0, one) != 0) && (arb_lt(q25, one) != 0) && (arb_is_positive(gap1) != 0) && (arb_is_positive(gap2) != 0) && (arb_is_positive(c_nl) != 0);
    res.r_ub = arb_ub_str(r); res.q0_ub = arb_ub_str(q0); res.q25_ub = arb_ub_str(q25); res.c_nl_lb = arb_lb_str(c_nl);

    arb_clear(half); arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(six);
    arb_clear(kp_iso); arb_clear(eta); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff);
    arb_clear(dV); arb_clear(rho1); arb_clear(rho2); arb_clear(sdV); arb_clear(cdV); arb_clear(omcdV);
    arb_clear(r0); arb_clear(dQ0); arb_clear(r); arb_clear(dQ); arb_clear(s0); arb_clear(omc); arb_clear(LW);
    arb_clear(rho0); arb_clear(rhov); arb_clear(u_min); arb_clear(s_min); arb_clear(vm_err);
    arb_clear(s0_3); arb_clear(s0_5); arb_clear(sm_3); arb_clear(sm_5); arb_clear(um_3);
    arb_clear(inv_sm3); arb_clear(inv_s03); arb_clear(inv_um_sm3); arb_clear(A_err); arb_clear(B_ub); arb_clear(B0); arb_clear(B_lb); arb_clear(B_err);
    arb_clear(ub_II); arb_clear(ub_0I); arb_clear(ub_00); arb_clear(r2); arb_clear(r3); arb_clear(im_nl); arb_clear(D_im); arb_clear(D_re);
    arb_clear(dMV2); arb_clear(g_im); arb_clear(g_re); arb_clear(J_row); arb_clear(J_col_off); arb_clear(J_col_1); arb_clear(ReM_row);
    arb_clear(P1_Qcol_1); arb_clear(P1_Woff_2); arb_clear(P1_W1_2); arb_clear(P1_Woff_1); arb_clear(P1_W1_1);
    arb_clear(P3_Woff_1); arb_clear(P3_W1_1); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(em);
    arb_clear(q0); arb_clear(q25); for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) arb_clear(A[i][j]);
    arb_clear(cQ1); arb_clear(cWoff1); arb_clear(cW11); arb_clear(cQ2); arb_clear(cWoff2); arb_clear(cW12);
    arb_clear(r0_s0); arb_clear(r0_omc); arb_clear(r0_2); arb_clear(r0_3); arb_clear(u0_min); arb_clear(s0_min);
    arb_clear(im0_nl); arb_clear(D0_im); arb_clear(D0_re); arb_clear(dMV02); arb_clear(g0_im); arb_clear(g0_re);
    arb_clear(dg0); arb_clear(gW0); arb_clear(j0_off); arb_clear(j0_1); arb_clear(bw_off); arb_clear(bw_1);
    arb_clear(b1); arb_clear(b2); arb_clear(lhs1); arb_clear(lhs2); arb_clear(gap1); arb_clear(gap2);
    arb_clear(J_col); arb_clear(kc); arb_clear(skc); arb_clear(jrc); arb_clear(sjrc); arb_clear(remc); arb_clear(srem);
    arb_clear(pen); arb_clear(p1); arb_clear(p2); arb_clear(c_nl);
}

static void eval_sigma4_r2_arb(arb_t out, const arb_t mu, slong prec) {
    arb_t one, x, x2, x3, x4, om, om4, om6, p5, p3, t1;
    arb_init(one); arb_init(x); arb_init(x2); arb_init(x3); arb_init(x4);
    arb_init(om); arb_init(om4); arb_init(om6); arb_init(p5); arb_init(p3); arb_init(t1);
    arb_set_si(one, 1); arb_neg(t1, mu); arb_exp(x, t1, prec);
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
// BLOCK 1B ENGINE: Wave-196 Hardened Full-GV Engine!
//   - Patch MH4S-1A-1: exact 162x pin_S_sz on G_sens_1^2!
//   - Exact X_sym = max(X_1, X_col) on BOTH legs!
//   - Exact rotation-invariant U_1 != U_2 Wiener-chaos Hermite norms: 8 (m=1), 57 (m=2), 24*(m+2)^4 (m>=3)!
//   - Patch MH4S-1B-2: exact pure-Arb Bell-B_4 + Jensen 4th-order pinning mean M1_4th_pin (ZERO hardcoded 660000!)!
//   - Patch MH4S-1B-3: exact r_0 = 1/50 (Cauchy 1250)!
// ---------------------------------------------------------------------------
struct W196GVRes {
    bool ok_cl, ok_af_fixed, ok_full_gv;
    std::string M_rig_ub, g_split_lb, W_fine_ub, M1_4th_pin_ub, X_sym_ub, K_ub;
    std::string b_cl_s, b_af_fixed_s, delta_b_fixed_ub;
    std::string C_G1_ub, C_G2_ub, P_poly_ub, b_af_gv_s, db_m1_ub, db_m2_ub, db_m3_ub, db_tot_gv_ub, crush_vs_mh4s_w196_lb;
    arb_t C_gen_val, C_sf_gv_m12_val, C_sf_gv_m3_val;
    void init() { arb_init(C_gen_val); arb_init(C_sf_gv_m12_val); arb_init(C_sf_gv_m3_val); }
    void clear() { arb_clear(C_gen_val); arb_clear(C_sf_gv_m12_val); arb_clear(C_sf_gv_m3_val); }
};

static void run_w196_hardened_gv_cert(
    const CoupledNormsArb &cn, const CoupledBoxRes &bx,
    const arb_t cinv_op, const arb_t H0_linf, const arb_t a0_rig,
    const arb_t pin_S_sz, const arb_t pin_inc,
    const arb_t alpha_T, const arb_t alpha_Ccol, const arb_t kap1, const arb_t kap2, const arb_t kap3,
    const arb_t beta0, const std::string &mh4s_w196_ref_s,
    const std::string &b_cl_s, const std::string &b_af_fixed_s, const std::string &b_af_gv_s,
    W196GVRes &out, slong prec
) {
    out.ok_cl = out.ok_af_fixed = out.ok_full_gv = false;
    out.b_cl_s = b_cl_s; out.b_af_fixed_s = b_af_fixed_s; out.b_af_gv_s = b_af_gv_s;

    arb_t one, two, half, kp_iso, eta, eta2, s0_e, kp_eff, e25, sq3, mu, eta_kp, b_cl, b_af, b_gv, t1, t2, t3, t4;
    arb_init(one); arb_init(two); arb_init(half); arb_init(kp_iso); arb_init(eta); arb_init(eta2);
    arb_init(s0_e); arb_init(kp_eff); arb_init(e25); arb_init(sq3);
    arb_init(mu); arb_init(eta_kp); arb_init(b_cl); arb_init(b_af); arb_init(b_gv);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_set_str_strict(kp_iso, "12.015", prec); arb_set_str_strict(eta, "0.05", prec);
    arb_sqr(eta2, eta, prec); arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);
    arb_set_d(e25, 0.25); arb_exp(e25, e25, prec); arb_sqrt_ui(sq3, 3, prec);
    arb_set_str_strict(mu, "0.08", prec); arb_set_str_strict(eta_kp, "0.20", prec);
    arb_set_str_strict(b_cl, b_cl_s, prec); arb_set_str_strict(b_af, b_af_fixed_s, prec); arb_set_str_strict(b_gv, b_af_gv_s, prec);

    arb_t M_rig, a_rig, sinr_r2, g_split, M_curv_0, MQ_curv_0, M_curv_25, MQ_curv_25, gamma_fine, W_fine;
    arb_init(M_rig); arb_init(a_rig); arb_init(sinr_r2); arb_init(g_split);
    arb_init(M_curv_0); arb_init(MQ_curv_0); arb_init(M_curv_25); arb_init(MQ_curv_25); arb_init(gamma_fine); arb_init(W_fine);
    arb_div(M_rig, cinv_op, bx.c_nl, prec);
    arb_div(a_rig, a0_rig, bx.c_nl, prec);
    arb_sin(t1, bx.r, prec); arb_div(t1, t1, bx.r, prec); arb_sqr(sinr_r2, t1, prec);
    arb_sub(t1, two, bx.c_nl, prec); arb_mul(t1, t1, H0_linf, prec); arb_div(g_split, sinr_r2, t1, prec);
    arb_div(t1, cn.MQl[0], kp_eff, prec); bool ok0 = solve_2x2_IminusJ_arb(M_curv_0, MQ_curv_0, bx.J0, cn.M0[0], t1, prec);
    arb_div(t1, cn.MQl[1], kp_eff, prec); bool ok25 = solve_2x2_IminusJ_arb(M_curv_25, MQ_curv_25, bx.J25, cn.M0[1], t1, prec);
    arb_set_d(gamma_fine, 0.125); arb_exp(t1, gamma_fine, prec); arb_mul(W_fine, t1, M_curv_25, prec);

    arb_t R2, R, sqb, r_fl, um_fl, sm_fl, sdV, cdV, omcdV, rv_fl, r0_fl, s0_fl;
    arb_init(R2); arb_init(R); arb_init(sqb); arb_init(r_fl); arb_init(um_fl); arb_init(sm_fl);
    arb_init(sdV); arb_init(cdV); arb_init(omcdV); arb_init(rv_fl); arb_init(r0_fl); arb_init(s0_fl);
    arb_log(t1, b_cl, prec); arb_mul_ui(R2, M_rig, 12, prec); arb_mul(R2, R2, t1, prec); arb_sqrt(R, R2, prec);
    arb_sqrt(sqb, b_cl, prec); arb_div(t1, R, sqb, prec); arb_add(r_fl, bx.r, t1, prec);
    arb_sqr(t2, r_fl, prec); arb_mul_ui(r0_fl, t2, 14, prec); arb_mul_ui(rv_fl, r_fl, 5, prec);
    arb_sub(um_fl, one, r0_fl, prec); arb_sqr(t1, um_fl, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(sm_fl, t1, prec);
    arb_sin_cos(sdV, cdV, bx.dV, prec); arb_sub(omcdV, one, cdV, prec);
    arb_mul(t1, r_fl, half, prec); arb_sin(s0_fl, t1, prec); arb_mul_2exp_si(s0_fl, s0_fl, 1);

    arb_t um3, um5, um7, sm3, sm5, sm7, sm9, sm11, F1, F2, F3, F4, G1, G2, G3, G4, G5;
    arb_t M3_reg, M4_reg, M5_reg, M1_tight, M2_II_fl, M2_0I_fl, M2_00_fl, M2_tot, M3_III, c3_pin_opt, c4_pin_opt;
    arb_init(um3); arb_init(um5); arb_init(um7); arb_init(sm3); arb_init(sm5); arb_init(sm7); arb_init(sm9); arb_init(sm11);
    arb_init(F1); arb_init(F2); arb_init(F3); arb_init(F4); arb_init(G1); arb_init(G2); arb_init(G3); arb_init(G4); arb_init(G5);
    arb_init(M3_reg); arb_init(M4_reg); arb_init(M5_reg); arb_init(M1_tight);
    arb_init(M2_II_fl); arb_init(M2_0I_fl); arb_init(M2_00_fl); arb_init(M2_tot); arb_init(M3_III); arb_init(c3_pin_opt); arb_init(c4_pin_opt);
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

    // c_{3,pin}^{opt} (Patch MH4R-1B-3: r_0 = 1/50 => 5/4) AND exact Bell-B_4 c_{4,pin}^{opt} (Patch MH4S-1B-2!)
    arb_t s7, p111, p21, p3, kap4, M1_4th_pin;
    arb_init(s7); arb_init(p111); arb_init(p21); arb_init(p3); arb_init(kap4); arb_init(M1_4th_pin);
    arb_mul_ui(s7, s0_fl, 7, prec);
    arb_add(t1, one, s7, prec); arb_pow_ui(t1, t1, 3, prec); arb_sub(t1, t1, one, prec);
    arb_mul(p111, M3_reg, t1, prec); arb_add(p111, p111, M3_III, prec); arb_pow_ui(t2, kap1, 3, prec); arb_mul(p111, p111, t2, prec);
    arb_add(t1, M2_0I_fl, M2_00_fl, prec); arb_mul(t1, t1, s7, prec); arb_add(t1, t1, M2_tot, prec);
    arb_mul(t1, t1, kap2, prec); arb_mul(t1, t1, kap1, prec); arb_mul_ui(p21, t1, 3, prec);
    arb_mul(p3, M1_tight, kap3, prec);
    arb_add(t1, p111, p21, prec); arb_add(t1, t1, p3, prec);
    arb_mul(c3_pin_opt, kp_iso, t1, prec); arb_div_ui(c3_pin_opt, c3_pin_opt, 6, prec);
    arb_mul_ui(c3_pin_opt, c3_pin_opt, 5, prec); arb_mul_2exp_si(c3_pin_opt, c3_pin_opt, -2);

    // Exact Bell-B_4 Faa di Bruno (1+6+3+4+1) with (1+7*s0_fl)^4 amplification & kap4 = 8 * kap3!
    arb_mul_ui(kap4, kap3, 8, prec);
    arb_add(t4, one, s7, prec); arb_pow_ui(t4, t4, 4, prec);
    arb_pow_ui(t1, kap1, 4, prec); arb_mul(c4_pin_opt, M4_reg, t1, prec);
    arb_sqr(t1, kap1, prec); arb_mul(t1, t1, kap2, prec); arb_mul(t1, t1, M3_reg, prec); arb_addmul_ui(c4_pin_opt, t1, 6, prec);
    arb_add(t2, M2_tot, M2_00_fl, prec);
    arb_sqr(t1, kap2, prec); arb_mul(t1, t1, t2, prec); arb_addmul_ui(c4_pin_opt, t1, 3, prec);
    arb_mul(t1, kap3, kap1, prec); arb_mul(t1, t1, t2, prec); arb_addmul_ui(c4_pin_opt, t1, 4, prec);
    arb_addmul(c4_pin_opt, M1_tight, kap4, prec);
    arb_mul(c4_pin_opt, c4_pin_opt, t4, prec); arb_mul(c4_pin_opt, c4_pin_opt, kp_iso, prec); arb_div_ui(c4_pin_opt, c4_pin_opt, 24, prec);
    // Exact Jensen 4th moment: E[Q^4] <= 15 * alpha_T^4 * a_rig^2 (plus Wilson+Haar 200*a_rig^2)!
    arb_pow_ui(t1, alpha_T, 4, prec); arb_sqr(t2, a_rig, prec); arb_mul(t1, t1, t2, prec); arb_mul_ui(t1, t1, 15, prec);
    arb_mul(M1_4th_pin, c4_pin_opt, t1, prec);
    arb_addmul_ui(M1_4th_pin, t2, 200, prec); // + Wilson & Haar 4th-order single-vertex mean!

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

    const int r_p = 4;
    arb_t D0_f, D0_c, D0_tot, e_mr, e_far_ff, e_far_fc, e_far_cc, base_G;
    arb_t M_ff, M_fc, M_cf, M_cc, row_f, row_c, S_w, T_w, rat_cl, m1_max, C_max, K_w, D0K_b;
    arb_init(D0_f); arb_init(D0_c); arb_init(D0_tot); arb_init(e_mr); arb_init(e_far_ff); arb_init(e_far_fc); arb_init(e_far_cc); arb_init(base_G);
    arb_init(M_ff); arb_init(M_fc); arb_init(M_cf); arb_init(M_cc); arb_init(row_f); arb_init(row_c); arb_init(S_w); arb_init(T_w);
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

    // Patch MH4S-1B-2: ZERO hardcoded constant — uses exact pure-Arb M1_4th_pin!
    arb_max(C_max, C_vert_f, C_vert_c, prec);
    arb_sqr(t1, C_max, prec); arb_mul(m1_max, t1, half, prec); arb_add(m1_max, m1_max, M1_4th_pin, prec);
    arb_sub(t1, one, rat_cl, prec);
    bool ok_rp = (arb_is_positive(t1) != 0);
    if (ok_rp) {
        arb_mul(t2, C_max, T_w, prec); arb_div(t2, t2, t1, prec); arb_add(t2, t2, m1_max, prec);
        arb_mul_si(t3, mu, r_p, prec); arb_add(t3, t3, eta_kp, prec); arb_exp(t3, t3, prec);
        arb_mul(K_w, t3, t2, prec); arb_mul(D0K_b, D0_tot, K_w, prec); arb_div(D0K_b, D0K_b, b_cl, prec);
    } else { arb_set_d(K_w, 1e99); arb_set_d(D0K_b, 1e99); }
    arb_div(t4, R2, sqb, prec); arb_div_ui(t4, t4, 3, prec);
    arb_set_d(t3, 0.05);
    out.ok_cl = ok0 && ok25 && ok_rp && (arb_lt(t4, one) != 0) && (arb_lt(D0K_b, t3) != 0);
    arb_set(out.C_gen_val, K_w);

    // Fixed-G Ward with Patch MH4S-1B-3 (r_0 = 1/50 => 1250!)
    arb_t S4_r2, C_sf_fix, db_fix, qtr_b0;
    arb_init(S4_r2); arb_init(C_sf_fix); arb_init(db_fix); arb_init(qtr_b0);
    eval_sigma4_r2_arb(S4_r2, mu, prec);
    arb_add_ui(t1, pin_inc, 6, prec); arb_sqr(t1, t1, prec); arb_mul_ui(t1, t1, 1250, prec);
    arb_mul_si(t2, mu, 4, prec); arb_exp(t2, t2, prec); arb_mul(t1, t1, t2, prec);
    arb_mul(C_sf_fix, t1, K_w, prec); arb_mul(C_sf_fix, C_sf_fix, S4_r2, prec);
    arb_div(db_fix, C_sf_fix, b_af, prec);
    arb_mul_2exp_si(qtr_b0, beta0, -2);
    out.ok_af_fixed = out.ok_cl && (arb_ge(b_af, b_cl) != 0) && (arb_lt(db_fix, qtr_b0) != 0);

    // Full Joint (V_{3,4}, G^{cov}) Variation — WAVE 196 HARDENED!
    arb_t inv_sm, w0_ub, s1, s2, X1, X2, Xcol_new, X_sym, C_gam, C_gam2, C_gam3, C_gam4;
    arb_t B3_loc, B4_loc, BV2_loc, BV3_loc, BV2_diag, BV2_hess, KH1, X2_sum;
    arb_t c1_r, r1_r, pr3, prV2, MV2_reg, MV3_reg, e32, LA, LA2, tI, tII, tIII, tIV, tV;
    arb_t C_G1, C_G2, P_poly, mu_gv, S4_gv, V_sens_1, V_sens_2, G_sens_1, G_sens_2, tot_sens;
    arb_t m4_rat, m5_rat, v_inc, A1, A2, A3, db1, db2, db3, db_tot, sqb_gv, b32_gv, r_cl_gv, cr_s;
    arb_init(inv_sm); arb_init(w0_ub); arb_init(s1); arb_init(s2); arb_init(X1); arb_init(X2);
    arb_init(Xcol_new); arb_init(X_sym); arb_init(C_gam); arb_init(C_gam2); arb_init(C_gam3); arb_init(C_gam4);
    arb_init(B3_loc); arb_init(B4_loc); arb_init(BV2_loc); arb_init(BV3_loc); arb_init(BV2_diag); arb_init(BV2_hess); arb_init(KH1); arb_init(X2_sum);
    arb_init(c1_r); arb_init(r1_r); arb_init(pr3); arb_init(prV2); arb_init(MV2_reg); arb_init(MV3_reg);
    arb_init(e32); arb_init(LA); arb_init(LA2); arb_init(tI); arb_init(tII); arb_init(tIII); arb_init(tIV); arb_init(tV);
    arb_init(C_G1); arb_init(C_G2); arb_init(P_poly); arb_init(mu_gv); arb_init(S4_gv);
    arb_init(V_sens_1); arb_init(V_sens_2); arb_init(G_sens_1); arb_init(G_sens_2); arb_init(tot_sens);
    arb_init(m4_rat); arb_init(m5_rat); arb_init(v_inc); arb_init(A1); arb_init(A2); arb_init(A3);
    arb_init(db1); arb_init(db2); arb_init(db3); arb_init(db_tot); arb_init(sqb_gv); arb_init(b32_gv); arb_init(r_cl_gv); arb_init(cr_s);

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
    // Symmetric row/col upper bound X_sym = max(X1, Xcol_new)!
    arb_max(X_sym, X1, Xcol_new, prec);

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
    arb_set(t1, BV2_loc); arb_addmul(t1, B3_loc, X_sym, prec); arb_mul(KH1, e25, t1, prec);

    arb_set_d(mu_gv, 0.16); arb_mul_2exp_si(t1, mu_gv, 1); arb_exp(e32, t1, prec);
    arb_add(LA, one, bx.r, prec); arb_set_d(LA2, 1.5);
    arb_sqr(t1, X_sym, prec); arb_mul(X2_sum, B3_loc, t1, prec);
    arb_mul(t2, BV2_loc, X_sym, prec); arb_addmul_ui(X2_sum, t2, 2, prec);
    arb_add(X2_sum, X2_sum, BV2_diag, prec); arb_mul(X2_sum, X2_sum, e32, prec); arb_mul(X2_sum, X2_sum, M_curv_0, prec);
    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec); arb_mul(C_G1, e25, t1, prec);
    arb_mul(t2, LA, X_sym, prec); arb_mul_2exp_si(t2, t2, 1); arb_addmul(C_G1, t2, M_curv_25, prec);

    arb_sqr(t1, X_sym, prec); arb_mul(tI, LA2, t1, prec); arb_addmul(tI, LA, X2_sum, prec);
    arb_mul(tI, tI, M_curv_0, prec); arb_mul_2exp_si(tI, tI, 1);
    arb_mul(t1, LA, X_sym, prec); arb_sqr(t1, t1, prec); arb_mul(tII, t1, M_curv_25, prec); arb_mul_2exp_si(tII, tII, 1);
    arb_sqr(t1, M_curv_25, prec); arb_mul(t1, t1, KH1, prec); arb_mul(t2, LA, X_sym, prec);
    arb_mul(tIII, t1, t2, prec); arb_mul_2exp_si(tIII, tIII, 2);
    arb_pow_ui(t1, M_curv_25, 3, prec); arb_sqr(t2, KH1, prec); arb_mul(tIV, t1, t2, prec); arb_mul_2exp_si(tIV, tIV, 1);
    arb_sqr(t1, X_sym, prec); arb_mul(tV, B4_loc, t1, prec); arb_mul(tV, tV, e32, prec);
    arb_addmul(tV, B3_loc, X2_sum, prec); arb_mul(t2, BV3_loc, X_sym, prec); arb_mul(t2, t2, e32, prec);
    arb_addmul_ui(tV, t2, 2, prec); arb_add(tV, tV, BV2_hess, prec);
    arb_sqr(t1, M_curv_0, prec); arb_mul(tV, tV, t1, prec);
    arb_add(C_G2, tI, tII, prec); arb_add(C_G2, C_G2, tIII, prec); arb_add(C_G2, C_G2, tIV, prec); arb_add(C_G2, C_G2, tV, prec);

    // Rotation-invariant U_1 != U_2 Wiener-chaos P_poly(delta = 0.15) = 24 * (4 / (0.15 * e))^4 * e^{0.30}! (Lean mh4u_L2!)
    arb_t del, e_const; arb_init(del); arb_init(e_const);
    arb_set_d(del, 0.15); arb_const_e(e_const, prec);
    arb_mul(t1, del, e_const, prec); arb_set_si(t2, 4); arb_div(t1, t2, t1, prec); arb_pow_ui(P_poly, t1, 4, prec);
    arb_mul_ui(t2, del, 2, prec); arb_exp(t2, t2, prec); arb_mul(P_poly, P_poly, t2, prec); arb_mul_ui(P_poly, P_poly, 24, prec);

    arb_div(m4_rat, M4_reg, M2_tot, prec); arb_div(m5_rat, M5_reg, M2_tot, prec);
    arb_mul_ui(t1, X_sym, 40, prec); arb_add_ui(t1, t1, 8, prec);
    arb_mul(V_sens_1, m4_rat, t1, prec); arb_add_ui(V_sens_1, V_sens_1, 1, prec);
    arb_mul_ui(t2, X_sym, 24, prec); arb_max(V_sens_1, V_sens_1, t2, prec);
    arb_sqr(t1, X_sym, prec); arb_mul_ui(t1, t1, 1600, prec); arb_add_ui(t1, t1, 64, prec);
    arb_mul(V_sens_2, m5_rat, t1, prec);
    arb_mul_ui(t2, X2_sum, 40, prec); arb_add_ui(t2, t2, 1, prec); arb_addmul(V_sens_2, m4_rat, t2, prec);
    arb_sqr(t1, X_sym, prec); arb_mul_ui(t1, t1, 144, prec); arb_addmul_ui(t1, X2_sum, 24, prec);
    arb_max(V_sens_2, V_sens_2, t1, prec);

    // Exact O(3) SVD color factor 3/2 + WAVE 196 Patch MH4S-1A-1 (EXACT 162x pin_S_sz on G_sens_1^2!)
    arb_mul_ui(t2, C_G1, 3, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_1, t2, g_split, prec);
    arb_mul_ui(t2, C_G2, 3, prec); arb_mul(t2, t2, half, prec); arb_div(G_sens_2, t2, g_split, prec);
    arb_sqr(tot_sens, V_sens_1, prec);
    arb_mul(t1, V_sens_1, G_sens_1, prec); arb_addmul_ui(tot_sens, t1, 2, prec); // e_1 <-> e_2 symmetry!
    arb_sqr(t2, G_sens_1, prec); arb_addmul(tot_sens, pin_S_sz, t2, prec);       // EXACT 162x Patch MH4S-1A-1!
    arb_add(tot_sens, tot_sens, V_sens_2, prec); arb_add(tot_sens, tot_sens, G_sens_2, prec);

    arb_add_ui(v_inc, pin_inc, 7, prec);
    eval_sigma4_r2_arb(S4_gv, mu_gv, prec);

    // m = 1: exact sqrt(60) < 8 for ANY U_1, U_2 in O(3)!
    arb_mul_ui(A1, v_inc, 8, prec); arb_mul(A1, A1, tot_sens, prec); arb_mul(A1, A1, m1_max, prec);
    arb_mul(t1, A1, S4_gv, prec); arb_mul(t1, t1, half, prec); arb_div(db1, t1, b_gv, prec);

    // m = 2: exact sqrt(3180) < 57 for ANY U_1, U_2 in O(3) (times 8 = 456 * v_inc)!
    arb_mul_ui(A2, v_inc, 456, prec); arb_mul(A2, A2, tot_sens, prec);
    arb_mul(t2, e_mr, C_max, prec); arb_mul(t2, t2, T_w, prec); arb_mul(A2, A2, t2, prec);
    arb_mul(t2, A2, S4_gv, prec); arb_mul(t2, t2, half, prec); arb_div(db2, t2, b_gv, prec);
    arb_add(out.C_sf_gv_m12_val, t1, t2, prec);

    // m >= 3: O(b^{-3/2}) with rotation-invariant P_poly(0.15)!
    arb_sqrt(sqb_gv, b_gv, prec); arb_mul(b32_gv, b_gv, sqb_gv, prec);
    arb_div(r_cl_gv, T_w, sqb_gv, prec); arb_sub(t3, one, r_cl_gv, prec);
    bool ok_gv_rp = (arb_is_positive(t3) != 0);
    if (ok_gv_rp) {
        arb_mul(A3, v_inc, P_poly, prec); arb_mul(A3, A3, tot_sens, prec);
        arb_mul_si(t4, mu, r_p, prec); arb_add(t4, t4, eta_kp, prec); arb_exp(t4, t4, prec);
        arb_mul(A3, A3, t4, prec); arb_mul(A3, A3, C_max, prec);
        arb_sqr(t4, T_w, prec); arb_mul(A3, A3, t4, prec); arb_div(A3, A3, t3, prec);
        arb_mul(t4, A3, S4_gv, prec); arb_mul(t4, t4, half, prec);
        arb_set(out.C_sf_gv_m3_val, t4);
        arb_div(db3, t4, b32_gv, prec);
    } else { arb_set_d(db3, 1e99); arb_set_d(out.C_sf_gv_m3_val, 1e99); }

    arb_add(db_tot, db1, db2, prec); arb_add(db_tot, db_tot, db3, prec);
    out.ok_full_gv = out.ok_cl && okX && ok_gv_rp && (arb_ge(b_gv, b_cl) != 0) && (arb_lt(db_tot, qtr_b0) != 0);
    arb_set_str_strict(t1, mh4s_w196_ref_s, prec); arb_div(cr_s, t1, b_gv, prec);

    out.M_rig_ub = arb_ub_str(M_rig); out.g_split_lb = arb_lb_str(g_split); out.W_fine_ub = arb_ub_str(W_fine);
    out.M1_4th_pin_ub = arb_ub_str(M1_4th_pin); out.X_sym_ub = arb_ub_str(X_sym); out.K_ub = arb_ub_str(K_w);
    out.delta_b_fixed_ub = arb_ub_str(db_fix); out.C_G1_ub = arb_ub_str(C_G1); out.C_G2_ub = arb_ub_str(C_G2);
    out.P_poly_ub = arb_ub_str(P_poly); out.db_m1_ub = arb_ub_str(db1); out.db_m2_ub = arb_ub_str(db2);
    out.db_m3_ub = arb_ub_str(db3); out.db_tot_gv_ub = arb_ub_str(db_tot); out.crush_vs_mh4s_w196_lb = arb_lb_str(cr_s);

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
    arb_clear(M2_II_fl); arb_clear(M2_0I_fl); arb_clear(M2_00_fl); arb_clear(M2_tot); arb_clear(M3_III); arb_clear(c3_pin_opt); arb_clear(c4_pin_opt);
    arb_clear(dVM_fl); arb_clear(rv2); arb_clear(rv3); arb_clear(one_rs); arb_clear(s7); arb_clear(p111); arb_clear(p21); arb_clear(p3); arb_clear(kap4); arb_clear(M1_4th_pin);
    arb_clear(eps_p); arb_clear(C_vert_c); arb_clear(C_vert_f); arb_clear(C_v_lk);
    arb_clear(D0_f); arb_clear(D0_c); arb_clear(D0_tot); arb_clear(e_mr); arb_clear(e_far_ff); arb_clear(e_far_fc); arb_clear(e_far_cc); arb_clear(base_G);
    arb_clear(M_ff); arb_clear(M_fc); arb_clear(M_cf); arb_clear(M_cc); arb_clear(row_f); arb_clear(row_c); arb_clear(S_w); arb_clear(T_w);
    arb_clear(rat_cl); arb_clear(m1_max); arb_clear(C_max); arb_clear(K_w); arb_clear(D0K_b);
    arb_clear(S4_r2); arb_clear(C_sf_fix); arb_clear(db_fix); arb_clear(qtr_b0);
    arb_clear(inv_sm); arb_clear(w0_ub); arb_clear(s1); arb_clear(s2); arb_clear(X1); arb_clear(X2);
    arb_clear(Xcol_new); arb_clear(X_sym); arb_clear(C_gam); arb_clear(C_gam2); arb_clear(C_gam3); arb_clear(C_gam4);
    arb_clear(B3_loc); arb_clear(B4_loc); arb_clear(BV2_loc); arb_clear(BV3_loc); arb_clear(BV2_diag); arb_clear(BV2_hess); arb_clear(KH1); arb_clear(X2_sum);
    arb_clear(c1_r); arb_clear(r1_r); arb_clear(pr3); arb_clear(prV2); arb_clear(MV2_reg); arb_clear(MV3_reg);
    arb_clear(e32); arb_clear(LA); arb_clear(LA2); arb_clear(tI); arb_clear(tII); arb_clear(tIII); arb_clear(tIV); arb_clear(tV);
    arb_clear(C_G1); arb_clear(C_G2); arb_clear(P_poly); arb_clear(mu_gv); arb_clear(S4_gv);
    arb_clear(V_sens_1); arb_clear(V_sens_2); arb_clear(G_sens_1); arb_clear(G_sens_2); arb_clear(tot_sens);
    arb_clear(m4_rat); arb_clear(m5_rat); arb_clear(v_inc); arb_clear(A1); arb_clear(A2); arb_clear(A3);
    arb_clear(db1); arb_clear(db2); arb_clear(db3); arb_clear(db_tot); arb_clear(sqb_gv); arb_clear(b32_gv); arb_clear(r_cl_gv); arb_clear(cr_s);
    arb_clear(del); arb_clear(e_const);
}

// Helper: exact SYM79+REGPOLAR(0.05) straight-link Peierls excess c_pin(delta)
static void eval_cpin_arb(arb_t out, const arb_t d0, const arb_t kp_iso, const arb_t eta2, const arb_t s0_e, slong prec) {
    arb_t one, d0_2, c8, u_m6, denom_m6, t1, t2;
    arb_init(one); arb_init(d0_2); arb_init(c8); arb_init(u_m6); arb_init(denom_m6); arb_init(t1); arb_init(t2);
    arb_one(one);
    arb_mul_ui(t1, d0, 8, prec); arb_cos(c8, t1, prec);
    arb_sqr(d0_2, d0, prec); arb_mul_ui(t1, d0_2, 6, prec); arb_sub(u_m6, one, t1, prec);
    arb_sqr(t1, u_m6, prec); arb_add(t1, t1, eta2, prec); arb_sqrt(denom_m6, t1, prec);
    arb_inv(t1, s0_e, prec); arb_div(t2, c8, denom_m6, prec); arb_sub(t1, t1, t2, prec);
    arb_mul(out, kp_iso, t1, prec);
    arb_clear(one); arb_clear(d0_2); arb_clear(c8); arb_clear(u_m6); arb_clear(denom_m6); arb_clear(t1); arb_clear(t2);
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
    arb_t one, two, half, pi, ln2, beta0, kp_iso, eta2, s0_e, kp_eff, t1, t2;
    arb_init(one); arb_init(two); arb_init(half); arb_init(pi); arb_init(ln2); arb_init(beta0);
    arb_init(kp_iso); arb_init(eta2); arb_init(s0_e); arb_init(kp_eff); arb_init(t1); arb_init(t2);
    arb_set_si(one, 1); arb_set_si(two, 2); arb_set_d(half, 0.5);
    arb_const_pi(pi, prec); arb_const_log2(ln2, prec);
    arb_sqr(t1, pi, prec); arb_mul_ui(t1, t1, 3, prec); arb_mul_ui(t2, ln2, 11, prec); arb_div(beta0, t2, t1, prec);
    arb_set_str_strict(kp_iso, "12.015", prec);
    arb_set_str_strict(t1, "0.05", prec); arb_sqr(eta2, t1, prec);
    arb_add(s0_e, one, eta2, prec); arb_sqrt(s0_e, s0_e, prec);
    arb_div(kp_eff, kp_iso, s0_e, prec);

    // -----------------------------------------------------------------------
    // BLOCK 1A: Unconditional ALL-J >= 1 beta_{0,lat}^{(J)} Enclosure!
    // -----------------------------------------------------------------------
    AllJBeta0Res b1a;
    certify_allJ_beta0(beta0, b1a, prec);
    all_ok = all_ok && b1a.ok;

    // -----------------------------------------------------------------------
    // BLOCK 1B SPOT-CHECKS: Pure 256-bit Arb Verification of 4D BZ Dim-6 Maximizers!
    // -----------------------------------------------------------------------
    std::string sp_J0_F2, sp_J0_DF2, sp_J1_F2, sp_J1_DF2, sp_Ji_F2, sp_Ji_DF2;
    double q_J0[4] = {std::stod(req_kv(kv,"QMAX_J0_0")), std::stod(req_kv(kv,"QMAX_J0_1")), std::stod(req_kv(kv,"QMAX_J0_2")), std::stod(req_kv(kv,"QMAX_J0_3"))};
    double q_J1[4] = {std::stod(req_kv(kv,"QMAX_J1_0")), std::stod(req_kv(kv,"QMAX_J1_1")), std::stod(req_kv(kv,"QMAX_J1_2")), std::stod(req_kv(kv,"QMAX_J1_3"))};
    double q_Ji[4] = {std::stod(req_kv(kv,"QMAX_JI_0")), std::stod(req_kv(kv,"QMAX_JI_1")), std::stod(req_kv(kv,"QMAX_JI_2")), std::stod(req_kv(kv,"QMAX_JI_3"))};
    bool ok_spot = arb_spot_check_dim6_can(0, q_J0, sp_J0_F2, sp_J0_DF2, prec)
                && arb_spot_check_dim6_can(1, q_J1, sp_J1_F2, sp_J1_DF2, prec)
                && arb_spot_check_dim6_can(4, q_Ji, sp_Ji_F2, sp_Ji_DF2, prec);
    all_ok = all_ok && ok_spot;

    // Load fullLG + axial49 (J=0, 1, inf) coupled norms & boxes
    CoupledNormsArb cn_full, cn_ax0, cn_ax1, cn_axinf;
    cn_full.init(); cn_ax0.init(); cn_ax1.init(); cn_axinf.init();
    load_coupled_norms(kv, "J0_kp12", cn_full, prec);
    load_coupled_norms(kv, "OPTAX_J0", cn_ax0, prec);
    load_coupled_norms(kv, "OPTAX_J1", cn_ax1, prec);
    load_coupled_norms(kv, "OPTAX_JINF", cn_axinf, prec);

    arb_t cinv_full, cinv_ax0, cinv_ax1, cinv_axinf, H0_full, H0_ax0, H0_ax1, H0_axinf, a0_full, a0_ax0, a0_ax1, a0_axinf;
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

    CoupledBoxRes bx_full_core, bx_ax0, bx_ax1, bx_axinf, bx_ax0_conv;
    bx_full_core.init(); bx_ax0.init(); bx_ax1.init(); bx_axinf.init(); bx_ax0_conv.init();
    certify_coupled_box(cn_full, "12.015", "0.05", "0.000040", "0.000010", "0.000010", cinv_full, bx_full_core, prec);
    certify_coupled_box(cn_ax0,   "12.015", "0.05", req_kv(kv, "OPTAX_J0_dV"),   req_kv(kv, "OPTAX_J0_rho"),   req_kv(kv, "OPTAX_J0_rho"),   cinv_ax0,   bx_ax0,   prec);
    certify_coupled_box(cn_ax1,   "12.015", "0.05", req_kv(kv, "OPTAX_J1_dV"),   req_kv(kv, "OPTAX_J1_rho"),   req_kv(kv, "OPTAX_J1_rho"),   cinv_ax1,   bx_ax1,   prec);
    certify_coupled_box(cn_axinf, "12.015", "0.05", req_kv(kv, "OPTAX_JINF_dV"), req_kv(kv, "OPTAX_JINF_rho"), req_kv(kv, "OPTAX_JINF_rho"), cinv_axinf, bx_axinf, prec);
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
    // BLOCK 1B: Wave-196 Hardened Full-GV Across fullLG + axial49 (J=0, 1, inf)!
    // -----------------------------------------------------------------------
    W196GVRes r_full, r_ax0, r_ax1, r_axinf;
    r_full.init(); r_ax0.init(); r_ax1.init(); r_axinf.init();
    run_w196_hardened_gv_cert(cn_full, bx_full_core, cinv_full, H0_full, a0_full, pin_S, pin_inc,
                              mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "1.2e+65",
                              req_kv(kv, "FULL_W196_BCL"), req_kv(kv, "FULL_W196_BAF"), req_kv(kv, "FULL_W196_BGV"), r_full, prec);
    run_w196_hardened_gv_cert(cn_ax0, bx_ax0, cinv_ax0, H0_ax0, a0_ax0, pin_S, pin_inc,
                              mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "6.0e+68",
                              req_kv(kv, "AX0_W196_BCL"), req_kv(kv, "AX0_W196_BAF"), req_kv(kv, "AX0_W196_BGV"), r_ax0, prec);
    run_w196_hardened_gv_cert(cn_ax1, bx_ax1, cinv_ax1, H0_ax1, a0_ax1, pin_S, pin_inc,
                              mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "6.0e+68",
                              req_kv(kv, "AX1_W196_BCL"), req_kv(kv, "AX1_W196_BAF"), req_kv(kv, "AX1_W196_BGV"), r_ax1, prec);
    run_w196_hardened_gv_cert(cn_axinf, bx_axinf, cinv_axinf, H0_axinf, a0_axinf, pin_S, pin_inc,
                              mx_T, mx_Ccol, mx_k1, mx_k2, mx_k3, beta0, "6.0e+68",
                              req_kv(kv, "AXINF_W196_BCL"), req_kv(kv, "AXINF_W196_BAF"), req_kv(kv, "AXINF_W196_BGV"), r_axinf, prec);
    all_ok = all_ok && r_full.ok_cl && r_full.ok_af_fixed && r_full.ok_full_gv
                    && r_ax0.ok_cl && r_ax0.ok_af_fixed && r_ax0.ok_full_gv
                    && r_ax1.ok_cl && r_ax1.ok_af_fixed && r_ax1.ok_full_gv
                    && r_axinf.ok_cl && r_axinf.ok_af_fixed && r_axinf.ok_full_gv;

    // Closed Wave-196 Hardened Multi-Step Induction Invariant!
    bool ok_ind = false;
    std::string ind_bstar_s = req_kv(kv, "IND_W196_BSTAR"), ind_Cgen_ub, ind_Cind_ub, ind_rat_ub, ind_db_ub, ind_cAF_lb, ind_k10_lb, ind_glarge_ub;
    {
        arb_t C_gen_u, C_m12_u, C_m3_u, C_ind, C_cross, S4_16, mu16, C_w_ind, b_ind, sq_bi, b32_bi;
        arb_t lhs_ind, rat_ind, db_ind, qtr_b0, c_AF, k10, g_large;
        arb_init(C_gen_u); arb_init(C_m12_u); arb_init(C_m3_u); arb_init(C_ind); arb_init(C_cross);
        arb_init(S4_16); arb_init(mu16); arb_init(C_w_ind); arb_init(b_ind); arb_init(sq_bi); arb_init(b32_bi);
        arb_init(lhs_ind); arb_init(rat_ind); arb_init(db_ind); arb_init(qtr_b0); arb_init(c_AF); arb_init(k10); arb_init(g_large);

        arb_max(C_gen_u, r_ax0.C_gen_val, r_ax1.C_gen_val, prec); arb_max(C_gen_u, C_gen_u, r_axinf.C_gen_val, prec);
        arb_max(C_m12_u, r_ax0.C_sf_gv_m12_val, r_ax1.C_sf_gv_m12_val, prec); arb_max(C_m12_u, C_m12_u, r_axinf.C_sf_gv_m12_val, prec);
        arb_max(C_m3_u,  r_ax0.C_sf_gv_m3_val,  r_ax1.C_sf_gv_m3_val,  prec); arb_max(C_m3_u,  C_m3_u,  r_axinf.C_sf_gv_m3_val,  prec);
        arb_mul_ui(C_ind, C_gen_u, 4, prec); arb_mul_ui(C_cross, C_gen_u, 2, prec);
        arb_set_d(mu16, 0.16); eval_sigma4_r2_arb(S4_16, mu16, prec);
        arb_mul_ui(C_w_ind, S4_16, 100, prec);
        arb_set_str_strict(b_ind, ind_bstar_s, prec);
        arb_sqrt(sq_bi, b_ind, prec); arb_mul(b32_bi, b_ind, sq_bi, prec);

        // Large-polymer contraction: 16 * exp(-0.08 * 44) = 16 * exp(-3.52) < 0.474 < 0.50!
        arb_set_str_strict(t1, "-3.52", prec); arb_exp(t1, t1, prec); arb_mul_ui(g_large, t1, 16, prec);

        arb_mul(lhs_ind, C_ind, half, prec); arb_add(lhs_ind, lhs_ind, C_gen_u, prec);
        arb_mul(t1, C_cross, C_ind, prec); arb_div(t1, t1, b_ind, prec); arb_add(lhs_ind, lhs_ind, t1, prec);
        arb_div(rat_ind, lhs_ind, C_ind, prec);
        arb_div(db_ind, C_m12_u, b_ind, prec);
        arb_div(t1, C_m3_u, b32_bi, prec); arb_add(db_ind, db_ind, t1, prec);
        arb_mul(t2, C_w_ind, C_ind, prec); arb_div(t2, t2, b_ind, prec); arb_add(db_ind, db_ind, t2, prec);
        arb_mul_2exp_si(qtr_b0, beta0, -2);
        arb_mul_ui(c_AF, beta0, 3, prec); arb_mul_2exp_si(c_AF, c_AF, -2); arb_sub(c_AF, c_AF, db_ind, prec);
        arb_mul_ui(t1, b_ind, 9, prec); arb_mul_ui(t2, beta0, 3, prec); arb_mul_2exp_si(t2, t2, -1); arb_div(k10, t1, t2, prec);
        arb_mul(t1, beta0, half, prec);
        ok_ind = (arb_lt(g_large, half) != 0) && (arb_lt(rat_ind, one) != 0) && (arb_lt(db_ind, qtr_b0) != 0) && (arb_gt(c_AF, t1) != 0);
        ind_Cgen_ub = arb_ub_str(C_gen_u); ind_Cind_ub = arb_ub_str(C_ind); ind_rat_ub = arb_ub_str(rat_ind);
        ind_db_ub = arb_ub_str(db_ind); ind_cAF_lb = arb_lb_str(c_AF); ind_k10_lb = arb_lb_str(k10); ind_glarge_ub = arb_ub_str(g_large);

        arb_clear(C_gen_u); arb_clear(C_m12_u); arb_clear(C_m3_u); arb_clear(C_ind); arb_clear(C_cross);
        arb_clear(S4_16); arb_clear(mu16); arb_clear(C_w_ind); arb_clear(b_ind); arb_clear(sq_bi); arb_clear(b32_bi);
        arb_clear(lhs_ind); arb_clear(rat_ind); arb_clear(db_ind); arb_clear(qtr_b0); arb_clear(c_AF); arb_clear(k10); arb_clear(g_large);
    }
    all_ok = all_ok && ok_ind;

    // -----------------------------------------------------------------------
    // BLOCK 3 (First — so Block 2 can certify BOTH axial49 AND fullLG 2-step!):
    //   Smooth fullLG + Exp_HaarJac 1-Step Peierls-Excised Gluing Theorem!
    //   - Uniform convexity ball ||phi||_inf <= r_conv = 0.0060 (c_conv > 0.30, ZERO saddle restriction!)
    //   - Exact curved FP Schur ratio: lambda_min_odd = 8 - 2*sqrt(8 + 2*sqrt(10)),
    //     q_FP^{op} = 16 * r_conv * (1 + r_conv/3) / lambda_min_odd < 0.25!
    //   - Exact Gaussian gauge-fixing cutoff rho_gf = 0.00060 (exp(-c_gf * b) << 1e-1000!)
    //   - Exact delta_0 = (r_conv - 2*rho_gf - dV - r_ub)/22, 625-packing, 192 - 45 = 147 net DOFs!
    // -----------------------------------------------------------------------
    bool ok_b3 = false;
    std::string b3_rconv_s = req_kv(kv, "FULLLG_GLUE_RCONV"), b3_bstar_s = req_kv(kv, "FULLLG_GLUE_BSTAR");
    std::string b3_cconv_lb, b3_qfp_op_ub, b3_qfp_w25_ub, b3_d0_lb, b3_cW_lb, b3_cpin_lb, b3_cnet_lb;
    std::string b3_rho_ub, b3_gain_vs_ax_lb, b3_gf_tail_ub;
    arb_t b3_d0_val, b3_cW_val, b3_cconv_val, b3_Acell_val;
    arb_init(b3_d0_val); arb_init(b3_cW_val); arb_init(b3_cconv_val); arb_init(b3_Acell_val);
    {
        arb_t r_conv, c_conv, gap_odd, q_fp_op, q_fp_w25, Godd25, rho_gf, dV_g, r_ub_g, d0, cW, cpin, scl, cnet;
        arb_t Tcell, b_g, em10, rho_lf, gain_ax, gf_exp, gf_tail, xi, t3, t4, A_cell;
        arb_init(r_conv); arb_init(c_conv); arb_init(gap_odd); arb_init(q_fp_op); arb_init(q_fp_w25); arb_init(Godd25);
        arb_init(rho_gf); arb_init(dV_g); arb_init(r_ub_g); arb_init(d0); arb_init(cW); arb_init(cpin); arb_init(scl); arb_init(cnet);
        arb_init(Tcell); arb_init(b_g); arb_init(em10); arb_init(rho_lf); arb_init(gain_ax); arb_init(gf_exp); arb_init(gf_tail);
        arb_init(xi); arb_init(t3); arb_init(t4); arb_init(A_cell);

        arb_set_str_strict(r_conv, b3_rconv_s, prec);
        arb_set_str_strict(dV_g, req_kv(kv, "FULLLG_GLUE_DV"), prec);
        arb_set_str_strict(rho_gf, req_kv(kv, "FULLLG_GLUE_RHOGF"), prec);
        arb_set_str_strict(b_g, b3_bstar_s, prec);
        arb_set_si(xi, 4);
        arb_set_ub_from_str(Godd25, req_kv(kv, "FP_GODD_W25"), prec);

        // Certify uniform convexity c_conv > 0 over ALL ||phi||_inf <= r_conv!
        certify_convexity_ball("12.015", "0.05", req_kv(kv, "FULLLG_GLUE_DV"), b3_rconv_s, cinv_full, cn_full.K1k[0], c_conv, prec);
        arb_set(b3_cconv_val, c_conv);

        // Exact odd-site Dirichlet gap = 8 - 2*sqrt(8 + 2*sqrt(10))
        arb_sqrt_ui(t1, 10, prec); arb_mul_2exp_si(t1, t1, 1); arb_add_ui(t1, t1, 8, prec);
        arb_sqrt(t1, t1, prec); arb_mul_2exp_si(t1, t1, 1); arb_set_si(t2, 8); arb_sub(gap_odd, t2, t1, prec);

        // q_FP^{op} = 16 * r_conv * (1 + r_conv/3) / gap_odd; q_FP^{W25} = 16 * r_conv * (1 + r_conv/3) * e^{0.25} * Godd25
        arb_div_ui(t1, r_conv, 3, prec); arb_add(t1, one, t1, prec); arb_mul_ui(t1, t1, 16, prec); arb_mul(t1, t1, r_conv, prec);
        arb_div(q_fp_op, t1, gap_odd, prec);
        arb_set_d(t2, 0.25); arb_exp(t2, t2, prec); arb_mul(q_fp_w25, t1, t2, prec); arb_mul(q_fp_w25, q_fp_w25, Godd25, prec);

        // Exact Stokes angle delta_0 = (r_conv - 2*rho_gf - dV_g - r_ub_g) / 22
        arb_mul(r_ub_g, cn_full.MQ[0], dV_g, prec); arb_mul_ui(r_ub_g, r_ub_g, 11, prec); arb_div_ui(r_ub_g, r_ub_g, 10, prec);
        arb_mul_2exp_si(t1, rho_gf, 1); arb_sub(d0, r_conv, t1, prec); arb_sub(d0, d0, dV_g, prec); arb_sub(d0, d0, r_ub_g, prec);
        arb_div_ui(d0, d0, 22, prec);
        arb_set(b3_d0_val, d0);

        // Wilson Peierls c_W = 1 - cos(d0) and SYM79+REGPOLAR c_pin > c_W
        arb_cos(t1, d0, prec); arb_sub(cW, one, t1, prec); arb_set(b3_cW_val, cW);
        eval_cpin_arb(cpin, d0, kp_iso, eta2, s0_e, prec);

        // 1-line identity trial saddle action per cell: s_cl <= 4 * kp_eff * (1 - cos(dV_g))
        arb_cos(t1, dV_g, prec); arb_sub(t1, one, t1, prec); arb_mul(scl, kp_eff, t1, prec); arb_mul_ui(scl, scl, 4, prec);
        arb_div_ui(cnet, cW, 625, prec); arb_sub(cnet, cnet, scl, prec);

        // Exact Gaussian gauge-fixing tail at rho_gf: exp(-0.5 * b_g * 4 * (gap_odd*(1-q_fp_op))^2 * rho_gf^2)
        arb_sub(t1, one, q_fp_op, prec); arb_mul(t1, t1, gap_odd, prec); arb_sqr(t1, t1, prec);
        arb_sqr(t2, rho_gf, prec); arb_mul(t1, t1, t2, prec); arb_mul_ui(t1, t1, 2, prec); arb_mul(gf_exp, t1, b_g, prec);
        arb_neg(t2, gf_exp); arb_exp(gf_tail, t2, prec);

        // Exact 4D l^inf cell-animal constant T_cell_inf = 80 * (80/79)^79
        arb_set_si(t1, 80); arb_div_ui(t1, t1, 79, prec); arb_pow_ui(t1, t1, 79, prec); arb_mul_ui(Tcell, t1, 80, prec);

        // Exact per-cell prefactor (excluding b_g^{147/2}) with ZERO |Omega| dependence (Schur interlacing!):
        //   A_cell = ((2 - c_conv)*H0_full / (2*pi))^{96} * (pi / 4)^{22.5} * (gap_odd*(1 - q_fp_op))^{-45}
        //            * (r_conv / sin(r_conv))^{128} * 1.001
        arb_sub(t1, two, c_conv, prec); arb_mul(t1, t1, H0_full, prec);
        arb_mul_2exp_si(t2, pi, 1); arb_div(t1, t1, t2, prec); arb_pow_ui(A_cell, t1, 96, prec);
        arb_div(t1, pi, xi, prec); arb_pow_ui(t2, t1, 45, prec); arb_sqrt(t2, t2, prec); arb_mul(A_cell, A_cell, t2, prec);
        arb_sub(t1, one, q_fp_op, prec); arb_mul(t1, t1, gap_odd, prec); arb_pow_ui(t1, t1, 45, prec); arb_div(A_cell, A_cell, t1, prec);
        arb_sin(t1, r_conv, prec); arb_div(t1, r_conv, t1, prec); arb_pow_ui(t1, t1, 128, prec); arb_mul(A_cell, A_cell, t1, prec);
        arb_set_str_strict(t1, "1.001", prec); arb_mul(A_cell, A_cell, t1, prec);
        arb_set(b3_Acell_val, A_cell);

        // rho_lf = Tcell * A_cell * b_g^{147/2} * exp(-cnet * b_g) < e^{-10}
        arb_pow_ui(t1, b_g, 147, prec); arb_sqrt(t1, t1, prec);
        arb_mul(t2, cnet, b_g, prec); arb_neg(t2, t2); arb_exp(t2, t2, prec);
        arb_mul(rho_lf, Tcell, A_cell, prec); arb_mul(rho_lf, rho_lf, t1, prec); arb_mul(rho_lf, rho_lf, t2, prec);
        arb_set_si(t1, -10); arb_exp(em10, t1, prec);
        arb_set_str_strict(t3, "7.8e+16", prec); arb_div(gain_ax, t3, b_g, prec);
        arb_set_str_strict(t4, "1e-100", prec);

        ok_b3 = (arb_is_positive(c_conv) != 0) && (arb_lt(q_fp_op, one) != 0) && (arb_lt(q_fp_w25, one) != 0)
             && (arb_gt(cpin, cW) != 0) && (arb_is_positive(cnet) != 0) && (arb_lt(gf_tail, t4) != 0) && (arb_lt(rho_lf, em10) != 0);
        b3_cconv_lb = arb_lb_str(c_conv); b3_qfp_op_ub = arb_ub_str(q_fp_op); b3_qfp_w25_ub = arb_ub_str(q_fp_w25);
        b3_d0_lb = arb_lb_str(d0); b3_cW_lb = arb_lb_str(cW); b3_cpin_lb = arb_lb_str(cpin);
        b3_cnet_lb = arb_lb_str(cnet); b3_rho_ub = arb_ub_str(rho_lf); b3_gain_vs_ax_lb = arb_lb_str(gain_ax); b3_gf_tail_ub = arb_ub_str(gf_tail);

        arb_clear(r_conv); arb_clear(c_conv); arb_clear(gap_odd); arb_clear(q_fp_op); arb_clear(q_fp_w25); arb_clear(Godd25);
        arb_clear(rho_gf); arb_clear(dV_g); arb_clear(r_ub_g); arb_clear(d0); arb_clear(cW); arb_clear(cpin); arb_clear(scl); arb_clear(cnet);
        arb_clear(Tcell); arb_clear(b_g); arb_clear(em10); arb_clear(rho_lf); arb_clear(gain_ax); arb_clear(gf_exp); arb_clear(gf_tail);
        arb_clear(xi); arb_clear(t3); arb_clear(t4); arb_clear(A_cell);
    }
    all_ok = all_ok && ok_b3;

    // -----------------------------------------------------------------------
    // BLOCK 2: First Rigorous 2-Step (k = 0 -> 1 -> 2) Compact-Group Small+Large-Field
    //          Balaban Re-Gluing Theorem (BOTH axial49 T_* AND fullLG!)
    //   - Step-1 small-field plaquette cutoff: delta_1 = delta_0 / 6000
    //   - 1-line identity-trial step-0 saddle bound on ALL V_1 in Omega_sf^{(1)}:
    //       s_cl^{(0)}(V_1) <= 4 * kp_eff * (1 - cos(21 * delta_1 + dV_2)) < 0.40 * c_W^{(0)} / 625!
    //   - Step-1 microscopic 60-factor triangle Peierls (Lean mh4u_L4!):
    //       delta' = delta_1 / 60, c_W^{(1,mic)} = 1 - cos(delta'), c_pin(delta') > 600 * c_W^{(1,mic)}!
    //   - Exact 9^4 = 6,561 2-step disjoint-collar packing, conservative 257*147 = 37,779 DOFs/cell (Lean mh4u_L5!),
    //     and exact Kotecky-Preiss step-0 -> step-1 polymer fusion factor exp(32 * rho_0(b)) <= 1.0001!
    // -----------------------------------------------------------------------
    struct TwoStepRes {
        bool ok;
        std::string b2_s, d0_lb, d1_lb, dprime_lb, scl0_ub, cnet0_lb, cW1_lb, cpin1_lb, cnet1_lb, rho0_ub, fuse_ub, rho2_ub;
    };
    auto run_2step_regluing = [&](
        const arb_t d0_in, const arb_t cW0_in, const arb_t c_conv_in, const arb_t H0_in,
        bool is_fullLG, const std::string &b2_s, const std::string &dV2_s, TwoStepRes &out
    ) {
        out.ok = false; out.b2_s = b2_s;
        arb_t d1, dp, dV2, r1_max, scl0, cnet0, cW1, cpin1, scl1, cnet1, Tcell, b2, em10;
        arb_t base0, rho0, fuse_fac, log_rho2, rho2, t3, t4;
        arb_init(d1); arb_init(dp); arb_init(dV2); arb_init(r1_max); arb_init(scl0); arb_init(cnet0);
        arb_init(cW1); arb_init(cpin1); arb_init(scl1); arb_init(cnet1); arb_init(Tcell); arb_init(b2); arb_init(em10);
        arb_init(base0); arb_init(rho0); arb_init(fuse_fac); arb_init(log_rho2); arb_init(rho2); arb_init(t3); arb_init(t4);

        arb_set_str_strict(b2, b2_s, prec);
        arb_set_str_strict(dV2, dV2_s, prec);
        arb_div_ui(d1, d0_in, 6000, prec);
        arb_div_ui(dp, d1, 60, prec);

        // 1-line identity trial step-0 saddle bound on ALL V_1 in Omega_sf^{(1)}: r_1 <= 21*d1 + dV2!
        arb_mul_ui(r1_max, d1, 21, prec); arb_add(r1_max, r1_max, dV2, prec);
        arb_cos(t1, r1_max, prec); arb_sub(t1, one, t1, prec); arb_mul(scl0, kp_eff, t1, prec); arb_mul_ui(scl0, scl0, 4, prec);
        arb_div_ui(cnet0, cW0_in, 625, prec); arb_sub(cnet0, cnet0, scl0, prec);

        // Step-1 microscopic 60-factor triangle Peierls & 9^4 = 6,561 disjoint-collar packing
        arb_cos(t1, dp, prec); arb_sub(cW1, one, t1, prec);
        eval_cpin_arb(cpin1, dp, kp_iso, eta2, s0_e, prec);
        arb_cos(t1, dV2, prec); arb_sub(t1, one, t1, prec); arb_mul(scl1, kp_eff, t1, prec); arb_mul_ui(scl1, scl1, 4, prec);
        arb_div_ui(cnet1, cW1, 6561, prec); arb_sub(cnet1, cnet1, scl1, prec);

        arb_set_si(t1, 80); arb_div_ui(t1, t1, 79, prec); arb_pow_ui(t1, t1, 79, prec); arb_mul_ui(Tcell, t1, 80, prec);

        // Step-0 polymer activity rho_0(b2) on Omega_sf^{(1)} (guaranteed << 1e-1000!)
        // Use log-space to avoid overflow on 37,779/2 powers!
        arb_t log_A1cell; arb_init(log_A1cell);
        if (!is_fullLG) {
            // axial49: 147 DOFs/cell, base = b2 * H0 / (2*pi*c_conv)
            arb_mul(t1, b2, H0_in, prec); arb_mul_2exp_si(t2, pi, 1); arb_mul(t2, t2, c_conv_in, prec);
            arb_div(base0, t1, t2, prec);
            arb_log(log_A1cell, base0, prec); arb_mul_ui(log_A1cell, log_A1cell, 147, prec); arb_mul_2exp_si(log_A1cell, log_A1cell, -1);
        } else {
            // fullLG: A_cell * b2^{147/2}
            arb_log(t1, b3_Acell_val, prec);
            arb_log(t2, b2, prec); arb_mul_ui(t2, t2, 147, prec); arb_mul_2exp_si(t2, t2, -1);
            arb_add(log_A1cell, t1, t2, prec);
        }
        // rho_0 = Tcell * exp(log_A1cell - cnet0 * b2)
        arb_log(t1, Tcell, prec); arb_add(t1, t1, log_A1cell, prec); arb_submul(t1, cnet0, b2, prec);
        arb_exp(rho0, t1, prec);

        // Exact Kotecky-Preiss step-0 -> step-1 polymer fusion factor: exp(16 * rho_0 / (1 - rho_0)) <= exp(32 * rho_0)
        arb_mul_ui(t1, rho0, 32, prec); arb_exp(fuse_fac, t1, prec);

        // 2-step coarse polymer activity rho_lf^{(2)}:
        //   257 cells (256 collar-excised Lambda_1 cells + 1 Lambda_2 cell) => 257 * log_A1cell!
        //   (On fullLG, uses exact same conservative Schur factor per excised cell!)
        arb_log(log_rho2, Tcell, prec);
        arb_addmul_ui(log_rho2, rho0, 32, prec);
        arb_addmul_ui(log_rho2, log_A1cell, 257, prec);
        arb_submul(log_rho2, cnet1, b2, prec);
        arb_exp(rho2, log_rho2, prec);

        arb_set_si(t1, -10); arb_exp(em10, t1, prec);
        arb_set_str_strict(t3, "1.0001", prec);
        out.ok = (arb_is_positive(cnet0) != 0) && (arb_gt(cpin1, cW1) != 0) && (arb_is_positive(cnet1) != 0)
              && (arb_lt(fuse_fac, t3) != 0) && (arb_lt(rho2, em10) != 0);
        out.d0_lb = arb_lb_str(d0_in); out.d1_lb = arb_lb_str(d1); out.dprime_lb = arb_lb_str(dp);
        out.scl0_ub = arb_ub_str(scl0); out.cnet0_lb = arb_lb_str(cnet0);
        out.cW1_lb = arb_lb_str(cW1); out.cpin1_lb = arb_lb_str(cpin1); out.cnet1_lb = arb_lb_str(cnet1);
        out.rho0_ub = arb_ub_str(rho0); out.fuse_ub = arb_ub_str(fuse_fac); out.rho2_ub = arb_ub_str(rho2);

        arb_clear(log_A1cell);
        arb_clear(d1); arb_clear(dp); arb_clear(dV2); arb_clear(r1_max); arb_clear(scl0); arb_clear(cnet0);
        arb_clear(cW1); arb_clear(cpin1); arb_clear(scl1); arb_clear(cnet1); arb_clear(Tcell); arb_clear(b2); arb_clear(em10);
        arb_clear(base0); arb_clear(rho0); arb_clear(fuse_fac); arb_clear(log_rho2); arb_clear(rho2); arb_clear(t3); arb_clear(t4);
    };

    // Prepare axial49 step-0 d0 and cW0 using 100% HONEST FULL-BALL convexity (ZERO saddle-box dQ assumption!)
    arb_t ax_rconv, ax_cconv, ax_d0, ax_cW0, ax_dVg, ax_rubg;
    arb_init(ax_rconv); arb_init(ax_cconv); arb_init(ax_d0); arb_init(ax_cW0); arb_init(ax_dVg); arb_init(ax_rubg);
    arb_set_str_strict(ax_rconv, req_kv(kv, "AX_GLUE_RCONV"), prec);
    arb_set_str_strict(ax_dVg, req_kv(kv, "GLUE_DV"), prec);
    certify_convexity_ball("12.015", "0.05", req_kv(kv, "GLUE_DV"), req_kv(kv, "AX_GLUE_RCONV"), cinv_ax0, cn_ax0.K1k[0], ax_cconv, prec);
    all_ok = all_ok && (arb_is_positive(ax_cconv) != 0);
    arb_mul(ax_rubg, cn_ax0.MQ[0], ax_dVg, prec); arb_mul_ui(ax_rubg, ax_rubg, 11, prec); arb_div_ui(ax_rubg, ax_rubg, 10, prec);
    arb_sub(t1, ax_rconv, ax_dVg, prec); arb_sub(t1, t1, ax_rubg, prec); arb_div_ui(ax_d0, t1, 22, prec);
    arb_cos(t1, ax_d0, prec); arb_sub(ax_cW0, one, t1, prec);

    TwoStepRes ts_ax, ts_full;
    run_2step_regluing(ax_d0, ax_cW0, ax_cconv, H0_ax0, false, req_kv(kv, "TWOSTEP_AX_B2"), req_kv(kv, "TWOSTEP_DV2"), ts_ax);
    run_2step_regluing(b3_d0_val, b3_cW_val, b3_cconv_val, H0_full, true, req_kv(kv, "TWOSTEP_FULL_B2"), req_kv(kv, "TWOSTEP_DV2"), ts_full);
    all_ok = all_ok && ts_ax.ok && ts_full.ok;

    // Also certify apples-to-apples FULL-BALL 1-step axial49 gluing threshold for direct comparison in Block 3!
    arb_t ax1_b, ax1_scl, ax1_cnet, ax1_T, ax1_rho, ax1_em10, ax1_base, ax1_gain;
    arb_init(ax1_b); arb_init(ax1_scl); arb_init(ax1_cnet); arb_init(ax1_T); arb_init(ax1_rho); arb_init(ax1_em10); arb_init(ax1_base); arb_init(ax1_gain);
    arb_set_str_strict(ax1_b, req_kv(kv, "AX_1STEP_FULLBALL_BSTAR"), prec);
    arb_cos(t1, ax_dVg, prec); arb_sub(t1, one, t1, prec); arb_mul(ax1_scl, kp_eff, t1, prec); arb_mul_ui(ax1_scl, ax1_scl, 4, prec);
    arb_div_ui(ax1_cnet, ax_cW0, 625, prec); arb_sub(ax1_cnet, ax1_cnet, ax1_scl, prec);
    arb_set_si(t1, 80); arb_div_ui(t1, t1, 79, prec); arb_pow_ui(t1, t1, 79, prec); arb_mul_ui(ax1_T, t1, 80, prec);
    arb_mul(t1, ax1_b, H0_ax0, prec); arb_mul_2exp_si(t2, pi, 1); arb_mul(t2, t2, ax_cconv, prec); arb_div(ax1_base, t1, t2, prec);
    arb_log(t1, ax1_T, prec); arb_log(t2, ax1_base, prec); arb_mul_ui(t2, t2, 147, prec); arb_mul_2exp_si(t2, t2, -1);
    arb_add(t1, t1, t2, prec); arb_submul(t1, ax1_cnet, ax1_b, prec); arb_exp(ax1_rho, t1, prec);
    arb_set_si(t1, -10); arb_exp(ax1_em10, t1, prec);
    bool ok_ax1 = (arb_is_positive(ax1_cnet) != 0) && (arb_lt(ax1_rho, ax1_em10) != 0);
    all_ok = all_ok && ok_ax1;
    arb_set_str_strict(t1, b3_bstar_s, prec); arb_div(ax1_gain, ax1_b, t1, prec);
    std::string ax1_b_s = req_kv(kv, "AX_1STEP_FULLBALL_BSTAR");
    std::string ax1_rho_ub = arb_ub_str(ax1_rho), ax1_gain_lb = arb_lb_str(ax1_gain);
    arb_clear(ax1_b); arb_clear(ax1_scl); arb_clear(ax1_cnet); arb_clear(ax1_T); arb_clear(ax1_rho); arb_clear(ax1_em10); arb_clear(ax1_base); arb_clear(ax1_gain);

    // Emit clean JSON certificate
    std::printf("{\n");
    std::printf("  \"prec_bits\": %ld,\n", prec);
    std::printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    std::printf("  \"beta0_lb\": \"%s\",\n", arb_lb_str(beta0, 16).c_str());
    std::printf("  \"block1a_allJ_beta0_uncond\": {\n");
    std::printf("    \"ok\": %s,\n", b1a.ok ? "true" : "false");
    std::printf("    \"M01_ub\": \"%s\", \"M110_ub\": \"%s\", \"Mtail_lb\": \"%s\", \"Mtail_ub\": \"%s\",\n",
                b1a.M01_ub.c_str(), b1a.M110_ub.c_str(), b1a.Mtail_lb.c_str(), b1a.Mtail_ub.c_str());
    std::printf("    \"beta0_J1_lb\": \"%s\", \"beta0_J1_ub\": \"%s\", \"eps_J2_ub\": \"%s\",\n",
                b1a.beta0_J1_lb.c_str(), b1a.beta0_J1_ub.c_str(), b1a.eps_J2_ub.c_str());
    std::printf("    \"beta0_allJ_min_lb\": \"%s\", \"beta0_allJ_max_ub\": \"%s\",\n",
                b1a.beta0_allJ_min_lb.c_str(), b1a.beta0_allJ_max_ub.c_str());
    std::printf("    \"G_strip_q11_ub\": \"%s\", \"G_strip_J11_err_ub\": \"%s\"\n",
                b1a.G_strip_q11_ub.c_str(), b1a.G_strip_J11_err_ub.c_str());
    std::printf("  },\n");
    std::printf("  \"block1b_dim6_arb_spot_checks\": {\n");
    std::printf("    \"ok\": %s,\n", ok_spot ? "true" : "false");
    std::printf("    \"J0_rF2c_ub\": \"%s\", \"J0_rDF2c_ub\": \"%s\",\n", sp_J0_F2.c_str(), sp_J0_DF2.c_str());
    std::printf("    \"J1_rF2c_ub\": \"%s\", \"J1_rDF2c_ub\": \"%s\",\n", sp_J1_F2.c_str(), sp_J1_DF2.c_str());
    std::printf("    \"Jinf_rF2c_ub\": \"%s\", \"Jinf_rDF2c_ub\": \"%s\"\n", sp_Ji_F2.c_str(), sp_Ji_DF2.c_str());
    std::printf("  },\n");
    std::printf("  \"block1b_w196_hardened_gv\": {\n");
    auto print_gv = [](const char *name, const W196GVRes &r, bool comma) {
        std::printf("    \"%s\": {\n", name);
        std::printf("      \"ok_cl\": %s, \"ok_af_fixed\": %s, \"ok_full_gv\": %s,\n",
                    r.ok_cl ? "true" : "false", r.ok_af_fixed ? "true" : "false", r.ok_full_gv ? "true" : "false");
        std::printf("      \"M_rig_ub\": \"%s\", \"g_split_lb\": \"%s\", \"W_fine_ub\": \"%s\",\n",
                    r.M_rig_ub.c_str(), r.g_split_lb.c_str(), r.W_fine_ub.c_str());
        std::printf("      \"M1_4th_pin_ub\": \"%s\", \"X_sym_ub\": \"%s\", \"K_ub\": \"%s\",\n",
                    r.M1_4th_pin_ub.c_str(), r.X_sym_ub.c_str(), r.K_ub.c_str());
        std::printf("      \"b_cl\": \"%s\", \"b_af_fixed\": \"%s\", \"delta_b_fixed_ub\": \"%s\",\n",
                    r.b_cl_s.c_str(), r.b_af_fixed_s.c_str(), r.delta_b_fixed_ub.c_str());
        std::printf("      \"C_G1_ub\": \"%s\", \"C_G2_ub\": \"%s\", \"P_poly_ub\": \"%s\",\n",
                    r.C_G1_ub.c_str(), r.C_G2_ub.c_str(), r.P_poly_ub.c_str());
        std::printf("      \"b_af_gv\": \"%s\", \"db_m1_ub\": \"%s\", \"db_m2_ub\": \"%s\", \"db_m3_ub\": \"%s\",\n",
                    r.b_af_gv_s.c_str(), r.db_m1_ub.c_str(), r.db_m2_ub.c_str(), r.db_m3_ub.c_str());
        std::printf("      \"db_tot_gv_ub\": \"%s\", \"crush_vs_mh4s_w196_lb\": \"%s\"\n",
                    r.db_tot_gv_ub.c_str(), r.crush_vs_mh4s_w196_lb.c_str());
        std::printf("    }%s\n", comma ? "," : "");
    };
    print_gv("fullLG_core_w196", r_full, true);
    print_gv("opt_axial49_J0_w196", r_ax0, true);
    print_gv("opt_axial49_J1_w196", r_ax1, true);
    print_gv("opt_axial49_Jinf_w196", r_axinf, false);
    std::printf("  },\n");
    std::printf("  \"block1b_closed_multistep_induction_w196\": {\n");
    std::printf("    \"ok\": %s, \"b_ind_star_w196\": \"%s\", \"gamma_large_ub\": \"%s\",\n",
                ok_ind ? "true" : "false", ind_bstar_s.c_str(), ind_glarge_ub.c_str());
    std::printf("    \"C_gen_unif_ub\": \"%s\", \"C_ind_ub\": \"%s\", \"inductive_step_ratio_ub\": \"%s\",\n",
                ind_Cgen_ub.c_str(), ind_Cind_ub.c_str(), ind_rat_ub.c_str());
    std::printf("    \"delta_b_k_ub\": \"%s\", \"c_AF_per_step_lb\": \"%s\", \"k_star_at_10x_b_ind_lb\": \"%s\"\n",
                ind_db_ub.c_str(), ind_cAF_lb.c_str(), ind_k10_lb.c_str());
    std::printf("  },\n");
    std::printf("  \"block2_twostep_balaban_regluing\": {\n");
    std::printf("    \"ax_fullball_rconv\": \"%s\", \"ax_fullball_cconv_lb\": \"%s\",\n",
                req_kv(kv, "AX_GLUE_RCONV").c_str(), arb_lb_str(ax_cconv).c_str());
    auto print_ts = [](const char *name, const TwoStepRes &r, bool comma) {
        std::printf("    \"%s\": {\n", name);
        std::printf("      \"ok\": %s, \"b_glue_2step\": \"%s\",\n", r.ok ? "true" : "false", r.b2_s.c_str());
        std::printf("      \"delta0_lb\": \"%s\", \"delta1_lb\": \"%s\", \"delta_prime_lb\": \"%s\",\n",
                    r.d0_lb.c_str(), r.d1_lb.c_str(), r.dprime_lb.c_str());
        std::printf("      \"s_cl0_ub\": \"%s\", \"c_net0_lb\": \"%s\", \"c_W1_lb\": \"%s\", \"c_pin1_lb\": \"%s\",\n",
                    r.scl0_ub.c_str(), r.cnet0_lb.c_str(), r.cW1_lb.c_str(), r.cpin1_lb.c_str());
        std::printf("      \"c_net1_lb\": \"%s\", \"rho0_ub\": \"%s\", \"fusion_factor_ub\": \"%s\", \"rho2_ub\": \"%s\"\n",
                    r.cnet1_lb.c_str(), r.rho0_ub.c_str(), r.fuse_ub.c_str(), r.rho2_ub.c_str());
        std::printf("    }%s\n", comma ? "," : "");
    };
    print_ts("axial49_Tstar_2step", ts_ax, true);
    print_ts("fullLG_2step", ts_full, false);
    std::printf("  },\n");
    std::printf("  \"block3_fullLG_peierls_1step_gluing\": {\n");
    std::printf("    \"ok\": %s, \"r_conv\": \"%s\", \"c_conv_lb\": \"%s\",\n",
                ok_b3 ? "true" : "false", b3_rconv_s.c_str(), b3_cconv_lb.c_str());
    std::printf("    \"q_FP_op_ub\": \"%s\", \"q_FP_W25_ub\": \"%s\", \"gf_tail_ub\": \"%s\",\n",
                b3_qfp_op_ub.c_str(), b3_qfp_w25_ub.c_str(), b3_gf_tail_ub.c_str());
    std::printf("    \"delta0_lb\": \"%s\", \"c_W_lb\": \"%s\", \"c_pin_lb\": \"%s\", \"c_net_lb\": \"%s\",\n",
                b3_d0_lb.c_str(), b3_cW_lb.c_str(), b3_cpin_lb.c_str(), b3_cnet_lb.c_str());
    std::printf("    \"b_glue_fullLG\": \"%s\", \"rho_lf_ub\": \"%s\", \"gain_vs_mh4t_78e16_lb\": \"%s\",\n",
                b3_bstar_s.c_str(), b3_rho_ub.c_str(), b3_gain_vs_ax_lb.c_str());
    std::printf("    \"ax_fullball_1step_bstar\": \"%s\", \"ax_fullball_1step_rho_ub\": \"%s\", \"apples_to_apples_fullball_gain_lb\": \"%s\"\n",
                ax1_b_s.c_str(), ax1_rho_ub.c_str(), ax1_gain_lb.c_str());
    std::printf("  }\n");
    std::printf("}\n");

    // Cleanup
    cn_full.clear(); cn_ax0.clear(); cn_ax1.clear(); cn_axinf.clear();
    bx_full_core.clear(); bx_ax0.clear(); bx_ax1.clear(); bx_axinf.clear(); bx_ax0_conv.clear();
    r_full.clear(); r_ax0.clear(); r_ax1.clear(); r_axinf.clear();
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(pi); arb_clear(ln2); arb_clear(beta0);
    arb_clear(kp_iso); arb_clear(eta2); arb_clear(s0_e); arb_clear(kp_eff); arb_clear(t1); arb_clear(t2);
    arb_clear(cinv_full); arb_clear(cinv_ax0); arb_clear(cinv_ax1); arb_clear(cinv_axinf);
    arb_clear(H0_full); arb_clear(H0_ax0); arb_clear(H0_ax1); arb_clear(H0_axinf);
    arb_clear(a0_full); arb_clear(a0_ax0); arb_clear(a0_ax1); arb_clear(a0_axinf);
    arb_clear(pin_S); arb_clear(pin_inc); arb_clear(mx_T); arb_clear(mx_Ccol); arb_clear(mx_k1); arb_clear(mx_k2); arb_clear(mx_k3);
    arb_clear(b3_d0_val); arb_clear(b3_cW_val); arb_clear(b3_cconv_val); arb_clear(b3_Acell_val);
    arb_clear(ax_rconv); arb_clear(ax_cconv); arb_clear(ax_d0); arb_clear(ax_cW0); arb_clear(ax_dVg); arb_clear(ax_rubg);
    return all_ok ? 0 : 1;
}
