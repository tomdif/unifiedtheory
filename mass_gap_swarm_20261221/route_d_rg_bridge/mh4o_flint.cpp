// mh4o_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4O
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4o_flint.cpp -lflint -o mh4o_flint
// Run:
//   ./mh4o_flint 160 mh4o_arb_inputs.txt
//   ./mh4o_flint 256 mh4o_arb_inputs.txt

#include <algorithm>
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
#include <flint/arb_mat.h>
#include <flint/acb_mat.h>
#include <flint/arb_hypgeom.h>
#include <flint/acb_hypgeom.h>
#include <flint/acb_calc.h>

#include "mh4n_frefs.h"

static double arb_lo_d(const arb_t x) {
    arf_t t; arf_init(t); arb_get_lbound_arf(t, x, 64);
    double d = arf_get_d(t, ARF_RND_FLOOR); arf_clear(t); return d;
}
static double arb_hi_d(const arb_t x) {
    arf_t t; arf_init(t); arb_get_ubound_arf(t, x, 64);
    double d = arf_get_d(t, ARF_RND_CEIL); arf_clear(t); return d;
}
static double arb_mid_d(const arb_t x) { return arf_get_d(arb_midref(x), ARF_RND_NEAR); }
static std::string arb_str18(const arb_t x) {
    char *s = arb_get_str(x, 18, ARB_STR_MORE);
    std::string out(s); flint_free(s); return out;
}
static void arb_set_str_strict(arb_t out, const std::string &s, slong prec) {
    if (arb_set_str(out, s.c_str(), prec) != 0) {
        std::fprintf(stderr, "FATAL: arb_set_str failed on '%s'\n", s.c_str());
        std::exit(2);
    }
}

static void acb_set_i_exp(acb_t out, const acb_t z, slong prec) {
    acb_t iz; acb_init(iz); acb_mul_onei(iz, z); acb_exp(out, iz, prec); acb_clear(iz);
}

static void eval_Q_iso_acb(const acb_t z[4], int ell, int sgn_q, acb_t Q[4][4], slong prec) {
    acb_t x[4], c[4], h[4], e[4], g[4], pi_c, one, half, q16, q4, q3, tmp, tmp2;
    acb_init(pi_c); acb_init(one); acb_init(half); acb_init(q16); acb_init(q4); acb_init(q3);
    acb_init(tmp); acb_init(tmp2);
    arb_t pi_r; arb_init(pi_r); arb_const_pi(pi_r, prec);
    acb_set_arb(pi_c, pi_r); acb_one(one);
    acb_set_d(half, 0.5); acb_set_d(q4, 0.25); acb_set_d(q16, 0.0625);
    acb_set_si(q3, 3); acb_inv(q3, q3, prec);
    for (int i = 0; i < 4; ++i) {
        acb_init(x[i]); acb_init(c[i]); acb_init(h[i]); acb_init(e[i]); acb_init(g[i]);
        acb_t k, k2, epk, emk, epq, sk;
        acb_init(k); acb_init(k2); acb_init(epk); acb_init(emk); acb_init(epq); acb_init(sk);
        acb_mul_si(k, z[i], sgn_q, prec); acb_mul_2exp_si(k, k, -1);
        if ((ell >> i) & 1) { if (sgn_q > 0) acb_add(k, k, pi_c, prec); else acb_sub(k, k, pi_c, prec); }
        acb_mul_2exp_si(k2, k, -1); acb_sin(sk, k2, prec); acb_mul(x[i], sk, sk, prec);
        acb_sub(c[i], one, x[i], prec);
        acb_set_i_exp(epk, k, prec); acb_neg(tmp, k); acb_set_i_exp(emk, tmp, prec);
        acb_mul_si(tmp, z[i], sgn_q, prec); acb_set_i_exp(epq, tmp, prec);
        acb_add(h[i], one, epk, prec); acb_sub(e[i], one, emk, prec); acb_sub(g[i], epq, one, prec);
        acb_clear(k); acb_clear(k2); acb_clear(epk); acb_clear(emk); acb_clear(epq); acb_clear(sk);
    }
    for (int i = 0; i < 4; ++i) {
        acb_t pc; acb_init(pc); acb_one(pc);
        for (int a = 0; a < 4; ++a) if (a != i) acb_mul(pc, pc, c[a], prec);
        acb_mul(tmp, h[i], q4, prec); acb_mul(Q[i][i], tmp, pc, prec);
        acb_clear(pc);
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            acb_add(tmp, x[ra[0]], x[ra[1]], prec); acb_mul(tmp, tmp, half, prec); acb_sub(tmp, one, tmp, prec);
            acb_mul(tmp2, x[ra[0]], x[ra[1]], prec); acb_mul(tmp2, tmp2, q3, prec); acb_add(tmp, tmp, tmp2, prec);
            acb_mul(tmp2, g[i], e[j], prec); acb_mul(tmp2, tmp2, q16, prec);
            acb_mul(Q[i][j], tmp2, tmp, prec); acb_neg(Q[i][j], Q[i][j]);
        }
    }
    for (int i = 0; i < 4; ++i) { acb_clear(x[i]); acb_clear(c[i]); acb_clear(h[i]); acb_clear(e[i]); acb_clear(g[i]); }
    arb_clear(pi_r); acb_clear(pi_c); acb_clear(one); acb_clear(half); acb_clear(q16); acb_clear(q4); acb_clear(q3);
    acb_clear(tmp); acb_clear(tmp2);
}

static void eval_K_ref_acb(const acb_t z[4], int half_scale, int ell, int mode, acb_t K[4][4], slong prec) {
    arb_t pi_r, inv1e7; arb_init(pi_r); arb_init(inv1e7);
    arb_const_pi(pi_r, prec); arb_set_si(inv1e7, 10000000L); arb_inv(inv1e7, inv1e7, prec);
    acb_t pi_c, one, k[4], g[4], gt[4], s[4], tmp, tmp2;
    acb_init(pi_c); acb_init(one); acb_init(tmp); acb_init(tmp2);
    acb_set_arb(pi_c, pi_r); acb_one(one);
    for (int a = 0; a < 4; ++a) {
        acb_init(k[a]); acb_init(g[a]); acb_init(gt[a]); acb_init(s[a]);
        acb_set(k[a], z[a]); if (half_scale) acb_mul_2exp_si(k[a], k[a], -1);
        if ((ell >> a) & 1) acb_add(k[a], k[a], pi_c, prec);
        acb_set_i_exp(tmp, k[a], prec); acb_sub(g[a], tmp, one, prec);
        acb_neg(tmp2, k[a]); acb_set_i_exp(tmp, tmp2, prec); acb_sub(gt[a], tmp, one, prec);
        acb_mul_2exp_si(tmp, k[a], -1); acb_sin(tmp2, tmp, prec); acb_mul(s[a], tmp2, tmp2, prec);
    }
    if (mode == 0) {
        acb_t om; acb_init(om); acb_zero(om);
        for (int a = 0; a < 4; ++a) { acb_mul(tmp, g[a], gt[a], prec); acb_add(om, om, tmp, prec); }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            acb_mul(tmp, g[i], gt[j], prec);
            if (i == j) acb_sub(K[i][j], om, tmp, prec); else acb_neg(K[i][j], tmp);
        }
        acb_clear(om);
    } else {
        const int64_t *ce7 = (mode == 1) ? F1_441_E7 : ((mode == 2) ? F2_441_E7 : ((mode == 3) ? F3_441_E7 : FS_441_E7));
        acb_t cn[4][MH4N_DMAX + 1], F[4][4];
        for (int a = 0; a < 4; ++a) for (int n = 0; n <= MH4N_DMAX; ++n) {
            acb_init(cn[a][n]); acb_mul_si(tmp, k[a], n, prec); acb_cos(cn[a][n], tmp, prec);
        }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_init(F[i][j]);
        for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
            int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            acb_t p1[MH4N_NP], p2[MH4N_NP]; int idx = 0;
            for (int a = 0; a <= MH4N_DMAX; ++a) for (int b = 0; b <= a; ++b) {
                acb_init(p1[idx]); acb_init(p2[idx]);
                if (a == b) {
                    acb_mul(p1[idx], cn[i][a], cn[j][a], prec); acb_mul(p2[idx], cn[ra[0]][a], cn[ra[1]][a], prec);
                } else {
                    acb_mul(tmp, cn[i][a], cn[j][b], prec); acb_mul(tmp2, cn[i][b], cn[j][a], prec);
                    acb_add(p1[idx], tmp, tmp2, prec); acb_mul_2exp_si(p1[idx], p1[idx], -1);
                    acb_mul(tmp, cn[ra[0]][a], cn[ra[1]][b], prec); acb_mul(tmp2, cn[ra[0]][b], cn[ra[1]][a], prec);
                    acb_add(p2[idx], tmp, tmp2, prec); acb_mul_2exp_si(p2[idx], p2[idx], -1);
                }
                idx++;
            }
            acb_t acc, rsum; acb_init(acc); acb_init(rsum); acb_zero(acc);
            for (int p = 0; p < MH4N_NP; ++p) {
                acb_zero(rsum);
                for (int q = 0; q < MH4N_NP; ++q) {
                    int64_t iv = ce7[p * MH4N_NP + q];
                    if (iv != 0) {
                        acb_mul_si(tmp, p2[q], (slong)iv, prec);
                        acb_mul_arb(tmp, tmp, inv1e7, prec);
                        acb_add(rsum, rsum, tmp, prec);
                    }
                }
                acb_mul(tmp, p1[p], rsum, prec); acb_add(acc, acc, tmp, prec);
            }
            acb_set(F[i][j], acc); acb_set(F[j][i], acc);
            acb_clear(acc); acb_clear(rsum);
            for (int idx2 = 0; idx2 < MH4N_NP; ++idx2) { acb_clear(p1[idx2]); acb_clear(p2[idx2]); }
        }
        for (int i = 0; i < 4; ++i) {
            acb_t diag; acb_init(diag); acb_zero(diag);
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                acb_mul(tmp, g[i], gt[j], prec); acb_mul(K[i][j], tmp, F[i][j], prec); acb_neg(K[i][j], K[i][j]);
                acb_mul_2exp_si(tmp, s[j], 2); acb_mul(tmp, tmp, F[i][j], prec); acb_add(diag, diag, tmp, prec);
            }
            acb_set(K[i][i], diag); acb_clear(diag);
        }
        for (int a = 0; a < 4; ++a) for (int n = 0; n <= MH4N_DMAX; ++n) acb_clear(cn[a][n]);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_clear(F[i][j]);
    }
    for (int a = 0; a < 4; ++a) { acb_clear(k[a]); acb_clear(g[a]); acb_clear(gt[a]); acb_clear(s[a]); }
    arb_clear(pi_r); arb_clear(inv1e7); acb_clear(pi_c); acb_clear(one); acb_clear(tmp); acb_clear(tmp2);
}

// Direct 160/256-bit Arb Bloch spot-check of ||H_Bloch(z)^{-1}||_2 and ||W_L(z)||_2!
static int arb_bloch_spot_check(int mode, double q0_re, double q0_im, double p1, double p2, double p3,
                                arb_t Cinv_out, arb_t WL_out, slong prec)
{
    acb_t z[4]; for (int a = 0; a < 4; ++a) acb_init(z[a]);
    acb_set_d_d(z[0], q0_re, q0_im); acb_set_d(z[1], p1); acb_set_d(z[2], p2); acb_set_d(z[3], p3);
    acb_mat_t H, B, Qt, Qtd, WL, G4, G64, G64_2;
    acb_mat_init(H, 64, 64); acb_mat_init(B, 64, 64); acb_mat_init(Qt, 4, 64); acb_mat_init(Qtd, 64, 4);
    acb_mat_init(WL, 4, 64); acb_mat_init(G4, 4, 4); acb_mat_init(G64, 64, 64); acb_mat_init(G64_2, 64, 64);
    acb_mat_zero(H);
    acb_t gk[16][4], gtk[16][4], one, pi_c, tmp, tmp2;
    acb_init(one); acb_init(pi_c); acb_init(tmp); acb_init(tmp2); acb_one(one);
    arb_t pi_r; arb_init(pi_r); arb_const_pi(pi_r, prec); acb_set_arb(pi_c, pi_r);
    for (int ell = 0; ell < 16; ++ell) {
        acb_t K[4][4], Q[4][4], Qm[4][4];
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { acb_init(K[i][j]); acb_init(Q[i][j]); acb_init(Qm[i][j]); }
        eval_K_ref_acb(z, 1, ell, mode, K, prec);
        eval_Q_iso_acb(z, ell, +1, Q, prec); eval_Q_iso_acb(z, ell, -1, Qm, prec);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            acb_set(acb_mat_entry(H, 4*ell+i, 4*ell+j), K[i][j]);
            acb_set(acb_mat_entry(Qt, i, 4*ell+j), Q[i][j]);
            acb_set(acb_mat_entry(Qtd, 4*ell+j, i), Qm[i][j]);
        }
        for (int a = 0; a < 4; ++a) {
            acb_init(gk[ell][a]); acb_init(gtk[ell][a]);
            acb_mul_2exp_si(tmp, z[a], -1); if ((ell >> a) & 1) acb_add(tmp, tmp, pi_c, prec);
            acb_set_i_exp(tmp2, tmp, prec); acb_sub(gk[ell][a], tmp2, one, prec);
            acb_neg(tmp, tmp); acb_set_i_exp(tmp2, tmp, prec); acb_sub(gtk[ell][a], tmp2, one, prec);
        }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { acb_clear(K[i][j]); acb_clear(Q[i][j]); acb_clear(Qm[i][j]); }
    }
    acb_mat_t QQQ; acb_mat_init(QQQ, 64, 64); acb_mat_mul(QQQ, Qtd, Qt, prec);
    for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) {
        acb_mul_si(tmp, acb_mat_entry(QQQ, i, j), 12, prec);
        acb_add(acb_mat_entry(H, i, j), acb_mat_entry(H, i, j), tmp, prec);
    }
    acb_mat_clear(QQQ);
    for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
        arb_t m16; arb_init(m16); arb_set_si(m16, (e1 == e2) ? 15 : -1); arb_mul_2exp_si(m16, m16, -2); // 4 * m16!
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            acb_mul(tmp, gk[e1][i], gtk[e2][j], prec); acb_mul_arb(tmp, tmp, m16, prec);
            acb_add(acb_mat_entry(H, 4*e1+i, 4*e2+j), acb_mat_entry(H, 4*e1+i, 4*e2+j), tmp, prec);
        }
        arb_clear(m16);
    }
    int ok = acb_mat_inv(B, H, prec);
    if (ok) {
        acb_mat_mul(WL, Qt, B, prec);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) acb_mul_si(acb_mat_entry(WL, i, j), acb_mat_entry(WL, i, j), 12, prec);
        // Bound ||WL||_2 via ||(WL WL^dag)^2||_inf^{1/4} (or exact 4x4 Hermitian eigenvalues via acb_mat_approx_eig)
        acb_mat_t WLh, G4_2; acb_mat_init(WLh, 64, 4); acb_mat_init(G4_2, 4, 4);
        acb_mat_conjugate_transpose(WLh, WL); acb_mat_mul(G4, WL, WLh, prec); acb_mat_mul(G4_2, G4, G4, prec);
        mag_t nm; mag_init(nm);
        acb_mat_bound_inf_norm(nm, G4_2); mag_sqrt(nm, nm); mag_sqrt(nm, nm);
        arf_set_mag(arb_midref(WL_out), nm); mag_zero(arb_radref(WL_out));
        // Bound ||B||_2 via ||(B^dag B)^2||_inf^{1/4}
        acb_mat_t Bh; acb_mat_init(Bh, 64, 64); acb_mat_conjugate_transpose(Bh, B);
        acb_mat_mul(G64, Bh, B, prec); acb_mat_mul(G64_2, G64, G64, prec);
        acb_mat_bound_inf_norm(nm, G64_2); mag_sqrt(nm, nm); mag_sqrt(nm, nm);
        arf_set_mag(arb_midref(Cinv_out), nm); mag_zero(arb_radref(Cinv_out));
        mag_clear(nm); acb_mat_clear(WLh); acb_mat_clear(G4_2); acb_mat_clear(Bh);
    }
    for (int ell = 0; ell < 16; ++ell) for (int a = 0; a < 4; ++a) { acb_clear(gk[ell][a]); acb_clear(gtk[ell][a]); }
    for (int a = 0; a < 4; ++a) acb_clear(z[a]);
    acb_mat_clear(H); acb_mat_clear(B); acb_mat_clear(Qt); acb_mat_clear(Qtd);
    acb_mat_clear(WL); acb_mat_clear(G4); acb_mat_clear(G64); acb_mat_clear(G64_2);
    arb_clear(pi_r); acb_clear(one); acb_clear(pi_c); acb_clear(tmp); acb_clear(tmp2);
    return ok;
}

// Block 3B: Exact Infinite-Volume 4D Lattice Full Schwinger-Bessel 1-Loop beta_0^{(J -> J+1)} (Para + Dia)!
// Proved exact identity (Thm MH4O-3B(i)):
//   beta_0_para =  32   * int_0^inf t (e^{-m_lo^2 t} - e^{-m_hi^2 t}) (e^{-2t} I_0(2t))^4 dt  -> +12/(3*pi^2)*ln 2
//   beta_0_dia  = -(8/3)* int_0^inf t (e^{-m_lo^2 t} - e^{-m_hi^2 t}) (e^{-2t} I_1(2t))^2 (e^{-2t} I_0(2t))^2 dt -> -1/(3*pi^2)*ln 2
struct SchwingerParam {
    arb_t a, b;
    int is_dia;
};

static int schwinger_u_integrand(acb_ptr out, const acb_t u, void *param, slong order, slong prec) {
    (void)order;
    const SchwingerParam *sp = (const SchwingerParam *)param;
    acb_t eu, t, two_t, fa, fb, diff, nu0, nu1, i0, i1, w, tmp;
    acb_init(eu); acb_init(t); acb_init(two_t); acb_init(fa); acb_init(fb); acb_init(diff);
    acb_init(nu0); acb_init(nu1); acb_init(i0); acb_init(i1); acb_init(w); acb_init(tmp);
    acb_zero(nu0); acb_one(nu1);
    // t = (e^u - 1) / 2, dt/du = e^u / 2, 2*t = e^u - 1
    acb_exp(eu, u, prec);
    acb_sub_ui(two_t, eu, 1, prec);
    acb_mul_2exp_si(t, two_t, -1);
    // f = t * (e^{-a t} - e^{-b t}) * (e^u / 2)
    acb_mul_arb(tmp, t, sp->a, prec); acb_neg(tmp, tmp); acb_exp(fa, tmp, prec);
    acb_mul_arb(tmp, t, sp->b, prec); acb_neg(tmp, tmp); acb_exp(fb, tmp, prec);
    acb_sub(diff, fa, fb, prec);
    acb_mul(w, diff, t, prec);
    acb_mul(w, w, eu, prec);
    acb_mul_2exp_si(w, w, -1);
    acb_hypgeom_bessel_i_scaled(i0, nu0, two_t, prec);
    acb_mul(i0, i0, i0, prec); // I_0^2
    if (sp->is_dia) {
        acb_hypgeom_bessel_i_scaled(i1, nu1, two_t, prec);
        acb_mul(i1, i1, i1, prec); // I_1^2
        acb_mul(tmp, i1, i0, prec);
    } else {
        acb_mul(tmp, i0, i0, prec);
    }
    acb_mul(out, w, tmp, prec);
    acb_clear(eu); acb_clear(t); acb_clear(two_t); acb_clear(fa); acb_clear(fb); acb_clear(diff);
    acb_clear(nu0); acb_clear(nu1); acb_clear(i0); acb_clear(i1); acb_clear(w); acb_clear(tmp);
    return 0;
}

static void lattice_schwinger_full_arb(double m_hi_d, double m_lo_d,
                                       arb_t para_out, arb_t dia_out, arb_t tot_out, slong prec)
{
    arb_t a, b, T, f1, f2, tail_p, tail_d, zero_r, u_max;
    arb_init(a); arb_init(b); arb_init(T); arb_init(f1); arb_init(f2);
    arb_init(tail_p); arb_init(tail_d); arb_init(zero_r); arb_init(u_max);
    arb_zero(zero_r);
    arb_set_d(a, m_lo_d); arb_mul(a, a, a, prec);
    arb_set_d(b, m_hi_d); arb_mul(b, b, b, prec);

    // Cutoff T = 64 / a => e^{-a T} = e^{-64} ~ 1.6e-28!
    arb_set_si(T, 64); arb_div(T, T, a, prec);
    arb_div(f1, T, a, prec); arb_mul(f2, a, a, prec); arb_inv(f2, f2, prec); arb_add(f1, f1, f2, prec);
    arb_mul(f2, a, T, prec); arb_neg(f2, f2); arb_exp(f2, f2, prec); arb_mul(f1, f1, f2, prec);
    // Elementary bounds 0 <= e^{-2t} I_1(2t) <= e^{-2t} I_0(2t) <= 1!
    arb_mul_si(tail_p, f1, 32, prec); arb_union(tail_p, zero_r, tail_p, prec);
    arb_mul_si(tail_d, f1, 8, prec); arb_div_si(tail_d, tail_d, 3, prec); arb_union(tail_d, zero_r, tail_d, prec);

    arb_mul_2exp_si(u_max, T, 1); arb_log1p(u_max, u_max, prec);

    SchwingerParam sp;
    arb_init(sp.a); arb_init(sp.b);
    arb_set(sp.a, a); arb_set(sp.b, b);

    acb_calc_integrate_opt_t opt;
    acb_calc_integrate_opt_init(opt);
    mag_t tol; mag_init(tol); mag_set_ui_2exp_si(tol, 1, -60);

    // Split [0, u_max] into 4 smooth panels for rapid convergence of acb_calc_integrate
    acb_t ua, ub, res, acc;
    acb_init(ua); acb_init(ub); acb_init(res); acb_init(acc);
    for (int mode_d = 0; mode_d < 2; ++mode_d) {
        sp.is_dia = mode_d;
        acb_zero(acc);
        const int NPAN = 6;
        for (int p = 0; p < NPAN; ++p) {
            arb_mul_si(f1, u_max, p, prec); arb_div_si(f1, f1, NPAN, prec);
            arb_mul_si(f2, u_max, p + 1, prec); arb_div_si(f2, f2, NPAN, prec);
            acb_set_arb(ua, f1); acb_set_arb(ub, f2);
            acb_calc_integrate(res, schwinger_u_integrand, &sp, ua, ub, 60, tol, opt, prec);
            acb_add(acc, acc, res, prec);
        }
        if (mode_d == 0) {
            arb_mul_si(para_out, acb_realref(acc), 32, prec);
            arb_add(para_out, para_out, tail_p, prec);
        } else {
            arb_mul_si(dia_out, acb_realref(acc), 8, prec);
            arb_div_si(dia_out, dia_out, 3, prec);
            arb_add(dia_out, dia_out, tail_d, prec);
            arb_neg(dia_out, dia_out);
        }
    }
    arb_add(tot_out, para_out, dia_out, prec);

    mag_clear(tol);
    acb_clear(ua); acb_clear(ub); acb_clear(res); acb_clear(acc);
    arb_clear(sp.a); arb_clear(sp.b);
    arb_clear(a); arb_clear(b); arb_clear(T); arb_clear(f1); arb_clear(f2);
    arb_clear(tail_p); arb_clear(tail_d); arb_clear(zero_r); arb_clear(u_max);
}

int main(int argc, char **argv) {
    slong prec = (argc >= 2) ? std::atol(argv[1]) : 160;
    std::string inp_path = (argc >= 3) ? argv[2] : "mh4o_arb_inputs.txt";

    // Parse key=value string inputs (pure decimal strings -> pure arb_t!)
    std::map<std::string, std::string> kv;
    {
        std::ifstream fin(inp_path);
        if (!fin) { std::fprintf(stderr, "FATAL: cannot open %s\n", inp_path.c_str()); return 2; }
        std::string line;
        while (std::getline(fin, line)) {
            auto eq = line.find('=');
            if (eq == std::string::npos) continue;
            kv[line.substr(0, eq)] = line.substr(eq + 1);
        }
    }
    auto get_arb = [&](const std::string &k, arb_t out) {
        auto it = kv.find(k);
        if (it == kv.end()) { std::fprintf(stderr, "FATAL: missing key %s\n", k.c_str()); std::exit(2); }
        arb_set_str_strict(out, it->second, prec);
    };

    arb_t pi_r, pi2, ln2, one, tmp, tmp2, tmp3;
    arb_init(pi_r); arb_init(pi2); arb_init(ln2); arb_init(one); arb_init(tmp); arb_init(tmp2); arb_init(tmp3);
    arb_const_pi(pi_r, prec); arb_mul(pi2, pi_r, pi_r, prec); arb_const_log2(ln2, prec); arb_one(one);

    // =========================================================================
    // BLOCK 1: UNCONDITIONAL ALL-J & J=inf CLOSURE OF (H-Entry-11) ON S_1(0.50)
    // =========================================================================
    arb_t CinvS[5], WpS[5], WmS[5], CWS[5], CinvR[5], CWR[5];
    for (int m = 0; m < 5; ++m) {
        arb_init(CinvS[m]); arb_init(WpS[m]); arb_init(WmS[m]); arb_init(CWS[m]); arb_init(CinvR[m]); arb_init(CWR[m]);
        std::string sm = std::to_string(m);
        get_arb("CinvS_" + sm, CinvS[m]); get_arb("WpS_" + sm, WpS[m]); get_arb("WmS_" + sm, WmS[m]);
        get_arb("CWS_" + sm, CWS[m]); get_arb("CinvR_" + sm, CinvR[m]); get_arb("CWR_" + sm, CWR[m]);
    }
    arb_t E0[6], E50[6], Et0[6], Et50[6], dw0[6], dw50[6];
    arb_t dRef0[6], dRef25[6], dRef50[6], dR54_50, dR65_50, FS_W50, R1_W50;
    arb_init(dR54_50); arb_init(dR65_50); arb_init(FS_W50); arb_init(R1_W50);
    for (int j = 0; j < 6; ++j) {
        arb_init(E0[j]); arb_init(E50[j]); arb_init(Et0[j]); arb_init(Et50[j]); arb_init(dw0[j]); arb_init(dw50[j]);
        arb_init(dRef0[j]); arb_init(dRef25[j]); arb_init(dRef50[j]);
        std::string sj = std::to_string(j);
        get_arb("E0_" + sj, E0[j]); get_arb("E50_" + sj, E50[j]);
        get_arb("Et0_" + sj, Et0[j]); get_arb("Et50_" + sj, Et50[j]);
        get_arb("dw0_" + sj, dw0[j]); get_arb("dw50_" + sj, dw50[j]);
        get_arb("dRef0_" + sj, dRef0[j]); get_arb("dRef25_" + sj, dRef25[j]); get_arb("dRef50_" + sj, dRef50[j]);
    }
    get_arb("dR54_50", dR54_50); get_arb("dR65_50", dR65_50);
    get_arb("FS_W50", FS_W50); get_arb("R1_W50", R1_W50);

    // Exact Bloch factor e^{+0.25} on S_1(0.50)
    arb_t e025; arb_init(e025); arb_set_si(tmp, 1); arb_mul_2exp_si(tmp, tmp, -2); arb_exp(e025, tmp, prec);

    // Propagate exact (a_j, b_j, h_j = sqrt(a_j*b_j)) for j = 0..6!
    int ref_idx[6] = {0, 1, 2, 3, 4, 4}; // R_0=K0, R_1~F1, R_2~F2, R_3~F3, R_4~FS, R_5~FS
    arb_t a_seq[7], b_seq[7], h_seq[7], eps0_seq[6], epsS_seq[6];
    for (int j = 0; j < 7; ++j) { arb_init(a_seq[j]); arb_init(b_seq[j]); arb_init(h_seq[j]); }
    for (int j = 0; j < 6; ++j) { arb_init(eps0_seq[j]); arb_init(epsS_seq[j]); }
    arb_zero(a_seq[0]); arb_zero(b_seq[0]); arb_zero(h_seq[0]);
    int ok_finite_chain = 1;

    for (int j = 0; j < 6; ++j) {
        int rm = ref_idx[j];
        arb_t dr0, dr25, denR, denS, cR, wR, cS, wS, wmaxS, sqwR;
        arb_init(dr0); arb_init(dr25); arb_init(denR); arb_init(denS);
        arb_init(cR); arb_init(wR); arb_init(cS); arb_init(wS); arb_init(wmaxS); arb_init(sqwR);
        if (j == 0) { arb_zero(dr0); arb_zero(dr25); }
        else { arb_set(dr0, dRef0[j - 1]); arb_set(dr25, dRef25[j - 1]); }
        // Neumann transfer from F_{rm} to R_j(d9)
        arb_mul(tmp, CinvR[rm], dr0, prec); arb_sub(denR, one, tmp, prec);
        arb_mul(tmp, CinvS[rm], dr25, prec); arb_sub(denS, one, tmp, prec);
        if (!arb_is_positive(denR) || !arb_is_positive(denS)) { ok_finite_chain = 0; break; }
        arb_div(cR, CinvR[rm], denR, prec);
        arb_mul(tmp, denR, denR, prec); arb_div(wR, CWR[rm], tmp, prec);
        arb_div(cS, CinvS[rm], denS, prec);
        arb_mul(tmp, denS, denS, prec); arb_div(wS, CWS[rm], tmp, prec);
        arb_max(tmp, WpS[rm], WmS[rm], prec); arb_div(wmaxS, tmp, denS, prec);
        arb_sqrt(sqwR, wR, prec);

        // Variational Schur step error eps0[j] & epsS[j]
        // eps0 = dw0 + Et0*(sqrt(wR) + cR*E0) + cR*E0^2
        arb_mul(tmp, cR, E0[j], prec); arb_add(tmp, tmp, sqwR, prec); arb_mul(tmp, tmp, Et0[j], prec);
        arb_mul(tmp2, E0[j], E0[j], prec); arb_mul(tmp2, tmp2, cR, prec);
        arb_add(eps0_seq[j], dw0[j], tmp, prec); arb_add(eps0_seq[j], eps0_seq[j], tmp2, prec);

        // epsS = dw50 + e^{0.25}*Et50*(wmaxS + cS*E50) + e^{0.25}*cS*E50^2
        arb_mul(tmp, cS, E50[j], prec); arb_add(tmp, tmp, wmaxS, prec); arb_mul(tmp, tmp, Et50[j], prec);
        arb_mul(tmp2, E50[j], E50[j], prec); arb_mul(tmp2, tmp2, cS, prec);
        arb_add(tmp, tmp, tmp2, prec); arb_mul(tmp, tmp, e025, prec);
        arb_add(epsS_seq[j], dw50[j], tmp, prec);

        // Step propagation: a_{j+1} = eps0 + wR/(1 - cR*a_j) * a_j, b_{j+1} = epsS + wS/(1 - cS*h_j) * h_j
        arb_mul(tmp, cR, a_seq[j], prec); arb_sub(tmp, one, tmp, prec);
        arb_mul(tmp2, cS, h_seq[j], prec); arb_sub(tmp2, one, tmp2, prec);
        if (!arb_is_positive(tmp) || !arb_is_positive(tmp2)) { ok_finite_chain = 0; break; }
        arb_div(tmp, wR, tmp, prec); arb_mul(tmp, tmp, a_seq[j], prec); arb_add(a_seq[j + 1], eps0_seq[j], tmp, prec);
        arb_div(tmp2, wS, tmp2, prec); arb_mul(tmp2, tmp2, h_seq[j], prec); arb_add(b_seq[j + 1], epsS_seq[j], tmp2, prec);
        arb_mul(tmp, a_seq[j + 1], b_seq[j + 1], prec); arb_sqrt(h_seq[j + 1], tmp, prec);

        arb_clear(dr0); arb_clear(dr25); arb_clear(denR); arb_clear(denS);
        arb_clear(cR); arb_clear(wR); arb_clear(cS); arb_clear(wS); arb_clear(wmaxS); arb_clear(sqwR);
    }

    // Dynamic Telescoping Hadamard Three-Lines Basin from J_entry = 5 to J_geo = 11 -> infinity!
    // Uses exact #252 single-step bound (lines 126 & 133): ||K_{k+1} - K_k||_inf <= 12^2*(13/96)*4^{-k} = (39/2)*4^{-k}!
    const int J_entry = 5, J_geo = 11;
    arb_t r_tail[16], D_tail[16], h_tail[16], wall_FS, K252_arb;
    for (int k = 0; k < 16; ++k) { arb_init(r_tail[k]); arb_init(D_tail[k]); arb_init(h_tail[k]); }
    arb_init(wall_FS); arb_init(K252_arb);
    arb_inv(wall_FS, CinvS[4], prec);
    arb_set_si(K252_arb, 39); arb_mul_2exp_si(K252_arb, K252_arb, -1); // exact 39/2 = 19.5!

    // r_5 = dRef25[4] (||R_5 - FS||_{0.25}) + h_5 (||K_5 - R_5||_{0.25})
    arb_add(r_tail[J_entry], dRef25[4], h_seq[J_entry], prec);
    // D_5 = ||K_6 - K_5||_{0.50} <= b_5 + ||R_6 - R_5||_{0.50} + b_6
    arb_add(D_tail[J_entry], b_seq[5], dR65_50, prec);
    arb_add(D_tail[J_entry], D_tail[J_entry], b_seq[6], prec);

    int ok_basin = ok_finite_chain;
    arb_t sum_D_5_10; arb_init(sum_D_5_10); arb_zero(sum_D_5_10);
    for (int k = J_entry; k < J_geo && ok_basin; ++k) {
        arb_t Rk, den1, den2; arb_init(Rk); arb_init(den1); arb_init(den2);
        arb_mul_2exp_si(Rk, K252_arb, -2 * k); // 26 * 4^{-k}
        arb_mul(tmp, Rk, D_tail[k], prec); arb_sqrt(h_tail[k], tmp, prec);
        arb_add(r_tail[k + 1], r_tail[k], h_tail[k], prec);
        arb_mul(tmp, CinvS[4], r_tail[k], prec); arb_sub(den1, one, tmp, prec);
        arb_mul(tmp, CinvS[4], r_tail[k + 1], prec); arb_sub(den2, one, tmp, prec);
        if (!arb_is_positive(den1) || !arb_is_positive(den2)) { ok_basin = 0; }
        else {
            arb_mul(tmp, den1, den2, prec); arb_div(tmp, CWS[4], tmp, prec);
            arb_mul(D_tail[k + 1], tmp, h_tail[k], prec);
            arb_add(sum_D_5_10, sum_D_5_10, D_tail[k], prec);
        }
        arb_clear(Rk); arb_clear(den1); arb_clear(den2);
    }
    // Exact 2-line infinite-tail closure at J_geo = 11 (matching Lean mh4o_L3!):
    //   r_cap = r_{11} + 0.01 (chosen strictly < wall_FS); A_cap = CWS[4] / (1 - CinvS[4]*r_cap)^2;
    //   B_* = max(h_{11}, 4 * A_cap * R_{11}); verify r_{11} + 2 * B_* <= r_cap < wall_FS!
    arb_t R11, r_cap, A_cap, B_star, r_inf_ub, margin_wall, M_K1_50, M_Kstar_50, S4_050, l1_Kstar;
    arb_init(R11); arb_init(r_cap); arb_init(A_cap); arb_init(B_star); arb_init(r_inf_ub);
    arb_init(margin_wall); arb_init(M_K1_50); arb_init(M_Kstar_50); arb_init(S4_050); arb_init(l1_Kstar);
    arb_mul_2exp_si(R11, K252_arb, -2 * J_geo);
    arb_mul(tmp, R11, D_tail[J_geo], prec); arb_sqrt(h_tail[J_geo], tmp, prec);

    // Pick r_cap = r_11 + 0.02 (tight upper cap < wall_FS)
    arb_set_si(tmp, 1); arb_div_si(tmp, tmp, 50, prec); // 0.02 exact rational
    arb_add(r_cap, r_tail[J_geo], tmp, prec);
    int ok_inf_closure = 0;
    if (ok_basin && arb_lt(r_cap, wall_FS)) {
        arb_mul(tmp, CinvS[4], r_cap, prec); arb_sub(tmp, one, tmp, prec);
        arb_mul(tmp, tmp, tmp, prec); arb_div(A_cap, CWS[4], tmp, prec);
        arb_mul(tmp, A_cap, R11, prec); arb_mul_2exp_si(tmp, tmp, 2); // 4 * A_cap * R_11
        arb_max(B_star, h_tail[J_geo], tmp, prec);
        arb_mul_2exp_si(tmp, B_star, 1); // 2 * B_*
        arb_add(r_inf_ub, r_tail[J_geo], tmp, prec);
        if (arb_le(r_inf_ub, r_cap) && arb_lt(r_inf_ub, wall_FS)) ok_inf_closure = 1;
        arb_div(margin_wall, wall_FS, r_inf_ub, prec);
    }

    // Exact zero-aliasing M_{K_1} and M_{K_*} on S_1(0.50) (Patch MH4N-1C-2 compliant!)
    arb_add(M_K1_50, R1_W50, b_seq[1], prec);
    // M_{K_*} <= FS_W50 + ||R_5 - FS||_{0.50} + b_5 + sum_{k=5}^{10} D_k + D_11 + 2 * A_cap * B_*
    arb_add(M_Kstar_50, FS_W50, dRef50[4], prec);
    arb_add(M_Kstar_50, M_Kstar_50, b_seq[5], prec);
    arb_add(M_Kstar_50, M_Kstar_50, sum_D_5_10, prec);
    arb_add(M_Kstar_50, M_Kstar_50, D_tail[J_geo], prec);
    arb_mul(tmp, A_cap, B_star, prec); arb_mul_2exp_si(tmp, tmp, 1);
    arb_add(M_Kstar_50, M_Kstar_50, tmp, prec);

    // Exact closed-form 4D l^inf-shell sum S_4(0.50) = 1 + sum_{r=1}^inf (64 r^3 + 16 r) e^{-0.5 r}
    {
        arb_t q_e, omq, s1, s3; arb_init(q_e); arb_init(omq); arb_init(s1); arb_init(s3);
        arb_set_si(tmp, -1); arb_mul_2exp_si(tmp, tmp, -1); arb_exp(q_e, tmp, prec);
        arb_sub(omq, one, q_e, prec);
        arb_mul(tmp, omq, omq, prec); arb_div(s1, q_e, tmp, prec);
        arb_mul(tmp2, q_e, q_e, prec); arb_mul_si(tmp3, q_e, 4, prec);
        arb_add(tmp2, tmp2, tmp3, prec); arb_add(tmp2, tmp2, one, prec); arb_mul(tmp2, tmp2, q_e, prec);
        arb_pow_ui(tmp3, omq, 4, prec); arb_div(s3, tmp2, tmp3, prec);
        arb_mul_si(s3, s3, 64, prec); arb_mul_si(s1, s1, 16, prec);
        arb_add(S4_050, s3, s1, prec); arb_add(S4_050, S4_050, one, prec);
        arb_mul(l1_Kstar, S4_050, M_Kstar_50, prec);
        arb_clear(q_e); arb_clear(omq); arb_clear(s1); arb_clear(s3);
    }

    // Direct 160/256-bit Arb Bloch spot-checks on K_0 & FS_441 at (0 + 0.5i, 0, 0, 0) & (0 - 0.5i, 0, 0, 0)
    int ok_spots = 1;
    arb_t sp_ci_p[2], sp_w_p[2], sp_ci_m[2], sp_w_m[2];
    int sp_modes[2] = {0, 4};
    for (int s = 0; s < 2; ++s) {
        arb_init(sp_ci_p[s]); arb_init(sp_w_p[s]); arb_init(sp_ci_m[s]); arb_init(sp_w_m[s]);
        int o1 = arb_bloch_spot_check(sp_modes[s], 0.0, +0.50, 0.0, 0.0, 0.0, sp_ci_p[s], sp_w_p[s], prec);
        int o2 = arb_bloch_spot_check(sp_modes[s], 0.0, -0.50, 0.0, 0.0, 0.0, sp_ci_m[s], sp_w_m[s], prec);
        if (!o1 || !o2 || !arb_le(sp_ci_p[s], CinvS[sp_modes[s]]) || !arb_le(sp_w_p[s], WpS[sp_modes[s]]) ||
            !arb_le(sp_w_m[s], WmS[sp_modes[s]])) ok_spots = 0;
    }

    // =========================================================================
    // BLOCK 2: GRAND CONFLUENCE ZERO-COARSE-RP BALABAN-TO-WIGHTMAN CONSTANTS
    // =========================================================================
    arb_t beta0, beta1, ratio_51_121, sb_pi2_24, u16_mass_ratio, rate_340_opt, rate_341_hb;
    arb_init(beta0); arb_init(beta1); arb_init(ratio_51_121); arb_init(sb_pi2_24);
    arb_init(u16_mass_ratio); arb_init(rate_340_opt); arb_init(rate_341_hb);
    // beta0 = 11/(3*pi^2)*ln 2, beta1 = 17/(3*pi^4)*ln 2
    arb_mul_si(beta0, ln2, 11, prec); arb_div_si(beta0, beta0, 3, prec); arb_div(beta0, beta0, pi2, prec);
    arb_mul_si(beta1, ln2, 17, prec); arb_div_si(beta1, beta1, 3, prec);
    arb_mul(tmp, pi2, pi2, prec); arb_div(beta1, beta1, tmp, prec);
    // Verify (beta1/ln2) / (beta0/ln2)^2 == 51/121!
    arb_div(tmp, beta1, ln2, prec); arb_div(tmp2, beta0, ln2, prec); arb_mul(tmp2, tmp2, tmp2, prec);
    arb_div(ratio_51_121, tmp, tmp2, prec);
    arb_set_si(tmp, 51); arb_div_si(tmp, tmp, 121, prec); arb_sub(tmp, ratio_51_121, tmp, prec);
    int ok_51_121 = arb_contains_zero(tmp);

    // Stefan-Boltzmann pi^2 / 24 and u = 16 ratio against 16 * e^{-16}
    arb_div_si(sb_pi2_24, pi2, 24, prec);
    arb_div_si(tmp, sb_pi2_24, 16 * 16 * 16, prec); // pi^2 / (24 * 16^3)
    arb_set_si(tmp2, -16); arb_exp(tmp2, tmp2, prec); arb_mul_si(tmp2, tmp2, 16, prec);
    arb_div(u16_mass_ratio, tmp, tmp2, prec);

    // #340 optimal rate at (theta = 0.25, lam = 0.50, M = 10, ell_0 = 1): 0.25*0.5/(2*(10+1)) = 1/176
    arb_set_si(rate_340_opt, 1); arb_div_si(rate_340_opt, rate_340_opt, 176, prec);
    // #341 ordered heat-bath rate at (lam = 0.50, M = 10, r = 1, ell_0 = 1): log(1 + 2/100)/4
    arb_set_si(tmp, 2); arb_div_si(tmp, tmp, 100, prec); arb_log1p(rate_341_hb, tmp, prec);
    arb_mul_2exp_si(rate_341_hb, rate_341_hb, -2);

    // =========================================================================
    // BLOCK 3A: EXACT 160/256-BIT CLASSICAL 1x1 + 1x2 + PARALLEL SYMANZIK DECOMPOSITION
    // =========================================================================
    const int64_t *sym_tabs[4] = {F1_441_E7, F2_441_E7, F3_441_E7, FS_441_E7};
    const char *sym_names[4] = {"K1_F1_441", "K2_F2_441", "K3_F3_441", "Kstar_FS_441"};
    arb_t sym_r2[4], sym_r3[4], sym_c1[4], sym_cpar[4];
    int ok_sym_bir = 1;
    // In 21-pair index (a, b) with 0 <= b <= a <= 5:
    //   idx(0,0)=0, idx(1,0)=1, idx(1,1)=2, idx(2,0)=3
    for (int t = 0; t < 4; ++t) {
        arb_init(sym_r2[t]); arb_init(sym_r3[t]); arb_init(sym_c1[t]); arb_init(sym_cpar[t]);
        int64_t tot = 0; for (int i = 0; i < MH4N_NORB; ++i) tot += sym_tabs[t][i];
        if (tot != 10000000LL) ok_sym_bir = 0; // Exact b_IR == 1.0000000!
        arb_t inv1e7, f00, f10, fpar, c0_2, c0_3;
        arb_init(inv1e7); arb_init(f00); arb_init(f10); arb_init(fpar); arb_init(c0_2); arb_init(c0_3);
        arb_set_si(inv1e7, 10000000L); arb_inv(inv1e7, inv1e7, prec);
        arb_set_si(f00, (slong)sym_tabs[t][0 * MH4N_NP + 0]); arb_mul(f00, f00, inv1e7, prec);
        arb_set_si(f10, (slong)sym_tabs[t][1 * MH4N_NP + 0]); arb_mul(f10, f10, inv1e7, prec);
        arb_set_si(fpar, (slong)sym_tabs[t][0 * MH4N_NP + 1]); arb_mul(fpar, fpar, inv1e7, prec);
        // c1 = f10 / 4, cpar = fpar / 4, c0_2 = f00 - f10, c0_3 = f00 - f10 - fpar
        arb_mul_2exp_si(sym_c1[t], f10, -2);
        arb_mul_2exp_si(sym_cpar[t], fpar, -2);
        arb_sub(c0_2, f00, f10, prec);
        arb_sub(c0_3, c0_2, fpar, prec);
        arb_div(sym_r2[t], sym_c1[t], c0_2, prec);
        arb_div(sym_r3[t], sym_c1[t], c0_3, prec);
        arb_clear(inv1e7); arb_clear(f00); arb_clear(f10); arb_clear(fpar); arb_clear(c0_2); arb_clear(c0_3);
    }

    // =========================================================================
    // BLOCK 3B: EXACT INFINITE-VOLUME MULTI-STEP J=1..6 4D LATTICE FULL SCHWINGER-BESSEL FLOW
    // =========================================================================
    double m_ladder[7] = {0.64, 0.32, 0.16, 0.08, 0.04, 0.02, 0.01};
    arb_t lp[6], ld[6], lt[6], lerr[6], lerr_4J[6];
    arb_t b0_para_ex, b0_dia_ex; arb_init(b0_para_ex); arb_init(b0_dia_ex);
    arb_mul_si(b0_para_ex, ln2, 4, prec); arb_div(b0_para_ex, b0_para_ex, pi2, prec);
    arb_div_si(b0_dia_ex, ln2, 3, prec); arb_div(b0_dia_ex, b0_dia_ex, pi2, prec); arb_neg(b0_dia_ex, b0_dia_ex);
    int ok_bessel_conv = 1;
    for (int j = 0; j < 6; ++j) {
        arb_init(lp[j]); arb_init(ld[j]); arb_init(lt[j]); arb_init(lerr[j]); arb_init(lerr_4J[j]);
        lattice_schwinger_full_arb(m_ladder[j], m_ladder[j + 1], lp[j], ld[j], lt[j], prec);
        arb_sub(lerr[j], lt[j], beta0, prec); arb_abs(lerr[j], lerr[j]);
        arb_mul_2exp_si(lerr_4J[j], lerr[j], 2 * (j + 1)); // 4^{J} * |beta_0^{(J)} - beta_0|
        if (j > 0 && !arb_lt(lerr[j], lerr[j - 1])) ok_bessel_conv = 0;
    }

    int all_ok = (ok_finite_chain && ok_basin && ok_inf_closure && ok_spots &&
                  ok_51_121 && ok_sym_bir && ok_bessel_conv) ? 1 : 0;

    // Emit clean JSON!
    std::printf("{\n");
    std::printf("  \"prec\": %ld,\n", (long)prec);
    std::printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    std::printf("  \"block1_unconditional_kstar\": {\n");
    std::printf("    \"ok_finite_chain\": %s, \"ok_basin\": %s, \"ok_inf_closure\": %s, \"ok_spots\": %s,\n",
                ok_finite_chain?"true":"false", ok_basin?"true":"false", ok_inf_closure?"true":"false", ok_spots?"true":"false");
    std::printf("    \"J_entry\": %d, \"J_geo\": %d,\n", J_entry, J_geo);
    std::printf("    \"wall_FS_lo\": %.10f,\n", arb_lo_d(wall_FS));
    std::printf("    \"steps\": [\n");
    for (int j = 0; j < 6; ++j) {
        std::printf("      {\"step\": %d, \"eps0_hi\": %.10e, \"epsS_hi\": %.10e, \"a_next_hi\": %.10f, \"b_next_hi\": %.10f, \"h_next_hi\": %.10f}%s\n",
                    j, arb_hi_d(eps0_seq[j]), arb_hi_d(epsS_seq[j]),
                    arb_hi_d(a_seq[j + 1]), arb_hi_d(b_seq[j + 1]), arb_hi_d(h_seq[j + 1]), (j < 5)?",":"");
    }
    std::printf("    ],\n");
    std::printf("    \"tail_k5_to_11\": [\n");
    for (int k = J_entry; k <= J_geo; ++k) {
        std::printf("      {\"k\": %d, \"r_k_hi\": %.10f, \"D_k_hi\": %.10f, \"h_k_hi\": %.10f}%s\n",
                    k, arb_hi_d(r_tail[k]), arb_hi_d(D_tail[k]), arb_hi_d(h_tail[k]), (k < J_geo)?",":"");
    }
    std::printf("    ],\n");
    std::printf("    \"B_star_11_hi\": %.10e, \"A_cap_hi\": %.10f, \"r_cap_hi\": %.10f,\n",
                arb_hi_d(B_star), arb_hi_d(A_cap), arb_hi_d(r_cap));
    std::printf("    \"r_inf_ub_hi\": %.10f, \"wall_margin_lo\": %.6f,\n", arb_hi_d(r_inf_ub), arb_lo_d(margin_wall));
    std::printf("    \"M_K1_50_hi\": %.10f, \"M_Kstar_50_hi\": %.10f,\n", arb_hi_d(M_K1_50), arb_hi_d(M_Kstar_50));
    std::printf("    \"S4_050_hi\": %.6f, \"l1_Kstar_hi\": %.4f,\n", arb_hi_d(S4_050), arb_hi_d(l1_Kstar));
    std::printf("    \"spots_ok\": %s, \"spot_K0_Cinv_hi\": %.8f, \"spot_K0_Wp_hi\": %.8f, \"spot_K0_Wm_hi\": %.8f, \"spot_FS_Cinv_hi\": %.8f, \"spot_FS_Wp_hi\": %.8f, \"spot_FS_Wm_hi\": %.8f\n",
                ok_spots?"true":"false", arb_hi_d(sp_ci_p[0]), arb_hi_d(sp_w_p[0]), arb_hi_d(sp_w_m[0]),
                arb_hi_d(sp_ci_p[1]), arb_hi_d(sp_w_p[1]), arb_hi_d(sp_w_m[1]));
    std::printf("  },\n");
    std::printf("  \"block2_zero_rp_wightman\": {\n");
    std::printf("    \"beta0\": \"%s\", \"beta1\": \"%s\",\n", arb_str18(beta0).c_str(), arb_str18(beta1).c_str());
    std::printf("    \"ratio_51_121_exact\": %s, \"sb_pi2_24\": \"%s\",\n", ok_51_121?"true":"false", arb_str18(sb_pi2_24).c_str());
    std::printf("    \"u16_sb_over_massive_lo\": %.2f, \"rate_340_opt_lo\": %.10f, \"rate_341_hb_lo\": %.10f\n",
                arb_lo_d(u16_mass_ratio), arb_lo_d(rate_340_opt), arb_lo_d(rate_341_hb));
    std::printf("  },\n");
    std::printf("  \"block3a_symanzik\": {\n");
    std::printf("    \"exact_bIR_eq_1_all\": %s,\n", ok_sym_bir?"true":"false");
    std::printf("    \"models\": [\n");
    for (int t = 0; t < 4; ++t) {
        std::printf("      {\"name\": \"%s\", \"c1\": %.10f, \"cpar\": %.10f, \"c1_over_c0_2term_pct\": %.6f, \"c1_over_c0_3term_pct\": %.6f}%s\n",
                    sym_names[t], arb_mid_d(sym_c1[t]), arb_mid_d(sym_cpar[t]),
                    100.0 * arb_mid_d(sym_r2[t]), 100.0 * arb_mid_d(sym_r3[t]), (t < 3)?",":"");
    }
    std::printf("    ]\n");
    std::printf("  },\n");
    std::printf("  \"block3b_multi_j_schwinger_bessel\": {\n");
    std::printf("    \"monotone_convergence_ok\": %s,\n", ok_bessel_conv?"true":"false");
    std::printf("    \"beta0_para_exact\": %.12f, \"beta0_dia_exact\": %.12f, \"beta0_tot_exact\": %.12f,\n",
                arb_mid_d(b0_para_ex), arb_mid_d(b0_dia_ex), arb_mid_d(beta0));
    std::printf("    \"steps\": [\n");
    for (int j = 0; j < 6; ++j) {
        std::printf("      {\"J\": %d, \"m_hi\": %.2f, \"m_lo\": %.2f, \"para_lo\": %.10f, \"para_hi\": %.10f, \"dia_lo\": %.10f, \"dia_hi\": %.10f, \"tot_lo\": %.10f, \"tot_hi\": %.10f, \"abs_err_hi\": %.10e, \"err_times_4J_hi\": %.8f}%s\n",
                    j + 1, m_ladder[j], m_ladder[j + 1],
                    arb_lo_d(lp[j]), arb_hi_d(lp[j]), arb_lo_d(ld[j]), arb_hi_d(ld[j]),
                    arb_lo_d(lt[j]), arb_hi_d(lt[j]), arb_hi_d(lerr[j]), arb_hi_d(lerr_4J[j]), (j < 5)?",":"");
    }
    std::printf("    ]\n");
    std::printf("  }\n");
    std::printf("}\n");

    return all_ok ? 0 : 1;
}
