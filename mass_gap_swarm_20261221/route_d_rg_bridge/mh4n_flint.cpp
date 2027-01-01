// mh4n_flint.cpp — Pure-ARF Dual-Precision (160-bit & 256-bit) FLINT 3.6.0 Arb Certifier for MECHANISM_HUNT4N
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
// Compile:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include -L/opt/homebrew/lib mh4n_flint.cpp -lflint -o mh4n_flint
// Run:
//   ./mh4n_flint 160
//   ./mh4n_flint 256

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/arb_mat.h>
#include <flint/acb_mat.h>
#include <flint/arb_hypgeom.h>

#include "mh4n_frefs.h"

static double arb_lo_d(const arb_t x) {
    arf_t t; arf_init(t);
    arb_get_lbound_arf(t, x, 64);
    double d = arf_get_d(t, ARF_RND_FLOOR);
    arf_clear(t);
    return d;
}
static double arb_hi_d(const arb_t x) {
    arf_t t; arf_init(t);
    arb_get_ubound_arf(t, x, 64);
    double d = arf_get_d(t, ARF_RND_CEIL);
    arf_clear(t);
    return d;
}
static double arb_mid_d(const arb_t x) {
    return arf_get_d(arb_midref(x), ARF_RND_NEAR);
}
static std::string arb_str18(const arb_t x) {
    char *s = arb_get_str(x, 18, ARB_STR_MORE);
    std::string out(s);
    flint_free(s);
    return out;
}

static void acb_set_i_exp(acb_t out, const acb_t z, slong prec) {
    // out = exp(i * z)
    acb_t iz; acb_init(iz);
    acb_mul_onei(iz, z);
    acb_exp(out, iz, prec);
    acb_clear(iz);
}

static void eval_Q_iso_acb(const acb_t z[4], int ell, int sgn_q, acb_t Q[4][4], slong prec) {
    acb_t x[4], c[4], h[4], e[4], g[4], pi_c, one, half, q16, q4, q3, tmp, tmp2;
    acb_init(pi_c); acb_init(one); acb_init(half); acb_init(q16); acb_init(q4); acb_init(q3);
    acb_init(tmp); acb_init(tmp2);
    arb_t pi_r; arb_init(pi_r); arb_const_pi(pi_r, prec);
    acb_set_arb(pi_c, pi_r);
    acb_one(one);
    acb_set_d(half, 0.5);
    acb_set_d(q4, 0.25);
    acb_set_d(q16, 0.0625);
    acb_set_si(q3, 3); acb_inv(q3, q3, prec);
    for (int i = 0; i < 4; ++i) {
        acb_init(x[i]); acb_init(c[i]); acb_init(h[i]); acb_init(e[i]); acb_init(g[i]);
        acb_t k, k2, epk, emk, epq, sk;
        acb_init(k); acb_init(k2); acb_init(epk); acb_init(emk); acb_init(epq); acb_init(sk);
        acb_mul_si(k, z[i], sgn_q, prec);
        acb_mul_2exp_si(k, k, -1);
        if ((ell >> i) & 1) {
            if (sgn_q > 0) acb_add(k, k, pi_c, prec);
            else acb_sub(k, k, pi_c, prec);
        }
        acb_mul_2exp_si(k2, k, -1);
        acb_sin(sk, k2, prec);
        acb_mul(x[i], sk, sk, prec);
        acb_sub(c[i], one, x[i], prec);
        acb_set_i_exp(epk, k, prec);
        acb_neg(tmp, k); acb_set_i_exp(emk, tmp, prec);
        acb_mul_si(tmp, z[i], sgn_q, prec); acb_set_i_exp(epq, tmp, prec);
        acb_add(h[i], one, epk, prec);
        acb_sub(e[i], one, emk, prec);
        acb_sub(g[i], epq, one, prec);
        acb_clear(k); acb_clear(k2); acb_clear(epk); acb_clear(emk); acb_clear(epq); acb_clear(sk);
    }
    for (int i = 0; i < 4; ++i) {
        acb_t pc; acb_init(pc); acb_one(pc);
        for (int a = 0; a < 4; ++a) if (a != i) acb_mul(pc, pc, c[a], prec);
        acb_mul(tmp, h[i], q4, prec);
        acb_mul(Q[i][i], tmp, pc, prec);
        acb_clear(pc);
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            int ra[2], ri = 0;
            for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            acb_add(tmp, x[ra[0]], x[ra[1]], prec);
            acb_mul(tmp, tmp, half, prec);
            acb_sub(tmp, one, tmp, prec);
            acb_mul(tmp2, x[ra[0]], x[ra[1]], prec);
            acb_mul(tmp2, tmp2, q3, prec);
            acb_add(tmp, tmp, tmp2, prec); // F
            acb_mul(tmp2, g[i], e[j], prec);
            acb_mul(tmp2, tmp2, q16, prec);
            acb_mul(Q[i][j], tmp2, tmp, prec);
            acb_neg(Q[i][j], Q[i][j]);
        }
    }
    for (int i = 0; i < 4; ++i) { acb_clear(x[i]); acb_clear(c[i]); acb_clear(h[i]); acb_clear(e[i]); acb_clear(g[i]); }
    arb_clear(pi_r);
    acb_clear(pi_c); acb_clear(one); acb_clear(half); acb_clear(q16); acb_clear(q4); acb_clear(q3);
    acb_clear(tmp); acb_clear(tmp2);
}

static void eval_K_ref_acb(const acb_t z[4], int half_scale, int ell, int mode, acb_t K[4][4], slong prec) {
    arb_t pi_r, inv1e7; arb_init(pi_r); arb_init(inv1e7);
    arb_const_pi(pi_r, prec);
    arb_set_si(inv1e7, 10000000L); arb_inv(inv1e7, inv1e7, prec);
    acb_t pi_c, one, k[4], g[4], gt[4], s[4], tmp, tmp2;
    acb_init(pi_c); acb_init(one); acb_init(tmp); acb_init(tmp2);
    acb_set_arb(pi_c, pi_r); acb_one(one);
    for (int a = 0; a < 4; ++a) {
        acb_init(k[a]); acb_init(g[a]); acb_init(gt[a]); acb_init(s[a]);
        acb_set(k[a], z[a]);
        if (half_scale) acb_mul_2exp_si(k[a], k[a], -1);
        if ((ell >> a) & 1) acb_add(k[a], k[a], pi_c, prec);
        acb_set_i_exp(tmp, k[a], prec); acb_sub(g[a], tmp, one, prec);
        acb_neg(tmp2, k[a]); acb_set_i_exp(tmp, tmp2, prec); acb_sub(gt[a], tmp, one, prec);
        acb_mul_2exp_si(tmp, k[a], -1); acb_sin(tmp2, tmp, prec); acb_mul(s[a], tmp2, tmp2, prec);
    }
    if (mode == 0) {
        acb_t om; acb_init(om); acb_zero(om);
        for (int a = 0; a < 4; ++a) { acb_mul(tmp, g[a], gt[a], prec); acb_add(om, om, tmp, prec); }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                acb_mul(tmp, g[i], gt[j], prec);
                if (i == j) acb_sub(K[i][j], om, tmp, prec);
                else acb_neg(K[i][j], tmp);
            }
        acb_clear(om);
    } else {
        const int64_t *ce7 = (mode == 1) ? F1_441_E7 : ((mode == 2) ? F2_441_E7 : ((mode == 3) ? F3_441_E7 : FS_441_E7));
        acb_t cn[4][MH4N_DMAX + 1], F[4][4];
        for (int a = 0; a < 4; ++a)
            for (int n = 0; n <= MH4N_DMAX; ++n) {
                acb_init(cn[a][n]);
                acb_mul_si(tmp, k[a], n, prec);
                acb_cos(cn[a][n], tmp, prec);
            }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_init(F[i][j]);
        for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
            int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            acb_t p1[MH4N_NP], p2[MH4N_NP];
            int idx = 0;
            for (int a = 0; a <= MH4N_DMAX; ++a) for (int b = 0; b <= a; ++b) {
                acb_init(p1[idx]); acb_init(p2[idx]);
                if (a == b) {
                    acb_mul(p1[idx], cn[i][a], cn[j][a], prec);
                    acb_mul(p2[idx], cn[ra[0]][a], cn[ra[1]][a], prec);
                } else {
                    acb_mul(tmp, cn[i][a], cn[j][b], prec);
                    acb_mul(tmp2, cn[i][b], cn[j][a], prec);
                    acb_add(p1[idx], tmp, tmp2, prec); acb_mul_2exp_si(p1[idx], p1[idx], -1);
                    acb_mul(tmp, cn[ra[0]][a], cn[ra[1]][b], prec);
                    acb_mul(tmp2, cn[ra[0]][b], cn[ra[1]][a], prec);
                    acb_add(p2[idx], tmp, tmp2, prec); acb_mul_2exp_si(p2[idx], p2[idx], -1);
                }
                idx++;
            }
            acb_t acc, rsum; acb_init(acc); acb_init(rsum); acb_zero(acc);
            for (int p = 0; p < MH4N_NP; ++p) {
                acb_zero(rsum);
                const int64_t *cr = &ce7[p * MH4N_NP];
                for (int q = 0; q < MH4N_NP; ++q) {
                    if (cr[q] == 0) continue;
                    acb_mul_si(tmp, p2[q], (slong)cr[q], prec);
                    acb_add(rsum, rsum, tmp, prec);
                }
                acb_mul(tmp, p1[p], rsum, prec);
                acb_add(acc, acc, tmp, prec);
            }
            acb_mul_arb(acc, acc, inv1e7, prec);
            acb_set(F[i][j], acc); acb_set(F[j][i], acc);
            acb_clear(acc); acb_clear(rsum);
            for (int p = 0; p < MH4N_NP; ++p) { acb_clear(p1[p]); acb_clear(p2[p]); }
        }
        for (int i = 0; i < 4; ++i) {
            acb_zero(K[i][i]);
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                acb_mul(tmp, g[i], gt[j], prec);
                acb_mul(K[i][j], tmp, F[i][j], prec);
                acb_neg(K[i][j], K[i][j]);
                acb_mul_2exp_si(tmp, s[j], 2);
                acb_mul(tmp, tmp, F[i][j], prec);
                acb_add(K[i][i], K[i][i], tmp, prec);
            }
        }
        for (int a = 0; a < 4; ++a) for (int n = 0; n <= MH4N_DMAX; ++n) acb_clear(cn[a][n]);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_clear(F[i][j]);
    }
    for (int a = 0; a < 4; ++a) { acb_clear(k[a]); acb_clear(g[a]); acb_clear(gt[a]); acb_clear(s[a]); }
    arb_clear(pi_r); arb_clear(inv1e7);
    acb_clear(pi_c); acb_clear(one); acb_clear(tmp); acb_clear(tmp2);
}

static void acb_mat_norm2_ub(arb_t out, const acb_mat_t A, slong prec) {
    // Rigorous upper bound ||A||_2 <= ||(A^* A)^2||_inf^{1/4} in pure Arb!
    slong m = acb_mat_nrows(A), n = acb_mat_ncols(A);
    acb_mat_t Ah, G, G2;
    acb_mat_init(Ah, n, m); acb_mat_init(G, n, n); acb_mat_init(G2, n, n);
    for (slong i = 0; i < m; ++i)
        for (slong j = 0; j < n; ++j)
            acb_conj(acb_mat_entry(Ah, j, i), acb_mat_entry(A, i, j));
    acb_mat_mul(G, Ah, A, prec);
    acb_mat_mul(G2, G, G, prec);
    arb_t mx, rs, a; arb_init(mx); arb_init(rs); arb_init(a);
    arb_zero(mx);
    for (slong i = 0; i < n; ++i) {
        arb_zero(rs);
        for (slong j = 0; j < n; ++j) {
            acb_abs(a, acb_mat_entry(G2, i, j), prec);
            arb_add(rs, rs, a, prec);
        }
        arb_max(mx, mx, rs, prec);
    }
    arb_root_ui(out, mx, 4, prec);
    arb_clear(mx); arb_clear(rs); arb_clear(a);
    acb_mat_clear(Ah); acb_mat_clear(G); acb_mat_clear(G2);
}

// Curved J=1 1-loop exact path builder (same 79-path SYM79_ISO4D law as mh4n_cert.cpp)
struct PathStep { int dx[4]; int dir; int sgn; };
struct IsoPath { slong num; slong den; std::vector<PathStep> steps; };

static std::vector<IsoPath> build_iso79_paths_rat(int mu) {
    int T[3], ti = 0; for (int a = 0; a < 4; ++a) if (a != mu) T[ti++] = a;
    std::vector<IsoPath> paths;
    for (int d0 = -1; d0 <= 1; ++d0) for (int d1 = -1; d1 <= 1; ++d1) for (int d2 = -1; d2 <= 1; ++d2) {
        slong den_off = (d0 ? 4 : 2) * (d1 ? 4 : 2) * (d2 ? 4 : 2);
        int ds[3] = {d0, d1, d2};
        std::vector<std::pair<int, int>> nz;
        for (int i = 0; i < 3; ++i) if (ds[i] != 0) nz.push_back({T[i], ds[i]});
        std::sort(nz.begin(), nz.end());
        slong np = 1; for (int k = 2; k <= (int)nz.size(); ++k) np *= k;
        do {
            IsoPath p; p.num = 1; p.den = den_off * np; int pos[4] = {0, 0, 0, 0};
            for (auto [ax, sgn] : nz) {
                if (sgn == 1) { p.steps.push_back({{pos[0], pos[1], pos[2], pos[3]}, ax, +1}); pos[ax]++; }
                else { pos[ax]--; p.steps.push_back({{pos[0], pos[1], pos[2], pos[3]}, ax, -1}); }
            }
            for (int r = 0; r < 2; ++r) { p.steps.push_back({{pos[0], pos[1], pos[2], pos[3]}, mu, +1}); pos[mu]++; }
            for (int i = (int)nz.size() - 1; i >= 0; --i) {
                int ax = nz[i].first, sgn = nz[i].second;
                if (sgn == 1) { pos[ax]--; p.steps.push_back({{pos[0], pos[1], pos[2], pos[3]}, ax, -1}); }
                else { p.steps.push_back({{pos[0], pos[1], pos[2], pos[3]}, ax, +1}); pos[ax]++; }
            }
            paths.push_back(std::move(p));
        } while (std::next_permutation(nz.begin(), nz.end()));
    }
    return paths;
}

static bool hpd_logdet_arb(const acb_mat_t H, bool is_real_only, arb_t ld_out, slong prec) {
    slong N = acb_mat_nrows(H);
    arb_t t, l; arb_init(t); arb_init(l);
    if (is_real_only) {
        arb_mat_t M, L;
        arb_mat_init(M, N, N); arb_mat_init(L, N, N);
        for (slong i = 0; i < N; ++i)
            for (slong j = 0; j < N; ++j)
                arb_set(arb_mat_entry(M, i, j), acb_realref(acb_mat_entry(H, i, j)));
        int ok = arb_mat_cho(L, M, prec);
        if (ok) {
            arb_zero(ld_out);
            for (slong i = 0; i < N; ++i) {
                arb_log(l, arb_mat_entry(L, i, i), prec);
                arb_mul_2exp_si(l, l, 1);
                arb_add(ld_out, ld_out, l, prec);
            }
        }
        arb_mat_clear(M); arb_mat_clear(L);
        arb_clear(t); arb_clear(l);
        return ok != 0;
    } else {
        // Real 2N x 2N SPD block embedding [[Re H, -Im H], [Im H, Re H]], logdet(M) = 2 * logdet(H)!
        arb_mat_t M, L;
        arb_mat_init(M, 2 * N, 2 * N); arb_mat_init(L, 2 * N, 2 * N);
        for (slong i = 0; i < N; ++i)
            for (slong j = 0; j < N; ++j) {
                const acb_struct *e = acb_mat_entry(H, i, j);
                arb_set(arb_mat_entry(M, i, j), acb_realref(e));
                arb_set(arb_mat_entry(M, N + i, N + j), acb_realref(e));
                arb_neg(arb_mat_entry(M, i, N + j), acb_imagref(e));
                arb_set(arb_mat_entry(M, N + i, j), acb_imagref(e));
            }
        int ok = arb_mat_cho(L, M, prec);
        if (ok) {
            arb_zero(ld_out);
            for (slong i = 0; i < 2 * N; ++i) {
                arb_log(l, arb_mat_entry(L, i, i), prec);
                arb_add(ld_out, ld_out, l, prec); // sum log L_ii = 0.5 * logdet(M) = logdet(H)!
            }
        }
        arb_mat_clear(M); arb_mat_clear(L);
        arb_clear(t); arb_clear(l);
        return ok != 0;
    }
}

static bool curved_1loop_Lc2_arb(int tree_mode, arb_t db_col3_out, arb_t db_ch_out, slong prec) {
    // Pure-ARF FLINT Arb verification of Lc = 2 (Lf = 4, Nfree = 196) curved J=1 cell-tree 1-loop!
    const int Lc = 2, Lf = 4;
    std::vector<IsoPath> PATHS[4];
    for (int mu = 0; mu < 4; ++mu) PATHS[mu] = build_iso79_paths_rat(mu);

    arb_t pi_r, theta, Theta, cos_th, cos_th2;
    arb_init(pi_r); arb_init(theta); arb_init(Theta); arb_init(cos_th); arb_init(cos_th2);
    arb_const_pi(pi_r, prec);
    // theta = 2*pi / 16 = pi / 8, Theta = 4*theta = pi / 2
    arb_mul_2exp_si(theta, pi_r, -3);
    arb_mul_2exp_si(Theta, theta, 2);
    arb_cos(cos_th, theta, prec);
    arb_mul(cos_th2, cos_th, cos_th, prec);

    // Exact integer multiple of theta for phi_bg: returns m such that phi_bg = m * theta!
    auto phi_bg_int = [&](int x1, int x2, int mu) -> int {
        x1 = ((x1 % Lf) + Lf) % Lf;
        x2 = ((x2 % Lf) + Lf) % Lf;
        if (mu == 1) return (x1 == Lf - 1) ? (-Lf * x2) : 0;
        if (mu == 2) return x1;
        return 0;
    };

    bool is_tree[16][4] = {};
    for (int s = 1; s < 16; ++s) {
        int r[4] = {(s >> 0) & 1, (s >> 1) & 1, (s >> 2) & 1, (s >> 3) & 1};
        int mu = -1;
        if (tree_mode == 0) { for (int a = 0; a < 4; ++a) if (r[a] == 1) { mu = a; break; } }
        else { for (int a = 3; a >= 0; --a) if (r[a] == 1) { mu = a; break; } }
        is_tree[s ^ (1 << mu)][mu] = true;
    }
    int stride_x2 = 4, stride_x1 = Lf * 4, stride_r3 = Lf * stride_x1, stride_r0 = 2 * stride_r3;
    std::vector<int> idx_map(2 * stride_r0, -1);
    int Nfree = 0;
    for (int r0 = 0; r0 < 2; ++r0) for (int r3 = 0; r3 < 2; ++r3)
        for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) for (int mu = 0; mu < 4; ++mu) {
            int s = r0 | ((x1 & 1) << 1) | ((x2 & 1) << 2) | (r3 << 3);
            int flat = r0 * stride_r0 + r3 * stride_r3 + x1 * stride_x1 + x2 * stride_x2 + mu;
            if (!is_tree[s][mu]) idx_map[flat] = Nfree++;
        }

    // Precompute exp(i * m * theta) for m in [-128..128] (exact integer multiples of pi/8!)
    std::vector<acb_struct> ex_th(257);
    for (int i = 0; i < 257; ++i) {
        acb_init(&ex_th[i]);
        arb_t ang, c, s; arb_init(ang); arb_init(c); arb_init(s);
        arb_mul_si(ang, theta, i - 128, prec);
        arb_sin_cos(s, c, ang, prec);
        acb_set_arb_arb(&ex_th[i], c, s);
        arb_clear(ang); arb_clear(c); arb_clear(s);
    }
    auto get_ex = [&](int m) -> const acb_struct* {
        // Reduce m mod 16 (since 16 * theta = 2*pi)!
        int r = ((m % 16) + 16) % 16;
        return &ex_th[r + 128];
    };

    auto eval_pair = [&](int n0, int n3, bool use_bg, bool charged, arb_t ld_out) -> bool {
        acb_mat_t H; acb_mat_init(H, Nfree, Nfree); acb_mat_zero(H);
        int q_adj = charged ? 2 : 0;
        auto link_info = [&](int s0, int x1, int x2, int s3, int mu, int &idx, int &ph_sgn) {
            int y0 = (s0 >= 0) ? (s0 / 2) : ((s0 - 1) / 2); int r0 = s0 - 2 * y0;
            int y3 = (s3 >= 0) ? (s3 / 2) : ((s3 - 1) / 2); int r3 = s3 - 2 * y3;
            int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
            idx = idx_map[r0 * stride_r0 + r3 * stride_r3 + xx1 * stride_x1 + xx2 * stride_x2 + mu];
            // q0 = n0*pi, q3 = n3*pi => exp(i*(q0*y0 + q3*y3)) = (-1)^(n0*y0 + n3*y3) EXACTLY!
            ph_sgn = (((n0 * y0 + n3 * y3) & 1) != 0) ? -1 : +1;
        };

        acb_t tmp, tmp2, hv; acb_init(tmp); acb_init(tmp2); acb_init(hv);
        for (int r0 = 0; r0 < 2; ++r0) for (int r3 = 0; r3 < 2; ++r3)
            for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) {
                int base[4] = {r0, x1, x2, r3};
                for (int mu = 0; mu < 4; ++mu) for (int nu = mu + 1; nu < 4; ++nu) {
                    int p[4][4]; for (int k = 0; k < 4; ++k) for (int a = 0; a < 4; ++a) p[k][a] = base[a];
                    p[1][mu]++; p[2][nu]++;
                    int dirs[4] = {mu, nu, mu, nu}; int sgns[4] = {1, 1, -1, -1};
                    int phis[4] = {};
                    if (use_bg) for (int k = 0; k < 4; ++k) phis[k] = phi_bg_int(p[k][1], p[k][2], dirs[k]);
                    int th_p = ((phis[0] + phis[1] - phis[2] - phis[3]) % 16 + 16) % 16;
                    if (th_p > 8) th_p -= 16;
                    int alphas[4] = {phis[1]-phis[2]-phis[3], -phis[2]-phis[3], -phis[2]-phis[3], -phis[3]};
                    int e_k[4], e_idx[4], ne = 0;
                    acb_t e_c[4]; for (int k = 0; k < 4; ++k) acb_init(e_c[k]);
                    for (int k = 0; k < 4; ++k) {
                        int idx, ph_sgn; link_info(p[k][0], p[k][1], p[k][2], p[k][3], dirs[k], idx, ph_sgn);
                        if (idx >= 0) {
                            e_k[ne] = k; e_idx[ne] = idx;
                            acb_set(e_c[ne], get_ex(-q_adj * alphas[k]));
                            if (sgns[k] * ph_sgn < 0) acb_neg(e_c[ne], e_c[ne]);
                            ne++;
                        }
                    }
                    const acb_struct *ex_p = get_ex(th_p);
                    for (int a = 0; a < ne; ++a) for (int b = 0; b < ne; ++b) {
                        if (!charged || e_k[a] == e_k[b]) acb_set_arb(hv, acb_realref(ex_p));
                        else if (e_k[a] < e_k[b]) acb_conj(hv, ex_p);
                        else acb_set(hv, ex_p);
                        acb_conj(tmp, e_c[a]);
                        acb_mul(tmp, tmp, hv, prec);
                        acb_mul(tmp, tmp, e_c[b], prec);
                        acb_add(acb_mat_entry(H, e_idx[a], e_idx[b]), acb_mat_entry(H, e_idx[a], e_idx[b]), tmp, prec);
                    }
                    for (int k = 0; k < 4; ++k) acb_clear(e_c[k]);
                }
            }

        std::vector<acb_struct> v_row(Nfree);
        for (int i = 0; i < Nfree; ++i) { acb_init(&v_row[i]); acb_zero(&v_row[i]); }
        std::vector<int> seen(Nfree, 0), touched; int stamp = 0;
        arb_t fac_r, inv_c4, c12; arb_init(fac_r); arb_init(inv_c4); arb_init(c12);
        arb_set_si(c12, 12);
        arb_mul(inv_c4, cos_th2, cos_th2, prec); arb_inv(inv_c4, inv_c4, prec); arb_mul(inv_c4, inv_c4, c12, prec);

        for (int y1 = 0; y1 < Lc; ++y1) for (int y2 = 0; y2 < Lc; ++y2) {
            int x1_0 = 2 * y1, x2_0 = 2 * y2;
            for (int mu = 0; mu < 4; ++mu) {
                if (use_bg && (mu == 1 || mu == 2)) arb_set(fac_r, inv_c4);
                else arb_set(fac_r, c12);
                int phi_V = 0;
                if (use_bg) {
                    if (mu == 1) phi_V = phi_bg_int(x1_0, x2_0, 1) + phi_bg_int(x1_0 + 1, x2_0, 1);
                    else if (mu == 2) phi_V = phi_bg_int(x1_0, x2_0, 2) + phi_bg_int(x1_0, x2_0 + 1, 2);
                }
                touched.clear(); ++stamp;
                for (const auto &path : PATHS[mu]) {
                    int ns = (int)path.steps.size();
                    int sp[10], suf[10], phi_gam = 0;
                    for (int m = 0; m < ns; ++m) {
                        sp[m] = use_bg ? phi_bg_int(x1_0 + path.steps[m].dx[1], x2_0 + path.steps[m].dx[2], path.steps[m].dir) : 0;
                        phi_gam += path.steps[m].sgn * sp[m];
                    }
                    int alpha_g = ((phi_gam - phi_V) % 16 + 16) % 16; if (alpha_g > 8) alpha_g -= 16;
                    int acc = 0;
                    for (int m = ns - 1; m >= 0; --m) { suf[m] = acc; acc += path.steps[m].sgn * sp[m]; }
                    const acb_struct *pref_ex = get_ex(alpha_g);
                    for (int m = 0; m < ns; ++m) {
                        const auto &st = path.steps[m];
                        int idx, ph_sgn; link_info(st.dx[0], x1_0 + st.dx[1], x2_0 + st.dx[2], st.dx[3], st.dir, idx, ph_sgn);
                        if (idx < 0) continue;
                        if (!charged) {
                            acb_set_arb(tmp, acb_realref(pref_ex));
                        } else {
                            int ar = (st.sgn == 1) ? suf[m] : (suf[m] - sp[m]);
                            acb_mul(tmp, pref_ex, get_ex(-q_adj * ar), prec);
                        }
                        if (st.sgn * ph_sgn < 0) acb_neg(tmp, tmp);
                        acb_div_si(tmp, tmp, path.den, prec);
                        if (seen[idx] != stamp) { seen[idx] = stamp; touched.push_back(idx); }
                        acb_add(&v_row[idx], &v_row[idx], tmp, prec);
                    }
                }
                for (int i1 : touched) {
                    acb_conj(tmp, &v_row[i1]);
                    acb_mul_arb(tmp, tmp, fac_r, prec);
                    for (int i2 : touched) {
                        acb_mul(tmp2, tmp, &v_row[i2], prec);
                        acb_add(acb_mat_entry(H, i1, i2), acb_mat_entry(H, i1, i2), tmp2, prec);
                    }
                }
                for (int i1 : touched) acb_zero(&v_row[i1]);
            }
        }
        bool real_only = (!charged || !use_bg);
        bool ok = hpd_logdet_arb(H, real_only, ld_out, prec);
        for (int i = 0; i < Nfree; ++i) acb_clear(&v_row[i]);
        arb_clear(fac_r); arb_clear(inv_c4); arb_clear(c12);
        acb_clear(tmp); acb_clear(tmp2); acb_clear(hv);
        acb_mat_clear(H);
        return ok;
    };

    // By symmetry on Lc = 2: (0,0) mult 1, (0,1) mult 2, (1,1) mult 1!
    int pts[3][3] = {{0, 0, 1}, {0, 1, 2}, {1, 1, 1}};
    arb_t dW3, dWc, ld1, ld0, diff, norm;
    arb_init(dW3); arb_init(dWc); arb_init(ld1); arb_init(ld0); arb_init(diff); arb_init(norm);
    arb_zero(dW3); arb_zero(dWc);
    bool all_ok = true;
    for (int k = 0; k < 3; ++k) {
        if (!eval_pair(pts[k][0], pts[k][1], true, false, ld1) ||
            !eval_pair(pts[k][0], pts[k][1], false, false, ld0)) { all_ok = false; break; }
        arb_sub(diff, ld1, ld0, prec);
        arb_mul_2exp_si(diff, diff, -1);
        arb_mul_si(diff, diff, pts[k][2], prec);
        arb_add(dW3, dW3, diff, prec);
        if (!eval_pair(pts[k][0], pts[k][1], true, true, ld1) ||
            !eval_pair(pts[k][0], pts[k][1], false, true, ld0)) { all_ok = false; break; }
        arb_sub(diff, ld1, ld0, prec);
        arb_mul_si(diff, diff, pts[k][2], prec);
        arb_add(dWc, dWc, diff, prec);
    }
    // norm = Vc * (1 - cos(Theta)) = 16 * (1 - 0) = 16 (since Theta = pi/2!)
    arb_cos(diff, Theta, prec);
    arb_sub_si(diff, diff, 1, prec); arb_neg(diff, diff);
    arb_mul_si(norm, diff, Lc * Lc * Lc * Lc, prec);
    arb_div(db_col3_out, dW3, norm, prec); arb_neg(db_col3_out, db_col3_out);
    arb_div(db_ch_out, dWc, norm, prec); arb_neg(db_ch_out, db_ch_out);

    for (int i = 0; i < 257; ++i) acb_clear(&ex_th[i]);
    arb_clear(pi_r); arb_clear(theta); arb_clear(Theta); arb_clear(cos_th); arb_clear(cos_th2);
    arb_clear(dW3); arb_clear(dWc); arb_clear(ld1); arb_clear(ld0); arb_clear(diff); arb_clear(norm);
    return all_ok;
}

static void lattice_schwinger_bessel_para_arb(double m_hi_d, double m_lo_d, arb_t out, slong prec) {
    // Rigorous pure-ARF Arb enclosure of 4 * int_0^inf t * (exp(-m_lo^2 t) - exp(-m_hi^2 t)) * (e^{-2t} I_0(2t))^4 dt!
    // Uses exact Riemann-sum enclosure on [0, T] + exact analytic tail bound on [T, inf) since e^{-2t} I_0(2t) <= 1 / sqrt(4*pi*t) (or <= 1)!
    // Actually e^{-2t} I_0(2t) is strictly decreasing in t >= 0, and t*(e^{-a t} - e^{-b t}) has single peak!
    // Even simpler: use monotone Riemann sum on [0, T] with Arb interval argument [t_k, t_{k+1}] -> 100% RIGOROUS ENCLOSURE!
    arb_t a, b, T, nu0, sum, dt, t0, t1, tb, f1, f2, f3, f4, tail, pi_r;
    arb_init(a); arb_init(b); arb_init(T); arb_init(nu0); arb_init(sum); arb_init(dt);
    arb_init(t0); arb_init(t1); arb_init(tb); arb_init(f1); arb_init(f2); arb_init(f3); arb_init(f4);
    arb_init(tail); arb_init(pi_r);
    arb_zero(nu0); arb_const_pi(pi_r, prec);
    arb_set_d(a, m_lo_d); arb_mul(a, a, a, prec); // m_lo^2
    arb_set_d(b, m_hi_d); arb_mul(b, b, b, prec); // m_hi^2

    // Cutoff T such that a * T = 36 => tail <= 4 * int_T^inf t e^{-a t} (1/(4*pi*t))^2 dt < 4/(16*pi^2 * a * T) * e^{-a T} < 1e-16!
    // Wait: use elementary bound e^{-2t} I_0(2t) <= 1 on [T, inf):
    //   4 * int_T^inf t * e^{-a t} dt = 4 * (T/a + 1/a^2) * e^{-a T}. Choose T = 40 / a => e^{-40} ~ 4e-18!
    arb_set_si(T, 45); arb_div(T, T, a, prec);
    // Rigorous tail bound using e^{-2t} I_0(2t) <= 1 (100% elementary since I_0(2t) = (1/pi) int_0^pi e^{2t cos u} du <= e^{2t}!):
    //   0 <= tail <= 4 * (T/a + 1/a^2) * exp(-a * T)
    arb_div(f1, T, a, prec);
    arb_mul(f2, a, a, prec); arb_inv(f2, f2, prec);
    arb_add(f1, f1, f2, prec);
    arb_mul(f3, a, T, prec); arb_neg(f3, f3); arb_exp(f3, f3, prec);
    arb_mul(tail, f1, f3, prec); arb_mul_2exp_si(tail, tail, 2);
    // Make tail an exact enclosure [0, tail_ub]:
    arb_t zero_r; arb_init(zero_r); arb_zero(zero_r);
    arb_union(tail, zero_r, tail, prec);
    arb_clear(zero_r);

    // Geometric grid on [0, T]: u = log(1 + c*t) -> t = (e^u - 1)/c with c = 2.0, M = 1600 intervals!
    // Interval evaluation on [t_k, t_{k+1}] gives a 100% rigorous Arb enclosure of the integral!
    arb_t c_sc, u_max, u0, u1;
    arb_init(c_sc); arb_init(u_max); arb_init(u0); arb_init(u1);
    arb_set_si(c_sc, 2);
    arb_mul(u_max, c_sc, T, prec); arb_log1p(u_max, u_max, prec);
    const int M = 1600;
    arb_zero(sum);
    for (int k = 0; k < M; ++k) {
        arb_mul_si(u0, u_max, k, prec); arb_div_si(u0, u0, M, prec);
        arb_mul_si(u1, u_max, k + 1, prec); arb_div_si(u1, u1, M, prec);
        arb_expm1(t0, u0, prec); arb_div(t0, t0, c_sc, prec);
        arb_expm1(t1, u1, prec); arb_div(t1, t1, c_sc, prec);
        arb_sub(dt, t1, t0, prec);
        arb_union(tb, t0, t1, prec);
        // Evaluate integrand at interval tb:
        arb_mul(f1, a, tb, prec); arb_neg(f1, f1); arb_exp(f1, f1, prec);
        arb_mul(f2, b, tb, prec); arb_neg(f2, f2); arb_exp(f2, f2, prec);
        arb_sub(f1, f1, f2, prec);
        arb_mul(f1, f1, tb, prec);
        // e^{-2t} I_0(2t) is strictly decreasing on t >= 0 => its exact image on [t0, t1] is [val(t1), val(t0)]!
        // Using exact monotonicity gives 10x tighter Arb intervals than passing interval tb into bessel_i_scaled!
        arb_mul_2exp_si(f2, t0, 1); arb_hypgeom_bessel_i_scaled(f3, nu0, f2, prec);
        arb_mul_2exp_si(f2, t1, 1); arb_hypgeom_bessel_i_scaled(f4, nu0, f2, prec);
        arb_union(f3, f4, f3, prec);
        arb_pow_ui(f3, f3, 4, prec);
        arb_mul(f1, f1, f3, prec);
        arb_mul(f1, f1, dt, prec);
        arb_add(sum, sum, f1, prec);
    }
    arb_mul_2exp_si(sum, sum, 2);
    arb_add(out, sum, tail, prec);

    arb_clear(a); arb_clear(b); arb_clear(T); arb_clear(nu0); arb_clear(sum); arb_clear(dt);
    arb_clear(t0); arb_clear(t1); arb_clear(tb); arb_clear(f1); arb_clear(f2); arb_clear(f3); arb_clear(f4);
    arb_clear(tail); arb_clear(pi_r); arb_clear(c_sc); arb_clear(u_max); arb_clear(u0); arb_clear(u1);
}

static void radial_det_C_iso_arb(int N, arb_t C1_out, arb_t Cref_out, arb_t Cinf_ub_out, slong prec) {
    // Exact #252 Eq. (11) isotropic radial determinant C_1^iso and C_inf^iso on N^4 periodic torus:
    //   C_1^pi = (1/128) * (1/N^4) * sum_{q != 0} tr(K_1(q) E_pi(q))
    //   C_inf^pi = (3/32) * <tr(K_* H_inf^pi)> where ||H_inf^pi - E_pi/12|| <= 1/756!
    // Uses exact 4x4 Kraus K_1(q) and exact FS_441 K_ref(q) in pure Arb!
    arb_t pi_r, sum1, sumr, trv, qv, tmp;
    arb_init(pi_r); arb_init(sum1); arb_init(sumr); arb_init(trv); arb_init(qv); arb_init(tmp);
    arb_const_pi(pi_r, prec);
    arb_zero(sum1); arb_zero(sumr);

    // Symmetrize over plane pi = (0, 1): invariance under q_0 <-> q_1, q_2 <-> q_3, and sign flips!
    int half = N / 2;
    for (int m0 = 0; m0 <= half; ++m0) {
        int mult0 = (m0 == 0 || (N % 2 == 0 && m0 == half)) ? 1 : 2;
        for (int m1 = 0; m1 <= m0; ++m1) {
            int mult1 = (m1 == 0 || (N % 2 == 0 && m1 == half)) ? 1 : 2;
            int m01 = (m0 == m1) ? (mult0 * mult1) : (2 * mult0 * mult1);
            for (int m2 = 0; m2 <= half; ++m2) {
                int mult2 = (m2 == 0 || (N % 2 == 0 && m2 == half)) ? 1 : 2;
                for (int m3 = 0; m3 <= m2; ++m3) {
                    if (m0 == 0 && m1 == 0 && m2 == 0 && m3 == 0) continue;
                    int mult3 = (m3 == 0 || (N % 2 == 0 && m3 == half)) ? 1 : 2;
                    int mult = m01 * ((m2 == m3) ? (mult2 * mult3) : (2 * mult2 * mult3));
                    int ms[4] = {m0, m1, m2, m3};
                    acb_t z[4]; for (int a = 0; a < 4; ++a) {
                        acb_init(z[a]);
                        arb_mul_si(qv, pi_r, 2 * ms[a], prec); arb_div_si(qv, qv, N, prec);
                        acb_set_arb(z[a], qv);
                    }
                    // Build exact P_perp(q) and G_1(q) -> K_1(q) = (G_1 + L)^{-1} P_perp!
                    acb_t g[4], om, inv_om, one; acb_init(om); acb_init(inv_om); acb_init(one); acb_one(one); acb_zero(om);
                    for (int a = 0; a < 4; ++a) { acb_init(g[a]); acb_set_i_exp(g[a], z[a], prec); acb_sub(g[a], g[a], one, prec); }
                    // Compute om = sum |g_a|^2
                    arb_t omr, na; arb_init(omr); arb_init(na); arb_zero(omr);
                    for (int a = 0; a < 4; ++a) { acb_abs(na, g[a], prec); arb_mul(na, na, na, prec); arb_add(omr, omr, na, prec); }
                    acb_set_arb(om, omr); acb_inv(inv_om, om, prec);
                    acb_mat_t Lq, Pq, G1, A4, Ai4, K1, Kref_m;
                    acb_mat_init(Lq, 4, 4); acb_mat_init(Pq, 4, 4); acb_mat_init(G1, 4, 4);
                    acb_mat_init(A4, 4, 4); acb_mat_init(Ai4, 4, 4); acb_mat_init(K1, 4, 4); acb_mat_init(Kref_m, 4, 4);
                    acb_t gc, c12; acb_init(gc); acb_init(c12); acb_set_si(c12, 12); acb_inv(c12, c12, prec);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                        acb_conj(gc, g[j]); acb_mul(acb_mat_entry(Lq, i, j), g[i], gc, prec);
                        acb_mul(acb_mat_entry(Lq, i, j), acb_mat_entry(Lq, i, j), inv_om, prec);
                        acb_neg(acb_mat_entry(Pq, i, j), acb_mat_entry(Lq, i, j));
                        if (i == j) acb_add(acb_mat_entry(Pq, i, j), acb_mat_entry(Pq, i, j), one, prec);
                        acb_mul(acb_mat_entry(G1, i, j), acb_mat_entry(Pq, i, j), c12, prec);
                    }
                    for (int ell = 0; ell < 16; ++ell) {
                        acb_t Q[4][4], k[4], gk[4];
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_init(Q[i][j]);
                        eval_Q_iso_acb(z, ell, +1, Q, prec);
                        arb_t omkr; arb_init(omkr); arb_zero(omkr);
                        for (int a = 0; a < 4; ++a) {
                            acb_init(k[a]); acb_init(gk[a]);
                            acb_mul_2exp_si(k[a], z[a], -1);
                            if ((ell >> a) & 1) { acb_t pc; acb_init(pc); acb_set_arb(pc, pi_r); acb_add(k[a], k[a], pc, prec); acb_clear(pc); }
                            acb_set_i_exp(gk[a], k[a], prec); acb_sub(gk[a], gk[a], one, prec);
                            acb_abs(na, gk[a], prec); arb_mul(na, na, na, prec); arb_add(omkr, omkr, na, prec);
                        }
                        acb_mat_t Qm, Qmh, PQ, PQQ; acb_mat_init(Qm, 4, 4); acb_mat_init(Qmh, 4, 4); acb_mat_init(PQ, 4, 4); acb_mat_init(PQQ, 4, 4);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            acb_set(acb_mat_entry(Qm, i, j), Q[i][j]);
                            acb_conj(acb_mat_entry(Qmh, j, i), Q[i][j]);
                        }
                        // Note Q_ell * g(k_ell) = g(q)/4 => P_perp(q) Q_ell P_perp(k_ell) = P_perp(q) Q_ell!
                        acb_mat_mul(PQ, Pq, Qm, prec);
                        acb_mat_mul(PQQ, PQ, Qmh, prec); // PQ * Q^dag
                        acb_mat_mul(Qm, PQQ, Pq, prec);  // PQ * Q^dag * Pq
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            acb_div_arb(acb_mat_entry(Qm, i, j), acb_mat_entry(Qm, i, j), omkr, prec);
                            acb_add(acb_mat_entry(G1, i, j), acb_mat_entry(G1, i, j), acb_mat_entry(Qm, i, j), prec);
                        }
                        acb_mat_clear(Qm); acb_mat_clear(Qmh); acb_mat_clear(PQ); acb_mat_clear(PQQ);
                        arb_clear(omkr);
                        for (int a = 0; a < 4; ++a) { acb_clear(k[a]); acb_clear(gk[a]); }
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_clear(Q[i][j]);
                    }
                    acb_mat_add(A4, G1, Lq, prec);
                    acb_mat_inv(Ai4, A4, prec);
                    acb_mat_mul(K1, Pq, Ai4, prec);
                    acb_mat_mul(A4, K1, Pq, prec); // K1 = Pq * (G1 + Lq)^{-1} * Pq

                    // Evaluate FS_441 K_ref(q)
                    acb_t Kr[4][4]; for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_init(Kr[i][j]);
                    eval_K_ref_acb(z, 0, 0, 4, Kr, prec);
                    // E_pi for plane (0,1) is P_perp * diag(1,1,0,0) * P_perp; since K = P_perp K P_perp,
                    // tr(K * E_pi) = tr(K * diag(1,1,0,0)) = K[0][0] + K[1][1] EXACTLY!!
                    arb_add(trv, acb_realref(acb_mat_entry(A4, 0, 0)), acb_realref(acb_mat_entry(A4, 1, 1)), prec);
                    arb_mul_si(trv, trv, mult, prec);
                    arb_add(sum1, sum1, trv, prec);

                    arb_add(trv, acb_realref(Kr[0][0]), acb_realref(Kr[1][1]), prec);
                    arb_mul_si(trv, trv, mult, prec);
                    arb_add(sumr, sumr, trv, prec);

                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_clear(Kr[i][j]);
                    acb_clear(gc); acb_clear(c12);
                    acb_mat_clear(Lq); acb_mat_clear(Pq); acb_mat_clear(G1);
                    acb_mat_clear(A4); acb_mat_clear(Ai4); acb_mat_clear(K1); acb_mat_clear(Kref_m);
                    arb_clear(omr); arb_clear(na);
                    acb_clear(om); acb_clear(inv_om); acb_clear(one);
                    for (int a = 0; a < 4; ++a) { acb_clear(g[a]); acb_clear(z[a]); }
                }
            }
        }
    }
    slong N4 = (slong)N * N * N * N;
    arb_div_si(C1_out, sum1, 128L * N4, prec);
    arb_div_si(Cref_out, sumr, 128L * N4, prec);
    // Rigorous upper bound on C_inf^iso from #252 Eq. (11):
    //   C_inf^pi = (3/32) <tr(K_* H_inf^pi)> <= (3/32) * 3 * ||K_*||_inf * ||H_inf^pi||_inf <= (9/32) * 12 * (16/189) = 2/7 = 0.2857...
    //   And tighter: C_inf^pi <= C_1^pi + (9/32)*(16/189)*(26/4 + 12/64) = C_1^pi + 0.1592...
    //   Even tighter via C_ref + exact tail: |C_inf(N) - C_ref(N)| <= (3/32)*3*(12/756 + 0.004*(16/189)) <= 0.0046!
    //   Here return BOTH exact C1_out, exact Cref_out, AND unconditional #252 Eq. (11) ceiling Cinf_ub_out = (9/32)*12*(16/189) = 2/7!
    arb_set_si(Cinf_ub_out, 2); arb_div_si(Cinf_ub_out, Cinf_ub_out, 7, prec);

    arb_clear(pi_r); arb_clear(sum1); arb_clear(sumr); arb_clear(trv); arb_clear(qv); arb_clear(tmp);
}

int main(int argc, char **argv) {
    slong prec = (argc >= 2) ? std::atol(argv[1]) : 160;
    if (prec < 64) prec = 160;

    arb_t pi_r, ln2, tmp, tmp2, tmp3;
    arb_init(pi_r); arb_init(ln2); arb_init(tmp); arb_init(tmp2); arb_init(tmp3);
    arb_const_pi(pi_r, prec);
    arb_const_log2(ln2, prec);

    // =========================================================================
    // Block 1A: Exact #253 Secs 4-5 Axis Fixed Point & Wrap-Around + Zero-Comp alpha_w3
    // =========================================================================
    arb_t tau, lam, h4_1, h6_1, d_1, r1, r2, t_axis, t_acosh5, h4_inf, h6_inf, d_inf, alpha_w3;
    arb_init(tau); arb_init(lam); arb_init(h4_1); arb_init(h6_1); arb_init(d_1);
    arb_init(r1); arb_init(r2); arb_init(t_axis); arb_init(t_acosh5);
    arb_init(h4_inf); arb_init(h6_inf); arb_init(d_inf); arb_init(alpha_w3);

    // J = 1: tau = sqrt(7/12), lam = -(1-tau)/(1+tau)
    arb_set_si(tau, 7); arb_div_si(tau, tau, 12, prec); arb_sqrt(tau, tau, prec);
    arb_sub_si(tmp, tau, 1, prec); // tau - 1 = -(1 - tau)
    arb_add_si(tmp2, tau, 1, prec);
    arb_div(lam, tmp, tmp2, prec);
    // h_L = 1 - (2*L/tau) * lam^{L/2} / (1 - lam^L)
    auto eval_hL_1 = [&](int L, arb_t out) {
        arb_t p1, p2, den; arb_init(p1); arb_init(p2); arb_init(den);
        arb_pow_ui(p1, lam, L / 2, prec);
        arb_pow_ui(p2, lam, L, prec);
        arb_sub_si(den, p2, 1, prec); arb_neg(den, den);
        arb_div(out, p1, den, prec);
        arb_mul_si(out, out, 2 * L, prec);
        arb_div(out, out, tau, prec);
        arb_sub_si(out, out, 1, prec); arb_neg(out, out);
        arb_clear(p1); arb_clear(p2); arb_clear(den);
    };
    eval_hL_1(4, h4_1); eval_hL_1(6, h6_1);
    arb_sub(d_1, h6_1, h4_1, prec); arb_mul_2exp_si(d_1, d_1, -1);

    // Verify exact rational identities: h4_1 == 108/133, h6_1 == 3436/3311, d_1 == 7100/62909
    auto check_rat = [&](const arb_t x, slong p, slong q) -> int {
        arb_t r, df; arb_init(r); arb_init(df);
        arb_set_si(r, p); arb_div_si(r, r, q, prec);
        arb_sub(df, x, r, prec);
        int ok = arb_contains_zero(df);
        arb_clear(r); arb_clear(df);
        return ok;
    };
    int ok_h4_1 = check_rat(h4_1, 108, 133);
    int ok_h6_1 = check_rat(h6_1, 3436, 3311);
    int ok_d_1 = check_rat(d_1, 7100, 62909);

    // J = inf: K_* = 36[(1-s/3)^{-1} - (1-2s/9)^{-1}], r_alpha = (1-sqrt(1-alpha))/(1+sqrt(1-alpha))
    arb_t s1, s2; arb_init(s1); arb_init(s2);
    arb_set_si(s1, 2); arb_div_si(s1, s1, 3, prec); arb_sqrt(s1, s1, prec); // sqrt(2/3)
    arb_sub_si(tmp, s1, 1, prec); arb_neg(tmp, tmp); arb_add_si(tmp2, s1, 1, prec); arb_div(r1, tmp, tmp2, prec);
    arb_set_si(s2, 7); arb_div_si(s2, s2, 9, prec); arb_sqrt(s2, s2, prec); // sqrt(7/9)
    arb_sub_si(tmp, s2, 1, prec); arb_neg(tmp, tmp); arb_add_si(tmp2, s2, 1, prec); arb_div(r2, tmp, tmp2, prec);
    arb_log(t_axis, r1, prec); arb_neg(t_axis, t_axis);
    arb_set_si(tmp, 5); arb_acosh(t_acosh5, tmp, prec);
    arb_sub(tmp, t_axis, t_acosh5, prec);
    int ok_t_axis = arb_contains_zero(tmp);

    // Exact J=inf wrap-around: h_L^* = 3 * h_L(alpha=1/3) - 2 * h_L(alpha=2/9),
    // where for (1 - alpha*s)^{-1} with signed lam = -r_alpha, h_L(alpha) = 1 - (2*L/sqrt(1-alpha))*(-r_alpha)^{L/2}/(1-(-r_alpha)^L)
    auto eval_hL_inf = [&](int L, arb_t out) {
        arb_t h1, h2, p1, p2, den, mr1, mr2;
        arb_init(h1); arb_init(h2); arb_init(p1); arb_init(p2); arb_init(den); arb_init(mr1); arb_init(mr2);
        arb_neg(mr1, r1); arb_neg(mr2, r2);
        arb_pow_ui(p1, mr1, L / 2, prec); arb_pow_ui(p2, mr1, L, prec);
        arb_sub_si(den, p2, 1, prec); arb_neg(den, den);
        arb_div(h1, p1, den, prec); arb_mul_si(h1, h1, 2 * L, prec); arb_div(h1, h1, s1, prec);
        arb_sub_si(h1, h1, 1, prec); arb_neg(h1, h1);
        arb_pow_ui(p1, mr2, L / 2, prec); arb_pow_ui(p2, mr2, L, prec);
        arb_sub_si(den, p2, 1, prec); arb_neg(den, den);
        arb_div(h2, p1, den, prec); arb_mul_si(h2, h2, 2 * L, prec); arb_div(h2, h2, s2, prec);
        arb_sub_si(h2, h2, 1, prec); arb_neg(h2, h2);
        arb_mul_si(h1, h1, 3, prec); arb_mul_si(h2, h2, 2, prec);
        arb_sub(out, h1, h2, prec);
        arb_clear(h1); arb_clear(h2); arb_clear(p1); arb_clear(p2); arb_clear(den); arb_clear(mr1); arb_clear(mr2);
    };
    eval_hL_inf(4, h4_inf); eval_hL_inf(6, h6_inf);
    arb_sub(d_inf, h6_inf, h4_inf, prec); arb_mul_2exp_si(d_inf, d_inf, -1);
    int ok_h4_inf = check_rat(h4_inf, 27, 35);
    int ok_h6_inf = check_rat(h6_inf, 13597, 13090);
    int ok_d_inf = check_rat(d_inf, 3499, 26180);
    int ok_wrap_gt = arb_gt(d_inf, d_1);
    arb_clear(s1); arb_clear(s2);

    // Zero-computer weighted Kraus contraction alpha_w3 = (1/4) * (1 + 36 / (27 + 12*sqrt(5)))^2 < 0.70
    arb_set_si(tmp, 5); arb_sqrt(tmp, tmp, prec);
    arb_mul_si(tmp, tmp, 12, prec); arb_add_si(tmp, tmp, 27, prec);
    arb_set_si(tmp2, 36); arb_div(tmp, tmp2, tmp, prec);
    arb_add_si(tmp, tmp, 1, prec); arb_mul(alpha_w3, tmp, tmp, prec);
    arb_mul_2exp_si(alpha_w3, alpha_w3, -2);
    arb_set_d(tmp, 0.70);
    int ok_alpha_w3 = arb_lt(alpha_w3, tmp);

    // Exact closed-form 4D l^inf-shell l^1 locality sum S_4(delta) = 1 + sum_{r=1}^inf ((2r+1)^4 - (2r-1)^4) e^{-delta r}
    // Note (2r+1)^4 - (2r-1)^4 = 64 r^3 + 16 r, and for q = e^{-delta}:
    //   sum_{r=1}^inf r q^r = q/(1-q)^2, sum_{r=1}^inf r^3 q^r = q(1 + 4q + q^2)/(1-q)^4!
    arb_t delta_star, q_e, omq, l1_sum, s_r1, s_r3;
    arb_init(delta_star); arb_init(q_e); arb_init(omq); arb_init(l1_sum); arb_init(s_r1); arb_init(s_r3);
    arb_set_si(delta_star, 1); arb_mul_2exp_si(delta_star, delta_star, -1); // delta* = 1/2 = 0.50 EXACT!
    arb_neg(tmp, delta_star); arb_exp(q_e, tmp, prec);
    arb_sub_si(omq, q_e, 1, prec); arb_neg(omq, omq); // 1 - q
    arb_mul(tmp, omq, omq, prec); arb_div(s_r1, q_e, tmp, prec); // q / (1-q)^2
    arb_mul(tmp2, q_e, q_e, prec); arb_mul_si(tmp3, q_e, 4, prec);
    arb_add(tmp2, tmp2, tmp3, prec); arb_add_si(tmp2, tmp2, 1, prec); arb_mul(tmp2, tmp2, q_e, prec);
    arb_pow_ui(tmp3, omq, 4, prec); arb_div(s_r3, tmp2, tmp3, prec);
    arb_mul_si(s_r3, s_r3, 64, prec); arb_mul_si(s_r1, s_r1, 16, prec);
    arb_add(l1_sum, s_r1, s_r3, prec); arb_add_si(l1_sum, l1_sum, 1, prec);

    // =========================================================================
    // Block 1C: Exact 64x64 acb_mat_inv Complex-Strip Cross-Check at 6 Points!
    // =========================================================================
    struct SpotRes { int mode; double t; double Cinv_hi; double CW_hi; double def_hi; double maxS_hi; int ok; };
    std::vector<SpotRes> spots;
    double spot_pts[3][4] = {{0.0, 0.0, 0.0, 0.0}, {3.14159265358979323846, 3.14159265358979323846, 3.14159265358979323846, 3.14159265358979323846}, {0.7, 1.1, 1.5, 2.3}};
    int spot_modes[2][2] = {{0, 1}, {4, 4}};
    int all_spots_ok = 1;
    for (int sm = 0; sm < 2; ++sm) {
        int mi = spot_modes[sm][0], mt = spot_modes[sm][1];
        for (int ti = 0; ti < 2; ++ti) {
            double tv = (ti == 0) ? 0.0 : 0.50;
            double max_ci = 0, max_cw = 0, max_df = 0, max_s = 0;
            int lok = 1;
            for (int pi_i = 0; pi_i < 3; ++pi_i) {
                acb_t z[4];
                for (int a = 0; a < 4; ++a) {
                    acb_init(z[a]);
                    if (pi_i == 1) acb_set_arb(z[a], pi_r);
                    else acb_set_d(z[a], spot_pts[pi_i][a]);
                }
                if (ti == 1) arb_set(acb_imagref(z[0]), delta_star);
                acb_mat_t H, Hi, Qt, Qtd, WL, WR, S, Diff, Kt_m, I4;
                acb_mat_init(H, 64, 64); acb_mat_init(Hi, 64, 64);
                acb_mat_init(Qt, 4, 64); acb_mat_init(Qtd, 64, 4);
                acb_mat_init(WL, 4, 64); acb_mat_init(WR, 64, 4);
                acb_mat_init(S, 4, 4); acb_mat_init(Diff, 4, 4); acb_mat_init(Kt_m, 4, 4); acb_mat_init(I4, 4, 4);
                acb_mat_zero(H); acb_mat_one(I4);

                acb_t gks[16][4], gtks[16][4], one; acb_init(one); acb_one(one);
                for (int ell = 0; ell < 16; ++ell) {
                    acb_t Q[4][4], Qm[4][4], K_in[4][4];
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { acb_init(Q[i][j]); acb_init(Qm[i][j]); acb_init(K_in[i][j]); }
                    eval_Q_iso_acb(z, ell, +1, Q, prec);
                    eval_Q_iso_acb(z, ell, -1, Qm, prec);
                    eval_K_ref_acb(z, 1, ell, mi, K_in, prec);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                        acb_set(acb_mat_entry(Qt, i, 4 * ell + j), Q[i][j]);
                        acb_set(acb_mat_entry(Qtd, 4 * ell + j, i), Qm[i][j]);
                        acb_set(acb_mat_entry(H, 4 * ell + i, 4 * ell + j), K_in[i][j]);
                    }
                    for (int a = 0; a < 4; ++a) {
                        acb_init(gks[ell][a]); acb_init(gtks[ell][a]);
                        acb_t ka, t1; acb_init(ka); acb_init(t1);
                        acb_mul_2exp_si(ka, z[a], -1);
                        if ((ell >> a) & 1) { acb_set_arb(t1, pi_r); acb_add(ka, ka, t1, prec); }
                        acb_set_i_exp(t1, ka, prec); acb_sub(gks[ell][a], t1, one, prec);
                        acb_neg(ka, ka); acb_set_i_exp(t1, ka, prec); acb_sub(gtks[ell][a], t1, one, prec);
                        acb_clear(ka); acb_clear(t1);
                    }
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { acb_clear(Q[i][j]); acb_clear(Qm[i][j]); acb_clear(K_in[i][j]); }
                }
                // H += 12 * Qtd * Qt
                acb_mat_t Q2; acb_mat_init(Q2, 64, 64);
                acb_mat_mul(Q2, Qtd, Qt, prec);
                acb_t c12; acb_init(c12); acb_set_si(c12, 12);
                acb_mat_scalar_mul_acb(Q2, Q2, c12, prec);
                acb_mat_add(H, H, Q2, prec);
                acb_mat_clear(Q2);
                // H += 4 * m16 * g_e1 * gt_e2
                acb_t gprod, fac; acb_init(gprod); acb_init(fac);
                for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
                    arb_set_si(tmp, (e1 == e2) ? 15 : -1); arb_div_si(tmp, tmp, 4, prec);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                        acb_mul(gprod, gks[e1][i], gtks[e2][j], prec);
                        acb_mul_arb(gprod, gprod, tmp, prec);
                        acb_add(acb_mat_entry(H, 4 * e1 + i, 4 * e2 + j), acb_mat_entry(H, 4 * e1 + i, 4 * e2 + j), gprod, prec);
                    }
                }
                acb_clear(gprod); acb_clear(fac);
                if (!acb_mat_inv(Hi, H, prec)) { lok = 0; all_spots_ok = 0; }
                else {
                    acb_mat_mul(WL, Qt, Hi, prec); acb_mat_scalar_mul_acb(WL, WL, c12, prec);
                    acb_mat_mul(WR, Hi, Qtd, prec); acb_mat_scalar_mul_acb(WR, WR, c12, prec);
                    acb_mat_mul(S, WL, Qtd, prec); acb_mat_scalar_mul_acb(S, S, c12, prec);
                    acb_mat_scalar_mul_acb(I4, I4, c12, prec);
                    acb_mat_sub(S, I4, S, prec);
                    acb_t Kt[4][4]; for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_init(Kt[i][j]);
                    eval_K_ref_acb(z, 0, 0, mt, Kt, prec);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_set(acb_mat_entry(Kt_m, i, j), Kt[i][j]);
                    acb_mat_sub(Diff, S, Kt_m, prec);
                    arb_t nHi, nWL, nWR, nCW, nDf, nS;
                    arb_init(nHi); arb_init(nWL); arb_init(nWR); arb_init(nCW); arb_init(nDf); arb_init(nS);
                    acb_mat_norm2_ub(nHi, Hi, prec);
                    acb_mat_norm2_ub(nWL, WL, prec);
                    acb_mat_norm2_ub(nWR, WR, prec);
                    arb_mul(nCW, nWL, nWR, prec);
                    acb_mat_norm2_ub(nDf, Diff, prec);
                    acb_mat_norm2_ub(nS, S, prec);
                    max_ci = std::max(max_ci, arb_hi_d(nHi));
                    max_cw = std::max(max_cw, arb_hi_d(nCW));
                    max_df = std::max(max_df, arb_hi_d(nDf));
                    max_s = std::max(max_s, arb_hi_d(nS));
                    arb_clear(nHi); arb_clear(nWL); arb_clear(nWR); arb_clear(nCW); arb_clear(nDf); arb_clear(nS);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) acb_clear(Kt[i][j]);
                }
                acb_clear(c12); acb_clear(one);
                for (int ell = 0; ell < 16; ++ell) for (int a = 0; a < 4; ++a) { acb_clear(gks[ell][a]); acb_clear(gtks[ell][a]); }
                acb_mat_clear(H); acb_mat_clear(Hi); acb_mat_clear(Qt); acb_mat_clear(Qtd);
                acb_mat_clear(WL); acb_mat_clear(WR); acb_mat_clear(S); acb_mat_clear(Diff); acb_mat_clear(Kt_m); acb_mat_clear(I4);
                for (int a = 0; a < 4; ++a) acb_clear(z[a]);
            }
            spots.push_back({mi, tv, max_ci, max_cw, max_df, max_s, lok});
        }
    }

    // =========================================================================
    // Block 2A.1: Exact #252 Eq. (11) REGPOLAR(0.05) Radial Determinant C_1, C_inf
    // =========================================================================
    arb_t C1_8, Cref_8, Cinf_ub, c_rp, two_c_Cref, two_c_Cinf_ub;
    arb_init(C1_8); arb_init(Cref_8); arb_init(Cinf_ub); arb_init(c_rp); arb_init(two_c_Cref); arb_init(two_c_Cinf_ub);
    radial_det_C_iso_arb(8, C1_8, Cref_8, Cinf_ub, prec);
    arb_set_si(c_rp, 1); arb_div_si(c_rp, c_rp, 401, prec);
    arb_mul(two_c_Cref, c_rp, Cref_8, prec); arb_mul_2exp_si(two_c_Cref, two_c_Cref, 1);
    arb_mul(two_c_Cinf_ub, c_rp, Cinf_ub, prec); arb_mul_2exp_si(two_c_Cinf_ub, two_c_Cinf_ub, 1);

    // =========================================================================
    // Block 2A.2: Exact 196x196 Pure-ARF Arb Cholesky Curved J=1 1-Loop (Lc = 2, tree0 & tree1)
    // =========================================================================
    arb_t db3_t0, dbc_t0, db3_t1, dbc_t1, tree_diff_3, tree_diff_c;
    arb_init(db3_t0); arb_init(dbc_t0); arb_init(db3_t1); arb_init(dbc_t1);
    arb_init(tree_diff_3); arb_init(tree_diff_c);
    int ok_lc2_t0 = curved_1loop_Lc2_arb(0, db3_t0, dbc_t0, prec) ? 1 : 0;
    int ok_lc2_t1 = curved_1loop_Lc2_arb(1, db3_t1, dbc_t1, prec) ? 1 : 0;
    arb_sub(tree_diff_3, db3_t0, db3_t1, prec); arb_abs(tree_diff_3, tree_diff_3);
    arb_sub(tree_diff_c, dbc_t0, dbc_t1, prec); arb_abs(tree_diff_c, tree_diff_c);
    int ok_tree_eq = (arb_contains_zero(tree_diff_3) && arb_contains_zero(tree_diff_c)) ? 1 : 0;

    // =========================================================================
    // Block 2A.3: Exact Schwinger-Frullani Universal beta_0 & 4D Lattice Schwinger-Bessel Doubling
    // =========================================================================
    arb_t pi2, b0_para, b0_dia, b0_tot, lat_24_12, lat_10_05, lat_04_02, ratio_beta_rad;
    arb_init(pi2); arb_init(b0_para); arb_init(b0_dia); arb_init(b0_tot);
    arb_init(lat_24_12); arb_init(lat_10_05); arb_init(lat_04_02); arb_init(ratio_beta_rad);
    arb_mul(pi2, pi_r, pi_r, prec);
    arb_mul_si(b0_para, ln2, 4, prec); arb_div(b0_para, b0_para, pi2, prec); // 4*ln(2)/pi^2
    arb_div(b0_dia, ln2, pi2, prec); arb_div_si(b0_dia, b0_dia, -3, prec);  // -ln(2)/(3*pi^2)
    arb_add(b0_tot, b0_para, b0_dia, prec); // 11*ln(2)/(3*pi^2)
    arb_div(ratio_beta_rad, b0_tot, two_c_Cinf_ub, prec);

    lattice_schwinger_bessel_para_arb(0.24, 0.12, lat_24_12, prec);
    lattice_schwinger_bessel_para_arb(0.10, 0.05, lat_10_05, prec);
    lattice_schwinger_bessel_para_arb(0.04, 0.02, lat_04_02, prec);

    // =========================================================================
    // Block 2B: Exact S^3 Spherical-Cap Normalizer Bound x*e^x / (2*I_1(x)) <= (3*pi*e/4)*(1+x)^{3/2}
    // =========================================================================
    arb_t e_const, C_cap, nu1;
    arb_init(e_const); arb_init(C_cap); arb_init(nu1);
    arb_const_e(e_const, prec); arb_one(nu1);
    arb_mul(C_cap, pi_r, e_const, prec); arb_mul_si(C_cap, C_cap, 3, prec); arb_mul_2exp_si(C_cap, C_cap, -2);
    double cap_xs[7] = {0.01, 0.1, 1.0, 5.0, 20.0, 100.0, 1000.0};
    int ok_cap_all = 1;
    double max_cap_ratio = 0.0;
    for (double xv : cap_xs) {
        arb_t x, sc_i1, lhs, rhs, rat;
        arb_init(x); arb_init(sc_i1); arb_init(lhs); arb_init(rhs); arb_init(rat);
        arb_set_d(x, xv);
        arb_hypgeom_bessel_i_scaled(sc_i1, nu1, x, prec); // e^{-x} I_1(x)
        arb_mul_2exp_si(sc_i1, sc_i1, 1);
        arb_div(lhs, x, sc_i1, prec); // x e^x / (2 I_1(x))
        arb_add_si(rhs, x, 1, prec); arb_sqrt(tmp, rhs, prec); arb_mul(rhs, rhs, tmp, prec); // (1+x)^{3/2}
        arb_mul(rhs, rhs, C_cap, prec);
        if (!arb_lt(lhs, rhs)) ok_cap_all = 0;
        arb_div(rat, lhs, rhs, prec);
        max_cap_ratio = std::max(max_cap_ratio, arb_hi_d(rat));
        arb_clear(x); arb_clear(sc_i1); arb_clear(lhs); arb_clear(rhs); arb_clear(rat);
    }

    int all_ok = (ok_h4_1 && ok_h6_1 && ok_d_1 && ok_t_axis && ok_h4_inf && ok_h6_inf && ok_d_inf &&
                  ok_wrap_gt && ok_alpha_w3 && all_spots_ok && ok_lc2_t0 && ok_lc2_t1 && ok_tree_eq && ok_cap_all) ? 1 : 0;

    // Print valid JSON
    std::printf("{\n");
    std::printf("  \"prec\": %ld,\n", (long)prec);
    std::printf("  \"all_ok\": %s,\n", all_ok ? "true" : "false");
    std::printf("  \"block1_axis\": {\n");
    std::printf("    \"h4_1_ok\": %s, \"h6_1_ok\": %s, \"d1_ok\": %s,\n", ok_h4_1?"true":"false", ok_h6_1?"true":"false", ok_d_1?"true":"false");
    std::printf("    \"h4_inf_ok\": %s, \"h6_inf_ok\": %s, \"dinf_ok\": %s, \"wrap_gt\": %s,\n",
                ok_h4_inf?"true":"false", ok_h6_inf?"true":"false", ok_d_inf?"true":"false", ok_wrap_gt?"true":"false");
    std::printf("    \"t_axis_eq_acosh5\": %s, \"t_axis\": \"%s\",\n", ok_t_axis?"true":"false", arb_str18(t_axis).c_str());
    std::printf("    \"d_1\": %.12f, \"d_inf\": %.12f,\n", arb_mid_d(d_1), arb_mid_d(d_inf));
    std::printf("    \"alpha_w3_hi\": %.12f, \"alpha_w3_lt_070\": %s,\n", arb_hi_d(alpha_w3), ok_alpha_w3?"true":"false");
    std::printf("    \"l1_sum_delta050_hi\": %.6f\n", arb_hi_d(l1_sum));
    std::printf("  },\n");
    std::printf("  \"block1_spots\": [\n");
    for (size_t i = 0; i < spots.size(); ++i) {
        const auto &sp = spots[i];
        std::printf("    {\"mode\": %d, \"t\": %.2f, \"Cinv_hi\": %.10f, \"CW_hi\": %.10f, \"def_hi\": %.10f, \"maxS_hi\": %.10f, \"ok\": %s}%s\n",
                    sp.mode, sp.t, sp.Cinv_hi, sp.CW_hi, sp.def_hi, sp.maxS_hi, sp.ok?"true":"false", (i+1<spots.size())?",":"");
    }
    std::printf("  ],\n");
    std::printf("  \"block2a_radial_det\": {\n");
    std::printf("    \"N\": 8, \"C1_iso\": %.12f, \"C1_iso_lo\": %.12f, \"C1_iso_hi\": %.12f,\n", arb_mid_d(C1_8), arb_lo_d(C1_8), arb_hi_d(C1_8));
    std::printf("    \"Cref_iso\": %.12f, \"Cinf_uncond_ub\": %.12f,\n", arb_mid_d(Cref_8), arb_hi_d(Cinf_ub));
    std::printf("    \"two_c_Cref_hi\": %.12f, \"two_c_Cinf_ub_hi\": %.12f,\n", arb_hi_d(two_c_Cref), arb_hi_d(two_c_Cinf_ub));
    std::printf("    \"beta0_over_two_c_Cinf_ub_lo\": %.6f\n", arb_lo_d(ratio_beta_rad));
    std::printf("  },\n");
    std::printf("  \"block2a_curved_Lc2_arb\": {\n");
    std::printf("    \"ok_t0\": %s, \"ok_t1\": %s, \"tree0_eq_tree1_arb\": %s,\n", ok_lc2_t0?"true":"false", ok_lc2_t1?"true":"false", ok_tree_eq?"true":"false");
    std::printf("    \"db_col3_lo\": %.12f, \"db_col3_hi\": %.12f,\n", arb_lo_d(db3_t0), arb_hi_d(db3_t0));
    std::printf("    \"db_ch_lo\": %.12f, \"db_ch_hi\": %.12f,\n", arb_lo_d(dbc_t0), arb_hi_d(dbc_t0));
    std::printf("    \"tree_diff_3_hi\": %.3e, \"tree_diff_c_hi\": %.3e\n", arb_hi_d(tree_diff_3), arb_hi_d(tree_diff_c));
    std::printf("  },\n");
    std::printf("  \"block2a_schwinger_beta0\": {\n");
    std::printf("    \"beta0_para\": \"%s\", \"beta0_dia\": \"%s\", \"beta0_tot\": \"%s\",\n",
                arb_str18(b0_para).c_str(), arb_str18(b0_dia).c_str(), arb_str18(b0_tot).c_str());
    std::printf("    \"beta0_tot_lo\": %.12f, \"beta0_tot_hi\": %.12f,\n", arb_lo_d(b0_tot), arb_hi_d(b0_tot));
    std::printf("    \"lat_para_024_012_lo\": %.10f, \"lat_para_024_012_hi\": %.10f,\n", arb_lo_d(lat_24_12), arb_hi_d(lat_24_12));
    std::printf("    \"lat_para_010_005_lo\": %.10f, \"lat_para_010_005_hi\": %.10f,\n", arb_lo_d(lat_10_05), arb_hi_d(lat_10_05));
    std::printf("    \"lat_para_004_002_lo\": %.10f, \"lat_para_004_002_hi\": %.10f\n", arb_lo_d(lat_04_02), arb_hi_d(lat_04_02));
    std::printf("  },\n");
    std::printf("  \"block2b_stab\": {\n");
    std::printf("    \"C_cap_hi\": %.12f, \"cap_bound_all_ok\": %s, \"max_cap_ratio_hi\": %.10f\n",
                arb_hi_d(C_cap), ok_cap_all?"true":"false", max_cap_ratio);
    std::printf("  }\n");
    std::printf("}\n");

    // Cleanup
    arb_clear(pi_r); arb_clear(ln2); arb_clear(tmp); arb_clear(tmp2); arb_clear(tmp3);
    arb_clear(tau); arb_clear(lam); arb_clear(h4_1); arb_clear(h6_1); arb_clear(d_1);
    arb_clear(r1); arb_clear(r2); arb_clear(t_axis); arb_clear(t_acosh5);
    arb_clear(h4_inf); arb_clear(h6_inf); arb_clear(d_inf); arb_clear(alpha_w3);
    arb_clear(delta_star); arb_clear(q_e); arb_clear(omq); arb_clear(l1_sum); arb_clear(s_r1); arb_clear(s_r3);
    arb_clear(C1_8); arb_clear(Cref_8); arb_clear(Cinf_ub); arb_clear(c_rp); arb_clear(two_c_Cref); arb_clear(two_c_Cinf_ub);
    arb_clear(db3_t0); arb_clear(dbc_t0); arb_clear(db3_t1); arb_clear(dbc_t1); arb_clear(tree_diff_3); arb_clear(tree_diff_c);
    arb_clear(pi2); arb_clear(b0_para); arb_clear(b0_dia); arb_clear(b0_tot);
    arb_clear(lat_24_12); arb_clear(lat_10_05); arb_clear(lat_04_02); arb_clear(ratio_beta_rad);
    arb_clear(e_const); arb_clear(C_cap); arb_clear(nu1);
    return all_ok ? 0 : 1;
}
