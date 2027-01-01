/*
 * mh4m_flint_lc.cpp
 * =================
 * Route D (Agent 4) — MECHANISM_HUNT4M Exact Pure-ARF FLINT Arb Finite-Lc Evaluator
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
 *
 * Compiles cleanly with:
 *   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread -I/opt/homebrew/include \
 *     -L/opt/homebrew/lib -Wl,-rpath,/opt/homebrew/lib mh4m_flint_lc.cpp -lflint -o mh4m_flint_lc
 *
 * ZERO float64 arithmetic in any certified matrix entry:
 *   All 14 coefficients c_int_e8[a] / 10^8, all SYM79 weights, K_diag = (16/3, 12, 12, 12),
 *   P15 = I - (1/16) 11^T, momenta 2*pi*m/Lc, 64x64 acb_mat_solve, Meff, B_b, dM_list,
 *   Gmat, rhs, J_rhs are evaluated 100% in FLINT Arb/Acb at arbitrary `prec` (160 & 256 bits)
 *   and exported as exact outward-rounded ARB_STR_MORE balls for Python-FLINT consumption!
 */

#include <flint/acb.h>
#include <flint/acb_mat.h>
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <flint/flint.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

static constexpr int N64 = 64;
static constexpr int PL_AX[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

static inline int d_axial_col(int pk, int i) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (i == mu || i == nu) return 2;
        return (i == 0) ? 5 : 4;
    }
    if (i == 0) return 14;
    return (i == nu) ? 3 : 6;
}

static inline int d_diag_col(int pk, int d1, int d2) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (d1 == 0) return (d2 == mu || d2 == nu) ? 12 : 13;
        return (d1 == mu && d2 == nu) ? 8 : 9;
    }
    if (d1 == 0 || d2 == 0) return -1;
    return (d1 == nu || d2 == nu) ? 10 : 11;
}

struct StepEntry { int d, ox, oy, oz; slong num, den; };
struct EndEntry  { int ox, oy, oz; slong num, den; };

static std::vector<StepEntry> g_steps;
static std::vector<EndEntry> g_ends;
static int SIGS[16][4];

static void init_sym79_exact() {
    for (int s = 0; s < 16; ++s) {
        SIGS[s][0] = (s >> 3) & 1;
        SIGS[s][1] = (s >> 2) & 1;
        SIGS[s][2] = (s >> 1) & 1;
        SIGS[s][3] = s & 1;
    }
    // Common denominator 384!
    struct Path { int len; int dirs[3]; int sgns[3]; slong w384; };
    std::vector<Path> paths;
    paths.push_back({0, {0,0,0}, {0,0,0}, 48});
    for (int d = 1; d <= 3; ++d)
        for (int s : {-1, 1}) paths.push_back({1, {d,0,0}, {s,0,0}, 24});
    for (int d1 = 1; d1 <= 3; ++d1)
        for (int d2 = 1; d2 <= 3; ++d2)
            if (d1 != d2)
                for (int s1 : {-1, 1})
                    for (int s2 : {-1, 1}) paths.push_back({2, {d1,d2,0}, {s1,s2,0}, 6});
    const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int ip = 0; ip < 6; ++ip)
        for (int s1 : {-1, 1})
            for (int s2 : {-1, 1})
                for (int s3 : {-1, 1})
                    paths.push_back({3, {perms[ip][0],perms[ip][1],perms[ip][2]}, {s1,s2,s3}, 1});

    std::map<std::array<int, 4>, slong> smap;
    std::map<std::array<int, 3>, slong> emap;
    for (const auto &p : paths) {
        int off[4] = {0, 0, 0, 0};
        for (int st = 0; st < p.len; ++st) {
            int d = p.dirs[st], sgn = p.sgns[st];
            if (sgn < 0) off[d] -= 1;
            smap[{d, off[1], off[2], off[3]}] += sgn * p.w384;
            if (sgn > 0) off[d] += 1;
        }
        emap[{off[1], off[2], off[3]}] += p.w384;
    }
    g_steps.clear();
    for (const auto &kv : smap)
        if (kv.second != 0)
            g_steps.push_back({kv.first[0], kv.first[1], kv.first[2], kv.first[3], kv.second, 384});
    g_ends.clear();
    for (const auto &kv : emap)
        if (kv.second != 0)
            g_ends.push_back({kv.first[0], kv.first[1], kv.first[2], kv.second, 384});
}

static void acb_set_q(acb_t out, slong num, slong den, slong prec) {
    arb_set_si(acb_realref(out), num);
    arb_div_si(acb_realref(out), acb_realref(out), den, prec);
    arb_zero(acb_imagref(out));
}

static void arb_set_q(arb_t out, slong num, slong den, slong prec) {
    arb_set_si(out, num);
    arb_div_si(out, out, den, prec);
}

static void eval_M14_acb(const acb_t k[4], acb_t M14[14][16], slong prec) {
    for (int c = 0; c < 14; ++c)
        for (int t = 0; t < 16; ++t) acb_zero(M14[c][t]);

    acb_t ep[4], em[4], wp[4], wm[4], k2[4], tmp, tmp2, w, ik;
    acb_init(tmp); acb_init(tmp2); acb_init(w); acb_init(ik);
    for (int a = 0; a < 4; ++a) {
        acb_init(ep[a]); acb_init(em[a]); acb_init(wp[a]); acb_init(wm[a]); acb_init(k2[a]);
        acb_mul_onei(ik, k[a]);
        acb_exp(ep[a], ik, prec);
        acb_neg(ik, ik);
        acb_exp(em[a], ik, prec);
        acb_sub_ui(wp[a], ep[a], 1, prec);
        acb_sub_ui(wm[a], em[a], 1, prec);
        acb_add(tmp, ep[a], em[a], prec);
        acb_sub_ui(k2[a], tmp, 2, prec);
        acb_neg(k2[a], k2[a]);
    }

    acb_t fp[4], fm[4], Mp[16];
    for (int i = 0; i < 4; ++i) { acb_init(fp[i]); acb_init(fm[i]); }
    for (int t = 0; t < 16; ++t) acb_init(Mp[t]);

    for (int pk = 0; pk < 6; ++pk) {
        int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
        for (int i = 0; i < 4; ++i) { acb_zero(fp[i]); acb_zero(fm[i]); }
        acb_set(fp[nu], wp[mu]); acb_neg(fp[mu], wp[nu]);
        acb_set(fm[nu], wm[mu]); acb_neg(fm[mu], wm[nu]);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                acb_mul(Mp[4 * i + j], fm[i], fp[j], prec);

        int base = (pk < 3) ? 1 : 0;
        for (int t = 0; t < 16; ++t) acb_add(M14[base][t], M14[base][t], Mp[t], prec);
        for (int i = 0; i < 4; ++i) {
            int col = d_axial_col(pk, i);
            if (col != 14)
                for (int t = 0; t < 16; ++t) acb_addmul(M14[col][t], k2[i], Mp[t], prec);
        }
        if (pk < 3) {
            acb_sub_ui(w, k2[0], 4, prec); acb_neg(w, w);
            for (int t = 0; t < 16; ++t) acb_addmul(M14[7][t], w, Mp[t], prec);
        }
        for (int d1 = 0; d1 < 4; ++d1)
            for (int d2 = d1 + 1; d2 < 4; ++d2) {
                int col = d_diag_col(pk, d1, d2);
                if (col >= 0) {
                    acb_add(tmp, k2[d1], k2[d2], prec);
                    acb_mul_si(tmp, tmp, 2, prec);
                    acb_mul(tmp2, k2[d1], k2[d2], prec);
                    acb_sub(w, tmp, tmp2, prec);
                    for (int t = 0; t < 16; ++t) acb_addmul(M14[col][t], w, Mp[t], prec);
                }
            }
    }

    for (int i = 0; i < 4; ++i) { acb_clear(fp[i]); acb_clear(fm[i]); }
    for (int t = 0; t < 16; ++t) acb_clear(Mp[t]);
    for (int a = 0; a < 4; ++a) {
        acb_clear(ep[a]); acb_clear(em[a]); acb_clear(wp[a]); acb_clear(wm[a]); acb_clear(k2[a]);
    }
    acb_clear(tmp); acb_clear(tmp2); acb_clear(w); acb_clear(ik);
}

struct Orbit { int m0, m1, m2, m3; slong mult; };

static std::vector<Orbit> build_orbits(int Lc) {
    std::map<std::array<int, 4>, slong> cnt;
    for (int i0 = 0; i0 < Lc; ++i0) {
        int m0 = std::min(i0, Lc - i0);
        for (int i1 = 0; i1 < Lc; ++i1) {
            int a1 = std::min(i1, Lc - i1);
            for (int i2 = 0; i2 < Lc; ++i2) {
                int a2 = std::min(i2, Lc - i2);
                for (int i3 = 0; i3 < Lc; ++i3) {
                    if (i0 == 0 && i1 == 0 && i2 == 0 && i3 == 0) continue;
                    int a3 = std::min(i3, Lc - i3);
                    int s[3] = {a1, a2, a3};
                    if (s[0] > s[1]) std::swap(s[0], s[1]);
                    if (s[1] > s[2]) std::swap(s[1], s[2]);
                    if (s[0] > s[1]) std::swap(s[0], s[1]);
                    cnt[{m0, s[0], s[1], s[2]}] += 1;
                }
            }
        }
    }
    std::vector<Orbit> out;
    out.reserve(cnt.size());
    slong tot = 0;
    for (const auto &kv : cnt) {
        out.push_back({kv.first[0], kv.first[1], kv.first[2], kv.first[3], kv.second});
        tot += kv.second;
    }
    slong expect = slong(Lc) * Lc * Lc * Lc - 1;
    if (tot != expect) { std::fprintf(stderr, "Orbit count mismatch!\n"); std::exit(2); }
    return out;
}

static void print_arb_json(FILE *fp, const arb_t x, slong digits) {
    char *s = arb_get_str(x, digits, ARB_STR_MORE);
    std::fprintf(fp, "\"%s\"", s);
    flint_free(s);
}

int main(int argc, char **argv) {
    // Usage: ./mh4m_flint_lc Lc metric(0=Frob,1=SD) nc prec n_threads c0_e8 ... c13_e8 [col0 ... col_{nc-1}]
    if (argc < 20) {
        std::fprintf(stderr, "Usage: %s Lc metric nc prec n_threads c0..c13 [cols...]\n", argv[0]);
        return 1;
    }
    int Lc = std::atoi(argv[1]);
    int metric = std::atoi(argv[2]);
    int nc = std::atoi(argv[3]);
    slong prec = std::atol(argv[4]);
    int n_threads = std::atoi(argv[5]);
    slong c_e8[14];
    for (int i = 0; i < 14; ++i) c_e8[i] = std::atol(argv[6 + i]);
    std::vector<int> cols;
    if (argc >= 20 + nc) {
        for (int i = 0; i < nc; ++i) cols.push_back(std::atoi(argv[20 + i]));
    } else {
        for (int i = 0; i < nc; ++i) cols.push_back(i);
    }

    init_sym79_exact();
    auto orbs = build_orbits(Lc);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 8) n_threads = 8;

    const slong Lc4 = slong(Lc) * Lc * Lc * Lc;
    const slong db_num[14] = {1, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0}; // / 2

    struct ThreadAcc {
        int n = 0;
        arb_ptr Gmat = nullptr;
        arb_ptr rhs = nullptr;
        arb_ptr J_rhs = nullptr;
        arb_t num_m, den_m, num_fr, den_fr;
        int fail = 0;
        void init(int n_) {
            n = n_;
            Gmat = _arb_vec_init(n * n);
            rhs = _arb_vec_init(n);
            J_rhs = _arb_vec_init(n * n);
            arb_init(num_m); arb_init(den_m); arb_init(num_fr); arb_init(den_fr);
        }
        void clear() {
            _arb_vec_clear(Gmat, n * n);
            _arb_vec_clear(rhs, n);
            _arb_vec_clear(J_rhs, n * n);
            arb_clear(num_m); arb_clear(den_m); arb_clear(num_fr); arb_clear(den_fr);
        }
    };

    std::vector<ThreadAcc> accs(n_threads);
    for (int t = 0; t < n_threads; ++t) accs[t].init(nc);

    std::atomic<size_t> next_orb(0);
    std::atomic<int> any_fail(0);

    auto worker = [&](int tid) {
        ThreadAcc &acc = accs[tid];
        arb_t pi_val, two_pi_Lc, wt, c14_arb[14], b_eff_arb, xi_b_arb;
        arb_init(pi_val); arb_const_pi(pi_val, prec);
        arb_init(two_pi_Lc); arb_mul_ui(two_pi_Lc, pi_val, 2, prec); arb_div_si(two_pi_Lc, two_pi_Lc, Lc, prec);
        arb_init(wt); arb_init(b_eff_arb); arb_init(xi_b_arb);
        for (int i = 0; i < 14; ++i) {
            arb_init(c14_arb[i]);
            arb_set_q(c14_arb[i], c_e8[i], 100000000L, prec);
        }
        // b_eff = 0.5 * (c0 + c1 + 4*c7)
        arb_mul_si(b_eff_arb, c14_arb[7], 4, prec);
        arb_add(b_eff_arb, b_eff_arb, c14_arb[0], prec);
        arb_add(b_eff_arb, b_eff_arb, c14_arb[1], prec);
        arb_mul_2exp_si(b_eff_arb, b_eff_arb, -1);
        arb_mul_si(xi_b_arb, b_eff_arb, 4, prec);

        acb_t K_diag[4], P15_a[16][16], qtr, b_eff_c, xi_b_c, db_c[14];
        acb_init(qtr); acb_set_q(qtr, 1, 4, prec);
        acb_init(b_eff_c); acb_set_arb(b_eff_c, b_eff_arb);
        acb_init(xi_b_c); acb_set_arb(xi_b_c, xi_b_arb);
        for (int mu = 0; mu < 4; ++mu) {
            acb_init(K_diag[mu]);
            if (mu == 0) acb_set_q(K_diag[mu], 16, 3, prec);
            else acb_set_si(K_diag[mu], 12);
        }
        for (int i = 0; i < 16; ++i)
            for (int j = 0; j < 16; ++j) {
                acb_init(P15_a[i][j]);
                acb_set_q(P15_a[i][j], (i == j) ? 15 : -1, 16, prec);
            }
        for (int i = 0; i < 14; ++i) {
            acb_init(db_c[i]);
            acb_set_q(db_c[i], db_num[i], 2, prec);
        }
        acb_ptr step_w = _acb_vec_init(slong(g_steps.size()));
        acb_ptr end_w = _acb_vec_init(slong(g_ends.size()));
        for (size_t i = 0; i < g_steps.size(); ++i) acb_set_q(step_w + i, g_steps[i].num, g_steps[i].den, prec);
        for (size_t i = 0; i < g_ends.size(); ++i)  acb_set_q(end_w + i,  g_ends[i].num,  g_ends[i].den,  prec);

        acb_mat_t H4, Y, X, Qp, QmT, Kmat, KQp, Meff, QX, ImQX, ImQXH, Bb;
        acb_mat_init(H4, N64, N64); acb_mat_init(Y, N64, 4); acb_mat_init(X, N64, 4);
        acb_mat_init(Qp, 4, N64); acb_mat_init(QmT, N64, 4); acb_mat_init(Kmat, 4, 4);
        acb_mat_init(KQp, 4, N64); acb_mat_init(Meff, 4, 4); acb_mat_init(QX, 4, 4);
        acb_mat_init(ImQX, 4, 4); acb_mat_init(ImQXH, 4, 4); acb_mat_init(Bb, 4, 4);
        for (int mu = 0; mu < 4; ++mu) acb_set(acb_mat_entry(Kmat, mu, mu), K_diag[mu]);

        acb_t pc[4], ks[16][4], Mc14[14][16], Mf14[16][14][16], G0[16];
        for (int a = 0; a < 4; ++a) acb_init(pc[a]);
        for (int s = 0; s < 16; ++s)
            for (int a = 0; a < 4; ++a) acb_init(ks[s][a]);
        for (int c = 0; c < 14; ++c)
            for (int t = 0; t < 16; ++t) acb_init(Mc14[c][t]);
        for (int s = 0; s < 16; ++s)
            for (int c = 0; c < 14; ++c)
                for (int t = 0; t < 16; ++t) acb_init(Mf14[s][c][t]);
        for (int t = 0; t < 16; ++t) acb_init(G0[t]);

        acb_t w_op[16][4], w_om[16][4], ep_s[4], em_s[4], om_p[4], om_m[4], ik, tmp, tmp2;
        acb_init(ik); acb_init(tmp); acb_init(tmp2);
        for (int a = 0; a < 4; ++a) { acb_init(ep_s[a]); acb_init(em_s[a]); acb_init(om_p[a]); acb_init(om_m[a]); }
        for (int s = 0; s < 16; ++s)
            for (int a = 0; a < 4; ++a) { acb_init(w_op[s][a]); acb_init(w_om[s][a]); }

        acb_t ph_p[3][3][3], ph_m[3][3][3], p1[3], p2[3], p3[3];
        for (int i = 0; i < 3; ++i) { acb_init(p1[i]); acb_init(p2[i]); acb_init(p3[i]); }
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k) { acb_init(ph_p[i][j][k]); acb_init(ph_m[i][j][k]); }

        acb_t Sp_p[4], Sp_m[4], Ee_p, Ee_m;
        for (int a = 0; a < 4; ++a) { acb_init(Sp_p[a]); acb_init(Sp_m[a]); }
        acb_init(Ee_p); acb_init(Ee_m);

        acb_t MaG[14][16], dM_list[14][16], Mfit[16], diff[16], Xs[16][16], XsH[16][16];
        for (int c = 0; c < 14; ++c)
            for (int t = 0; t < 16; ++t) { acb_init(MaG[c][t]); acb_init(dM_list[c][t]); }
        for (int t = 0; t < 16; ++t) { acb_init(Mfit[t]); acb_init(diff[t]); }
        for (int s = 0; s < 16; ++s)
            for (int t = 0; t < 16; ++t) { acb_init(Xs[s][t]); acb_init(XsH[s][t]); }

        acb_t wc[4], wmc[4], kc2, inv_kc2, inv_kc4, c_acb[14];
        for (int a = 0; a < 4; ++a) { acb_init(wc[a]); acb_init(wmc[a]); }
        acb_init(kc2); acb_init(inv_kc2); acb_init(inv_kc4);
        for (int c = 0; c < 14; ++c) { acb_init(c_acb[c]); acb_set_arb(c_acb[c], c14_arb[c]); }

        acb_mat_t QKQ, tmp44, tmp44_2;
        acb_mat_init(QKQ, N64, N64); acb_mat_init(tmp44, 4, 4); acb_mat_init(tmp44_2, 4, 4);
        arb_t pi_acb; arb_init(pi_acb); arb_set(pi_acb, pi_val);

        while (any_fail.load(std::memory_order_relaxed) == 0) {
            size_t idx = next_orb.fetch_add(1);
            if (idx >= orbs.size()) break;
            const Orbit &ob = orbs[idx];
            arb_set_si(wt, ob.mult);
            arb_div_si(wt, wt, Lc4, prec);

            int mv[4] = {ob.m0, ob.m1, ob.m2, ob.m3};
            for (int a = 0; a < 4; ++a) {
                arb_mul_si(acb_realref(pc[a]), two_pi_Lc, mv[a], prec);
                arb_zero(acb_imagref(pc[a]));
                acb_mul_onei(ik, pc[a]);
                acb_exp(tmp, ik, prec);
                acb_sub_ui(wc[a], tmp, 1, prec);
                acb_neg(om_p[a], wc[a]);
                acb_neg(ik, ik);
                acb_exp(tmp, ik, prec);
                acb_sub_ui(wmc[a], tmp, 1, prec);
                acb_neg(om_m[a], wmc[a]);
            }
            eval_M14_acb(pc, Mc14, prec);

            // Build G0
            if (metric == 0) {
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) acb_set_si(G0[4 * i + j], (i == j) ? 1 : 0);
            } else {
                acb_zero(kc2);
                for (int a = 0; a < 4; ++a) acb_addmul(kc2, wc[a], wmc[a], prec);
                acb_inv(inv_kc2, kc2, prec);
                acb_mul(inv_kc4, inv_kc2, inv_kc2, prec);
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        acb_mul(tmp, wc[i], wmc[j], prec);
                        acb_mul(tmp, tmp, inv_kc4, prec);
                        acb_neg(tmp, tmp);
                        if (i == j) acb_add(tmp, tmp, inv_kc2, prec);
                        acb_set(G0[4 * i + j], tmp);
                    }
            }

            // Build Qp, QmT, Mf14, w_op, w_om
            for (int s = 0; s < 16; ++s) {
                for (int a = 0; a < 4; ++a) {
                    acb_mul_2exp_si(ks[s][a], pc[a], -1);
                    if (SIGS[s][a]) arb_add(acb_realref(ks[s][a]), acb_realref(ks[s][a]), pi_acb, prec);
                    acb_mul_onei(ik, ks[s][a]);
                    acb_exp(ep_s[a], ik, prec);
                    acb_neg(ik, ik);
                    acb_exp(em_s[a], ik, prec);
                    acb_sub_ui(tmp, ep_s[a], 1, prec); acb_neg(w_op[s][a], tmp);
                    acb_sub_ui(tmp, em_s[a], 1, prec); acb_neg(w_om[s][a], tmp);
                }
                eval_M14_acb(ks[s], Mf14[s], prec);

                acb_one(p1[1]); acb_set(p1[2], ep_s[1]); acb_set(p1[0], em_s[1]);
                acb_one(p2[1]); acb_set(p2[2], ep_s[2]); acb_set(p2[0], em_s[2]);
                acb_one(p3[1]); acb_set(p3[2], ep_s[3]); acb_set(p3[0], em_s[3]);
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) {
                        acb_mul(tmp, p1[i], p2[j], prec);
                        for (int k = 0; k < 3; ++k) {
                            acb_mul(ph_p[i][j][k], tmp, p3[k], prec);
                            acb_conj(ph_m[i][j][k], ph_p[i][j][k]);
                        }
                    }
                for (int a = 0; a < 4; ++a) { acb_zero(Sp_p[a]); acb_zero(Sp_m[a]); }
                acb_zero(Ee_p); acb_zero(Ee_m);
                for (size_t i = 0; i < g_steps.size(); ++i) {
                    const auto &se = g_steps[i];
                    acb_addmul(Sp_p[se.d], step_w + i, ph_p[se.ox + 1][se.oy + 1][se.oz + 1], prec);
                    acb_addmul(Sp_m[se.d], step_w + i, ph_m[se.ox + 1][se.oy + 1][se.oz + 1], prec);
                }
                for (size_t i = 0; i < g_ends.size(); ++i) {
                    const auto &ee = g_ends[i];
                    acb_addmul(Ee_p, end_w + i, ph_p[ee.ox + 1][ee.oy + 1][ee.oz + 1], prec);
                    acb_addmul(Ee_m, end_w + i, ph_m[ee.ox + 1][ee.oy + 1][ee.oz + 1], prec);
                }
                for (int mu = 0; mu < 4; ++mu)
                    for (int nu = 0; nu < 4; ++nu) {
                        acb_mul(tmp, om_p[mu], Sp_p[nu], prec); acb_mul(tmp, tmp, qtr, prec);
                        acb_mul(tmp2, om_m[mu], Sp_m[nu], prec); acb_mul(tmp2, tmp2, qtr, prec);
                        if (mu == nu) {
                            acb_add_ui(ik, ep_s[mu], 1, prec); acb_mul(ik, ik, Ee_p, prec); acb_addmul(tmp, qtr, ik, prec);
                            acb_add_ui(ik, em_s[mu], 1, prec); acb_mul(ik, ik, Ee_m, prec); acb_addmul(tmp2, qtr, ik, prec);
                        }
                        acb_set(acb_mat_entry(Qp, mu, 4 * s + nu), tmp);
                        acb_set(acb_mat_entry(QmT, 4 * s + nu, mu), tmp2);
                    }
            }

            // Y = b_eff QmT K, KQp = b_eff K Qp, QKQ = QmT K Qp
            for (int i = 0; i < N64; ++i)
                for (int mu = 0; mu < 4; ++mu) {
                    acb_mul(tmp, b_eff_c, K_diag[mu], prec);
                    acb_mul(acb_mat_entry(Y, i, mu), acb_mat_entry(QmT, i, mu), tmp, prec);
                    acb_mul(acb_mat_entry(KQp, mu, i), acb_mat_entry(Qp, mu, i), tmp, prec);
                }
            acb_mat_mul(QKQ, Y, Qp, prec); // = b_eff QmT K Qp!

            // Assemble H4
            for (int i = 0; i < N64; ++i) {
                int s1 = i >> 2, a1 = i & 3;
                for (int j = 0; j < N64; ++j) {
                    int s2 = j >> 2, a2 = j & 3;
                    acb_mul(tmp, w_op[s1][a1], w_om[s2][a2], prec);
                    acb_mul(tmp, tmp, P15_a[s1][s2], prec);
                    acb_mul(tmp, tmp, xi_b_c, prec);
                    acb_add(acb_mat_entry(H4, i, j), acb_mat_entry(QKQ, i, j), tmp, prec);
                }
            }
            for (int s = 0; s < 16; ++s)
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) {
                        acb_ptr entry = acb_mat_entry(H4, 4 * s + r, 4 * s + c);
                        for (int col : cols)
                            acb_addmul(entry, c_acb[col], Mf14[s][col][4 * r + c], prec);
                    }

            if (!acb_mat_solve(X, H4, Y, prec)) {
                acc.fail = 1; any_fail.store(1); break;
            }

            // Meff = b_eff K - KQp * X
            acb_mat_mul(tmp44, KQp, X, prec);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    acb_neg(acb_mat_entry(Meff, i, j), acb_mat_entry(tmp44, i, j));
                    if (i == j) acb_addmul(acb_mat_entry(Meff, i, j), b_eff_c, K_diag[i], prec);
                }

            // B_b = (I - Qp X)^H K (I - Qp X)
            acb_mat_mul(QX, Qp, X, prec);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    acb_neg(tmp, acb_mat_entry(QX, i, j));
                    if (i == j) acb_add_ui(tmp, tmp, 1, prec);
                    acb_set(acb_mat_entry(ImQX, i, j), tmp);
                    acb_conj(acb_mat_entry(ImQXH, j, i), tmp);
                }
            acb_mat_mul(tmp44, Kmat, ImQX, prec);
            acb_mat_mul(Bb, ImQXH, tmp44, prec);

            // Extract Xs[s], XsH[s]
            for (int s = 0; s < 16; ++s)
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        acb_set(Xs[s][4 * i + j], acb_mat_entry(X, 4 * s + i, j));
                        acb_conj(XsH[s][4 * j + i], acb_mat_entry(X, 4 * s + i, j));
                    }

            // Compute dM_list[ia] for ia in 0..nc-1
            for (int ia = 0; ia < nc; ++ia) {
                int col = cols[ia];
                for (int t = 0; t < 16; ++t) acb_zero(dM_list[ia][t]);
                for (int s = 0; s < 16; ++s) {
                    // XsH[s] * Mf14[s][col] * Xs[s]
                    acb_t MX[16];
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j) {
                            acb_init(MX[4 * i + j]); acb_zero(MX[4 * i + j]);
                            for (int k = 0; k < 4; ++k)
                                acb_addmul(MX[4 * i + j], Mf14[s][col][4 * i + k], Xs[s][4 * k + j], prec);
                        }
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            for (int k = 0; k < 4; ++k)
                                acb_addmul(dM_list[ia][4 * i + j], XsH[s][4 * i + k], MX[4 * k + j], prec);
                    for (int t = 0; t < 16; ++t) acb_clear(MX[t]);
                }
                if (db_num[col] != 0)
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            acb_addmul(dM_list[ia][4 * i + j], db_c[col], acb_mat_entry(Bb, i, j), prec);
            }

            // MaG[ia] = Mc14[cols[ia]] * G0
            for (int ia = 0; ia < nc; ++ia) {
                int col = cols[ia];
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        acb_zero(MaG[ia][4 * i + j]);
                        for (int k = 0; k < 4; ++k)
                            acb_addmul(MaG[ia][4 * i + j], Mc14[col][4 * i + k], G0[4 * k + j], prec);
                    }
            }

            // Accumulate rhs, Gmat, J_rhs
            for (int ia = 0; ia < nc; ++ia) {
                acb_zero(tmp);
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        acb_addmul(tmp, MaG[ia][4 * i + j], acb_mat_entry(Meff, j, i), prec);
                arb_addmul(acc.rhs + ia, wt, acb_realref(tmp), prec);

                for (int ib = ia; ib < nc; ++ib) {
                    int cb = cols[ib];
                    acb_zero(tmp);
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            acb_addmul(tmp, MaG[ia][4 * i + j], Mc14[cb][4 * j + i], prec);
                    arb_mul(acb_imagref(tmp2), wt, acb_realref(tmp), prec);
                    arb_add(acc.Gmat + (ia * nc + ib), acc.Gmat + (ia * nc + ib), acb_imagref(tmp2), prec);
                    if (ib != ia)
                        arb_add(acc.Gmat + (ib * nc + ia), acc.Gmat + (ib * nc + ia), acb_imagref(tmp2), prec);
                }

                for (int jb = 0; jb < nc; ++jb) {
                    acb_zero(tmp);
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            acb_addmul(tmp, MaG[ia][4 * i + j], dM_list[jb][4 * j + i], prec);
                    arb_addmul(acc.J_rhs + (ia * nc + jb), wt, acb_realref(tmp), prec);
                }
            }

            // OOB residual
            for (int t = 0; t < 16; ++t) acb_zero(Mfit[t]);
            for (int col : cols)
                for (int t = 0; t < 16; ++t) acb_addmul(Mfit[t], c_acb[col], Mc14[col][t], prec);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    acb_sub(diff[4 * i + j], acb_mat_entry(Meff, i, j), Mfit[4 * i + j], prec);

            acb_t diffG[16], MeG[16];
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    acb_init(diffG[4 * i + j]); acb_zero(diffG[4 * i + j]);
                    acb_init(MeG[4 * i + j]); acb_zero(MeG[4 * i + j]);
                    for (int k = 0; k < 4; ++k) {
                        acb_addmul(diffG[4 * i + j], diff[4 * i + k], G0[4 * k + j], prec);
                        acb_addmul(MeG[4 * i + j], acb_mat_entry(Meff, i, k), G0[4 * k + j], prec);
                    }
                }
            acb_t tdm, tmm, tdf, tmf;
            acb_init(tdm); acb_init(tmm); acb_init(tdf); acb_init(tmf);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    acb_addmul(tdm, diffG[4 * i + j], diff[4 * j + i], prec);
                    acb_addmul(tmm, MeG[4 * i + j], acb_mat_entry(Meff, j, i), prec);
                    acb_addmul(tdf, diff[4 * i + j], diff[4 * j + i], prec);
                    acb_addmul(tmf, acb_mat_entry(Meff, i, j), acb_mat_entry(Meff, j, i), prec);
                }
            arb_addmul(acc.num_m, wt, acb_realref(tdm), prec);
            arb_addmul(acc.den_m, wt, acb_realref(tmm), prec);
            arb_addmul(acc.num_fr, wt, acb_realref(tdf), prec);
            arb_addmul(acc.den_fr, wt, acb_realref(tmf), prec);
            acb_clear(tdm); acb_clear(tmm); acb_clear(tdf); acb_clear(tmf);
            for (int t = 0; t < 16; ++t) { acb_clear(diffG[t]); acb_clear(MeG[t]); }
        }

        // Cleanup thread locals
        arb_clear(pi_val); arb_clear(two_pi_Lc); arb_clear(wt); arb_clear(b_eff_arb); arb_clear(xi_b_arb); arb_clear(pi_acb);
        for (int i = 0; i < 14; ++i) { arb_clear(c14_arb[i]); acb_clear(db_c[i]); acb_clear(c_acb[i]); }
        acb_clear(qtr); acb_clear(b_eff_c); acb_clear(xi_b_c);
        for (int mu = 0; mu < 4; ++mu) acb_clear(K_diag[mu]);
        for (int i = 0; i < 16; ++i) for (int j = 0; j < 16; ++j) acb_clear(P15_a[i][j]);
        _acb_vec_clear(step_w, slong(g_steps.size()));
        _acb_vec_clear(end_w, slong(g_ends.size()));
        acb_mat_clear(H4); acb_mat_clear(Y); acb_mat_clear(X); acb_mat_clear(Qp); acb_mat_clear(QmT);
        acb_mat_clear(Kmat); acb_mat_clear(KQp); acb_mat_clear(Meff); acb_mat_clear(QX);
        acb_mat_clear(ImQX); acb_mat_clear(ImQXH); acb_mat_clear(Bb);
        acb_mat_clear(QKQ); acb_mat_clear(tmp44); acb_mat_clear(tmp44_2);
        for (int a = 0; a < 4; ++a) { acb_clear(pc[a]); acb_clear(ep_s[a]); acb_clear(em_s[a]); acb_clear(om_p[a]); acb_clear(om_m[a]); acb_clear(wc[a]); acb_clear(wmc[a]); acb_clear(Sp_p[a]); acb_clear(Sp_m[a]); }
        for (int s = 0; s < 16; ++s) for (int a = 0; a < 4; ++a) { acb_clear(ks[s][a]); acb_clear(w_op[s][a]); acb_clear(w_om[s][a]); }
        for (int c = 0; c < 14; ++c) for (int t = 0; t < 16; ++t) { acb_clear(Mc14[c][t]); acb_clear(MaG[c][t]); acb_clear(dM_list[c][t]); }
        for (int s = 0; s < 16; ++s) for (int c = 0; c < 14; ++c) for (int t = 0; t < 16; ++t) acb_clear(Mf14[s][c][t]);
        for (int s = 0; s < 16; ++s) for (int t = 0; t < 16; ++t) { acb_clear(Xs[s][t]); acb_clear(XsH[s][t]); }
        for (int t = 0; t < 16; ++t) { acb_clear(G0[t]); acb_clear(Mfit[t]); acb_clear(diff[t]); }
        acb_clear(ik); acb_clear(tmp); acb_clear(tmp2); acb_clear(Ee_p); acb_clear(Ee_m);
        acb_clear(kc2); acb_clear(inv_kc2); acb_clear(inv_kc4);
        for (int i = 0; i < 3; ++i) { acb_clear(p1[i]); acb_clear(p2[i]); acb_clear(p3[i]); }
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) for (int k = 0; k < 3; ++k) { acb_clear(ph_p[i][j][k]); acb_clear(ph_m[i][j][k]); }
        flint_cleanup();
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto &th : ths) th.join();
    if (any_fail.load() != 0) { std::fprintf(stderr, "acb_mat_solve failed!\n"); return 3; }

    // Reduce thread accumulators into accs[0]
    for (int t = 1; t < n_threads; ++t) {
        for (int i = 0; i < nc * nc; ++i) {
            arb_add(accs[0].Gmat + i, accs[0].Gmat + i, accs[t].Gmat + i, prec);
            arb_add(accs[0].J_rhs + i, accs[0].J_rhs + i, accs[t].J_rhs + i, prec);
        }
        for (int i = 0; i < nc; ++i) arb_add(accs[0].rhs + i, accs[0].rhs + i, accs[t].rhs + i, prec);
        arb_add(accs[0].num_m, accs[0].num_m, accs[t].num_m, prec);
        arb_add(accs[0].den_m, accs[0].den_m, accs[t].den_m, prec);
        arb_add(accs[0].num_fr, accs[0].num_fr, accs[t].num_fr, prec);
        arb_add(accs[0].den_fr, accs[0].den_fr, accs[t].den_fr, prec);
    }

    slong digits = (prec >= 250) ? 80 : 50;
    std::printf("{\"Lc\": %d, \"metric\": %d, \"nc\": %d, \"prec\": %ld, \"n_orbs\": %zu, ",
                Lc, metric, nc, prec, orbs.size());
    std::printf("\"rhs\": [");
    for (int i = 0; i < nc; ++i) { if (i) std::printf(", "); print_arb_json(stdout, accs[0].rhs + i, digits); }
    std::printf("], \"Gmat\": [");
    for (int i = 0; i < nc * nc; ++i) { if (i) std::printf(", "); print_arb_json(stdout, accs[0].Gmat + i, digits); }
    std::printf("], \"J_rhs\": [");
    for (int i = 0; i < nc * nc; ++i) { if (i) std::printf(", "); print_arb_json(stdout, accs[0].J_rhs + i, digits); }
    std::printf("], \"num_m\": "); print_arb_json(stdout, accs[0].num_m, digits);
    std::printf(", \"den_m\": "); print_arb_json(stdout, accs[0].den_m, digits);
    std::printf(", \"num_fr\": "); print_arb_json(stdout, accs[0].num_fr, digits);
    std::printf(", \"den_fr\": "); print_arb_json(stdout, accs[0].den_fr, digits);
    std::printf("}\n");

    for (int t = 0; t < n_threads; ++t) accs[t].clear();
    flint_cleanup_master();
    return 0;
}
