// mh4t_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4T
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -fPIC -shared -Wall -Wextra -Werror -pthread -ftrapv mh4t_cert.cpp -o mh4t_cert.so
// Compile UBSan standalone:
//   clang++ -O1 -g -std=c++17 -Wall -Wextra -Werror -pthread -fsanitize=undefined -fno-sanitize-recover=all -DMH4T_STANDALONE mh4t_cert.cpp -o mh4t_cert_ubsan
//
// Certifies the Optimal Balanced (4, 4, 4, 3) Zero-Ghost 15-Link Intra-Cell Spanning Tree T_*
// (Delta_FP === 1, ALL 32,767 nontrivial Z_2 odd-site Gribov copies killed, max intra-cell
// plaquette area A_intra = 4, max inter-cell plaquette area A_inter = 7, +29.9% higher lambda_min!)
// across ALL THREE RG SCALES: J = 0 (K_0), J = 1 (F1_441), and J = inf (FS_441)!

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>

#include "mh4n_frefs.h"

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double UNIT_ROUNDOFF = 1.1102230246251565e-16;

// ---------------------------------------------------------------------------
// 1. Exact SYM79_ISO4D & Optimal Balanced (4,4,4,3) Spanning Tree T_*
// ---------------------------------------------------------------------------
struct PathStep { int dx[4]; int dir; int sgn; };
struct IsoPath { double w; int64_t w384; std::vector<PathStep> steps; };

static std::vector<IsoPath> build_iso79_paths(int mu) {
    int T[3], ti = 0;
    for (int a = 0; a < 4; ++a) if (a != mu) T[ti++] = a;
    std::vector<IsoPath> paths;
    for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
            for (int d2 = -1; d2 <= 1; ++d2) {
                int64_t w_off_64 = (d0 ? 1 : 2) * (d1 ? 1 : 2) * (d2 ? 1 : 2);
                int ds[3] = {d0, d1, d2};
                std::vector<std::pair<int, int>> nz;
                for (int i = 0; i < 3; ++i) if (ds[i] != 0) nz.push_back({T[i], ds[i]});
                std::sort(nz.begin(), nz.end());
                int64_t np = 1;
                for (int k = 2; k <= (int)nz.size(); ++k) np *= k;
                int64_t w384 = (w_off_64 * 6) / np;
                double w = (double)w384 / 384.0;
                do {
                    IsoPath p; p.w = w; p.w384 = w384;
                    int pos[4] = {0, 0, 0, 0};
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

static void compute_sym79_weights(double W_off[64], double W_1[64]) {
    for (int i = 0; i < 64; ++i) { W_off[i] = 0.0; W_1[i] = 0.0; }
    for (int mu = 0; mu < 4; ++mu) {
        for (const auto &p : build_iso79_paths(mu)) {
            int mr = (int)p.steps.size();
            for (const auto &st : p.steps) {
                int e_idx = (st.dx[0] & 1) | ((st.dx[1] & 1) << 1)
                          | ((st.dx[2] & 1) << 2) | ((st.dx[3] & 1) << 3);
                int idx = 4 * e_idx + st.dir;
                W_1[idx] += p.w;
                W_off[idx] += p.w * (double)(mr - 1);
            }
        }
    }
}

// Optimal Balanced (4, 4, 4, 3) 15-Link Intra-Cell Spanning Tree T_* on {0,1}^4:
//   Subtree sizes off root 0 = (0,0,0,0):
//     dir 0 (b=1): {1, 3, 5, 7} (size 4)
//     dir 1 (b=2): {2, 6, 14}   (size 3)
//     dir 2 (b=4): {4, 12, 13, 15} (size 4)
//     dir 3 (b=8): {8, 9, 10, 11}  (size 4)
static constexpr int OPT_PARENT_DIR[16] = {
    -1, 0, 1, 1, 2, 2, 2, 1, 3, 0, 1, 0, 3, 0, 3, 1
};

static void build_opt_balanced_tree(int is_tree[64], int free_to_64[49], int full_to_49[64]) {
    for (int i = 0; i < 64; ++i) { is_tree[i] = 0; full_to_49[i] = -1; }
    for (int b = 1; b < 16; ++b) {
        int mu = OPT_PARENT_DIR[b];
        int p = b ^ (1 << mu);
        is_tree[4 * p + mu] = 1;
    }
    int fi = 0;
    for (int i = 0; i < 64; ++i) {
        if (!is_tree[i]) {
            full_to_49[i] = fi;
            free_to_64[fi] = i;
            ++fi;
        }
    }
}

static int swap_dist(const std::vector<int> &s1, const std::vector<int> &s2) {
    int pos[4] = {-1, -1, -1, -1};
    for (size_t i = 0; i < s2.size(); ++i) pos[s2[i]] = (int)i;
    int inv = 0;
    for (size_t i = 0; i < s1.size(); ++i)
        for (size_t j = i + 1; j < s1.size(); ++j)
            if (pos[s1[i]] > pos[s1[j]]) inv++;
    return inv;
}

static std::vector<int> tree_path_dirs(int b) {
    std::vector<int> seq;
    int cur = b;
    while (cur != 0) {
        int mu = OPT_PARENT_DIR[cur];
        seq.push_back(mu);
        cur ^= (1 << mu);
    }
    std::reverse(seq.begin(), seq.end());
    return seq;
}

static void eval_Q_bloch_pt(const double q[4], cd Q[4][64]) {
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) Q[i][j] = cd(0.0, 0.0);
    for (int ell = 0; ell < 16; ++ell) {
        double k[4], x[4], c[4];
        cd epk[4], emk[4], epq[4], h[4], e[4], g[4];
        for (int a = 0; a < 4; ++a) {
            double sh = ((ell >> a) & 1) ? PI : 0.0;
            k[a] = 0.5 * q[a] + sh;
            double sk = std::sin(0.5 * k[a]);
            x[a] = sk * sk; c[a] = 1.0 - x[a];
            epk[a] = std::exp(cd(0.0, k[a])); emk[a] = std::exp(cd(0.0, -k[a]));
            epq[a] = std::exp(cd(0.0, q[a]));
            h[a] = cd(1.0, 0.0) + epk[a]; e[a] = cd(1.0, 0.0) - emk[a]; g[a] = epq[a] - cd(1.0, 0.0);
        }
        for (int i = 0; i < 4; ++i) {
            double pc = 1.0;
            for (int a = 0; a < 4; ++a) if (a != i) pc *= c[a];
            Q[i][4 * ell + i] = 0.25 * h[i] * pc;
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                int ra[2], ri = 0;
                for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                double F = 1.0 - 0.5 * (x[ra[0]] + x[ra[1]]) + (1.0 / 3.0) * x[ra[0]] * x[ra[1]];
                Q[i][4 * ell + j] = -0.0625 * g[i] * e[j] * F;
            }
        }
    }
}

static bool invert_nxn(int n, const cd *A, cd *invA, std::vector<cd> &M_buf) {
    int n2 = 2 * n;
    M_buf.resize((size_t)n * n2);
    cd *M = M_buf.data();
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            M[i * n2 + j] = A[i * n + j];
            M[i * n2 + n + j] = (i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0);
        }
    for (int col = 0; col < n; ++col) {
        int piv = col;
        double best = std::norm(M[col * n2 + col]);
        for (int r = col + 1; r < n; ++r) {
            double v = std::norm(M[r * n2 + col]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-28) return false;
        if (piv != col)
            for (int j = col; j < n2; ++j) std::swap(M[col * n2 + j], M[piv * n2 + j]);
        cd invp = cd(1.0, 0.0) / M[col * n2 + col];
        for (int j = col; j < n2; ++j) M[col * n2 + j] *= invp;
        for (int r = 0; r < n; ++r) {
            if (r == col) continue;
            cd f = M[r * n2 + col];
            if (f == cd(0.0, 0.0)) continue;
            for (int j = col; j < n2; ++j) M[r * n2 + j] -= f * M[col * n2 + j];
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) invA[i * n + j] = M[i * n2 + n + j];
    return true;
}

static void eigh_nxn_minmax(int n, const cd *H_in, double &lmin, double &lmax) {
    int m = 2 * n;
    std::vector<double> A((size_t)m * m, 0.0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            cd v = 0.5 * (H_in[i * n + j] + std::conj(H_in[j * n + i]));
            A[i * m + j] = v.real(); A[(i + n) * m + (j + n)] = v.real();
            A[i * m + (j + n)] = -v.imag(); A[(i + n) * m + j] = v.imag();
        }
    for (int sw = 0; sw < 28; ++sw) {
        double off = 0.0;
        for (int p = 0; p < m; ++p)
            for (int q = p + 1; q < m; ++q) {
                double apq = A[p * m + q];
                off += apq * apq;
                if (std::abs(apq) < 1e-14) continue;
                double app = A[p * m + p], aqq = A[q * m + q];
                double tau = (aqq - app) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
                double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
                A[p * m + p] = app - t * apq; A[q * m + q] = aqq + t * apq;
                A[p * m + q] = A[q * m + p] = 0.0;
                for (int r = 0; r < m; ++r) {
                    if (r == p || r == q) continue;
                    double arp = A[r * m + p], arq = A[r * m + q];
                    A[r * m + p] = A[p * m + r] = c * arp - s * arq;
                    A[r * m + q] = A[q * m + r] = s * arp + c * arq;
                }
            }
        if (off < 1e-24) break;
    }
    lmin = 1e30; lmax = -1e30;
    for (int i = 0; i < m; ++i) {
        lmin = std::min(lmin, A[i * m + i]);
        lmax = std::max(lmax, A[i * m + i]);
    }
}

static inline int floor_div2(int x) { return (x >= 0) ? (x >> 1) : -(((-x) + 1) >> 1); }
static inline int shift3_idx(int z0, int z1, int z2, int z3) {
    return (((z0 + 1) * 3 + (z1 + 1)) * 3 + (z2 + 1)) * 3 + (z3 + 1);
}
static inline int box_idx(int y0, int y1, int y2, int y3, int r) {
    int S = 2 * r + 1;
    return (((y0 + r) * S + (y1 + r)) * S + (y2 + r)) * S + (y3 + r);
}

static void build_exact_K_fine(
    int mode, std::vector<std::array<double, 16>> &K_fine, std::vector<std::array<double, 16>> &K_err
) {
    const int S13 = 13, N13 = S13 * S13 * S13 * S13;
    K_fine.assign((size_t)N13, {});
    K_err.assign((size_t)N13, {});
    auto idx13 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 6) * S13 + (d1 + 6)) * S13 + (d2 + 6)) * S13 + (d3 + 6);
    };
    if (mode == 0) {
        for (int mu = 0; mu < 4; ++mu) {
            K_fine[idx13(0, 0, 0, 0)][mu * 4 + mu] += 6.0;
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int dm[4] = {0, 0, 0, 0}; dm[nu] = +1;
                K_fine[idx13(dm[0], dm[1], dm[2], dm[3])][mu * 4 + mu] -= 1.0;
                dm[nu] = -1;
                K_fine[idx13(dm[0], dm[1], dm[2], dm[3])][mu * 4 + mu] -= 1.0;
                int a[4] = {0, 0, 0, 0}; a[mu] = +1; a[nu] = -1;
                K_fine[idx13(a[0], a[1], a[2], a[3])][mu * 4 + nu] -= 1.0;
                int b[4] = {0, 0, 0, 0}; b[mu] = +1;
                K_fine[idx13(b[0], b[1], b[2], b[3])][mu * 4 + nu] += 1.0;
                int c[4] = {0, 0, 0, 0}; c[nu] = -1;
                K_fine[idx13(c[0], c[1], c[2], c[3])][mu * 4 + nu] += 1.0;
                K_fine[idx13(0, 0, 0, 0)][mu * 4 + nu] -= 1.0;
            }
        }
        return;
    }
    const int64_t *tab = (mode == 1) ? F1_441_E7 : FS_441_E7;
    std::pair<int, int> pairs[21]; int pi = 0;
    for (int a = 0; a <= 5; ++a) for (int b = 0; b <= a; ++b) pairs[pi++] = {a, b};
    const int S11 = 11, N11 = S11 * S11 * S11 * S11;
    std::vector<int64_t> F01_int((size_t)N11, 0);
    auto idx11 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 5) * S11 + (d1 + 5)) * S11 + (d2 + 5)) * S11 + (d3 + 5);
    };
    for (int i1 = 0; i1 < 21; ++i1) {
        int a1 = pairs[i1].first, b1 = pairs[i1].second, n1 = (a1 != b1) ? 2 : 1;
        int p1a[2] = {a1, b1}, p1b[2] = {b1, a1};
        for (int i2 = 0; i2 < 21; ++i2) {
            int64_t v = tab[i1 * 21 + i2]; if (v == 0) continue;
            int a2 = pairs[i2].first, b2 = pairs[i2].second, n2 = (a2 != b2) ? 2 : 1;
            int p2a[2] = {a2, b2}, p2b[2] = {b2, a2};
            int64_t wi = v * (4 / (n1 * n2));
            for (int t1 = 0; t1 < n1; ++t1) for (int t2 = 0; t2 < n2; ++t2)
                for (int s0 = -1; s0 <= 1; s0 += 2) for (int s1 = -1; s1 <= 1; s1 += 2)
                for (int s2 = -1; s2 <= 1; s2 += 2) for (int s3 = -1; s3 <= 1; s3 += 2)
                    F01_int[idx11(s0 * p1a[t1], s1 * p1b[t1], s2 * p2a[t2], s3 * p2b[t2])] += wi;
        }
    }
    std::vector<std::array<int64_t, 16>> K_int((size_t)N13, std::array<int64_t, 16>{});
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = 0; nu < 4; ++nu) {
            if (nu == mu) continue;
            int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != mu && a != nu) ra[ri++] = a;
            for (int d0 = -5; d0 <= 5; ++d0) for (int d1 = -5; d1 <= 5; ++d1)
            for (int d2 = -5; d2 <= 5; ++d2) for (int d3 = -5; d3 <= 5; ++d3) {
                int64_t fv = F01_int[idx11(d0, d1, d2, d3)]; if (fv == 0) continue;
                int dd[4]; dd[mu] = d0; dd[nu] = d1; dd[ra[0]] = d2; dd[ra[1]] = d3;
                K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] += 2 * fv;
                dd[nu] += 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] -= fv;
                dd[nu] -= 2; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] -= fv;
                dd[nu] += 1;
                K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] -= fv;
                dd[mu] += 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] += fv;
                dd[nu] -= 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] -= fv;
                dd[mu] -= 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] += fv;
            }
        }
    const double inv_scale = 1.0 / 6.4e8;
    for (int i = 0; i < N13; ++i)
        for (int k = 0; k < 16; ++k) {
            if (K_int[i][k] == 0) continue;
            double v = (double)K_int[i][k] * inv_scale;
            K_fine[i][k] = v;
            K_err[i][k] = 4.0 * UNIT_ROUNDOFF * std::abs(v);
        }
}

// ---------------------------------------------------------------------------
// 2. EXPORT: Multi-Scale Optimal Balanced Tree T_* Certifier (J = 0, 1, inf)
// ---------------------------------------------------------------------------
struct OptAxial49Out {
    int status;
    int mode; // 0 = J=0 (K_0), 1 = J=1 (F1_441), 4 = J=inf (FS_441)
    int n_tree, n_free;
    int gribov_z2_killed;
    int max_intra_area, max_inter_area;
    int r_B, r_H, N_init, nnz_H_sparse;
    double kp_iso, kp_eff, tau_split;
    double h_sym_err, b_sym_err, b_max_imag, bloch_chk_err, K_gauge_inv_err;
    double H0_axial_linf_ub, H0_axial_bloch_lmin, H0_axial_bloch_lmax;
    double Hrem_0, Hrem_25;
    double a0_axial_rig_ub;
    double norm_B[2], norm_RR[2], norm_RL[2];
    double norm_BQ[2], norm_QB[2], norm_PQQ[2], norm_ImPQQ[2], norm_RRQT[2];
    double norm_BWoff[2], norm_BW1[2], norm_QBWoff[2], norm_QBW1[2], norm_RRWoff[2], norm_RRW1[2];
    double M0[2], MQ[2], MQl[2], MQQ[2], K1k[2];
    double M0_Woff[2], M0_W1[2], MQl_Woff[2], MQl_W1[2];
};

extern "C" int certify_opt_axial49_multistep(
    int mode, double kp_iso, double eta, int r_B, int N_init, double tau_split, int n_threads, OptAxial49Out *out
) {
    std::memset(out, 0, sizeof(*out));
    out->mode = mode; out->r_B = r_B; out->N_init = N_init;
    out->kp_iso = kp_iso; out->tau_split = tau_split;
    if ((mode != 0 && mode != 1 && mode != 4) || r_B < 2 || r_B > 7) { out->status = -1; return -1; }
    double s0_e = std::sqrt(1.0 + eta * eta);
    double kp_eff = kp_iso / s0_e;
    out->kp_eff = kp_eff;

    int is_tree[64], free_to_64[49], full_to_49[64];
    build_opt_balanced_tree(is_tree, free_to_64, full_to_49);
    int nt_cnt = 0; for (int i = 0; i < 64; ++i) nt_cnt += is_tree[i];
    out->n_tree = nt_cnt; out->n_free = 64 - nt_cnt;
    if (nt_cnt != 15) { out->status = -1; return -1; }

    // Exhaustively check ALL 2^15 - 1 = 32,767 nontrivial Z_2 odd-site assignments violate >= 1 tree link!
    int killed = 0;
    for (int mask = 1; mask < (1 << 15); ++mask) {
        int viol = 0;
        for (int b = 1; b < 16; ++b) {
            int mu = OPT_PARENT_DIR[b], p = b ^ (1 << mu);
            int sb = ((mask >> (b - 1)) & 1) ? -1 : +1;
            int sp = (p == 0) ? +1 : (((mask >> (p - 1)) & 1) ? -1 : +1);
            if (sp * sb != 1) viol++;
        }
        if (viol >= 1) killed++;
    }
    out->gribov_z2_killed = killed;

    // Exact plaquette tiling areas A_intra (17 internal free links) & A_inter (32 inter-cell free links)!
    int max_ia = 0, max_ea = 0;
    for (int b = 0; b < 16; ++b) {
        for (int mu = 0; mu < 4; ++mu) {
            if (((b >> mu) & 1) == 0) {
                if (is_tree[4 * b + mu]) continue;
                int v = b | (1 << mu);
                auto s1 = tree_path_dirs(b); s1.push_back(mu);
                auto s2 = tree_path_dirs(v);
                max_ia = std::max(max_ia, swap_dist(s1, s2));
            } else {
                auto sb = tree_path_dirs(b);
                auto so = tree_path_dirs(b ^ (1 << mu));
                int idx_mu = 0;
                std::vector<int> sb_tr;
                for (size_t i = 0; i < sb.size(); ++i) {
                    if (sb[i] == mu) idx_mu = (int)i;
                    else sb_tr.push_back(sb[i]);
                }
                int area = idx_mu + (int)sb_tr.size() + swap_dist(sb_tr, so);
                max_ea = std::max(max_ea, area);
            }
        }
    }
    out->max_intra_area = max_ia;
    out->max_inter_area = max_ea;

    // 1. Build SYM79 weights & Q49_arr on [-1, 1]^4
    double W_off64[64], W_164[64], W_off49[49], W_149[49];
    compute_sym79_weights(W_off64, W_164);
    for (int i = 0; i < 49; ++i) { W_off49[i] = W_off64[free_to_64[i]]; W_149[i] = W_164[free_to_64[i]]; }

    std::vector<std::array<double, 4 * 49>> Q49_arr(81);
    for (int i = 0; i < 81; ++i) Q49_arr[i].fill(0.0);
    for (int mu = 0; mu < 4; ++mu) {
        for (const auto &p : build_iso79_paths(mu)) {
            for (const auto &st : p.steps) {
                int z[4], b[4];
                for (int a = 0; a < 4; ++a) { z[a] = floor_div2(st.dx[a]); b[a] = st.dx[a] - 2 * z[a]; }
                int idx64 = 4 * (b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3)) + st.dir;
                int f49 = full_to_49[idx64];
                if (f49 >= 0) Q49_arr[shift3_idx(z[0], z[1], z[2], z[3])][mu * 49 + f49] += p.w * (double)st.sgn;
            }
        }
    }

    // 2. Build EXACT full real-space H49_full(z) on [-r_full, r_full]^4 (r_full = 1 for mode=0, 3 for mode=1,4)
    std::vector<std::array<double, 16>> K_fine, K_ferr;
    build_exact_K_fine(mode, K_fine, K_ferr);
    const int S13 = 13;
    auto idx13 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 6) * S13 + (d1 + 6)) * S13 + (d2 + 6)) * S13 + (d3 + 6);
    };
    const int r_full = (mode == 0) ? 1 : 3;
    const int r_H = (mode == 0) ? 1 : 3;
    out->r_H = r_H;
    const int S_full = 2 * r_full + 1;
    const int N_full = S_full * S_full * S_full * S_full;
    std::vector<double> H49_full((size_t)N_full * 2401, 0.0);
    std::vector<double> H49_ferr((size_t)N_full * 2401, 0.0);

    // 2a. Inject K_fine restricted to 49 free links
    for (int e1 = 0; e1 < 16; ++e1) {
        int b1[4] = {(e1 >> 0) & 1, (e1 >> 1) & 1, (e1 >> 2) & 1, (e1 >> 3) & 1};
        for (int d0 = -6; d0 <= 6; ++d0) for (int d1 = -6; d1 <= 6; ++d1)
        for (int d2 = -6; d2 <= 6; ++d2) for (int d3 = -6; d3 <= 6; ++d3) {
            int ii = idx13(d0, d1, d2, d3);
            const auto &kf = K_fine[ii]; const auto &ke = K_ferr[ii];
            bool any = false; for (int k = 0; k < 16; ++k) if (kf[k] != 0.0) { any = true; break; }
            if (!any) continue;
            int f2[4] = {b1[0] + d0, b1[1] + d1, b1[2] + d2, b1[3] + d3};
            int z[4], b2[4];
            for (int a = 0; a < 4; ++a) { z[a] = floor_div2(f2[a]); b2[a] = f2[a] - 2 * z[a]; }
            int e2 = b2[0] | (b2[1] << 1) | (b2[2] << 2) | (b2[3] << 3);
            int hi = box_idx(z[0], z[1], z[2], z[3], r_full);
            for (int mu = 0; mu < 4; ++mu) {
                int r49 = full_to_49[4 * e1 + mu]; if (r49 < 0) continue;
                for (int nu = 0; nu < 4; ++nu) {
                    int c49 = full_to_49[4 * e2 + nu]; if (c49 < 0) continue;
                    double v = kf[mu * 4 + nu];
                    if (v != 0.0) {
                        size_t off = (size_t)hi * 2401 + r49 * 49 + c49;
                        H49_full[off] += v;
                        H49_ferr[off] += ke[mu * 4 + nu];
                    }
                }
            }
        }
    }
    // 2b. Add exact kp_eff Q49^T Q49 (range <= 1) — ZERO odd-site gauge penalty (Delta_FP === 1)!
    double kp_err = 4.0 * UNIT_ROUNDOFF * kp_eff;
    for (int d10 = -1; d10 <= 1; ++d10) for (int d11 = -1; d11 <= 1; ++d11)
    for (int d12 = -1; d12 <= 1; ++d12) for (int d13 = -1; d13 <= 1; ++d13) {
        int s1 = shift3_idx(d10, d11, d12, d13);
        for (int d20 = -1; d20 <= 1; ++d20) for (int d21 = -1; d21 <= 1; ++d21)
        for (int d22 = -1; d22 <= 1; ++d22) for (int d23 = -1; d23 <= 1; ++d23) {
            int dz0 = d20 - d10, dz1 = d21 - d11, dz2 = d22 - d12, dz3 = d23 - d13;
            if (std::abs(dz0) > 1 || std::abs(dz1) > 1 || std::abs(dz2) > 1 || std::abs(dz3) > 1) continue;
            int s2 = shift3_idx(d20, d21, d22, d23);
            int hi = box_idx(dz0, dz1, dz2, dz3, r_full);
            for (int mu = 0; mu < 4; ++mu)
                for (int r = 0; r < 49; ++r) {
                    double q1 = Q49_arr[s1][mu * 49 + r]; if (q1 == 0.0) continue;
                    for (int c = 0; c < 49; ++c) {
                        double q2 = Q49_arr[s2][mu * 49 + c]; if (q2 == 0.0) continue;
                        double term = kp_eff * q1 * q2;
                        size_t off = (size_t)hi * 2401 + r * 49 + c;
                        H49_full[off] += term;
                        H49_ferr[off] += std::abs(term) * (8.0 * UNIT_ROUNDOFF) + kp_err * std::abs(q1 * q2);
                    }
                }
        }
    }

    // Symmetrize H49_full and compute exact ||H49||_{l^inf->l^inf}
    double h_sym = 0.0;
    for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
    for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
        int i1 = box_idx(z0, z1, z2, z3, r_full), i2 = box_idx(-z0, -z1, -z2, -z3, r_full);
        if (i1 > i2) continue;
        for (int r = 0; r < 49; ++r)
            for (int c = 0; c < 49; ++c) {
                double a = H49_full[(size_t)i1 * 2401 + r * 49 + c];
                double b = H49_full[(size_t)i2 * 2401 + c * 49 + r];
                h_sym = std::max(h_sym, std::abs(a - b));
                double m = 0.5 * (a + b);
                double e = std::max(H49_ferr[(size_t)i1 * 2401 + r * 49 + c], H49_ferr[(size_t)i2 * 2401 + c * 49 + r]) + 0.5 * std::abs(a - b);
                H49_full[(size_t)i1 * 2401 + r * 49 + c] = H49_full[(size_t)i2 * 2401 + c * 49 + r] = m;
                H49_ferr[(size_t)i1 * 2401 + r * 49 + c] = H49_ferr[(size_t)i2 * 2401 + c * 49 + r] = e;
            }
    }
    out->h_sym_err = h_sym;

    double linf_rows[49] = {};
    for (int z = 0; z < N_full; ++z)
        for (int r = 0; r < 49; ++r)
            for (int c = 0; c < 49; ++c)
                linf_rows[r] += std::abs(H49_full[(size_t)z * 2401 + r * 49 + c]) + H49_ferr[(size_t)z * 2401 + r * 49 + c];
    double h_linf = 0.0; for (int r = 0; r < 49; ++r) h_linf = std::max(h_linf, linf_rows[r]);
    out->H0_axial_linf_ub = h_linf * (1.0 + 1e-11);

    // Cross-check H49_full(q) & K_{J+1}^{axial49}(q) == K_{J+1}^{fullLG}(q) at test momentum q_t = (0.3, 0.7, 1.1, 1.7)
    {
        double qt[4] = {0.3, 0.7, 1.1, 1.7};
        cd H49_rs[49 * 49] = {};
        for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
        for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
            cd ph = std::exp(cd(0.0, qt[0]*z0 + qt[1]*z1 + qt[2]*z2 + qt[3]*z3));
            const double *Hm = &H49_full[(size_t)box_idx(z0, z1, z2, z3, r_full) * 2401];
            for (int k = 0; k < 2401; ++k) if (Hm[k] != 0.0) H49_rs[k] += Hm[k] * ph;
        }
        cd Q[4][64]; eval_Q_bloch_pt(qt, Q);
        cd H_al_nogf[64][64] = {}, H_al_lg[64][64] = {};
        cd g_arr[16][4];
        const int64_t *tab = (mode == 1) ? F1_441_E7 : FS_441_E7;
        for (int ell = 0; ell < 16; ++ell) {
            double k[4], s[4], cn[4][6];
            for (int a = 0; a < 4; ++a) {
                k[a] = 0.5 * qt[a] + (((ell >> a) & 1) ? PI : 0.0);
                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                double sk = std::sin(0.5 * k[a]); s[a] = 4.0 * sk * sk;
                for (int n = 0; n < 6; ++n) cn[a][n] = std::cos((double)n * k[a]);
            }
            double F[4][4] = {};
            if (mode == 0) { for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) F[i][j] = (i == j) ? 0.0 : 1.0; }
            else {
                for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
                    int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                    double p1[21], p2[21]; int ix = 0;
                    for (int a = 0; a <= 5; ++a) for (int b = 0; b <= a; ++b) {
                        if (a == b) { p1[ix] = cn[i][a]*cn[j][a]; p2[ix] = cn[ra[0]][a]*cn[ra[1]][a]; }
                        else { p1[ix] = 0.5*(cn[i][a]*cn[j][b]+cn[i][b]*cn[j][a]); p2[ix] = 0.5*(cn[ra[0]][a]*cn[ra[1]][b]+cn[ra[0]][b]*cn[ra[1]][a]); }
                        ix++;
                    }
                    double acc = 0.0;
                    for (int a = 0; a < 21; ++a) for (int b = 0; b < 21; ++b) acc += p1[a] * ((double)tab[a * 21 + b] * 1e-7) * p2[b];
                    F[i][j] = F[j][i] = acc;
                }
            }
            for (int i = 0; i < 4; ++i) {
                double da = 0.0;
                for (int j = 0; j < 4; ++j) if (j != i) {
                    H_al_nogf[4*ell+i][4*ell+j] = -g_arr[ell][i] * std::conj(g_arr[ell][j]) * F[i][j];
                    da += s[j] * F[i][j];
                }
                H_al_nogf[4*ell+i][4*ell+i] = cd(da, 0.0);
            }
        }
        for (int r = 0; r < 64; ++r) for (int c = 0; c < 64; ++c) {
            cd acc = H_al_nogf[r][c];
            for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
            H_al_nogf[r][c] = acc;
            int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
            double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
            H_al_lg[r][c] = acc + (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
        }
        cd U16[16][16];
        for (int b = 0; b < 16; ++b) for (int ell = 0; ell < 16; ++ell) {
            int dot = 0; double dq = 0.0;
            for (int a = 0; a < 4; ++a) { int ba = (b>>a)&1, la = (ell>>a)&1; dot += ba*la; dq += 0.5*(double)ba*qt[a]; }
            U16[b][ell] = 0.25 * ((dot & 1) ? -1.0 : 1.0) * std::exp(cd(0.0, -dq));
        }
        cd T[64][64] = {}, H64_ref[64][64] = {};
        for (int b1 = 0; b1 < 16; ++b1) for (int l2 = 0; l2 < 16; ++l2)
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                cd acc = 0.0; for (int l1 = 0; l1 < 16; ++l1) acc += std::conj(U16[b1][l1]) * H_al_nogf[4*l1+i][4*l2+j];
                T[4*b1+i][4*l2+j] = acc;
            }
        for (int b1 = 0; b1 < 16; ++b1) for (int b2 = 0; b2 < 16; ++b2)
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                cd acc = 0.0; for (int l2 = 0; l2 < 16; ++l2) acc += T[4*b1+i][4*l2+j] * U16[b2][l2];
                H64_ref[4*b1+i][4*b2+j] = acc;
            }
        double bchk = 0.0;
        for (int r = 0; r < 49; ++r) for (int c = 0; c < 49; ++c)
            bchk = std::max(bchk, std::abs(H49_rs[r * 49 + c] - H64_ref[free_to_64[r]][free_to_64[c]]));
        out->bloch_chk_err = bchk;

        // Check K_{J+1}^{axial49}(qt) == K_{J+1}^{fullLG}(qt)!
        cd Q49q[4][49] = {};
        for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
        for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
            cd ph = std::exp(cd(0.0, qt[0]*z0 + qt[1]*z1 + qt[2]*z2 + qt[3]*z3));
            int sz = shift3_idx(z0, z1, z2, z3);
            for (int mu = 0; mu < 4; ++mu) for (int k = 0; k < 49; ++k) Q49q[mu][k] += ph * Q49_arr[sz][mu * 49 + k];
        }
        std::vector<cd> H49inv(2401), H64inv(4096), ibuf;
        if (!invert_nxn(49, H49_rs, H49inv.data(), ibuf) || !invert_nxn(64, &H_al_lg[0][0], H64inv.data(), ibuf)) {
            out->status = -2; return -2;
        }
        double kerr = 0.0;
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            cd a49 = 0.0, a64 = 0.0;
            for (int r = 0; r < 49; ++r) for (int c = 0; c < 49; ++c) a49 += Q49q[i][r] * H49inv[r * 49 + c] * std::conj(Q49q[j][c]);
            for (int r = 0; r < 64; ++r) for (int c = 0; c < 64; ++c) a64 += Q[i][r] * H64inv[r * 64 + c] * std::conj(Q[j][c]);
            kerr = std::max(kerr, kp_eff * kp_eff * std::abs(a49 - a64));
        }
        out->K_gauge_inv_err = kerr;
    }

    // 3. Symmetric magnitude split H49_full = H_sparse (||z||<=r_H, |v|>=tau_split) + H_rem
    struct SpCol { int k; double v; double ev; };
    struct SpShiftGrp { int z0, z1, z2, z3; std::vector<SpCol> cols; };
    std::vector<std::vector<SpShiftGrp>> H_rows(49);
    double Hrem_rs[2][49] = {}, exp_m[2][16];
    const double ms[2] = {0.0, 0.25};
    for (int mi = 0; mi < 2; ++mi)
        for (int d = 0; d < 16; ++d) exp_m[mi][d] = std::exp(ms[mi] * (double)d) * (1.0 + 8.0 * UNIT_ROUNDOFF);
    int nnz_sp = 0;
    for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
    for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
        int d_inf = std::max(std::max(std::abs(z0), std::abs(z1)), std::max(std::abs(z2), std::abs(z3)));
        int hi = box_idx(z0, z1, z2, z3, r_full);
        const double *Hm = &H49_full[(size_t)hi * 2401], *He = &H49_ferr[(size_t)hi * 2401];
        for (int r = 0; r < 49; ++r) {
            std::vector<SpCol> grp;
            for (int c = 0; c < 49; ++c) {
                double v = Hm[r * 49 + c], ev = He[r * 49 + c];
                if (v == 0.0 && ev == 0.0) continue;
                bool keep = (d_inf <= r_H) && ((mode == 0) || (std::abs(v) >= tau_split));
                if (keep) { grp.push_back({c, v, ev}); nnz_sp++; }
                else { double ub = std::abs(v) + ev; for (int mi = 0; mi < 2; ++mi) Hrem_rs[mi][r] += ub * exp_m[mi][d_inf]; }
            }
            if (!grp.empty()) H_rows[r].push_back({z0, z1, z2, z3, std::move(grp)});
        }
    }
    out->nnz_H_sparse = nnz_sp;
    double hr0 = 0.0, hr25 = 0.0;
    for (int r = 0; r < 49; ++r) { hr0 = std::max(hr0, Hrem_rs[0][r]); hr25 = std::max(hr25, Hrem_rs[1][r]); }
    out->Hrem_0 = hr0 * (1.0 + 1e-11); out->Hrem_25 = hr25 * (1.0 + 1e-11);

    // 4. Compute B_real(y) on [-r_B, r_B]^4 via N_init^4 inverse DFT of H49_full(q)^{-1}
    const int S_B = 2 * r_B + 1, N_B = S_B * S_B * S_B * S_B;
    std::vector<cd> B_cmplx((size_t)N_B * 2401, cd(0.0, 0.0));
    int S_f = 2 * r_full + 1;
    std::vector<cd> ep_H((size_t)N_init * S_f), em_tab((size_t)N_init * S_B);
    for (int n = 0; n < N_init; ++n) {
        double q = 2.0 * PI * (double)n / (double)N_init;
        for (int z = -r_full; z <= r_full; ++z) ep_H[(size_t)n * S_f + (z + r_full)] = std::exp(cd(0.0, q * (double)z));
        for (int y = -r_B; y <= r_B; ++y) em_tab[(size_t)n * S_B + (y + r_B)] = std::exp(cd(0.0, -q * (double)y));
    }
    struct ZBlk { int z0, z1, z2, z3; const double *blk; };
    std::vector<ZBlk> H49_nz;
    for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
    for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
        const double *blk = &H49_full[(size_t)box_idx(z0, z1, z2, z3, r_full) * 2401];
        bool any = false; for (int k = 0; k < 2401; ++k) if (std::abs(blk[k]) > 1e-15) { any = true; break; }
        if (any) H49_nz.push_back({z0 + r_full, z1 + r_full, z2 + r_full, z3 + r_full, blk});
    }

    int nt = std::max(1, n_threads);
    std::atomic<int> next_n01(0), inv_fail(0);
    std::mutex acc_mtx;
    double bl_lmin = 1e30, bl_lmax = -1e30;
    auto worker_B = [&]() {
        std::vector<cd> local_B((size_t)N_B * 2401, cd(0.0, 0.0));
        std::vector<cd> mid_y3((size_t)N_init * S_B * 2401), mid_y23((size_t)S_B * S_B * 2401);
        std::vector<cd> H23((size_t)S_f * S_f * 2401), H3((size_t)S_f * 2401);
        std::vector<cd> Hq(2401), Hinv(2401), ibuf;
        double loc_lm = 1e30, loc_lM = -1e30;
        while (true) {
            int p01 = next_n01.fetch_add(1);
            if (p01 >= N_init * N_init) break;
            int n0 = p01 / N_init, n1 = p01 % N_init;
            // Pre-contract z0, z1 into H23[z2, z3] (huge speedup for r_full = 3!)
            std::fill(H23.begin(), H23.end(), cd(0.0, 0.0));
            for (const auto &zb : H49_nz) {
                cd ph01 = ep_H[(size_t)n0 * S_f + zb.z0] * ep_H[(size_t)n1 * S_f + zb.z1];
                cd *dst = &H23[((size_t)zb.z2 * S_f + zb.z3) * 2401];
                for (int k = 0; k < 2401; ++k) if (zb.blk[k] != 0.0) dst[k] += ph01 * zb.blk[k];
            }
            std::fill(mid_y3.begin(), mid_y3.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                std::fill(H3.begin(), H3.end(), cd(0.0, 0.0));
                for (int z2 = 0; z2 < S_f; ++z2) {
                    cd ph2 = ep_H[(size_t)n2 * S_f + z2];
                    for (int z3 = 0; z3 < S_f; ++z3) {
                        const cd *src = &H23[((size_t)z2 * S_f + z3) * 2401];
                        cd *dst = &H3[(size_t)z3 * 2401];
                        for (int k = 0; k < 2401; ++k) dst[k] += ph2 * src[k];
                    }
                }
                for (int n3 = 0; n3 < N_init; ++n3) {
                    std::fill(Hq.begin(), Hq.end(), cd(0.0, 0.0));
                    for (int z3 = 0; z3 < S_f; ++z3) {
                        cd ph3 = ep_H[(size_t)n3 * S_f + z3];
                        const cd *src = &H3[(size_t)z3 * 2401];
                        for (int k = 0; k < 2401; ++k) Hq[k] += ph3 * src[k];
                    }
                    if (!invert_nxn(49, Hq.data(), Hinv.data(), ibuf)) { inv_fail.store(1); return; }
                    int step = std::max(1, N_init / 4);
                    if ((n0 % step == 0) && (n1 % step == 0) && (n2 % step == 0) && (n3 % step == 0)) {
                        double lm, lM; eigh_nxn_minmax(49, Hq.data(), lm, lM);
                        loc_lm = std::min(loc_lm, lm); loc_lM = std::max(loc_lM, lM);
                    }
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        cd w3 = em_tab[(size_t)n3 * S_B + y3i];
                        cd *dst = &mid_y3[((size_t)n2 * S_B + y3i) * 2401];
                        for (int k = 0; k < 2401; ++k) dst[k] += w3 * Hinv[k];
                    }
                }
            }
            std::fill(mid_y23.begin(), mid_y23.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2)
                for (int y2i = 0; y2i < S_B; ++y2i) {
                    cd w2 = em_tab[(size_t)n2 * S_B + y2i];
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        const cd *src = &mid_y3[((size_t)n2 * S_B + y3i) * 2401];
                        cd *dst = &mid_y23[((size_t)y2i * S_B + y3i) * 2401];
                        for (int k = 0; k < 2401; ++k) dst[k] += w2 * src[k];
                    }
                }
            for (int y0i = 0; y0i < S_B; ++y0i) {
                cd w0 = em_tab[(size_t)n0 * S_B + y0i];
                for (int y1i = 0; y1i < S_B; ++y1i) {
                    cd w01 = w0 * em_tab[(size_t)n1 * S_B + y1i];
                    for (int y23 = 0; y23 < S_B * S_B; ++y23) {
                        const cd *src = &mid_y23[(size_t)y23 * 2401];
                        cd *dst = &local_B[(((size_t)y0i * S_B + y1i) * S_B * S_B + y23) * 2401];
                        for (int k = 0; k < 2401; ++k) dst[k] += w01 * src[k];
                    }
                }
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (size_t i = 0; i < B_cmplx.size(); ++i) B_cmplx[i] += local_B[i];
        bl_lmin = std::min(bl_lmin, loc_lm); bl_lmax = std::max(bl_lmax, loc_lM);
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_B);
    for (auto &th : ths) th.join();
    if (inv_fail.load()) { out->status = -2; return -2; }
    out->H0_axial_bloch_lmin = bl_lmin; out->H0_axial_bloch_lmax = bl_lmax;

    double invN4 = 1.0 / ((double)N_init * N_init * N_init * N_init);
    std::vector<double> B_real((size_t)N_B * 2401, 0.0);
    double max_im = 0.0;
    for (size_t i = 0; i < B_cmplx.size(); ++i) {
        cd v = B_cmplx[i] * invN4; B_real[i] = v.real(); max_im = std::max(max_im, std::abs(v.imag()));
    }
    out->b_max_imag = max_im;
    double b_sym = 0.0;
    for (int y0 = -r_B; y0 <= r_B; ++y0) for (int y1 = -r_B; y1 <= r_B; ++y1)
    for (int y2 = -r_B; y2 <= r_B; ++y2) for (int y3 = -r_B; y3 <= r_B; ++y3) {
        int i1 = box_idx(y0, y1, y2, y3, r_B), i2 = box_idx(-y0, -y1, -y2, -y3, r_B);
        if (i1 > i2) continue;
        for (int r = 0; r < 49; ++r) for (int c = 0; c < 49; ++c) {
            double a = B_real[(size_t)i1 * 2401 + r * 49 + c], b = B_real[(size_t)i2 * 2401 + c * 49 + r];
            b_sym = std::max(b_sym, std::abs(a - b));
            double m = 0.5 * (a + b);
            B_real[(size_t)i1 * 2401 + r * 49 + c] = B_real[(size_t)i2 * 2401 + c * 49 + r] = m;
        }
    }
    out->b_sym_err = b_sym;

    // 5. Coupled W_4(m) passes A, B, C, D + exact H_rem folding (matching Wave-193 audited mh4q_cert.cpp!)
    struct QTEnt { int z0, z1, z2, z3, k; double v; };
    std::vector<QTEnt> QT_cols[4];
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int sz = shift3_idx(-z0, -z1, -z2, -z3);
        for (int mu = 0; mu < 4; ++mu)
            for (int k = 0; k < 49; ++k) {
                double v = Q49_arr[sz][mu * 49 + k];
                if (v != 0.0) QT_cols[mu].push_back({z0, z1, z2, z3, k, v});
            }
    }

    const int r_BQ = r_B + 1, S_BQ = 2 * r_BQ + 1, N_BQ = S_BQ * S_BQ * S_BQ * S_BQ;
    std::vector<double> BQ_arr((size_t)N_BQ * 196, 0.0), BQ_err((size_t)N_BQ * 196, 0.0);
    double B_rs[2][49] = {}, BWoff_rs[2][49] = {}, BW1_rs[2][49] = {}, BQ_rs[2][49] = {};
    double QB_rs[2][4] = {}, QBWoff_rs[2][4] = {}, QBW1_rs[2][4] = {};
    std::atomic<int> next_yA(0);
    auto worker_A = [&]() {
        double lB[2][49] = {}, lBWoff[2][49] = {}, lBW1[2][49] = {}, lBQ[2][49] = {};
        double lQB[2][4] = {}, lQBWoff[2][4] = {}, lQBW1[2][4] = {};
        while (true) {
            int yi = next_yA.fetch_add(1); if (yi >= N_BQ) break;
            int tmp = yi, y3 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y2 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y1 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y0 = tmp - r_BQ;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            if (d_inf <= r_B) {
                const double *Bm = &B_real[(size_t)box_idx(y0, y1, y2, y3, r_B) * 2401];
                for (int r = 0; r < 49; ++r) {
                    double s = 0.0, sw = 0.0, s1 = 0.0;
                    for (int c = 0; c < 49; ++c) { double av = std::abs(Bm[r * 49 + c]); s += av; sw += av * W_off49[c]; s1 += av * W_149[c]; }
                    for (int mi = 0; mi < 2; ++mi) {
                        lB[mi][r] += s * exp_m[mi][d_inf]; lBWoff[mi][r] += sw * exp_m[mi][d_inf]; lBW1[mi][r] += s1 * exp_m[mi][d_inf];
                    }
                }
            }
            double *dst_v = &BQ_arr[(size_t)yi * 196], *dst_e = &BQ_err[(size_t)yi * 196];
            for (int mu = 0; mu < 4; ++mu) {
                double acc[49] = {}, ab[49] = {}; int cnt = 0;
                for (const auto &e : QT_cols[mu]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bm = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 2401];
                    double v = kp_eff * e.v, av = std::abs(v); cnt++;
                    for (int r = 0; r < 49; ++r) { double brk = Bm[r * 49 + e.k]; acc[r] += brk * v; ab[r] += std::abs(brk) * av; }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double qb_s = 0.0, qbw_s = 0.0, qb1_s = 0.0;
                for (int r = 0; r < 49; ++r) {
                    double err = gam * ab[r] + kp_err * (ab[r] / kp_eff);
                    double ub = std::abs(acc[r]) + err;
                    dst_v[r * 4 + mu] = acc[r]; dst_e[r * 4 + mu] = err;
                    for (int mi = 0; mi < 2; ++mi) lBQ[mi][r] += ub * exp_m[mi][d_inf];
                    qb_s += ub; qbw_s += ub * W_off49[r]; qb1_s += ub * W_149[r];
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lQB[mi][mu] += qb_s * exp_m[mi][d_inf]; lQBWoff[mi][mu] += qbw_s * exp_m[mi][d_inf]; lQBW1[mi][mu] += qb1_s * exp_m[mi][d_inf];
                }
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi) {
            for (int r = 0; r < 49; ++r) { B_rs[mi][r] += lB[mi][r]; BWoff_rs[mi][r] += lBWoff[mi][r]; BW1_rs[mi][r] += lBW1[mi][r]; BQ_rs[mi][r] += lBQ[mi][r]; }
            for (int mu = 0; mu < 4; ++mu) { QB_rs[mi][mu] += lQB[mi][mu]; QBWoff_rs[mi][mu] += lQBWoff[mi][mu]; QBW1_rs[mi][mu] += lQBW1[mi][mu]; }
        }
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_A); for (auto &th : ths) th.join();

    // Pass B: kp Q B Q^T
    const int r_QQ = r_B + 2, S_QQ = 2 * r_QQ + 1, N_QQ = S_QQ * S_QQ * S_QQ * S_QQ;
    double PQQ_rs[2][4] = {}, ImPQQ_rs[2][4] = {};
    for (int yi = 0; yi < N_QQ; ++yi) {
        int tmp = yi, y3 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
        int y2 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
        int y1 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
        int y0 = tmp - r_QQ;
        int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
        bool is_z = (d_inf == 0);
        for (int mu = 0; mu < 4; ++mu) {
            double acc[4] = {}, ab[4] = {}, perr[4] = {}; int cnt = 0;
            for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
            for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
                int u0 = y0 - z0, u1 = y1 - z1, u2 = y2 - z2, u3 = y3 - z3;
                if (std::abs(u0) > r_BQ || std::abs(u1) > r_BQ || std::abs(u2) > r_BQ || std::abs(u3) > r_BQ) continue;
                int sz = shift3_idx(z0, z1, z2, z3), qi = box_idx(u0, u1, u2, u3, r_BQ);
                const double *qv = &Q49_arr[sz][mu * 49], *bv = &BQ_arr[(size_t)qi * 196], *be = &BQ_err[(size_t)qi * 196];
                for (int r = 0; r < 49; ++r) {
                    if (qv[r] == 0.0) continue;
                    double aq = std::abs(qv[r]); cnt++;
                    for (int nu = 0; nu < 4; ++nu) {
                        acc[nu] += qv[r] * bv[r * 4 + nu]; ab[nu] += aq * std::abs(bv[r * 4 + nu]); perr[nu] += aq * be[r * 4 + nu];
                    }
                }
            }
            double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
            double sP = 0.0, sIm = 0.0;
            for (int nu = 0; nu < 4; ++nu) {
                double e0 = gam * ab[nu] + perr[nu];
                sP += std::abs(acc[nu]) + e0;
                double d_val = ((is_z && mu == nu) ? 1.0 : 0.0) - acc[nu];
                sIm += std::abs(d_val) + e0 + ((is_z && mu == nu) ? (2.0 * UNIT_ROUNDOFF) : 0.0);
            }
            for (int mi = 0; mi < 2; ++mi) { PQQ_rs[mi][mu] += sP * exp_m[mi][d_inf]; ImPQQ_rs[mi][mu] += sIm * exp_m[mi][d_inf]; }
        }
    }

    // Pass C: R_sp = I - H_sparse B + 1-step refined diagonal (B + B R_sp)(0)[r, r]
    const int r_R = r_B + r_H, S_R = 2 * r_R + 1, N_R = S_R * S_R * S_R * S_R;
    double RR_rs[2][49] = {}, RL_rs[2][49] = {}, RRWoff_rs[2][49] = {}, RRW1_rs[2][49] = {};
    double BR_diag[49] = {}, BR_diag_err[49] = {};
    std::atomic<int> next_yC(0);
    auto worker_C = [&]() {
        double lRR[2][49] = {}, lRL[2][49] = {}, lRRWoff[2][49] = {}, lRRW1[2][49] = {};
        double lBR[49] = {}, lBRe[49] = {};
        while (true) {
            int yi = next_yC.fetch_add(1); if (yi >= N_R) break;
            int tmp = yi, y3 = (tmp % S_R) - r_R; tmp /= S_R;
            int y2 = (tmp % S_R) - r_R; tmp /= S_R;
            int y1 = (tmp % S_R) - r_R; tmp /= S_R;
            int y0 = tmp - r_R;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_z = (d_inf == 0);
            double em0 = exp_m[0][d_inf], em1 = exp_m[1][d_inf];
            const double *Bm_my = (d_inf <= r_B) ? &B_real[(size_t)box_idx(-y0, -y1, -y2, -y3, r_B) * 2401] : nullptr;
            for (int r = 0; r < 49; ++r) {
                double row_acc[49] = {}, row_abs[49] = {}, row_herr[49] = {}; int cnt = 0;
                for (const auto &g : H_rows[r]) {
                    int u0 = y0 - g.z0, u1 = y1 - g.z1, u2 = y2 - g.z2, u3 = y3 - g.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bblk = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 2401];
                    for (const auto &e : g.cols) {
                        const double *Bk = Bblk + e.k * 49;
                        double v = e.v, ev = e.ev, av = std::abs(v); cnt++;
                        for (int c = 0; c < 49; ++c) {
                            double bc = Bk[c], abc = std::abs(bc);
                            row_acc[c] += v * bc; row_abs[c] += av * abc; row_herr[c] += ev * abc;
                        }
                    }
                }
                double gam = ((double)(cnt + 2) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 2) * UNIT_ROUNDOFF);
                double r_sum = 0.0, rw_sum = 0.0, r1_sum = 0.0;
                for (int c = 0; c < 49; ++c) {
                    double rv = ((is_z && r == c) ? 1.0 : 0.0) - row_acc[c];
                    double err = gam * (row_abs[c] + ((is_z && r == c) ? 1.0 : 0.0)) + row_herr[c];
                    double ub = std::abs(rv) + err;
                    r_sum += ub; rw_sum += ub * W_off49[c]; r1_sum += ub * W_149[c];
                    lRL[0][c] += ub * em0; lRL[1][c] += ub * em1;
                    if (Bm_my) {
                        double bcr = Bm_my[c * 49 + r];
                        lBR[c] += bcr * rv;
                        lBRe[c] += std::abs(bcr) * err + 4.0 * UNIT_ROUNDOFF * std::abs(bcr * rv);
                    }
                }
                lRR[0][r] += r_sum * em0; lRR[1][r] += r_sum * em1;
                lRRWoff[0][r] += rw_sum * em0; lRRWoff[1][r] += rw_sum * em1;
                lRRW1[0][r] += r1_sum * em0; lRRW1[1][r] += r1_sum * em1;
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi)
            for (int r = 0; r < 49; ++r) {
                RR_rs[mi][r] += lRR[mi][r]; RL_rs[mi][r] += lRL[mi][r];
                RRWoff_rs[mi][r] += lRRWoff[mi][r]; RRW1_rs[mi][r] += lRRW1[mi][r];
            }
        for (int r = 0; r < 49; ++r) { BR_diag[r] += lBR[r]; BR_diag_err[r] += lBRe[r]; }
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_C); for (auto &th : ths) th.join();

    // Pass D: R_sp Q^T = Q^T - H_sparse (B Q^T)
    const int r_RQ = r_BQ + r_H, S_RQ = 2 * r_RQ + 1, N_RQ = S_RQ * S_RQ * S_RQ * S_RQ;
    double RRQT_rs[2][49] = {};
    std::atomic<int> next_yD(0);
    auto worker_D = [&]() {
        double lQT[2][49] = {};
        while (true) {
            int yi = next_yD.fetch_add(1); if (yi >= N_RQ) break;
            int tmp = yi, y3 = (tmp % S_RQ) - r_RQ; tmp /= S_RQ;
            int y2 = (tmp % S_RQ) - r_RQ; tmp /= S_RQ;
            int y1 = (tmp % S_RQ) - r_RQ; tmp /= S_RQ;
            int y0 = tmp - r_RQ;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool in_Q = (d_inf <= 1);
            int smy = in_Q ? shift3_idx(-y0, -y1, -y2, -y3) : 0;
            for (int r = 0; r < 49; ++r) {
                double acc[4] = {}, ab[4] = {}, perr[4] = {}; int cnt = 0;
                for (const auto &g : H_rows[r]) {
                    int u0 = y0 - g.z0, u1 = y1 - g.z1, u2 = y2 - g.z2, u3 = y3 - g.z3;
                    if (std::abs(u0) > r_BQ || std::abs(u1) > r_BQ || std::abs(u2) > r_BQ || std::abs(u3) > r_BQ) continue;
                    int qi = box_idx(u0, u1, u2, u3, r_BQ);
                    const double *bv = &BQ_arr[(size_t)qi * 196], *be = &BQ_err[(size_t)qi * 196];
                    for (const auto &e : g.cols) {
                        double av = std::abs(e.v); cnt++;
                        for (int mu = 0; mu < 4; ++mu) {
                            acc[mu] += e.v * bv[e.k * 4 + mu];
                            ab[mu] += av * std::abs(bv[e.k * 4 + mu]);
                            perr[mu] += av * be[e.k * 4 + mu] + e.ev * std::abs(bv[e.k * 4 + mu]);
                        }
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double s_r = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    double qt_v = in_Q ? Q49_arr[smy][mu * 49 + r] : 0.0;
                    double rv = qt_v - acc[mu] / kp_eff;
                    double err = (gam * ab[mu] + perr[mu]) / kp_eff + 4.0 * UNIT_ROUNDOFF * std::abs(qt_v);
                    s_r += std::abs(rv) + err;
                }
                for (int mi = 0; mi < 2; ++mi) lQT[mi][r] += s_r * exp_m[mi][d_inf];
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi) for (int r = 0; r < 49; ++r) RRQT_rs[mi][r] += lQT[mi][r];
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_D); for (auto &th : ths) th.join();

    double padA = 1.0 + 4.0 * (double)N_BQ * UNIT_ROUNDOFF;
    double padB = 1.0 + 4.0 * (double)N_QQ * UNIT_ROUNDOFF;
    double padC = 1.0 + 4.0 * (double)N_R  * UNIT_ROUNDOFF;
    double padD = 1.0 + 4.0 * (double)N_RQ * UNIT_ROUNDOFF;
    auto max49 = [](const double a[49], double pad) { double m = 0.0; for (int i = 0; i < 49; ++i) m = std::max(m, a[i]); return m * pad; };
    auto max4  = [](const double a[4], double pad)  { double m = 0.0; for (int i = 0; i < 4; ++i)  m = std::max(m, a[i]); return m * pad; };
    double hrem[2] = {out->Hrem_0, out->Hrem_25};
    for (int mi = 0; mi < 2; ++mi) {
        out->norm_B[mi]      = max49(B_rs[mi], padA);
        out->norm_BWoff[mi]  = max49(BWoff_rs[mi], padA);
        out->norm_BW1[mi]    = max49(BW1_rs[mi], padA);
        out->norm_BQ[mi]     = max49(BQ_rs[mi], padA);
        out->norm_QB[mi]     = max4(QB_rs[mi], padA);
        out->norm_QBWoff[mi] = max4(QBWoff_rs[mi], padA);
        out->norm_QBW1[mi]   = max4(QBW1_rs[mi], padA);
        out->norm_PQQ[mi]    = max4(PQQ_rs[mi], padB);
        out->norm_ImPQQ[mi]  = max4(ImPQQ_rs[mi], padB);
        double hr = hrem[mi];
        out->norm_RR[mi]     = max49(RR_rs[mi], padC) + hr * out->norm_B[mi];
        out->norm_RL[mi]     = max49(RL_rs[mi], padC) + out->norm_B[mi] * hr;
        out->norm_RRQT[mi]   = max49(RRQT_rs[mi], padD) + hr * (out->norm_BQ[mi] / kp_eff);
        out->norm_RRWoff[mi] = max49(RRWoff_rs[mi], padC) + hr * out->norm_BWoff[mi];
        out->norm_RRW1[mi]   = max49(RRW1_rs[mi], padC) + hr * out->norm_BW1[mi];
        if (out->norm_RR[mi] < 1.0 && out->norm_RL[mi] < 1.0) {
            double iRR = 1.0 / (1.0 - out->norm_RR[mi]), iRL = 1.0 / (1.0 - out->norm_RL[mi]);
            out->M0[mi]       = out->norm_B[mi] * std::min(iRR, iRL);
            out->MQ[mi]       = out->norm_BQ[mi] * iRL;
            out->MQl[mi]      = out->norm_QB[mi] * iRR;
            double dQQ        = out->norm_QB[mi] * out->norm_RRQT[mi] * iRR;
            out->MQQ[mi]      = out->norm_PQQ[mi] + dQQ;
            out->K1k[mi]      = out->norm_ImPQQ[mi] + dQQ;
            out->M0_Woff[mi]  = out->norm_BWoff[mi] * iRL;
            out->M0_W1[mi]    = out->norm_BW1[mi] * iRL;
            out->MQl_Woff[mi] = out->norm_QBWoff[mi] + out->norm_QB[mi] * out->norm_RRWoff[mi] * iRR;
            out->MQl_W1[mi]   = out->norm_QBW1[mi] + out->norm_QB[mi] * out->norm_RRW1[mi] * iRR;
        } else {
            out->M0[mi] = out->MQ[mi] = out->MQl[mi] = out->MQQ[mi] = out->K1k[mi] = 1e30;
            out->M0_Woff[mi] = out->M0_W1[mi] = out->MQl_Woff[mi] = out->MQl_W1[mi] = 1e30;
        }
    }
    int bi0 = box_idx(0, 0, 0, 0, r_B);
    double br_d = 0.0;
    for (int r = 0; r < 49; ++r) br_d = std::max(br_d, B_real[(size_t)bi0 * 2401 + r * 49 + r] + BR_diag[r] + BR_diag_err[r]);
    // Account for H_rem in the 1st-order diagonal correction B * (-H_rem B) plus ||B|| * ||RR||^2 / (1 - ||RR||)!
    if (out->norm_RR[0] < 1.0)
        out->a0_axial_rig_ub = br_d * (1.0 + 1e-11) + out->norm_B[0] * out->Hrem_0 * out->norm_B[0]
                             + out->norm_B[0] * out->norm_RR[0] * out->norm_RR[0] / (1.0 - out->norm_RR[0]);
    else
        out->a0_axial_rig_ub = 1e30;

    out->status = 0;
    return 0;
}

#ifdef MH4T_STANDALONE
int main() {
    OptAxial49Out o0, o4;
    int rc0 = certify_opt_axial49_multistep(0, 12.015, 0.05, 4, 8, 0.0, 4, &o0);
    int rc4 = certify_opt_axial49_multistep(4, 12.015, 0.05, 4, 8, 5.0e-5, 4, &o4);
    printf("UBSAN J=0  : rc=%d tree=%d/%d grib=%d areas=(%d,%d) linf=%.4f bloch=[%.5f,%.4f] bchk=%.2e K_err=%.2e M0=[%.4f,%.4f] RR=[%.4f,%.4f] a0=%.4f\n",
           rc0, o0.n_tree, o0.n_free, o0.gribov_z2_killed, o0.max_intra_area, o0.max_inter_area,
           o0.H0_axial_linf_ub, o0.H0_axial_bloch_lmin, o0.H0_axial_bloch_lmax, o0.bloch_chk_err, o0.K_gauge_inv_err,
           o0.M0[0], o0.M0[1], o0.norm_RR[0], o0.norm_RR[1], o0.a0_axial_rig_ub);
    printf("UBSAN J=inf: rc=%d Hrem=[%.4f,%.4f] linf=%.4f bloch=[%.5f,%.4f] bchk=%.2e K_err=%.2e M0=[%.4f,%.4f] RR=[%.4f,%.4f] a0=%.4f\n",
           rc4, o4.Hrem_0, o4.Hrem_25, o4.H0_axial_linf_ub, o4.H0_axial_bloch_lmin, o4.H0_axial_bloch_lmax,
           o4.bloch_chk_err, o4.K_gauge_inv_err, o4.M0[0], o4.M0[1], o4.norm_RR[0], o4.norm_RR[1], o4.a0_axial_rig_ub);
    if (rc0 != 0 || rc4 != 0) return 1;
    if (o0.n_tree != 15 || o0.n_free != 49 || o0.gribov_z2_killed != 32767) return 2;
    if (o0.max_intra_area != 4 || o0.max_inter_area != 7) return 3;
    if (o0.bloch_chk_err > 1e-11 || o0.K_gauge_inv_err > 1e-11 || o4.bloch_chk_err > 1e-11 || o4.K_gauge_inv_err > 1e-11) return 4;
    printf("MH4T_UBSAN_OK=1\n");
    return 0;
}
#endif
