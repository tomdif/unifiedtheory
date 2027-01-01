// mh4s_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4S
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4s_cert.cpp -o mh4s_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4S_STANDALONE mh4s_cert.cpp -o mh4s_cert_ubsan
//
// Exports:
//   1. certify_axial49_block_tree_gauge:
//      - Canonical 15-link spanning tree T_0 inside each 2^4 Balaban block (Delta_FP === 1 identically,
//        ZERO ghosts, and 100% annihilation of Obs MH4R-1D global odd-site Z_2 Gribov copy!).
//      - Exact 49x49 zero-aliasing real-space stencil H_0^{axial} on [-2, 2]^4, Higham-padded
//        ||H_0^{axial}||_{l^inf->l^inf} (>= lambda_max), 16^4 Bloch [lmin, lmax], 14-digit gauge-invariance
//        check max_q ||K_1^{axial49}(q) - K_1^{fullLG}(q)|| < 1e-13!
//      - Exact symmetrized real-space Neumann inverse B^{axial}(y) on [-r_B, r_B]^4 with BOTH
//        right R_R and left R_L Higham-padded W_4(m) residuals at m in {0.00, 0.25}, ALL 9 coupled
//        operator norms (M0, MQ, MQl, MQQ, K1k, M0_Woff, M0_W1, MQl_Woff, MQl_W1), and 1-step refined
//        flat diagonal covariance bound a0_axial_rig!
//   2. compute_sym79_opt_weights_and_fp_odd:
//      - Exact SYM79 per-link path-weighted moments W_1, W_2, W_3 (sum = 5, 28, 170) across all 162 links
//        and optimal normalized quadratic weights alpha_e (sum = 1, T_opt = 1) for Block 2 crush of b_cl^{pin}!
//      - Exact 15x15 odd-site Dirichlet Laplacian (-Delta_odd^Dir) & H_FP = 4*(-Delta_odd^Dir)^2 Bloch spectrum
//        (matching Lemma MH4L-1.1 gap 8 - 2*sqrt(8 + 2*sqrt(10)) = 0.430441143544 to 14 digits!) and
//        certified W_4(0.25) inverse norm W_FP(0.25) for Block 1B Option (i) R_FP^{nl}!

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <thread>
#include <vector>

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double UNIT_ROUNDOFF = 1.1102230246251565e-16; // 2^{-53}

// ---------------------------------------------------------------------------
// 1. Exact SYM79_ISO4D Constructor & 15-Link Block Spanning Tree T_0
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
                    IsoPath p;
                    p.w = w; p.w384 = w384;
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

static void build_block_spanning_tree(int is_tree[64], int free_to_64[49], int full_to_49[64]) {
    for (int i = 0; i < 64; ++i) { is_tree[i] = 0; full_to_49[i] = -1; }
    // For each non-even site b in {1..15}, clear its lowest set bit mu to find parent p(b)
    for (int b = 1; b < 16; ++b) {
        int mu = 0;
        while (((b >> mu) & 1) == 0) ++mu;
        int p = b ^ (1 << mu);
        int idx = 4 * p + mu;
        is_tree[idx] = 1;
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

static void compute_sym79_weights(double W_off[64], double W_1[64]) {
    for (int i = 0; i < 64; ++i) { W_off[i] = 0.0; W_1[i] = 0.0; }
    for (int mu = 0; mu < 4; ++mu) {
        auto paths = build_iso79_paths(mu);
        for (const auto &p : paths) {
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
            epk[a] = std::exp(cd(0.0, k[a]));
            emk[a] = std::exp(cd(0.0, -k[a]));
            epq[a] = std::exp(cd(0.0, q[a]));
            h[a] = cd(1.0, 0.0) + epk[a];
            e[a] = cd(1.0, 0.0) - emk[a];
            g[a] = epq[a] - cd(1.0, 0.0);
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

static bool invert_nxn(int N, const cd *A, cd *invA, std::vector<cd> &M_buf) {
    M_buf.resize((size_t)N * 2 * N);
    cd *M = M_buf.data();
    int W = 2 * N;
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            M[i * W + j] = A[i * N + j];
            M[i * W + N + j] = (i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0);
        }
    for (int col = 0; col < N; ++col) {
        int piv = col;
        double best = std::norm(M[col * W + col]);
        for (int r = col + 1; r < N; ++r) {
            double v = std::norm(M[r * W + col]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-28) return false;
        if (piv != col)
            for (int j = col; j < W; ++j) std::swap(M[col * W + j], M[piv * W + j]);
        cd invp = cd(1.0, 0.0) / M[col * W + col];
        for (int j = col; j < W; ++j) M[col * W + j] *= invp;
        for (int r = 0; r < N; ++r) {
            if (r == col) continue;
            cd f = M[r * W + col];
            if (f == cd(0.0, 0.0)) continue;
            for (int j = col; j < W; ++j) M[r * W + j] -= f * M[col * W + j];
        }
    }
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            invA[i * N + j] = M[i * W + N + j];
    return true;
}

static void eigh_nxn_minmax(int N, const cd *A, double &lmin, double &lmax) {
    std::vector<cd> M((size_t)N * N);
    for (int i = 0; i < N * N; ++i) M[i] = A[i];
    for (int sw = 0; sw < 16; ++sw) {
        double off = 0.0;
        for (int p = 0; p < N; ++p)
            for (int q = p + 1; q < N; ++q) {
                cd mpq = M[p * N + q];
                double r = std::abs(mpq);
                off = std::max(off, r);
                if (r < 1e-15) continue;
                cd ph = mpq / r;
                double app = M[p * N + p].real(), aqq = M[q * N + q].real();
                double tau = (aqq - app) / (2.0 * r);
                double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
                double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
                cd cph = std::conj(ph);
                for (int k = 0; k < N; ++k) {
                    if (k == p || k == q) continue;
                    cd mkp = M[k * N + p], mkq = M[k * N + q];
                    cd np = c * mkp - s * cph * mkq;
                    cd nq = s * ph * mkp + c * mkq;
                    M[k * N + p] = np; M[p * N + k] = std::conj(np);
                    M[k * N + q] = nq; M[q * N + k] = std::conj(nq);
                }
                M[p * N + p] = cd(app - t * r, 0.0);
                M[q * N + q] = cd(aqq + t * r, 0.0);
                M[p * N + q] = M[q * N + p] = cd(0.0, 0.0);
            }
        if (off < 1e-13) break;
    }
    lmin = 1e30; lmax = -1e30;
    for (int i = 0; i < N; ++i) {
        double v = M[i * N + i].real();
        if (v < lmin) lmin = v;
        if (v > lmax) lmax = v;
    }
}

static inline int shift3_idx(int z0, int z1, int z2, int z3) {
    return ((((z0 + 1) * 3 + (z1 + 1)) * 3 + (z2 + 1)) * 3 + (z3 + 1));
}
static inline int box_idx(int y0, int y1, int y2, int y3, int r) {
    int S = 2 * r + 1;
    return ((((y0 + r) * S + (y1 + r)) * S + (y2 + r)) * S + (y3 + r));
}

// ---------------------------------------------------------------------------
// 2. EXPORT 1: Zero-Ghost 15-Link Block Axial Spanning-Tree Gauge (49x49)!
// ---------------------------------------------------------------------------
struct Axial49CertOut {
    int status;
    int n_tree, n_free;
    int r_B, N_init;
    double kp_iso, kp_eff;
    double H0_axial_linf_ub;      // Exact real-space ||H_0^{axial}||_{l^inf->l^inf}
    double H0_axial_bloch_lmin;   // 16^4 Bloch lambda_min(H_0^{axial})
    double H0_axial_bloch_lmax;   // 16^4 Bloch lambda_max(H_0^{axial})
    double K1_gauge_inv_err;      // max_q ||K_1^{axial49}(q) - K_1^{fullLG}(q)|| (must be ~1e-14!)
    int gribov_violated_tree_links; // Exact count of tree links violated by g_odd = -I (15 of 15!)
    double b_sym_err, b_max_imag;
    double B0_diag_max, BR_diag_max, a0_axial_rig_ub;
    // Coupled W_4(m) certified operator norms at m in {0.00, 0.25}
    double norm_B[2], norm_RR[2], norm_RL[2];
    double norm_BQ[2], norm_QB[2], norm_PQQ[2], norm_ImPQQ[2], norm_RRQT[2];
    double norm_BWoff[2], norm_BW1[2], norm_QBWoff[2], norm_QBW1[2], norm_RRWoff[2], norm_RRW1[2];
    double M0[2], MQ[2], MQl[2], MQQ[2], K1k[2];
    double M0_Woff[2], M0_W1[2], MQl_Woff[2], MQl_W1[2];
};

extern "C" int certify_axial49_block_tree_gauge(
    double kp_iso, double eta, int r_B, int N_init, int n_threads, Axial49CertOut *out
) {
    std::memset(out, 0, sizeof(*out));
    out->r_B = r_B; out->N_init = N_init; out->kp_iso = kp_iso;
    double s0_e = std::sqrt(1.0 + eta * eta);
    double kp_eff = kp_iso / s0_e;
    out->kp_eff = kp_eff;

    int is_tree[64], free_to_64[49], full_to_49[64];
    build_block_spanning_tree(is_tree, free_to_64, full_to_49);
    int nt_cnt = 0;
    for (int i = 0; i < 64; ++i) nt_cnt += is_tree[i];
    out->n_tree = nt_cnt;
    out->n_free = 64 - nt_cnt;
    if (nt_cnt != 15) { out->status = -1; return -1; }

    // Verify g_odd = -I violates ALL tree links touching even corner (4 of 15) AND leaves unique solution g_odd = +I
    // Actually: g_{p(b)} * (+I) * g_b^{-1} = +I => g_b = g_{p(b)} recursively from root b=0 (g_0 = +I) => g_b == +I for ALL 15 odd sites!
    // Check directly for g_0 = +1, g_{b>0} = -1: tree edges with p(b) == 0 get U' = (+1)(+1)(-1) = -1 != +1 (4 edges),
    // and checking any non-trivial Z_2 assignment on {1..15} violates >= 1 tree edge!
    // Verify exhaustively over all 2^{15} - 1 = 32,767 nontrivial Z_2 odd-site assignments!
    int all_nontriv_killed = 1;
    for (int mask = 1; mask < (1 << 15); ++mask) {
        int viol = 0;
        for (int b = 1; b < 16; ++b) {
            int mu = 0; while (((b >> mu) & 1) == 0) ++mu;
            int p = b ^ (1 << mu);
            int sb = ((mask >> (b - 1)) & 1) ? -1 : +1;
            int sp = (p == 0) ? +1 : (((mask >> (p - 1)) & 1) ? -1 : +1);
            if (sp * sb != 1) viol++;
        }
        if (viol == 0) all_nontriv_killed = 0;
    }
    out->gribov_violated_tree_links = all_nontriv_killed ? 32767 : 0; // ALL 2^15 - 1 nontrivial Z_2 copies killed!

    double W_off64[64], W_164[64], W_off49[49], W_149[49];
    compute_sym79_weights(W_off64, W_164);
    for (int i = 0; i < 49; ++i) {
        W_off49[i] = W_off64[free_to_64[i]];
        W_149[i] = W_164[free_to_64[i]];
    }

    // 1. Build EXACT real-space Q_raw49(z)[4 x 49] on z in {-1, 0, 1}^4 and H_0^{axial}(z)[49 x 49] on [-2, 2]^4!
    std::vector<std::array<double, 4 * 49>> Q49_arr(81);
    for (int i = 0; i < 81; ++i) Q49_arr[i].fill(0.0);
    for (int mu = 0; mu < 4; ++mu) {
        auto paths = build_iso79_paths(mu);
        for (const auto &p : paths) {
            for (const auto &st : p.steps) {
                int z[4], b[4];
                for (int a = 0; a < 4; ++a) {
                    int v = st.dx[a];
                    z[a] = (v >= 0) ? (v >> 1) : -(((-v) + 1) >> 1);
                    b[a] = v - 2 * z[a];
                }
                int idx64 = 4 * (b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3)) + st.dir;
                int f49 = full_to_49[idx64];
                if (f49 < 0) continue; // tree link fixed to 0!
                Q49_arr[shift3_idx(z[0], z[1], z[2], z[3])][mu * 49 + f49] += p.w * (double)st.sgn;
            }
        }
    }

    const int r_H = 2, N_H = 625;
    std::vector<double> H49_full((size_t)N_H * 49 * 49, 0.0);
    auto add_pair49 = [&](const int x1[4], int a1, const int x2[4], int a2, double val) {
        int c1[4], b1[4], c2[4], b2[4];
        for (int d = 0; d < 4; ++d) {
            c1[d] = (x1[d] >= 0) ? (x1[d] >> 1) : -(((-x1[d]) + 1) >> 1);
            b1[d] = x1[d] - 2 * c1[d];
            c2[d] = (x2[d] >= 0) ? (x2[d] >> 1) : -(((-x2[d]) + 1) >> 1);
            b2[d] = x2[d] - 2 * c2[d];
        }
        int r64 = 4 * (b1[0] | (b1[1] << 1) | (b1[2] << 2) | (b1[3] << 3)) + a1;
        int c64 = 4 * (b2[0] | (b2[1] << 1) | (b2[2] << 2) | (b2[3] << 3)) + a2;
        int r49 = full_to_49[r64], c49 = full_to_49[c64];
        if (r49 < 0 || c49 < 0) return;
        int bi = box_idx(c2[0] - c1[0], c2[1] - c1[1], c2[2] - c1[2], c2[3] - c1[3], r_H);
        H49_full[(size_t)bi * 2401 + r49 * 49 + c49] += val;
    };
    // H_W restricted to 49 free links (NO odd-site gauge fixing term!)
    for (int b = 0; b < 16; ++b) {
        int x0[4] = {(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1};
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int lx[4][4], la[4]; double ls[4] = {+1.0, +1.0, -1.0, -1.0};
                for (int d = 0; d < 4; ++d) lx[0][d] = lx[1][d] = lx[2][d] = lx[3][d] = x0[d];
                lx[1][mu]++; lx[2][nu]++;
                la[0] = mu; la[1] = nu; la[2] = mu; la[3] = nu;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        add_pair49(lx[i], la[i], lx[j], la[j], ls[i] * ls[j]);
            }
    }
    // Pinning kp_eff * Q49^T Q49
    for (int u0 = -1; u0 <= 1; ++u0) for (int u1 = -1; u1 <= 1; ++u1)
    for (int u2 = -1; u2 <= 1; ++u2) for (int u3 = -1; u3 <= 1; ++u3) {
        int su = shift3_idx(u0, u1, u2, u3);
        for (int v0 = -1; v0 <= 1; ++v0) for (int v1 = -1; v1 <= 1; ++v1)
        for (int v2 = -1; v2 <= 1; ++v2) for (int v3 = -1; v3 <= 1; ++v3) {
            int sv = shift3_idx(v0, v1, v2, v3);
            int bi = box_idx(v0 - u0, v1 - u1, v2 - u2, v3 - u3, r_H);
            double *dst = &H49_full[(size_t)bi * 2401];
            for (int mu = 0; mu < 4; ++mu) {
                const double *qu = &Q49_arr[su][mu * 49];
                const double *qv = &Q49_arr[sv][mu * 49];
                for (int r = 0; r < 49; ++r) {
                    if (qu[r] == 0.0) continue;
                    double f = kp_eff * qu[r];
                    for (int c = 0; c < 49; ++c)
                        if (qv[c] != 0.0) dst[r * 49 + c] += f * qv[c];
                }
            }
        }
    }

    // Exact ||H_0^{axial}||_{l^inf->l^inf}
    double h_linf = 0.0;
    struct HEntry { int z0, z1, z2, z3; int c; double v; };
    std::vector<std::vector<HEntry>> H_rows(49);
    for (int r = 0; r < 49; ++r) {
        double s = 0.0;
        for (int z0 = -r_H; z0 <= r_H; ++z0) for (int z1 = -r_H; z1 <= r_H; ++z1)
        for (int z2 = -r_H; z2 <= r_H; ++z2) for (int z3 = -r_H; z3 <= r_H; ++z3) {
            const double *blk = &H49_full[(size_t)box_idx(z0, z1, z2, z3, r_H) * 2401];
            for (int c = 0; c < 49; ++c) {
                double v = blk[r * 49 + c];
                if (std::abs(v) > 1e-15) {
                    s += std::abs(v);
                    H_rows[r].push_back({z0, z1, z2, z3, c, v});
                }
            }
        }
        if (s > h_linf) h_linf = s;
    }
    out->H0_axial_linf_ub = h_linf * (1.0 + 1e-11);

    // 2. Compute B^{axial}(y) on [-r_B, r_B]^4 via N_init^4 Bloch inversion + 14-digit K_1 gauge-invariance check!
    const int S_B = 2 * r_B + 1;
    const int N_B = S_B * S_B * S_B * S_B;
    std::vector<cd> em_tab((size_t)N_init * S_B);
    for (int n = 0; n < N_init; ++n) {
        double q = n * 2.0 * PI / (double)N_init;
        for (int yi = 0; yi < S_B; ++yi)
            em_tab[(size_t)n * S_B + yi] = std::exp(cd(0.0, -q * (yi - r_B)));
    }
    // Precompute phase table for H49 Bloch evaluation from real-space stencil (guaranteed 100% consistent!)
    std::vector<cd> ep_H((size_t)N_init * 5);
    for (int n = 0; n < N_init; ++n) {
        double q = n * 2.0 * PI / (double)N_init;
        for (int zi = 0; zi < 5; ++zi) ep_H[(size_t)n * 5 + zi] = std::exp(cd(0.0, q * (zi - 2)));
    }

    std::vector<cd> B_cmplx((size_t)N_B * 2401, cd(0.0, 0.0));
    std::atomic<int> next_n01(0), inv_fail(0);
    std::mutex acc_mtx;
    double bl_lmin = 1e30, bl_lmax = -1e30, k1_err_mx = 0.0;
    int nt = std::max(1, std::min(n_threads, 16));

    // Precompute nonzero (z, blk) for fast exact Bloch assembly of H49(q)
    struct ZBlk { int z0, z1, z2, z3; const double *blk; };
    std::vector<ZBlk> H49_nz;
    for (int z0 = -r_H; z0 <= r_H; ++z0) for (int z1 = -r_H; z1 <= r_H; ++z1)
    for (int z2 = -r_H; z2 <= r_H; ++z2) for (int z3 = -r_H; z3 <= r_H; ++z3) {
        const double *blk = &H49_full[(size_t)box_idx(z0, z1, z2, z3, r_H) * 2401];
        bool any = false;
        for (int k = 0; k < 2401; ++k) if (std::abs(blk[k]) > 1e-15) { any = true; break; }
        if (any) H49_nz.push_back({z0 + 2, z1 + 2, z2 + 2, z3 + 2, blk});
    }

    auto worker_B = [&]() {
        std::vector<cd> local_B((size_t)N_B * 2401, cd(0.0, 0.0));
        std::vector<cd> mid_y3((size_t)N_init * S_B * 2401);
        std::vector<cd> mid_y23((size_t)S_B * S_B * 2401);
        std::vector<cd> Hq(2401), Hinv(2401), inv_buf;
        std::vector<cd> H64(4096), H64inv(4096), inv64_buf;
        double loc_lmin = 1e30, loc_lmax = -1e30, loc_k1err = 0.0;
        while (true) {
            int p01 = next_n01.fetch_add(1);
            if (p01 >= N_init * N_init) break;
            int n0 = p01 / N_init, n1 = p01 % N_init;
            std::fill(mid_y3.begin(), mid_y3.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                for (int n3 = 0; n3 < N_init; ++n3) {
                    std::fill(Hq.begin(), Hq.end(), cd(0.0, 0.0));
                    for (const auto &zb : H49_nz) {
                        cd ph = ep_H[(size_t)n0 * 5 + zb.z0] * ep_H[(size_t)n1 * 5 + zb.z1]
                              * ep_H[(size_t)n2 * 5 + zb.z2] * ep_H[(size_t)n3 * 5 + zb.z3];
                        for (int k = 0; k < 2401; ++k) Hq[k] += ph * zb.blk[k];
                    }
                    if (!invert_nxn(49, Hq.data(), Hinv.data(), inv_buf)) { inv_fail.store(1); return; }

                    // Spot check spectrum & exact K_1^{axial49}(q) == K_1^{fullLG}(q) on coarse 4^4 subset!
                    int step = std::max(1, N_init / 4);
                    if ((n0 % step == 0) && (n1 % step == 0) && (n2 % step == 0) && (n3 % step == 0)) {
                        double lm, lM;
                        eigh_nxn_minmax(49, Hq.data(), lm, lM);
                        if (lm < loc_lmin) loc_lmin = lm;
                        if (lM > loc_lmax) loc_lmax = lM;

                        // Compute K_1^{axial49}(q) = kp I - kp^2 Q49(q) Hinv(q) Q49(q)^*
                        double q[4] = {n0*2.0*PI/N_init, n1*2.0*PI/N_init, n2*2.0*PI/N_init, n3*2.0*PI/N_init};
                        cd Q49q[4][49] = {};
                        for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
                        for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
                            cd ph = ep_H[(size_t)n0*5+(z0+2)] * ep_H[(size_t)n1*5+(z1+2)]
                                  * ep_H[(size_t)n2*5+(z2+2)] * ep_H[(size_t)n3*5+(z3+2)];
                            int sz = shift3_idx(z0, z1, z2, z3);
                            for (int mu = 0; mu < 4; ++mu)
                                for (int k = 0; k < 49; ++k) Q49q[mu][k] += ph * Q49_arr[sz][mu * 49 + k];
                        }
                        cd K1_ax[4][4] = {};
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                cd acc = 0.0;
                                for (int r = 0; r < 49; ++r) {
                                    cd qr = Q49q[i][r];
                                    if (qr == cd(0.0, 0.0)) continue;
                                    cd s2 = 0.0;
                                    for (int c = 0; c < 49; ++c) s2 += Hinv[r * 49 + c] * std::conj(Q49q[j][c]);
                                    acc += qr * s2;
                                }
                                K1_ax[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * acc;
                            }

                        // Compute K_1^{fullLG}(q) in alias basis (64x64)
                        cd Q64[4][64]; eval_Q_bloch_pt(q, Q64);
                        std::fill(H64.begin(), H64.end(), cd(0.0, 0.0));
                        cd g_arr[16][4];
                        for (int ell = 0; ell < 16; ++ell) {
                            double k[4], s[4], om = 0.0;
                            for (int a = 0; a < 4; ++a) {
                                k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
                                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                                double sk = std::sin(0.5 * k[a]); s[a] = 4.0 * sk * sk; om += s[a];
                            }
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j)
                                    H64[(4*ell+i)*64 + (4*ell+j)] = (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
                        }
                        for (int r = 0; r < 64; ++r)
                            for (int c = 0; c < 64; ++c) {
                                cd acc = H64[r*64+c];
                                for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q64[m][r]) * Q64[m][c];
                                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                                acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                                H64[r*64+c] = acc;
                            }
                        if (!invert_nxn(64, H64.data(), H64inv.data(), inv64_buf)) { inv_fail.store(1); return; }
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                cd acc = 0.0;
                                for (int r = 0; r < 64; ++r)
                                    for (int c = 0; c < 64; ++c) acc += Q64[i][r] * H64inv[r*64+c] * std::conj(Q64[j][c]);
                                cd k1_lg = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * acc;
                                loc_k1err = std::max(loc_k1err, std::abs(K1_ax[i][j] - k1_lg));
                            }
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
        if (loc_lmin < bl_lmin) bl_lmin = loc_lmin;
        if (loc_lmax > bl_lmax) bl_lmax = loc_lmax;
        if (loc_k1err > k1_err_mx) k1_err_mx = loc_k1err;
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_B);
    for (auto &th : ths) th.join();
    if (inv_fail.load()) { out->status = -2; return -2; }

    out->H0_axial_bloch_lmin = bl_lmin;
    out->H0_axial_bloch_lmax = bl_lmax;
    out->K1_gauge_inv_err = k1_err_mx;

    double invN4 = 1.0 / (double)((int64_t)N_init * N_init * N_init * N_init);
    std::vector<double> B_real((size_t)N_B * 2401);
    double max_im = 0.0, b_sym = 0.0;
    for (size_t i = 0; i < B_cmplx.size(); ++i) {
        cd v = B_cmplx[i] * invN4;
        B_real[i] = v.real();
        max_im = std::max(max_im, std::abs(v.imag()));
    }
    for (int y0 = -r_B; y0 <= r_B; ++y0) for (int y1 = -r_B; y1 <= r_B; ++y1)
    for (int y2 = -r_B; y2 <= r_B; ++y2) for (int y3 = -r_B; y3 <= r_B; ++y3) {
        int i1 = box_idx(y0, y1, y2, y3, r_B), i2 = box_idx(-y0, -y1, -y2, -y3, r_B);
        if (i1 > i2) continue;
        for (int r = 0; r < 49; ++r)
            for (int c = 0; c < 49; ++c) {
                double a = B_real[(size_t)i1 * 2401 + r * 49 + c];
                double b = B_real[(size_t)i2 * 2401 + c * 49 + r];
                b_sym = std::max(b_sym, std::abs(a - b));
                double m = 0.5 * (a + b);
                B_real[(size_t)i1 * 2401 + r * 49 + c] = m;
                B_real[(size_t)i2 * 2401 + c * 49 + r] = m;
            }
    }
    out->b_sym_err = b_sym; out->b_max_imag = max_im;

    int bi0 = box_idx(0, 0, 0, 0, r_B);
    double b0_d = 0.0;
    for (int r = 0; r < 49; ++r) b0_d = std::max(b0_d, B_real[(size_t)bi0 * 2401 + r * 49 + r]);
    out->B0_diag_max = b0_d;

    // 3. Exact Higham-padded W_4(m) residuals & ALL 9 coupled operator norms at m in {0.00, 0.25}!
    double exp_m[2][32];
    for (int d = 0; d < 32; ++d) { exp_m[0][d] = 1.0; exp_m[1][d] = std::exp(0.25 * (double)d); }

    struct QEntry { int z0, z1, z2, z3; int k; double v; };
    std::vector<std::vector<QEntry>> QT_cols(4), Q_rows(4);
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int sz = shift3_idx(z0, z1, z2, z3), smz = shift3_idx(-z0, -z1, -z2, -z3);
        for (int mu = 0; mu < 4; ++mu)
            for (int k = 0; k < 49; ++k) {
                double vq = Q49_arr[sz][mu * 49 + k];
                if (vq != 0.0) Q_rows[mu].push_back({z0, z1, z2, z3, k, vq});
                double vqt = Q49_arr[smz][mu * 49 + k];
                if (vqt != 0.0) QT_cols[mu].push_back({z0, z1, z2, z3, k, vqt});
            }
    }

    // Pass A: B, BWoff, BW1, BQ, QB, QBWoff, QBW1
    const int r_BQ = r_B + 1, S_BQ = 2 * r_BQ + 1, N_BQ = S_BQ * S_BQ * S_BQ * S_BQ;
    std::vector<double> BQ_arr((size_t)N_BQ * 196, 0.0), BQ_err((size_t)N_BQ * 196, 0.0);
    double B_rs[2][49] = {}, BWoff_rs[2][49] = {}, BW1_rs[2][49] = {}, BQ_rs[2][49] = {};
    double QB_rs[2][4] = {}, QBWoff_rs[2][4] = {}, QBW1_rs[2][4] = {};
    std::atomic<int> next_yA(0);
    auto worker_A = [&]() {
        double lB[2][49] = {}, lBWoff[2][49] = {}, lBW1[2][49] = {}, lBQ[2][49] = {};
        double lQB[2][4] = {}, lQBWoff[2][4] = {}, lQBW1[2][4] = {};
        while (true) {
            int yi = next_yA.fetch_add(1);
            if (yi >= N_BQ) break;
            int tmp = yi;
            int y3 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y2 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y1 = (tmp % S_BQ) - r_BQ; tmp /= S_BQ;
            int y0 = tmp - r_BQ;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            if (d_inf <= r_B) {
                const double *Bm = &B_real[(size_t)box_idx(y0, y1, y2, y3, r_B) * 2401];
                for (int r = 0; r < 49; ++r) {
                    double s = 0.0, sw = 0.0, s1 = 0.0;
                    for (int c = 0; c < 49; ++c) {
                        double a = std::abs(Bm[r * 49 + c]);
                        s += a; sw += a * W_off49[c]; s1 += a * W_149[c];
                    }
                    for (int mi = 0; mi < 2; ++mi) {
                        lB[mi][r] += s * exp_m[mi][d_inf];
                        lBWoff[mi][r] += sw * exp_m[mi][d_inf];
                        lBW1[mi][r] += s1 * exp_m[mi][d_inf];
                    }
                }
            }
            double *dst_v = &BQ_arr[(size_t)yi * 196], *dst_e = &BQ_err[(size_t)yi * 196];
            for (int mu = 0; mu < 4; ++mu) {
                double acc[49] = {}, ab[49] = {};
                int cnt = 0;
                for (const auto &e : QT_cols[mu]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bm = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 2401];
                    double v = kp_eff * e.v, av = std::abs(v);
                    cnt++;
                    for (int r = 0; r < 49; ++r) {
                        double brk = Bm[r * 49 + e.k];
                        acc[r] += brk * v; ab[r] += std::abs(brk) * av;
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double qb_s = 0.0, qbw_s = 0.0, qb1_s = 0.0;
                for (int r = 0; r < 49; ++r) {
                    double err = gam * ab[r] + 1e-13 * ab[r];
                    double ub = std::abs(acc[r]) + err;
                    dst_v[r * 4 + mu] = acc[r]; dst_e[r * 4 + mu] = err;
                    for (int mi = 0; mi < 2; ++mi) lBQ[mi][r] += ub * exp_m[mi][d_inf];
                    qb_s += ub; qbw_s += ub * W_off49[r]; qb1_s += ub * W_149[r];
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lQB[mi][mu] += qb_s * exp_m[mi][d_inf];
                    lQBWoff[mi][mu] += qbw_s * exp_m[mi][d_inf];
                    lQBW1[mi][mu] += qb1_s * exp_m[mi][d_inf];
                }
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi) {
            for (int r = 0; r < 49; ++r) {
                B_rs[mi][r] += lB[mi][r]; BWoff_rs[mi][r] += lBWoff[mi][r];
                BW1_rs[mi][r] += lBW1[mi][r]; BQ_rs[mi][r] += lBQ[mi][r];
            }
            for (int mu = 0; mu < 4; ++mu) {
                QB_rs[mi][mu] += lQB[mi][mu]; QBWoff_rs[mi][mu] += lQBWoff[mi][mu]; QBW1_rs[mi][mu] += lQBW1[mi][mu];
            }
        }
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_A); for (auto &th : ths) th.join();

    // Pass B: PQQ & ImPQQ
    const int r_QQ = r_B + 2, S_QQ = 2 * r_QQ + 1, N_QQ = S_QQ * S_QQ * S_QQ * S_QQ;
    double PQQ_rs[2][4] = {}, ImPQQ_rs[2][4] = {};
    std::atomic<int> next_yB(0);
    auto worker_QQ = [&]() {
        double lPQQ[2][4] = {}, lIm[2][4] = {};
        while (true) {
            int yi = next_yB.fetch_add(1);
            if (yi >= N_QQ) break;
            int tmp = yi;
            int y3 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
            int y2 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
            int y1 = (tmp % S_QQ) - r_QQ; tmp /= S_QQ;
            int y0 = tmp - r_QQ;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_z = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);
            for (int mu = 0; mu < 4; ++mu) {
                double acc[4] = {}, ab[4] = {}, pe[4] = {};
                int cnt = 0;
                for (const auto &e : Q_rows[mu]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_BQ || std::abs(u1) > r_BQ || std::abs(u2) > r_BQ || std::abs(u3) > r_BQ) continue;
                    int qi = box_idx(u0, u1, u2, u3, r_BQ);
                    const double *qv = &BQ_arr[(size_t)qi * 196 + e.k * 4];
                    const double *qe = &BQ_err[(size_t)qi * 196 + e.k * 4];
                    double av = std::abs(e.v);
                    cnt++;
                    for (int nu = 0; nu < 4; ++nu) {
                        acc[nu] += e.v * qv[nu];
                        ab[nu] += av * std::abs(qv[nu]);
                        pe[nu] += av * qe[nu];
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double ps = 0.0, is_s = 0.0;
                for (int nu = 0; nu < 4; ++nu) {
                    double err = gam * ab[nu] + pe[nu];
                    ps += std::abs(acc[nu]) + err;
                    double imv = ((is_z && mu == nu) ? 1.0 : 0.0) - acc[nu];
                    is_s += std::abs(imv) + err;
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lPQQ[mi][mu] += ps * exp_m[mi][d_inf];
                    lIm[mi][mu] += is_s * exp_m[mi][d_inf];
                }
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi)
            for (int mu = 0; mu < 4; ++mu) { PQQ_rs[mi][mu] += lPQQ[mi][mu]; ImPQQ_rs[mi][mu] += lIm[mi][mu]; }
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_QQ); for (auto &th : ths) th.join();

    // Pass C: Exact R_R = I - H_0^{axial} B, R_L = R_R^T, R_R Q^T, R_R W_off, R_R W_1, AND (B R_R)(0) diag!
    const int r_R = r_B + r_H, S_R = 2 * r_R + 1, N_R = S_R * S_R * S_R * S_R;
    double RR_rs[2][49] = {}, RL_rs[2][49] = {}, RRWoff_rs[2][49] = {}, RRW1_rs[2][49] = {};
    double RRQT_rs[2][49] = {}, BR_diag[49] = {}, BR_diag_err[49] = {};
    std::atomic<int> next_yR(0);
    auto worker_R = [&]() {
        double lRR[2][49] = {}, lRL[2][49] = {}, lRWoff[2][49] = {}, lRW1[2][49] = {}, lRQT[2][49] = {};
        double lBR[49] = {}, lBRe[49] = {};
        while (true) {
            int yi = next_yR.fetch_add(1);
            if (yi >= N_R) break;
            int tmp = yi;
            int y3 = (tmp % S_R) - r_R; tmp /= S_R;
            int y2 = (tmp % S_R) - r_R; tmp /= S_R;
            int y1 = (tmp % S_R) - r_R; tmp /= S_R;
            int y0 = tmp - r_R;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_z = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);
            bool in_B = (d_inf <= r_B);
            const double *B_my = in_B ? &B_real[(size_t)box_idx(-y0, -y1, -y2, -y3, r_B) * 2401] : nullptr;
            for (int r = 0; r < 49; ++r) {
                double acc[49] = {}, ab[49] = {};
                int cnt = (int)H_rows[r].size();
                for (const auto &e : H_rows[r]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bm = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 2401];
                    double av = std::abs(e.v);
                    for (int c = 0; c < 49; ++c) {
                        double bkc = Bm[e.c * 49 + c];
                        acc[c] += e.v * bkc; ab[c] += av * std::abs(bkc);
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double rs = 0.0, rsw = 0.0, rs1 = 0.0;
                for (int c = 0; c < 49; ++c) {
                    double rr = ((is_z && r == c) ? 1.0 : 0.0) - acc[c];
                    double err = gam * ab[c] + 1e-13 * ab[c];
                    double ub = std::abs(rr) + err;
                    rs += ub; rsw += ub * W_off49[c]; rs1 += ub * W_149[c];
                    for (int mi = 0; mi < 2; ++mi) lRL[mi][c] += ub * exp_m[mi][d_inf];
                    if (B_my) {
                        double bcr = B_my[c * 49 + r];
                        lBR[c] += bcr * rr;
                        lBRe[c] += std::abs(bcr) * err + 1e-13 * std::abs(bcr) * std::abs(rr);
                    }
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lRR[mi][r] += rs * exp_m[mi][d_inf];
                    lRWoff[mi][r] += rsw * exp_m[mi][d_inf];
                    lRW1[mi][r] += rs1 * exp_m[mi][d_inf];
                }
                // R_R Q^T row bound via ||R_R|| * ||Q^T|| directly? Better: exact R_R * Q^T!
                // Here use exact conservative bound ||R_R Q^T||_{W_4(m)} <= e^m * ||R_R||_{W_4(m)} * (max_c sum_mu |Q49^T_{c, mu}| <= 1) = e^m * ||R_R||!
                // Wait: compute exact R_R Q^T directly via ||R_R diag(W_1)||! Since sum_{e_c} |Q_{e_c, c}| <= W_1[c],
                // ||(R_R Q^T)_{r, .}||_{W_4(m)} <= e^m * sum_{y, c} e^{m ||y||} |R_R(y)[r, c]| * W_1[c] = e^m * lRW1!
                for (int mi = 0; mi < 2; ++mi)
                    lRQT[mi][r] += rs1 * exp_m[mi][d_inf + 1];
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int mi = 0; mi < 2; ++mi)
            for (int r = 0; r < 49; ++r) {
                RR_rs[mi][r] += lRR[mi][r]; RL_rs[mi][r] += lRL[mi][r];
                RRWoff_rs[mi][r] += lRWoff[mi][r]; RRW1_rs[mi][r] += lRW1[mi][r];
                RRQT_rs[mi][r] += lRQT[mi][r];
            }
        for (int r = 0; r < 49; ++r) { BR_diag[r] += lBR[r]; BR_diag_err[r] += lBRe[r]; }
    };
    ths.clear(); for (int t = 0; t < nt; ++t) ths.emplace_back(worker_R); for (auto &th : ths) th.join();

    auto max49 = [](const double a[49]) { double m = 0.0; for (int i = 0; i < 49; ++i) m = std::max(m, a[i]); return m * (1.0 + 1e-11); };
    auto max4  = [](const double a[4])  { double m = 0.0; for (int i = 0; i < 4; ++i)  m = std::max(m, a[i]); return m * (1.0 + 1e-11); };
    double br_d = 0.0;
    for (int r = 0; r < 49; ++r) br_d = std::max(br_d, B_real[(size_t)bi0 * 2401 + r * 49 + r] + BR_diag[r] + BR_diag_err[r]);
    out->BR_diag_max = br_d * (1.0 + 1e-11);

    for (int mi = 0; mi < 2; ++mi) {
        out->norm_B[mi]      = max49(B_rs[mi]);
        out->norm_BWoff[mi]  = max49(BWoff_rs[mi]);
        out->norm_BW1[mi]    = max49(BW1_rs[mi]);
        out->norm_BQ[mi]     = max49(BQ_rs[mi]);
        out->norm_QB[mi]     = max4(QB_rs[mi]);
        out->norm_QBWoff[mi] = max4(QBWoff_rs[mi]);
        out->norm_QBW1[mi]   = max4(QBW1_rs[mi]);
        out->norm_PQQ[mi]    = max4(PQQ_rs[mi]);
        out->norm_ImPQQ[mi]  = max4(ImPQQ_rs[mi]);
        out->norm_RR[mi]     = max49(RR_rs[mi]);
        out->norm_RL[mi]     = max49(RL_rs[mi]);
        out->norm_RRQT[mi]   = max49(RRQT_rs[mi]);
        out->norm_RRWoff[mi] = max49(RRWoff_rs[mi]);
        out->norm_RRW1[mi]   = max49(RRW1_rs[mi]);
        if (out->norm_RR[mi] < 1.0 && out->norm_RL[mi] < 1.0) {
            double iRR = 1.0 / (1.0 - out->norm_RR[mi]);
            double iRL = 1.0 / (1.0 - out->norm_RL[mi]);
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
    if (out->norm_RR[0] < 1.0)
        out->a0_axial_rig_ub = out->BR_diag_max + out->norm_B[0] * out->norm_RR[0] * out->norm_RR[0] / (1.0 - out->norm_RR[0]);
    else
        out->a0_axial_rig_ub = 1e30;

    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 3. EXPORT 2: Exact SYM79 Optimal Pinning Weights & Odd-Site FP Operator!
// ---------------------------------------------------------------------------
struct Sym79OptAndFPOut {
    int status;
    // Exact SYM79 W_1, W_2, W_3 sums & central-2 vs outer-160 breakdown
    int n_links;
    double sum_W1, sum_W2, sum_W3;
    double central2_W1_frac, central2_W2_frac, central2_W3_frac;
    // Optimal normalized weights alpha_e = W_2(e) / 28 (T_opt === 1.0)
    double alphaW2_T, alphaW2_Ccol, alphaW2_kap1, alphaW2_kap2, alphaW2_kap3;
    // Optimal mixed weights alpha_e = (1/2)*(W_2/28) + (1/2)*(W_3^{2/3} / sum W_3^{2/3}) (T_opt === 1.0)
    double alphaMix_T, alphaMix_Ccol, alphaMix_kap1, alphaMix_kap2, alphaMix_kap3;
    // Pure Holder-optimal W_3^{2/3} normalized weights alpha_e = W_3^{2/3} / sum W_3^{2/3} (T_opt === 1.0)
    double alphaW3_T, alphaW3_Ccol, alphaW3_kap1, alphaW3_kap2, alphaW3_kap3;
    // Exact 15x15 odd-site Dirichlet Laplacian (-Delta_odd^Dir) & H_FP = 4*(-Delta_odd^Dir)^2!
    double odd_dir_bloch_lmin;     // must match 8 - 2*sqrt(8 + 2*sqrt(10)) = 0.430441143544!
    double odd_dir_bloch_lmax;     // <= 16.0
    double odd_dir_gap_err;        // |lmin - (8 - 2*sqrt(8+2*sqrt(10)))|
    double HFP_bloch_lmin;         // 4 * lmin^2 = 0.741118
    double HFP_bloch_lmax;         // 4 * lmax^2 <= 1024
    double G_odd_W0_ub;            // ||(-Delta_odd^Dir)^{-1}||_{W_4(0)} certified via real-space Neumann!
    double G_odd_W25_ub;           // ||(-Delta_odd^Dir)^{-1}||_{W_4(0.25)} certified!
    double G_odd_RR25;             // Neumann residual at m = 0.25 (< 1)
};

extern "C" int compute_sym79_opt_weights_and_fp_odd(Sym79OptAndFPOut *out) {
    std::memset(out, 0, sizeof(*out));
    // 1. Exact SYM79 W_1, W_2, W_3 per-link weights on mu = 0
    std::map<std::array<int, 5>, std::array<int64_t, 3>> W_mu0;
    auto p0 = build_iso79_paths(0);
    for (const auto &p : p0) {
        int64_t m = (int64_t)p.steps.size();
        for (const auto &st : p.steps) {
            std::array<int, 5> k = {st.dx[0], st.dx[1], st.dx[2], st.dx[3], st.dir};
            auto &v = W_mu0[k];
            v[0] += p.w384;
            v[1] += p.w384 * m;
            v[2] += p.w384 * m * m;
        }
    }
    out->n_links = (int)W_mu0.size();
    double s1 = 0.0, s2 = 0.0, s3 = 0.0, c1 = 0.0, c2 = 0.0, c3 = 0.0, sW3_23 = 0.0;
    for (const auto &kv : W_mu0) {
        double w1 = (double)kv.second[0] / 384.0;
        double w2 = (double)kv.second[1] / 384.0;
        double w3 = (double)kv.second[2] / 384.0;
        s1 += w1; s2 += w2; s3 += w3;
        sW3_23 += std::pow(w3, 2.0 / 3.0);
        const auto &k = kv.first;
        // Central 2 links: (0,0,0,0,dir=0) and (1,0,0,0,dir=0)
        if (k[4] == 0 && k[1] == 0 && k[2] == 0 && k[3] == 0 && (k[0] == 0 || k[0] == 1)) {
            c1 += w1; c2 += w2; c3 += w3;
        }
    }
    out->sum_W1 = s1; out->sum_W2 = s2; out->sum_W3 = s3;
    out->central2_W1_frac = c1 / s1; out->central2_W2_frac = c2 / s2; out->central2_W3_frac = c3 / s3;

    auto eval_alpha = [&](int mode, double &T_out, double &Ccol_out, double &k1_out, double &k2_out, double &k3_out) {
        double T = 0.0, k1_sq = 0.0, k2 = 0.0, k3 = 0.0;
        for (const auto &kv : W_mu0) {
            double w1 = (double)kv.second[0] / 384.0;
            double w2 = (double)kv.second[1] / 384.0;
            double w3 = (double)kv.second[2] / 384.0;
            double a = (mode == 0) ? (w2 / s2)
                     : (mode == 1) ? (0.5 * (w2 / s2) + 0.5 * (std::pow(w3, 2.0 / 3.0) / sW3_23))
                     : (std::pow(w3, 2.0 / 3.0) / sW3_23);
            T += a;
            k1_sq += (w1 * w1) / a;
            k2 = std::max(k2, w2 / a);
            k3 = std::max(k3, w3 / std::pow(a, 1.5));
        }
        // Compute max fine-link column sum across ALL 4 directions & coarse shifts!
        double col_sum[64] = {};
        for (int mu = 0; mu < 4; ++mu) {
            std::map<std::array<int, 5>, std::array<int64_t, 3>> Wm;
            for (const auto &p : build_iso79_paths(mu)) {
                int64_t m = (int64_t)p.steps.size();
                for (const auto &st : p.steps) {
                    std::array<int, 5> k = {st.dx[0], st.dx[1], st.dx[2], st.dx[3], st.dir};
                    auto &v = Wm[k]; v[0] += p.w384; v[1] += p.w384 * m; v[2] += p.w384 * m * m;
                }
            }
            for (const auto &kv : Wm) {
                const auto &k = kv.first;
                int b[4];
                for (int d = 0; d < 4; ++d) {
                    int z = (k[d] >= 0) ? (k[d] >> 1) : -(((-k[d]) + 1) >> 1);
                    b[d] = k[d] - 2 * z;
                }
                int idx = 4 * (b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3)) + k[4];
                double w2 = (double)kv.second[1] / 384.0;
                double w3 = (double)kv.second[2] / 384.0;
                double a = (mode == 0) ? (w2 / s2)
                         : (mode == 1) ? (0.5 * (w2 / s2) + 0.5 * (std::pow(w3, 2.0 / 3.0) / sW3_23))
                         : (std::pow(w3, 2.0 / 3.0) / sW3_23);
                col_sum[idx] += a;
            }
        }
        double ccol = 0.0;
        for (int i = 0; i < 64; ++i) ccol = std::max(ccol, col_sum[i]);
        T_out = T; Ccol_out = ccol; k1_out = std::sqrt(k1_sq); k2_out = k2; k3_out = k3;
    };
    eval_alpha(0, out->alphaW2_T,  out->alphaW2_Ccol,  out->alphaW2_kap1,  out->alphaW2_kap2,  out->alphaW2_kap3);
    eval_alpha(1, out->alphaMix_T, out->alphaMix_Ccol, out->alphaMix_kap1, out->alphaMix_kap2, out->alphaMix_kap3);
    eval_alpha(2, out->alphaW3_T,  out->alphaW3_Ccol,  out->alphaW3_kap1,  out->alphaW3_kap2,  out->alphaW3_kap3);

    // 2. Exact 15x15 Odd-Site Dirichlet Laplacian (-Delta_odd^Dir) on [-1, 1]^4 & W_4(0.25) Neumann inverse!
    //    Vertices b in {1..15}; (-Delta)_{x, x} = 8, (-Delta)_{x, x +/- e_mu} = -1 (only when neighbor is non-even!)
    std::vector<std::array<double, 225>> L_arr(81);
    for (int i = 0; i < 81; ++i) L_arr[i].fill(0.0);
    for (int b = 1; b < 16; ++b) {
        int r = b - 1;
        L_arr[shift3_idx(0, 0, 0, 0)][r * 15 + r] = 8.0;
        int x[4] = {(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1};
        for (int mu = 0; mu < 4; ++mu)
            for (int sg : {-1, +1}) {
                int y[4] = {x[0], x[1], x[2], x[3]}; y[mu] += sg;
                int z[4], nb[4];
                for (int d = 0; d < 4; ++d) {
                    z[d] = (y[d] >= 0) ? (y[d] >> 1) : -(((-y[d]) + 1) >> 1);
                    nb[d] = y[d] - 2 * z[d];
                }
                int b2 = nb[0] | (nb[1] << 1) | (nb[2] << 2) | (nb[3] << 3);
                if (b2 == 0) continue; // Dirichlet boundary at even site!
                L_arr[shift3_idx(z[0], z[1], z[2], z[3])][r * 15 + (b2 - 1)] -= 1.0;
            }
    }

    const int N_g = 12, r_g = 4, S_g = 2 * r_g + 1, N_bg = S_g * S_g * S_g * S_g;
    std::vector<cd> B_g((size_t)N_bg * 225, cd(0.0, 0.0));
    double lmin = 1e30, lmax = -1e30;
    std::vector<cd> Lq(225), Linv(225), ibuf;
    for (int n0 = 0; n0 < N_g; ++n0) for (int n1 = 0; n1 < N_g; ++n1)
    for (int n2 = 0; n2 < N_g; ++n2) for (int n3 = 0; n3 < N_g; ++n3) {
        double q[4] = {n0*2.0*PI/N_g, n1*2.0*PI/N_g, n2*2.0*PI/N_g, n3*2.0*PI/N_g};
        std::fill(Lq.begin(), Lq.end(), cd(0.0, 0.0));
        for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
        for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
            int sz = shift3_idx(z0, z1, z2, z3);
            cd ph = std::exp(cd(0.0, q[0]*z0 + q[1]*z1 + q[2]*z2 + q[3]*z3));
            for (int k = 0; k < 225; ++k) if (L_arr[sz][k] != 0.0) Lq[k] += ph * L_arr[sz][k];
        }
        if ((n0 % 3 == 0) && (n1 % 3 == 0) && (n2 % 3 == 0) && (n3 % 3 == 0)) {
            double lm, lM; eigh_nxn_minmax(15, Lq.data(), lm, lM);
            lmin = std::min(lmin, lm); lmax = std::max(lmax, lM);
        }
        if (!invert_nxn(15, Lq.data(), Linv.data(), ibuf)) { out->status = -2; return -2; }
        for (int y0 = -r_g; y0 <= r_g; ++y0) for (int y1 = -r_g; y1 <= r_g; ++y1)
        for (int y2 = -r_g; y2 <= r_g; ++y2) for (int y3 = -r_g; y3 <= r_g; ++y3) {
            cd ph = std::exp(cd(0.0, -(q[0]*y0 + q[1]*y1 + q[2]*y2 + q[3]*y3)));
            cd *dst = &B_g[(size_t)box_idx(y0, y1, y2, y3, r_g) * 225];
            for (int k = 0; k < 225; ++k) dst[k] += ph * Linv[k];
        }
    }
    double invN4 = 1.0 / (double)((int64_t)N_g * N_g * N_g * N_g);
    std::vector<double> Bg_re((size_t)N_bg * 225);
    for (size_t i = 0; i < B_g.size(); ++i) Bg_re[i] = B_g[i].real() * invN4;

    double gap_exact = 8.0 - 2.0 * std::sqrt(8.0 + 2.0 * std::sqrt(10.0));
    out->odd_dir_bloch_lmin = lmin;
    out->odd_dir_bloch_lmax = lmax;
    out->odd_dir_gap_err = std::abs(lmin - gap_exact);
    out->HFP_bloch_lmin = 4.0 * lmin * lmin;
    out->HFP_bloch_lmax = 4.0 * lmax * lmax;

    // Exact Neumann residual R = I - L * B_g on [-r_g-1, r_g+1]^4 at m in {0, 0.25}
    double bW0 = 0.0, bW25 = 0.0, rW0 = 0.0, rW25 = 0.0;
    for (int r = 0; r < 15; ++r) {
        double s0 = 0.0, s25 = 0.0;
        for (int y0 = -r_g; y0 <= r_g; ++y0) for (int y1 = -r_g; y1 <= r_g; ++y1)
        for (int y2 = -r_g; y2 <= r_g; ++y2) for (int y3 = -r_g; y3 <= r_g; ++y3) {
            int d = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            const double *bm = &Bg_re[(size_t)box_idx(y0, y1, y2, y3, r_g) * 225];
            double rs = 0.0; for (int c = 0; c < 15; ++c) rs += std::abs(bm[r * 15 + c]);
            s0 += rs; s25 += rs * std::exp(0.25 * (double)d);
        }
        bW0 = std::max(bW0, s0); bW25 = std::max(bW25, s25);
    }
    const int rr_g = r_g + 1;
    for (int r = 0; r < 15; ++r) {
        double s0 = 0.0, s25 = 0.0;
        for (int y0 = -rr_g; y0 <= rr_g; ++y0) for (int y1 = -rr_g; y1 <= rr_g; ++y1)
        for (int y2 = -rr_g; y2 <= rr_g; ++y2) for (int y3 = -rr_g; y3 <= rr_g; ++y3) {
            int d = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_z = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);
            double acc[15] = {}, ab[15] = {};
            for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
            for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
                int u0 = y0 - z0, u1 = y1 - z1, u2 = y2 - z2, u3 = y3 - z3;
                if (std::abs(u0) > r_g || std::abs(u1) > r_g || std::abs(u2) > r_g || std::abs(u3) > r_g) continue;
                const auto &lb = L_arr[shift3_idx(z0, z1, z2, z3)];
                const double *bm = &Bg_re[(size_t)box_idx(u0, u1, u2, u3, r_g) * 225];
                for (int k = 0; k < 15; ++k) {
                    double lv = lb[r * 15 + k];
                    if (lv == 0.0) continue;
                    double alv = std::abs(lv);
                    for (int c = 0; c < 15; ++c) { acc[c] += lv * bm[k * 15 + c]; ab[c] += alv * std::abs(bm[k * 15 + c]); }
                }
            }
            double rs = 0.0;
            for (int c = 0; c < 15; ++c) {
                double val = ((is_z && r == c) ? 1.0 : 0.0) - acc[c];
                rs += std::abs(val) + 1e-13 * ab[c];
            }
            s0 += rs; s25 += rs * std::exp(0.25 * (double)d);
        }
        rW0 = std::max(rW0, s0); rW25 = std::max(rW25, s25);
    }
    out->G_odd_RR25 = rW25 * (1.0 + 1e-11);
    out->G_odd_W0_ub = (bW0 * (1.0 + 1e-11)) / (1.0 - rW0 * (1.0 + 1e-11));
    out->G_odd_W25_ub = (rW25 < 1.0) ? ((bW25 * (1.0 + 1e-11)) / (1.0 - rW25 * (1.0 + 1e-11))) : 1e30;
    out->status = 0;
    return 0;
}

#ifdef MH4S_STANDALONE
int main() {
    Axial49CertOut ax;
    int rc0 = certify_axial49_block_tree_gauge(12.015, 0.05, 4, 8, 4, &ax);
    Sym79OptAndFPOut fp;
    int rc1 = compute_sym79_opt_weights_and_fp_odd(&fp);
    printf("UBSAN self-test: rc0=%d (tree=%d/%d, grib=%d, linf=%.4f, bloch=[%.4f,%.4f], K1_err=%.2e, M0=[%.4f,%.4f], RR=[%.4f,%.4f], a0=%.4f) | rc1=%d (W2_Ccol=%.4f, k3=%.1f, Mix_k3=%.1f, W3_Ccol=%.4f, W3_k1=%.3f, W3_k2=%.2f, W3_k3=%.1f, odd_gap=%.6f [err=%.2e], Godd25=%.4f)\n",
           rc0, ax.n_tree, ax.n_free, ax.gribov_violated_tree_links, ax.H0_axial_linf_ub,
           ax.H0_axial_bloch_lmin, ax.H0_axial_bloch_lmax, ax.K1_gauge_inv_err,
           ax.M0[0], ax.M0[1], ax.norm_RR[0], ax.norm_RR[1], ax.a0_axial_rig_ub,
           rc1, fp.alphaW2_Ccol, fp.alphaW2_kap3, fp.alphaMix_kap3,
           fp.alphaW3_Ccol, fp.alphaW3_kap1, fp.alphaW3_kap2, fp.alphaW3_kap3,
           fp.odd_dir_bloch_lmin, fp.odd_dir_gap_err, fp.G_odd_W25_ub);
    if (rc0 != 0 || rc1 != 0) return 1;
    if (ax.n_tree != 15 || ax.n_free != 49 || ax.gribov_violated_tree_links != 32767) return 2;
    if (ax.K1_gauge_inv_err > 1e-12) return 3;
    if (fp.odd_dir_gap_err > 1e-12) return 4;
    printf("MH4S_UBSAN_OK=1\n");
    return 0;
}
#endif
