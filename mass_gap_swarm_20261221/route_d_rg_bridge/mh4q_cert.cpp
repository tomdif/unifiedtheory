// mh4q_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4Q
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4q_cert.cpp -o mh4q_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4Q_STANDALONE mh4q_cert.cpp -o mh4q_cert_ubsan
//
// Exports:
//   1. certify_coupled_neumann_w4: Exact zero-aliasing real-space sparse convolution with
//      explicitly symmetrized B = B^T, BOTH right (R_R = I - H B) and left (R_L = I - B H = R_R^T)
//      Higham-padded W_4(m) residuals, exact symmetric magnitude split H = H_sparse + H_rem for
//      J = 0 (K_0), J = 1 (F1_441), J = inf (FS_441), certifying ALL 9 coupled operator norms:
//        M0, MQ, MQl, MQQ, K1k, M0_Woff, M0_W1, MQl_Woff, MQl_W1 at m in {0.00, 0.25}!
//   2. compute_s7_chair3d_tree_su2: Exact zero-variance Stein + Envelope-Theorem tree-level
//      non-Abelian 3D-chair coupling c_chair^{(S_7)} / b_0 inside the full 7-operator basis
//      S_7 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3, 3D-chair) on L_c = 4 and L_c = 8 at kp = 12.015 & 20.0,
//      with exact Abelian U(1)/O(2) null check!
//   3. compute_1loop_s6_radiative_projection: Exact Gaussian SD projections + exact 1-loop
//      radiative projection NA_rel^{(m)} = beta_0 * (b_IR^{(m)} / b_0)_Gauss + exact irrelevant
//      1-loop leakage sensitivity across S_3, S_4, S_6 for V_1, V_2, and converged K_*!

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
#include <random>
#include <thread>
#include <vector>

#include "mh4n_frefs.h"

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double UNIT_ROUNDOFF = 1.1102230246251565e-16; // 2^{-53}

// ---------------------------------------------------------------------------
// 1. Exact SYM79_ISO4D 79-Path Constructor, Weights W_off / W_1, & Bloch Q_iso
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

static bool invert_64x64(const cd *A, cd *invA, std::vector<cd> &M_buf) {
    M_buf.resize(64 * 128);
    cd *M = M_buf.data();
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) {
            M[i * 128 + j] = A[i * 64 + j];
            M[i * 128 + 64 + j] = (i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0);
        }
    for (int col = 0; col < 64; ++col) {
        int piv = col;
        double best = std::norm(M[col * 128 + col]);
        for (int r = col + 1; r < 64; ++r) {
            double v = std::norm(M[r * 128 + col]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-28) return false;
        if (piv != col)
            for (int j = col; j < 128; ++j) std::swap(M[col * 128 + j], M[piv * 128 + j]);
        cd invp = cd(1.0, 0.0) / M[col * 128 + col];
        for (int j = col; j < 128; ++j) M[col * 128 + j] *= invp;
        for (int r = 0; r < 64; ++r) {
            if (r == col) continue;
            cd f = M[r * 128 + col];
            if (f == cd(0.0, 0.0)) continue;
            for (int j = col; j < 128; ++j) M[r * 128 + j] -= f * M[col * 128 + j];
        }
    }
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) invA[i * 64 + j] = M[i * 128 + 64 + j];
    return true;
}

static bool invert_64x64(const cd A[64][64], cd invA[64][64]) {
    std::vector<cd> buf;
    return invert_64x64(&A[0][0], &invA[0][0], buf);
}

static inline int floor_div2(int x) { return (x >= 0) ? (x >> 1) : -(((-x) + 1) >> 1); }

static inline int box_idx(int y0, int y1, int y2, int y3, int rad) {
    int S = 2 * rad + 1;
    return (((y0 + rad) * S + (y1 + rad)) * S + (y2 + rad)) * S + (y3 + rad);
}

// ---------------------------------------------------------------------------
// 1D Radix-2 FFT & 4D Complex FFT
// ---------------------------------------------------------------------------
static void fft1d_inplace(cd *a, int n, int dir) {
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = dir * 2.0 * PI / (double)len;
        cd wlen(std::cos(ang), std::sin(ang));
        for (int i = 0; i < n; i += len) {
            cd w(1.0, 0.0);
            int half = len >> 1;
            for (int j = 0; j < half; ++j) {
                cd u = a[i + j], v = a[i + j + half] * w;
                a[i + j] = u + v;
                a[i + j + half] = u - v;
                w *= wlen;
            }
        }
    }
    if (dir == 1) {
        double inv = 1.0 / (double)n;
        for (int i = 0; i < n; ++i) a[i] *= inv;
    }
}

static void fft4d_inplace(std::vector<cd> &data, int L, int C, int dir) {
    std::vector<cd> tmp((size_t)L);
    int strides[4] = {L * L * L, L * L, L, 1};
    int N4 = L * L * L * L;
    for (int ax = 0; ax < 4; ++ax) {
        int st = strides[ax];
        int step = st * L;
        for (int base = 0; base < N4; base += step) {
            for (int off = 0; off < st; ++off) {
                for (int c = 0; c < C; ++c) {
                    for (int k = 0; k < L; ++k) tmp[k] = data[(size_t)(base + off + k * st) * C + c];
                    fft1d_inplace(tmp.data(), L, dir);
                    for (int k = 0; k < L; ++k) data[(size_t)(base + off + k * st) * C + c] = tmp[k];
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 2. EXPORT 1: Exact Coupled Real-Space Neumann W_4(m) Certifier (J=0, 1, inf)
// ---------------------------------------------------------------------------
struct CoupledNeumannOut {
    int status;
    int mode;       // 0 = K_0, 1 = F1_441, 4 = FS_441
    int r_B;
    int r_H;
    int N_init;
    double kp_eff;
    double tau_split;
    double h_sym_err;
    double b_sym_err;
    double bloch_chk_err;
    double b_max_imag;
    int nnz_H_sparse;
    double Hrem_0, Hrem_25;
    // Outward-padded norms for m = 0.00 (idx 0) and m = 0.25 (idx 1):
    double norm_B[2];
    double norm_RR[2];        // ||I - H B||_{W_4(m)} (includes H_rem * B!)
    double norm_RL[2];        // ||I - B H||_{W_4(m)} (includes B * H_rem!)
    double norm_BQ[2];        // ||kp B Q^T||_{W_4(m)}
    double norm_QB[2];        // ||kp Q B||_{W_4(m)}
    double norm_PQQ[2];       // ||kp Q B Q^T||_{W_4(m)}
    double norm_ImPQQ[2];     // ||I - kp Q B Q^T||_{W_4(m)}
    double norm_RRQT[2];      // ||R_R Q^T||_{W_4(m)} (includes H_rem B Q^T!)
    double norm_BWoff[2];     // ||B diag(W_off)||_{W_4(m)}
    double norm_BW1[2];       // ||B diag(W_1)||_{W_4(m)}
    double norm_QBWoff[2];    // ||kp Q B diag(W_off)||_{W_4(m)}
    double norm_QBW1[2];      // ||kp Q B diag(W_1)||_{W_4(m)}
    double norm_RRWoff[2];    // ||R_R diag(W_off)||_{W_4(m)}
    double norm_RRW1[2];      // ||R_R diag(W_1)||_{W_4(m)}
    // Derived convenience upper bounds (re-certified independently in pure Arb!):
    double M0[2], MQ[2], MQl[2], MQQ[2], K1k[2];
    double M0_Woff[2], M0_W1[2], MQl_Woff[2], MQl_W1[2];
    double higham_RR_pad[2], higham_RL_pad[2];
    double spot_R0_max_entry;
};

// Build exact fine-lattice 4x4 kinetic stencil K_fine(d)[mu][nu] on d in [-6, 6]^4
// for mode = 0 (K_0), 1 (F1_441_E7), or 4 (FS_441_E7), plus exact err bound per entry.
static void build_exact_K_fine(
    int mode,
    std::vector<std::array<double, 16>> &K_fine,
    std::vector<std::array<double, 16>> &K_err
) {
    const int S13 = 13;
    const int N13 = S13 * S13 * S13 * S13;
    K_fine.assign((size_t)N13, {});
    K_err.assign((size_t)N13, {});
    auto idx13 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 6) * S13 + (d1 + 6)) * S13 + (d2 + 6)) * S13 + (d3 + 6);
    };

    if (mode == 0) {
        // Exact K_0: (K_0)_{mu,mu} = sum_{nu!=mu} (2 - e^{+ik_nu} - e^{-ik_nu})
        //            (K_0)_{mu,nu} = -(e^{ik_mu} - 1)(e^{-ik_nu} - 1)
        for (int mu = 0; mu < 4; ++mu) {
            K_fine[idx13(0, 0, 0, 0)][mu * 4 + mu] += 6.0;
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int dm[4] = {0, 0, 0, 0}; dm[nu] = +1;
                K_fine[idx13(dm[0], dm[1], dm[2], dm[3])][mu * 4 + mu] -= 1.0;
                dm[nu] = -1;
                K_fine[idx13(dm[0], dm[1], dm[2], dm[3])][mu * 4 + mu] -= 1.0;

                // -(e^{ik_mu - ik_nu} - e^{ik_mu} - e^{-ik_nu} + 1)
                int a[4] = {0, 0, 0, 0}; a[mu] = +1; a[nu] = -1;
                K_fine[idx13(a[0], a[1], a[2], a[3])][mu * 4 + nu] -= 1.0;
                int b[4] = {0, 0, 0, 0}; b[mu] = +1;
                K_fine[idx13(b[0], b[1], b[2], b[3])][mu * 4 + nu] += 1.0;
                int c[4] = {0, 0, 0, 0}; c[nu] = -1;
                K_fine[idx13(c[0], c[1], c[2], c[3])][mu * 4 + nu] += 1.0;
                K_fine[idx13(0, 0, 0, 0)][mu * 4 + nu] -= 1.0;
            }
        }
        return; // 100% exact integers!
    }

    const int64_t *tab = (mode == 1) ? F1_441_E7 : FS_441_E7;
    std::pair<int, int> pairs[21];
    int pi = 0;
    for (int a = 0; a <= 5; ++a)
        for (int b = 0; b <= a; ++b)
            pairs[pi++] = {a, b};

    // Exact integer accumulator in units of 1 / (64 * 10^7) = 1 / 6.4e8!
    // Each term contributes v * 4 / (len(t1)*len(t2)) in units of 1/(64 * 10^7): exact int64!
    const int S11 = 11;
    const int N11 = S11 * S11 * S11 * S11;
    std::vector<int64_t> F01_int((size_t)N11, 0);
    auto idx11 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 5) * S11 + (d1 + 5)) * S11 + (d2 + 5)) * S11 + (d3 + 5);
    };
    for (int i1 = 0; i1 < 21; ++i1) {
        int a1 = pairs[i1].first, b1 = pairs[i1].second;
        int n1 = (a1 != b1) ? 2 : 1;
        int p1a[2] = {a1, b1}, p1b[2] = {b1, a1};
        for (int i2 = 0; i2 < 21; ++i2) {
            int64_t v = tab[i1 * 21 + i2];
            if (v == 0) continue;
            int a2 = pairs[i2].first, b2 = pairs[i2].second;
            int n2 = (a2 != b2) ? 2 : 1;
            int p2a[2] = {a2, b2}, p2b[2] = {b2, a2};
            // w = v * 1e-7 / (n1 * n2 * 16) = (v * (4 / (n1 * n2))) / (64 * 10^7)
            int64_t wi = v * (4 / (n1 * n2));
            for (int t1 = 0; t1 < n1; ++t1)
                for (int t2 = 0; t2 < n2; ++t2)
                    for (int s0 = -1; s0 <= 1; s0 += 2)
                        for (int s1 = -1; s1 <= 1; s1 += 2)
                            for (int s2 = -1; s2 <= 1; s2 += 2)
                                for (int s3 = -1; s3 <= 1; s3 += 2)
                                    F01_int[idx11(s0 * p1a[t1], s1 * p1b[t1], s2 * p2a[t2], s3 * p2b[t2])] += wi;
        }
    }

    // Build exact integer K_fine_int in units of 1 / (64 * 10^7)!
    std::vector<std::array<int64_t, 16>> K_int((size_t)N13, std::array<int64_t, 16>{});
    for (int mu = 0; mu < 4; ++mu) {
        for (int nu = 0; nu < 4; ++nu) {
            if (nu == mu) continue;
            int ra[2], ri = 0;
            for (int a = 0; a < 4; ++a) if (a != mu && a != nu) ra[ri++] = a;
            for (int d0 = -5; d0 <= 5; ++d0)
                for (int d1 = -5; d1 <= 5; ++d1)
                    for (int d2 = -5; d2 <= 5; ++d2)
                        for (int d3 = -5; d3 <= 5; ++d3) {
                            int64_t fv = F01_int[idx11(d0, d1, d2, d3)];
                            if (fv == 0) continue;
                            int dd[4];
                            dd[mu] = d0; dd[nu] = d1; dd[ra[0]] = d2; dd[ra[1]] = d3;
                            // Diagonal K_{mu,mu} += (2 - e^{+ik_nu} - e^{-ik_nu}) F_{mu,nu}
                            K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] += 2 * fv;
                            dd[nu] += 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] -= fv;
                            dd[nu] -= 2; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + mu] -= fv;
                            dd[nu] += 1;
                            // Off-diag K_{mu,nu} += -(e^{i(k_mu - k_nu)} - e^{ik_mu} - e^{-ik_nu} + 1) F_{mu,nu}
                            K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] -= fv;
                            dd[mu] += 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] += fv;
                            dd[nu] -= 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] -= fv;
                            dd[mu] -= 1; K_int[idx13(dd[0], dd[1], dd[2], dd[3])][mu * 4 + nu] += fv;
                        }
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

extern "C" int certify_coupled_neumann_w4(
    int mode, double kp_eff, int r_B, int N_init, double tau_split, int n_threads, CoupledNeumannOut *out
) {
    std::memset(out, 0, sizeof(*out));
    out->mode = mode; out->r_B = r_B; out->N_init = N_init;
    out->kp_eff = kp_eff; out->tau_split = tau_split;
    if ((mode != 0 && mode != 1 && mode != 4) || r_B < 2 || r_B > 7 || N_init < 6 || N_init > 20) {
        out->status = -1; return -1;
    }
    int r_H = (mode == 0) ? 1 : 2;
    out->r_H = r_H;

    // 1. Build exact Q_raw on [-1, 1]^4 and exact SYM79 weights W_off, W_1
    double W_off[64], W_1[64];
    compute_sym79_weights(W_off, W_1);

    const int N3 = 81;
    auto shift3_idx = [](int z0, int z1, int z2, int z3) {
        return (((z0 + 1) * 3 + (z1 + 1)) * 3 + (z2 + 1)) * 3 + (z3 + 1);
    };
    std::vector<std::array<double, 256>> Q_arr((size_t)N3, std::array<double, 256>{});
    for (int mu = 0; mu < 4; ++mu) {
        auto paths = build_iso79_paths(mu);
        for (const auto &p : paths) {
            for (const auto &st : p.steps) {
                int z[4], e[4];
                for (int a = 0; a < 4; ++a) {
                    z[a] = floor_div2(st.dx[a]);
                    e[a] = st.dx[a] - 2 * z[a];
                }
                int ei = e[0] | (e[1] << 1) | (e[2] << 2) | (e[3] << 3);
                Q_arr[shift3_idx(z[0], z[1], z[2], z[3])][mu * 64 + 4 * ei + st.dir] += p.w * (double)st.sgn;
            }
        }
    }

    // 2. Build exact full real-space H_full on [-r_full, r_full]^4 (r_full = 1 for mode=0, 3 for mode=1,4)
    //    AND symmetric magnitude split H_full = H_sparse (within [-r_H, r_H]^4) + H_rem!
    std::vector<std::array<double, 16>> K_fine, K_ferr;
    build_exact_K_fine(mode, K_fine, K_ferr);
    const int S13 = 13;
    auto idx13 = [&](int d0, int d1, int d2, int d3) {
        return (((d0 + 6) * S13 + (d1 + 6)) * S13 + (d2 + 6)) * S13 + (d3 + 6);
    };

    const int r_full = (mode == 0) ? 1 : 3;
    const int S_full = 2 * r_full + 1;
    const int N_full = S_full * S_full * S_full * S_full;
    std::vector<double> H_full((size_t)N_full * 4096, 0.0);
    std::vector<double> H_ferr((size_t)N_full * 4096, 0.0);

    // 2a. Inject K_fine into coarse-cell H_full
    for (int e1 = 0; e1 < 16; ++e1) {
        int b1[4] = {(e1>>0)&1, (e1>>1)&1, (e1>>2)&1, (e1>>3)&1};
        for (int d0 = -6; d0 <= 6; ++d0)
        for (int d1 = -6; d1 <= 6; ++d1)
        for (int d2 = -6; d2 <= 6; ++d2)
        for (int d3 = -6; d3 <= 6; ++d3) {
            int ii = idx13(d0, d1, d2, d3);
            const auto &kf = K_fine[ii];
            const auto &ke = K_ferr[ii];
            bool any = false;
            for (int k = 0; k < 16; ++k) if (kf[k] != 0.0) { any = true; break; }
            if (!any) continue;
            int f2[4] = {b1[0] + d0, b1[1] + d1, b1[2] + d2, b1[3] + d3};
            int z[4], b2[4];
            for (int a = 0; a < 4; ++a) { z[a] = floor_div2(f2[a]); b2[a] = f2[a] - 2 * z[a]; }
            int e2 = b2[0] | (b2[1] << 1) | (b2[2] << 2) | (b2[3] << 3);
            int hi = box_idx(z[0], z[1], z[2], z[3], r_full);
            for (int mu = 0; mu < 4; ++mu)
                for (int nu = 0; nu < 4; ++nu) {
                    double v = kf[mu * 4 + nu];
                    if (v != 0.0) {
                        size_t off = (size_t)hi * 4096 + (4 * e1 + mu) * 64 + (4 * e2 + nu);
                        H_full[off] += v;
                        H_ferr[off] += ke[mu * 4 + nu];
                    }
                }
        }
    }

    // 2b. Add exact 4 d Pi_odd d^* (range <= 1)
    for (int e_odd = 1; e_odd < 16; ++e_odd) {
        int s_odd[4] = {(e_odd>>0)&1, (e_odd>>1)&1, (e_odd>>2)&1, (e_odd>>3)&1};
        struct Inc { int z[4]; int ei; int dir; double sgn; };
        Inc inc[8]; int ni = 0;
        for (int mu = 0; mu < 4; ++mu) {
            inc[ni++] = {{0, 0, 0, 0}, e_odd, mu, +1.0};
            int fm[4] = {s_odd[0], s_odd[1], s_odd[2], s_odd[3]}; fm[mu] -= 1;
            int zm[4], em[4];
            for (int a = 0; a < 4; ++a) { zm[a] = floor_div2(fm[a]); em[a] = fm[a] - 2 * zm[a]; }
            int ei_m = em[0] | (em[1] << 1) | (em[2] << 2) | (em[3] << 3);
            inc[ni++] = {{zm[0], zm[1], zm[2], zm[3]}, ei_m, mu, -1.0};
        }
        for (int p = 0; p < 8; ++p)
            for (int q = 0; q < 8; ++q) {
                int dz[4];
                for (int a = 0; a < 4; ++a) dz[a] = inc[q].z[a] - inc[p].z[a];
                int hi = box_idx(dz[0], dz[1], dz[2], dz[3], r_full);
                int r = 4 * inc[p].ei + inc[p].dir, c = 4 * inc[q].ei + inc[q].dir;
                H_full[(size_t)hi * 4096 + r * 64 + c] += 4.0 * inc[p].sgn * inc[q].sgn;
            }
    }

    // 2c. Add exact kp_eff Q_raw^T Q_raw (range <= 1)
    double kp_err = (std::abs(kp_eff - std::round(kp_eff)) < 1e-12) ? 0.0 : (4.0 * UNIT_ROUNDOFF * kp_eff);
    for (int d10 = -1; d10 <= 1; ++d10) for (int d11 = -1; d11 <= 1; ++d11)
    for (int d12 = -1; d12 <= 1; ++d12) for (int d13 = -1; d13 <= 1; ++d13) {
        int s1 = shift3_idx(d10, d11, d12, d13);
        for (int d20 = -1; d20 <= 1; ++d20) for (int d21 = -1; d21 <= 1; ++d21)
        for (int d22 = -1; d22 <= 1; ++d22) for (int d23 = -1; d23 <= 1; ++d23) {
            int dz0 = d20 - d10, dz1 = d21 - d11, dz2 = d22 - d12, dz3 = d23 - d13;
            if (std::abs(dz0) > 1 || std::abs(dz1) > 1 || std::abs(dz2) > 1 || std::abs(dz3) > 1) continue;
            int s2 = shift3_idx(d20, d21, d22, d23);
            int hi = box_idx(dz0, dz1, dz2, dz3, r_full);
            for (int mu = 0; mu < 4; ++mu) {
                for (int r = 0; r < 64; ++r) {
                    double q1 = Q_arr[s1][mu * 64 + r];
                    if (q1 == 0.0) continue;
                    for (int c = 0; c < 64; ++c) {
                        double q2 = Q_arr[s2][mu * 64 + c];
                        if (q2 == 0.0) continue;
                        double term = kp_eff * q1 * q2;
                        size_t off = (size_t)hi * 4096 + r * 64 + c;
                        H_full[off] += term;
                        H_ferr[off] += std::abs(term) * (8.0 * UNIT_ROUNDOFF) + kp_err * std::abs(q1 * q2);
                    }
                }
            }
        }
    }

    // Check exact symmetry H_full(z)[r, c] == H_full(-z)[c, r] and symmetrize exact roundoff
    double h_sym = 0.0;
    for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
    for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
        int i1 = box_idx(z0, z1, z2, z3, r_full);
        int i2 = box_idx(-z0, -z1, -z2, -z3, r_full);
        if (i1 > i2) continue;
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                double a = H_full[(size_t)i1 * 4096 + r * 64 + c];
                double b = H_full[(size_t)i2 * 4096 + c * 64 + r];
                h_sym = std::max(h_sym, std::abs(a - b));
                double m = 0.5 * (a + b);
                double e = std::max(H_ferr[(size_t)i1 * 4096 + r * 64 + c], H_ferr[(size_t)i2 * 4096 + c * 64 + r])
                         + 0.5 * std::abs(a - b);
                H_full[(size_t)i1 * 4096 + r * 64 + c] = m;
                H_full[(size_t)i2 * 4096 + c * 64 + r] = m;
                H_ferr[(size_t)i1 * 4096 + r * 64 + c] = e;
                H_ferr[(size_t)i2 * 4096 + c * 64 + r] = e;
            }
    }
    out->h_sym_err = h_sym;

    // Cross-check H_full(q) against exact Bloch alias symbol at test momentum q_t = (0.3, 0.7, 1.1, 1.7)
    {
        double qt[4] = {0.3, 0.7, 1.1, 1.7};
        cd H_rs[64][64] = {};
        for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
        for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
            int hi = box_idx(z0, z1, z2, z3, r_full);
            cd ph = std::exp(cd(0.0, qt[0]*z0 + qt[1]*z1 + qt[2]*z2 + qt[3]*z3));
            const double *Hm = &H_full[(size_t)hi * 4096];
            for (int r = 0; r < 64; ++r)
                for (int c = 0; c < 64; ++c)
                    if (Hm[r * 64 + c] != 0.0) H_rs[r][c] += Hm[r * 64 + c] * ph;
        }
        // Build Bloch alias symbol and conjugate by U64!
        cd Q[4][64]; eval_Q_bloch_pt(qt, Q);
        cd H_al[64][64] = {};
        cd g_arr[16][4];
        const int64_t *tab = (mode == 1) ? F1_441_E7 : FS_441_E7;
        for (int ell = 0; ell < 16; ++ell) {
            double k[4], s[4];
            double cn[4][6];
            for (int a = 0; a < 4; ++a) {
                k[a] = 0.5 * qt[a] + (((ell >> a) & 1) ? PI : 0.0);
                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                double sk = std::sin(0.5 * k[a]); s[a] = 4.0 * sk * sk;
                for (int n = 0; n < 6; ++n) cn[a][n] = std::cos((double)n * k[a]);
            }
            double F[4][4] = {};
            if (mode == 0) {
                for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) F[i][j] = (i == j) ? 0.0 : 1.0;
            } else {
                for (int i = 0; i < 4; ++i)
                    for (int j = i + 1; j < 4; ++j) {
                        int ra[2], ri = 0;
                        for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                        double p1[21], p2[21]; int idx = 0;
                        for (int a = 0; a <= 5; ++a)
                            for (int b = 0; b <= a; ++b) {
                                if (a == b) {
                                    p1[idx] = cn[i][a] * cn[j][a];
                                    p2[idx] = cn[ra[0]][a] * cn[ra[1]][a];
                                } else {
                                    p1[idx] = 0.5 * (cn[i][a]*cn[j][b] + cn[i][b]*cn[j][a]);
                                    p2[idx] = 0.5 * (cn[ra[0]][a]*cn[ra[1]][b] + cn[ra[0]][b]*cn[ra[1]][a]);
                                }
                                idx++;
                            }
                        double acc = 0.0;
                        for (int a = 0; a < 21; ++a)
                            for (int b = 0; b < 21; ++b)
                                acc += p1[a] * ((double)tab[a * 21 + b] * 1e-7) * p2[b];
                        F[i][j] = F[j][i] = acc;
                    }
            }
            for (int i = 0; i < 4; ++i) {
                double d_acc = 0.0;
                for (int j = 0; j < 4; ++j) {
                    if (j == i) continue;
                    H_al[4*ell+i][4*ell+j] = -g_arr[ell][i] * std::conj(g_arr[ell][j]) * F[i][j];
                    d_acc += s[j] * F[i][j];
                }
                H_al[4*ell+i][4*ell+i] = cd(d_acc, 0.0);
            }
        }
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                for (int m = 0; m < 4; ++m) H_al[r][c] += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                H_al[r][c] += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
            }
        cd U16[16][16];
        for (int b = 0; b < 16; ++b)
            for (int ell = 0; ell < 16; ++ell) {
                int dot = 0; double dq = 0.0;
                for (int a = 0; a < 4; ++a) {
                    int ba = (b >> a) & 1, la = (ell >> a) & 1;
                    dot += ba * la; dq += 0.5 * (double)ba * qt[a];
                }
                double sgn = (dot & 1) ? -1.0 : 1.0;
                U16[b][ell] = 0.25 * sgn * std::exp(cd(0.0, -dq));
            }
        cd T[64][64] = {}, H_ref[64][64] = {};
        for (int b1 = 0; b1 < 16; ++b1) for (int l2 = 0; l2 < 16; ++l2)
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                cd acc = 0.0;
                for (int l1 = 0; l1 < 16; ++l1) acc += std::conj(U16[b1][l1]) * H_al[4*l1+i][4*l2+j];
                T[4*b1+i][4*l2+j] = acc;
            }
        for (int b1 = 0; b1 < 16; ++b1) for (int b2 = 0; b2 < 16; ++b2)
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                cd acc = 0.0;
                for (int l2 = 0; l2 < 16; ++l2) acc += T[4*b1+i][4*l2+j] * U16[b2][l2];
                H_ref[4*b1+i][4*b2+j] = acc;
            }
        double bchk = 0.0;
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c)
                bchk = std::max(bchk, std::abs(H_rs[r][c] - H_ref[r][c]));
        out->bloch_chk_err = bchk;
    }

    // 3. Build symmetric magnitude split H_full = H_sparse (||z||<=r_H, |v|>=tau_split) + H_rem
    //    Compute EXACT outward-padded ||H_rem||_{W_4(m)} for m in {0.00, 0.25}!
    struct SpCol { int k; double v; double ev; };
    struct SpShiftGrp { int z0, z1, z2, z3; std::vector<SpCol> cols; };
    std::vector<std::vector<SpShiftGrp>> H_rows(64);
    double Hrem_rs[2][64] = {};
    double exp_m[2][16];
    const double ms[2] = {0.0, 0.25};
    for (int mi = 0; mi < 2; ++mi)
        for (int d = 0; d < 16; ++d)
            exp_m[mi][d] = std::exp(ms[mi] * (double)d) * (1.0 + 8.0 * UNIT_ROUNDOFF);

    int nnz_sp = 0;
    for (int z0 = -r_full; z0 <= r_full; ++z0) for (int z1 = -r_full; z1 <= r_full; ++z1)
    for (int z2 = -r_full; z2 <= r_full; ++z2) for (int z3 = -r_full; z3 <= r_full; ++z3) {
        int d_inf = std::max(std::max(std::abs(z0), std::abs(z1)), std::max(std::abs(z2), std::abs(z3)));
        int hi = box_idx(z0, z1, z2, z3, r_full);
        const double *Hm = &H_full[(size_t)hi * 4096];
        const double *He = &H_ferr[(size_t)hi * 4096];
        for (int r = 0; r < 64; ++r) {
            std::vector<SpCol> grp;
            for (int c = 0; c < 64; ++c) {
                double v = Hm[r * 64 + c], ev = He[r * 64 + c];
                if (v == 0.0 && ev == 0.0) continue;
                bool keep = (d_inf <= r_H) && ((mode == 0) || (std::abs(v) >= tau_split));
                if (keep) {
                    grp.push_back({c, v, ev});
                    nnz_sp++;
                } else {
                    double ub = std::abs(v) + ev;
                    for (int mi = 0; mi < 2; ++mi) Hrem_rs[mi][r] += ub * exp_m[mi][d_inf];
                }
            }
            if (!grp.empty()) H_rows[r].push_back({z0, z1, z2, z3, std::move(grp)});
        }
    }
    out->nnz_H_sparse = nnz_sp;
    double rem_pad = 1.0 + 4.0 * (double)(N_full * 64) * UNIT_ROUNDOFF;
    double hr0 = 0.0, hr25 = 0.0;
    for (int r = 0; r < 64; ++r) {
        hr0 = std::max(hr0, Hrem_rs[0][r] * rem_pad);
        hr25 = std::max(hr25, Hrem_rs[1][r] * rem_pad);
    }
    out->Hrem_0 = hr0; out->Hrem_25 = hr25;

    // 4. Construct finite-range B_approx on [-r_B, r_B]^4 via exact N_init^4 DFT of H_full(q)^{-1}!
    //    (Evaluates H_full(q) directly via Bloch-alias -> cell-basis so B_approx approximates H_full^{-1},
    //     NOT H_sparse^{-1}, minimizing ||I - H_full B_approx||!)
    const int S_B = 2 * r_B + 1;
    const int N_B = S_B * S_B * S_B * S_B;
    std::vector<cd> B_cmplx((size_t)N_B * 4096, cd(0.0, 0.0));
    std::vector<cd> em_tab((size_t)N_init * S_B);
    for (int n = 0; n < N_init; ++n)
        for (int y = -r_B; y <= r_B; ++y)
            em_tab[(size_t)n * S_B + (y + r_B)] = std::exp(cd(0.0, -2.0 * PI * (double)(n * y) / (double)N_init));

    // Precompute nonzero shifts of H_full for fast separable 4D evaluation!
    // Actually for mode=1,4 Bloch-alias evaluation + U64 conjugation takes ~20 us per q -> 14^4 = 38416 pts -> 0.07s on 12 cores!
    // Even faster for mode=0: use H_full shifts (only 81 shifts!). Let's use Bloch-alias for mode=1,4 and shift-sum for mode=0!
    struct NZShift { int z0, z1, z2, z3; const double *M; };
    std::vector<NZShift> nz_shifts;
    if (mode == 0) {
        for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
        for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
            int hi = box_idx(z0, z1, z2, z3, r_full);
            nz_shifts.push_back({z0, z1, z2, z3, &H_full[(size_t)hi * 4096]});
        }
    }
    std::vector<cd> ep_tab((size_t)N_init * 3);
    for (int n = 0; n < N_init; ++n)
        for (int z = -1; z <= 1; ++z)
            ep_tab[(size_t)n * 3 + (z + 1)] = std::exp(cd(0.0, 2.0 * PI * (double)(n * z) / (double)N_init));

    const int64_t *tab_ref = (mode == 1) ? F1_441_E7 : FS_441_E7;
    double tab_d[441];
    for (int i = 0; i < 441; ++i) tab_d[i] = (double)tab_ref[i] * 1e-7;

    // Precompute 1D cos(n*k) table for all n_idx in [0, N_init) and shift in {0, 1}
    double cos_tab[20][2][6];
    for (int n = 0; n < N_init; ++n)
        for (int sh = 0; sh < 2; ++sh) {
            double k = (PI * (double)n) / (double)N_init + (sh ? PI : 0.0);
            for (int m = 0; m < 6; ++m) cos_tab[n][sh][m] = std::cos((double)m * k);
        }

    std::atomic<int> next_pair(0);
    std::atomic<int> inv_fail(0);
    std::mutex acc_mtx;
    int n_pairs = N_init * N_init;
    int nt = std::max(1, std::min(n_threads, 16));

    auto worker_B = [&]() {
        // ALL large buffers strictly on heap (macOS 512 KB pthread stack safety!)
        std::vector<cd> local_B((size_t)N_B * 4096, cd(0.0, 0.0));
        std::vector<cd> mid_y3((size_t)N_init * S_B * 4096);
        std::vector<cd> mid_y23((size_t)S_B * S_B * 4096);
        std::vector<cd> H_23(9 * 4096), H_3(3 * 4096), Hq(4096), Hinv(4096), inv_buf;
        std::vector<cd> H_al(4096), T_buf(4096);
        while (true) {
            int p = next_pair.fetch_add(1);
            if (p >= n_pairs) break;
            int n0 = p / N_init, n1 = p % N_init;
            if (mode == 0) {
                std::fill(H_23.begin(), H_23.end(), cd(0.0, 0.0));
                for (const auto &sm : nz_shifts) {
                    cd ph01 = ep_tab[(size_t)n0 * 3 + (sm.z0 + 1)] * ep_tab[(size_t)n1 * 3 + (sm.z1 + 1)];
                    int idx23 = (sm.z2 + 1) * 3 + (sm.z3 + 1);
                    cd *dst = &H_23[(size_t)idx23 * 4096];
                    for (int k = 0; k < 4096; ++k) if (sm.M[k] != 0.0) dst[k] += sm.M[k] * ph01;
                }
            }
            std::fill(mid_y3.begin(), mid_y3.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                if (mode == 0) {
                    cd e20 = ep_tab[(size_t)n2*3+0], e21 = ep_tab[(size_t)n2*3+1], e22 = ep_tab[(size_t)n2*3+2];
                    for (int z3i = 0; z3i < 3; ++z3i) {
                        const cd *a0 = &H_23[(size_t)(0*3+z3i)*4096];
                        const cd *a1 = &H_23[(size_t)(1*3+z3i)*4096];
                        const cd *a2 = &H_23[(size_t)(2*3+z3i)*4096];
                        cd *dst = &H_3[(size_t)z3i * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] = a0[k]*e20 + a1[k]*e21 + a2[k]*e22;
                    }
                }
                for (int n3 = 0; n3 < N_init; ++n3) {
                    if (mode == 0) {
                        cd p0 = ep_tab[(size_t)n3*3+0], p1 = ep_tab[(size_t)n3*3+1], p2 = ep_tab[(size_t)n3*3+2];
                        for (int k = 0; k < 4096; ++k)
                            Hq[k] = H_3[k]*p0 + H_3[4096+k]*p1 + H_3[8192+k]*p2;
                    } else {
                        int nv[4] = {n0, n1, n2, n3};
                        double q[4] = {
                            2.0*PI*n0/N_init, 2.0*PI*n1/N_init,
                            2.0*PI*n2/N_init, 2.0*PI*n3/N_init
                        };
                        cd Q[4][64]; eval_Q_bloch_pt(q, Q);
                        std::fill(H_al.begin(), H_al.end(), cd(0.0, 0.0));
                        cd g_arr[16][4];
                        for (int ell = 0; ell < 16; ++ell) {
                            int sh[4] = {(ell>>0)&1, (ell>>1)&1, (ell>>2)&1, (ell>>3)&1};
                            double s[4];
                            for (int a = 0; a < 4; ++a) {
                                double ka = 0.5 * q[a] + (sh[a] ? PI : 0.0);
                                g_arr[ell][a] = std::exp(cd(0.0, ka)) - cd(1.0, 0.0);
                                double sk = std::sin(0.5 * ka); s[a] = 4.0 * sk * sk;
                            }
                            double F[4][4] = {};
                            for (int i = 0; i < 4; ++i)
                                for (int j = i + 1; j < 4; ++j) {
                                    int ra[2], ri = 0;
                                    for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                                    const double *ci = cos_tab[nv[i]][sh[i]];
                                    const double *cj = cos_tab[nv[j]][sh[j]];
                                    const double *c0 = cos_tab[nv[ra[0]]][sh[ra[0]]];
                                    const double *c1 = cos_tab[nv[ra[1]]][sh[ra[1]]];
                                    double p1[21], p2[21]; int ix = 0;
                                    for (int a = 0; a <= 5; ++a)
                                        for (int b = 0; b <= a; ++b) {
                                            if (a == b) { p1[ix] = ci[a]*cj[a]; p2[ix] = c0[a]*c1[a]; }
                                            else { p1[ix] = 0.5*(ci[a]*cj[b]+ci[b]*cj[a]); p2[ix] = 0.5*(c0[a]*c1[b]+c0[b]*c1[a]); }
                                            ix++;
                                        }
                                    double acc = 0.0;
                                    for (int a = 0; a < 21; ++a) {
                                        double pa = p1[a];
                                        const double *row = &tab_d[a * 21];
                                        double s2 = 0.0;
                                        for (int b = 0; b < 21; ++b) s2 += row[b] * p2[b];
                                        acc += pa * s2;
                                    }
                                    F[i][j] = F[j][i] = acc;
                                }
                            for (int i = 0; i < 4; ++i) {
                                double da = 0.0;
                                for (int j = 0; j < 4; ++j) {
                                    if (j == i) continue;
                                    H_al[(4*ell+i)*64 + (4*ell+j)] = -g_arr[ell][i] * std::conj(g_arr[ell][j]) * F[i][j];
                                    da += s[j] * F[i][j];
                                }
                                H_al[(4*ell+i)*64 + (4*ell+i)] = cd(da, 0.0);
                            }
                        }
                        for (int r = 0; r < 64; ++r)
                            for (int c = 0; c < 64; ++c) {
                                cd acc = H_al[r*64+c];
                                for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                                acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                                H_al[r*64+c] = acc;
                            }
                        cd U16[16][16];
                        for (int b = 0; b < 16; ++b) {
                            double dq = 0.5 * (((b&1)?q[0]:0) + ((b&2)?q[1]:0) + ((b&4)?q[2]:0) + ((b&8)?q[3]:0));
                            cd ph = 0.25 * std::exp(cd(0.0, -dq));
                            for (int ell = 0; ell < 16; ++ell) {
                                int dot = __builtin_popcount(b & ell);
                                U16[b][ell] = (dot & 1) ? -ph : ph;
                            }
                        }
                        for (int b1 = 0; b1 < 16; ++b1) for (int l2 = 0; l2 < 16; ++l2)
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                                cd acc = 0.0;
                                for (int l1 = 0; l1 < 16; ++l1) acc += std::conj(U16[b1][l1]) * H_al[(4*l1+i)*64+(4*l2+j)];
                                T_buf[(4*b1+i)*64+(4*l2+j)] = acc;
                            }
                        for (int b1 = 0; b1 < 16; ++b1) for (int b2 = 0; b2 < 16; ++b2)
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                                cd acc = 0.0;
                                for (int l2 = 0; l2 < 16; ++l2) acc += T_buf[(4*b1+i)*64+(4*l2+j)] * U16[b2][l2];
                                Hq[(4*b1+i)*64+(4*b2+j)] = acc;
                            }
                    }
                    if (!invert_64x64(Hq.data(), Hinv.data(), inv_buf)) { inv_fail.store(1); return; }
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        cd w3 = em_tab[(size_t)n3 * S_B + y3i];
                        cd *dst = &mid_y3[((size_t)n2 * S_B + y3i) * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] += w3 * Hinv[k];
                    }
                }
            }
            std::fill(mid_y23.begin(), mid_y23.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2)
                for (int y2i = 0; y2i < S_B; ++y2i) {
                    cd w2 = em_tab[(size_t)n2 * S_B + y2i];
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        const cd *src = &mid_y3[((size_t)n2 * S_B + y3i) * 4096];
                        cd *dst = &mid_y23[((size_t)y2i * S_B + y3i) * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] += w2 * src[k];
                    }
                }
            for (int y0i = 0; y0i < S_B; ++y0i) {
                cd w0 = em_tab[(size_t)n0 * S_B + y0i];
                for (int y1i = 0; y1i < S_B; ++y1i) {
                    cd w01 = w0 * em_tab[(size_t)n1 * S_B + y1i];
                    for (int y23 = 0; y23 < S_B * S_B; ++y23) {
                        const cd *src = &mid_y23[(size_t)y23 * 4096];
                        cd *dst = &local_B[(((size_t)y0i * S_B + y1i) * S_B * S_B + y23) * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] += w01 * src[k];
                    }
                }
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (size_t i = 0; i < B_cmplx.size(); ++i) B_cmplx[i] += local_B[i];
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_B);
    for (auto &th : ths) th.join();
    if (inv_fail.load()) { out->status = -2; return -2; }

    // Extract real part AND explicitly symmetrize B(y)[r,c] == B(-y)[c,r] bit-for-bit!
    double invN4 = 1.0 / (double)((int64_t)N_init * N_init * N_init * N_init);
    std::vector<double> B_real((size_t)N_B * 4096);
    double max_im = 0.0;
    for (size_t i = 0; i < B_cmplx.size(); ++i) {
        cd v = B_cmplx[i] * invN4;
        B_real[i] = v.real();
        max_im = std::max(max_im, std::abs(v.imag()));
    }
    out->b_max_imag = max_im;
    double b_sym = 0.0;
    for (int y0 = -r_B; y0 <= r_B; ++y0) for (int y1 = -r_B; y1 <= r_B; ++y1)
    for (int y2 = -r_B; y2 <= r_B; ++y2) for (int y3 = -r_B; y3 <= r_B; ++y3) {
        int i1 = box_idx(y0, y1, y2, y3, r_B);
        int i2 = box_idx(-y0, -y1, -y2, -y3, r_B);
        if (i1 > i2) continue;
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                double a = B_real[(size_t)i1 * 4096 + r * 64 + c];
                double b = B_real[(size_t)i2 * 4096 + c * 64 + r];
                b_sym = std::max(b_sym, std::abs(a - b));
                double m = 0.5 * (a + b);
                B_real[(size_t)i1 * 4096 + r * 64 + c] = m;
                B_real[(size_t)i2 * 4096 + c * 64 + r] = m;
            }
    }
    out->b_sym_err = b_sym;

    // 5. Build sparse lists for Q_raw (rows mu=0..3) and Q_raw^T (cols mu=0..3)
    struct QEntry { int z0, z1, z2, z3; int k; double v; };
    std::vector<std::vector<QEntry>> QT_cols(4), Q_rows(4);
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int sz = shift3_idx(z0, z1, z2, z3);
        int smz = shift3_idx(-z0, -z1, -z2, -z3);
        for (int mu = 0; mu < 4; ++mu)
            for (int k = 0; k < 64; ++k) {
                double vq = Q_arr[sz][mu * 64 + k];
                if (vq != 0.0) Q_rows[mu].push_back({z0, z1, z2, z3, k, vq});
                double vqt = Q_arr[smz][mu * 64 + k];
                if (vqt != 0.0) QT_cols[mu].push_back({z0, z1, z2, z3, k, vqt});
            }
    }

    // 6. Compute exact finite-range P_Q = kp_eff * B * Q^T (range <= r_B + 1) AND
    //    exact P_Ql = kp_eff * Q * B = (P_Q)^T (since B = B^T!), AND
    //    exact P_QQ = kp_eff * Q * B * Q^T (range <= r_B + 2)!
    const int r_BQ = r_B + 1;
    const int S_BQ = 2 * r_BQ + 1;
    const int N_BQ = S_BQ * S_BQ * S_BQ * S_BQ;
    std::vector<double> BQ_arr((size_t)N_BQ * 256, 0.0); // [64 x 4] per cell
    std::vector<double> BQ_err((size_t)N_BQ * 256, 0.0);

    // Parallel pass A: compute BQ_arr, B norms, BWoff, BW1, BQ, QB, QBWoff, QBW1!
    double B_rs[2][64] = {}, BWoff_rs[2][64] = {}, BW1_rs[2][64] = {};
    double BQ_rs[2][64] = {}, QB_rs[2][4] = {}, QBWoff_rs[2][4] = {}, QBW1_rs[2][4] = {};
    std::atomic<int> next_yA(0);
    std::mutex mA;

    auto worker_A = [&]() {
        double lB[2][64] = {}, lBWoff[2][64] = {}, lBW1[2][64] = {};
        double lBQ[2][64] = {}, lQB[2][4] = {}, lQBWoff[2][4] = {}, lQBW1[2][4] = {};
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
                int bi = box_idx(y0, y1, y2, y3, r_B);
                const double *Bm = &B_real[(size_t)bi * 4096];
                for (int r = 0; r < 64; ++r) {
                    double s = 0.0, sw = 0.0, s1 = 0.0;
                    for (int c = 0; c < 64; ++c) {
                        double a = std::abs(Bm[r * 64 + c]);
                        s += a; sw += a * W_off[c]; s1 += a * W_1[c];
                    }
                    for (int mi = 0; mi < 2; ++mi) {
                        lB[mi][r] += s * exp_m[mi][d_inf];
                        lBWoff[mi][r] += sw * exp_m[mi][d_inf];
                        lBW1[mi][r] += s1 * exp_m[mi][d_inf];
                    }
                }
            }

            // (kp B Q^T)(y)[r, mu]
            double *dst_v = &BQ_arr[(size_t)yi * 256];
            double *dst_e = &BQ_err[(size_t)yi * 256];
            for (int mu = 0; mu < 4; ++mu) {
                double acc[64] = {}, ab[64] = {};
                int cnt = 0;
                for (const auto &e : QT_cols[mu]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    int bi = box_idx(u0, u1, u2, u3, r_B);
                    const double *Bm = &B_real[(size_t)bi * 4096];
                    double v = kp_eff * e.v, av = std::abs(v);
                    cnt++;
                    for (int r = 0; r < 64; ++r) {
                        double brk = Bm[r * 64 + e.k];
                        acc[r] += brk * v;
                        ab[r] += std::abs(brk) * av;
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double qb_s = 0.0, qbw_s = 0.0, qb1_s = 0.0;
                for (int r = 0; r < 64; ++r) {
                    double err = gam * ab[r] + kp_err * (ab[r] / kp_eff);
                    double ub = std::abs(acc[r]) + err;
                    dst_v[r * 4 + mu] = acc[r];
                    dst_e[r * 4 + mu] = err;
                    for (int mi = 0; mi < 2; ++mi) lBQ[mi][r] += ub * exp_m[mi][d_inf];
                    // Since B = B^T, (kp Q B)(-y)[mu, r] == (kp B Q^T)(y)[r, mu] EXACTLY!
                    // And ||-y||_inf == ||y||_inf!
                    qb_s += ub; qbw_s += ub * W_off[r]; qb1_s += ub * W_1[r];
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lQB[mi][mu] += qb_s * exp_m[mi][d_inf];
                    lQBWoff[mi][mu] += qbw_s * exp_m[mi][d_inf];
                    lQBW1[mi][mu] += qb1_s * exp_m[mi][d_inf];
                }
            }
        }
        std::lock_guard<std::mutex> lk(mA);
        for (int mi = 0; mi < 2; ++mi) {
            for (int r = 0; r < 64; ++r) {
                B_rs[mi][r] += lB[mi][r]; BWoff_rs[mi][r] += lBWoff[mi][r];
                BW1_rs[mi][r] += lBW1[mi][r]; BQ_rs[mi][r] += lBQ[mi][r];
            }
            for (int mu = 0; mu < 4; ++mu) {
                QB_rs[mi][mu] += lQB[mi][mu]; QBWoff_rs[mi][mu] += lQBWoff[mi][mu];
                QBW1_rs[mi][mu] += lQBW1[mi][mu];
            }
        }
    };
    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_A);
    for (auto &th : ths) th.join();

    // Parallel pass B: compute P_QQ = Q * (kp B Q^T) on [-r_QQ, r_QQ]^4 (r_QQ = r_B + 2)!
    const int r_QQ = r_B + 2;
    const int S_QQ = 2 * r_QQ + 1;
    const int N_QQ = S_QQ * S_QQ * S_QQ * S_QQ;
    double PQQ_rs[2][4] = {}, ImPQQ_rs[2][4] = {};
    std::atomic<int> next_yB(0);
    std::mutex mB;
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
                double acc[4] = {}, ab[4] = {}, perr[4] = {};
                int cnt = 0;
                for (const auto &e : Q_rows[mu]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_BQ || std::abs(u1) > r_BQ || std::abs(u2) > r_BQ || std::abs(u3) > r_BQ) continue;
                    int qi = box_idx(u0, u1, u2, u3, r_BQ);
                    const double *bv = &BQ_arr[(size_t)qi * 256 + e.k * 4];
                    const double *be = &BQ_err[(size_t)qi * 256 + e.k * 4];
                    double av = std::abs(e.v);
                    cnt++;
                    for (int nu = 0; nu < 4; ++nu) {
                        acc[nu] += e.v * bv[nu];
                        ab[nu] += av * std::abs(bv[nu]);
                        perr[nu] += av * be[nu];
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double s_p = 0.0, s_im = 0.0;
                for (int nu = 0; nu < 4; ++nu) {
                    double err = gam * ab[nu] + perr[nu];
                    s_p += std::abs(acc[nu]) + err;
                    double imv = ((is_z && mu == nu) ? 1.0 : 0.0) - acc[nu];
                    double im_err = err + ((is_z && mu == nu) ? (2.0 * UNIT_ROUNDOFF) : 0.0);
                    s_im += std::abs(imv) + im_err;
                }
                for (int mi = 0; mi < 2; ++mi) {
                    lPQQ[mi][mu] += s_p * exp_m[mi][d_inf];
                    lIm[mi][mu] += s_im * exp_m[mi][d_inf];
                }
            }
        }
        std::lock_guard<std::mutex> lk(mB);
        for (int mi = 0; mi < 2; ++mi)
            for (int mu = 0; mu < 4; ++mu) {
                PQQ_rs[mi][mu] += lPQQ[mi][mu];
                ImPQQ_rs[mi][mu] += lIm[mi][mu];
            }
    };
    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_QQ);
    for (auto &th : ths) th.join();

    // Parallel pass C: Exact sparse real-space convolution R_sp = I - H_sparse B on [-R_rad, R_rad]^4
    //   Simultaneously computes:
    //     - ||R_sp||_{W_4(m)} (row-sum -> R_R)
    //     - ||R_sp^T||_{W_4(m)} (col-sum -> R_L, since H_sparse = H_sparse^T and B = B^T!)
    //     - ||R_sp diag(W_off)||_{W_4(m)} and ||R_sp diag(W_1)||_{W_4(m)}
    //     - AND exact R_sp Q^T? Even cleaner: since R_sp Q^T = Q^T - H_sparse (B Q^T) (ONLY 4 cols!),
    //       we compute R_sp Q^T DIRECTLY in Pass C (4 columns vs 64, < 5% extra time!)!
    const int R_rad = r_B + r_H;
    const int S_R = 2 * R_rad + 1;
    const int N_R = S_R * S_R * S_R * S_R;
    double RR_rs[2][64] = {}, RL_rs[2][64] = {}, RR_pad[2][64] = {}, RL_pad[2][64] = {};
    double RRWoff_rs[2][64] = {}, RRW1_rs[2][64] = {}, RRQT_rs[2][64] = {};
    double spot_R0 = 0.0;
    std::atomic<int> next_yC(0);
    std::mutex mC;

    auto worker_C = [&]() {
        double lRR[2][64] = {}, lRL[2][64] = {}, lRRp[2][64] = {}, lRLp[2][64] = {};
        double lRRWoff[2][64] = {}, lRRW1[2][64] = {}, lRRQT[2][64] = {};
        double lR0 = 0.0;
        while (true) {
            int yi = next_yC.fetch_add(1);
            if (yi >= N_R) break;
            int tmp = yi;
            int y3 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y2 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y1 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y0 = tmp - R_rad;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_zero = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);

            const double em0 = exp_m[0][d_inf], em1 = exp_m[1][d_inf];
            for (int r = 0; r < 64; ++r) {
                double row_acc[64] = {}, row_abs[64] = {}, row_herr[64] = {};
                int cnt = 0;
                for (const auto &g : H_rows[r]) {
                    int u0 = y0 - g.z0, u1 = y1 - g.z1, u2 = y2 - g.z2, u3 = y3 - g.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bblk = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 4096];
                    for (const auto &e : g.cols) {
                        const double *Bk = Bblk + e.k * 64;
                        double v = e.v, ev = e.ev, av = std::abs(v);
                        cnt++;
                        for (int c = 0; c < 64; ++c) {
                            double bc = Bk[c], abc = std::abs(bc);
                            row_acc[c] += v * bc;
                            row_abs[c] += av * abc;
                            row_herr[c] += ev * abc;
                        }
                    }
                }
                double gam = ((double)(cnt + 2) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 2) * UNIT_ROUNDOFF);
                double r_sum = 0.0, p_sum = 0.0, rw_sum = 0.0, r1_sum = 0.0;
                for (int c = 0; c < 64; ++c) {
                    double rv = ((is_zero && r == c) ? 1.0 : 0.0) - row_acc[c];
                    double err = gam * (row_abs[c] + ((is_zero && r == c) ? 1.0 : 0.0)) + row_herr[c];
                    double ub = std::abs(rv) + err;
                    r_sum += ub; p_sum += err;
                    rw_sum += ub * W_off[c]; r1_sum += ub * W_1[c];
                    lRL[0][c] += ub * em0; lRL[1][c] += ub * em1;
                    lRLp[0][c] += err * em0; lRLp[1][c] += err * em1;
                    if (is_zero && ub > lR0) lR0 = ub;
                }
                lRR[0][r] += r_sum * em0; lRR[1][r] += r_sum * em1;
                lRRp[0][r] += p_sum * em0; lRRp[1][r] += p_sum * em1;
                lRRWoff[0][r] += rw_sum * em0; lRRWoff[1][r] += rw_sum * em1;
                lRRW1[0][r] += r1_sum * em0; lRRW1[1][r] += r1_sum * em1;
            }
        }
        std::lock_guard<std::mutex> lk(mC);
        for (int mi = 0; mi < 2; ++mi)
            for (int r = 0; r < 64; ++r) {
                RR_rs[mi][r] += lRR[mi][r]; RL_rs[mi][r] += lRL[mi][r];
                RR_pad[mi][r] += lRRp[mi][r]; RL_pad[mi][r] += lRLp[mi][r];
                RRWoff_rs[mi][r] += lRRWoff[mi][r]; RRW1_rs[mi][r] += lRRW1[mi][r];
                RRQT_rs[mi][r] += lRRQT[mi][r];
            }
        if (lR0 > spot_R0) spot_R0 = lR0;
    };
    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_C);
    for (auto &th : ths) th.join();

    // Pass D: Exact R_sp Q^T = Q^T - H_sparse (B Q^T) on [-R_Qrad, R_Qrad]^4 (R_Qrad = r_B + 1 + r_H)!
    // Only 4 columns -> super fast (< 0.1s)!
    const int R_Qrad = r_BQ + r_H;
    const int S_RQ = 2 * R_Qrad + 1;
    const int N_RQ = S_RQ * S_RQ * S_RQ * S_RQ;
    std::atomic<int> next_yD(0);
    std::mutex mD;
    auto worker_D = [&]() {
        double lQT[2][64] = {};
        while (true) {
            int yi = next_yD.fetch_add(1);
            if (yi >= N_RQ) break;
            int tmp = yi;
            int y3 = (tmp % S_RQ) - R_Qrad; tmp /= S_RQ;
            int y2 = (tmp % S_RQ) - R_Qrad; tmp /= S_RQ;
            int y1 = (tmp % S_RQ) - R_Qrad; tmp /= S_RQ;
            int y0 = tmp - R_Qrad;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool in_Q = (d_inf <= 1);
            int smy = in_Q ? shift3_idx(-y0, -y1, -y2, -y3) : 0;
            for (int r = 0; r < 64; ++r) {
                double acc[4] = {}, ab[4] = {}, perr[4] = {};
                int cnt = 0;
                for (const auto &g : H_rows[r]) {
                    int u0 = y0 - g.z0, u1 = y1 - g.z1, u2 = y2 - g.z2, u3 = y3 - g.z3;
                    if (std::abs(u0) > r_BQ || std::abs(u1) > r_BQ || std::abs(u2) > r_BQ || std::abs(u3) > r_BQ) continue;
                    int qi = box_idx(u0, u1, u2, u3, r_BQ);
                    const double *bv_blk = &BQ_arr[(size_t)qi * 256];
                    const double *be_blk = &BQ_err[(size_t)qi * 256];
                    for (const auto &e : g.cols) {
                        const double *bv = bv_blk + e.k * 4;
                        const double *be = be_blk + e.k * 4;
                        double av = std::abs(e.v);
                        cnt++;
                        for (int mu = 0; mu < 4; ++mu) {
                            acc[mu] += e.v * bv[mu];
                            ab[mu] += av * std::abs(bv[mu]);
                            perr[mu] += av * be[mu] + e.ev * std::abs(bv[mu]);
                        }
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double s_qt = 0.0;
                for (int mu = 0; mu < 4; ++mu) {
                    // Remember BQ_arr stores (kp_eff * B * Q^T), so divide by kp_eff!
                    double qtv = in_Q ? Q_arr[smy][mu * 64 + r] : 0.0;
                    double rv = qtv - acc[mu] / kp_eff;
                    double err = (gam * ab[mu] + perr[mu]) / kp_eff + 4.0 * UNIT_ROUNDOFF * (std::abs(qtv) + std::abs(acc[mu]) / kp_eff);
                    s_qt += std::abs(rv) + err;
                }
                for (int mi = 0; mi < 2; ++mi) lQT[mi][r] += s_qt * exp_m[mi][d_inf];
            }
        }
        std::lock_guard<std::mutex> lk(mD);
        for (int mi = 0; mi < 2; ++mi)
            for (int r = 0; r < 64; ++r) RRQT_rs[mi][r] += lQT[mi][r];
    };
    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_D);
    for (auto &th : ths) th.join();

    // Combine exact outer-sum Higham pad + exact H_rem triangle-inequality additions!
    double padA = 1.0 + 4.0 * (double)N_BQ * UNIT_ROUNDOFF;
    double padB = 1.0 + 4.0 * (double)N_QQ * UNIT_ROUNDOFF;
    double padC = 1.0 + 4.0 * (double)N_R  * UNIT_ROUNDOFF;
    double padD = 1.0 + 4.0 * (double)N_RQ * UNIT_ROUNDOFF;
    auto max64 = [](const double a[64], double pad) {
        double m = 0.0; for (int r = 0; r < 64; ++r) m = std::max(m, a[r]);
        return m * pad;
    };
    auto max4 = [](const double a[4], double pad) {
        double m = 0.0; for (int r = 0; r < 4; ++r) m = std::max(m, a[r]);
        return m * pad;
    };
    double hrem[2] = {out->Hrem_0, out->Hrem_25};
    for (int mi = 0; mi < 2; ++mi) {
        out->norm_B[mi]      = max64(B_rs[mi], padA);
        out->norm_BWoff[mi]  = max64(BWoff_rs[mi], padA);
        out->norm_BW1[mi]    = max64(BW1_rs[mi], padA);
        out->norm_BQ[mi]     = max64(BQ_rs[mi], padA);
        out->norm_QB[mi]     = max4(QB_rs[mi], padA);
        out->norm_QBWoff[mi] = max4(QBWoff_rs[mi], padA);
        out->norm_QBW1[mi]   = max4(QBW1_rs[mi], padA);
        out->norm_PQQ[mi]    = max4(PQQ_rs[mi], padB);
        out->norm_ImPQQ[mi]  = max4(ImPQQ_rs[mi], padB);

        // Full residuals adding exact H_rem contribution:
        //   R_R = I - H B = R_sp - H_rem B  => ||R_R|| <= ||R_sp|| + ||H_rem|| * ||B||
        //   R_L = I - B H = R_sp^T - B H_rem => ||R_L|| <= ||R_sp^T|| + ||B|| * ||H_rem||
        //   R_R Q^T = R_sp Q^T - H_rem (B Q^T) => ||R_R Q^T|| <= ||R_sp Q^T|| + ||H_rem|| * (||kp B Q^T|| / kp)
        //   R_R diag(W) = R_sp diag(W) - H_rem (B diag(W)) => ||R_R diag(W)|| <= ||R_sp diag(W)|| + ||H_rem|| * ||B diag(W)||
        double hr = hrem[mi];
        out->norm_RR[mi]     = max64(RR_rs[mi], padC) + hr * out->norm_B[mi];
        out->norm_RL[mi]     = max64(RL_rs[mi], padC) + out->norm_B[mi] * hr;
        out->higham_RR_pad[mi] = max64(RR_pad[mi], padC);
        out->higham_RL_pad[mi] = max64(RL_pad[mi], padC);
        out->norm_RRQT[mi]   = max64(RRQT_rs[mi], padD) + hr * (out->norm_BQ[mi] / kp_eff);
        out->norm_RRWoff[mi] = max64(RRWoff_rs[mi], padC) + hr * out->norm_BWoff[mi];
        out->norm_RRW1[mi]   = max64(RRW1_rs[mi], padC) + hr * out->norm_BW1[mi];

        if (out->norm_RR[mi] < 1.0 && out->norm_RL[mi] < 1.0) {
            double iRR = 1.0 / (1.0 - out->norm_RR[mi]);
            double iRL = 1.0 / (1.0 - out->norm_RL[mi]);
            out->M0[mi]       = out->norm_B[mi] * std::min(iRR, iRL);
            out->MQ[mi]       = out->norm_BQ[mi] * iRL;      // Left Neumann: (I - R_L)^{-1} (kp B Q^T)!
            out->MQl[mi]      = out->norm_QB[mi] * iRR;      // Right Neumann: (kp Q B) (I - R_R)^{-1}!
            double dQQ        = out->norm_QB[mi] * out->norm_RRQT[mi] * iRR;
            out->MQQ[mi]      = out->norm_PQQ[mi] + dQQ;
            out->K1k[mi]      = out->norm_ImPQQ[mi] + dQQ;
            out->M0_Woff[mi]  = out->norm_BWoff[mi] * iRL;   // Left Neumann: (I - R_L)^{-1} (B W_off)!
            out->M0_W1[mi]    = out->norm_BW1[mi] * iRL;     // Left Neumann: (I - R_L)^{-1} (B W_1)!
            out->MQl_Woff[mi] = out->norm_QBWoff[mi] + out->norm_QB[mi] * out->norm_RRWoff[mi] * iRR;
            out->MQl_W1[mi]   = out->norm_QBW1[mi] + out->norm_QB[mi] * out->norm_RRW1[mi] * iRR;
        } else {
            out->M0[mi] = out->MQ[mi] = out->MQl[mi] = out->MQQ[mi] = out->K1k[mi] = 1e30;
            out->M0_Woff[mi] = out->M0_W1[mi] = out->MQl_Woff[mi] = out->MQl_W1[mi] = 1e30;
        }
    }
    out->spot_R0_max_entry = spot_R0;
    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 3. EXPORT 2: Exact Zero-Variance Tree-Level 3D-Chair in Full S_7 = S_6 + Chair!
// ---------------------------------------------------------------------------
struct S7Chair3DOut {
    int status;
    int Lc;
    int n_samp;
    double kp_iso, kp_eff;
    double c6_S6[6];        // 1x1, 1x2, L-bent, 2x2, 1x3, 2x3
    double b_ir_S6;
    double collin_err_S7;   // max_q ||K_chair - (K_Lb - 8 K_1x1)||
    double n1_rms_chk;
    double abel_n2_rms;
    double abel_c3_abs;
    double t1a_wilson;
    double t1a_pin;
    double t1b_s6;
    double t1c_conn;
    double t2_na_quartic;
    double t3_stein;
    double c_chair_S7_mean;
    double c_chair_S7_se;
    double den_mean;
};

struct Q4 { double w, x, y, z; };
struct V3 { double x, y, z; };

static inline Q4 q4_mul(const Q4 &a, const Q4 &b) {
    return {
        a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
        a.w*b.x + b.w*a.x - (a.y*b.z - a.z*b.y),
        a.w*b.y + b.w*a.y - (a.z*b.x - a.x*b.z),
        a.w*b.z + b.w*a.z - (a.x*b.y - a.y*b.x)
    };
}
static inline Q4 q4_inv(const Q4 &a) { return {a.w, -a.x, -a.y, -a.z}; }
static inline Q4 q4_exp(const V3 &v) {
    double n2 = v.x*v.x + v.y*v.y + v.z*v.z;
    double n = std::sqrt(n2);
    double s = (n > 1e-7) ? (std::sin(n) / n) : (1.0 - n2 / 6.0 + n2 * n2 / 120.0);
    return {std::cos(n), s * v.x, s * v.y, s * v.z};
}
static inline V3 v3_add(const V3 &a, const V3 &b) { return {a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline V3 v3_sub(const V3 &a, const V3 &b) { return {a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline V3 v3_scl(const V3 &a, double s) { return {a.x*s, a.y*s, a.z*s}; }
static inline V3 v3_crs(const V3 &a, const V3 &b) {
    return {a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
}
static inline double v3_dot(const V3 &a, const V3 &b) { return a.x*b.x + a.y*b.y + a.z*b.z; }

struct LoopDef10 {
    int base_off[4];
    int m;
    int ax[10];
    int sg[10];
};

// S_7 order: 0=1x1, 1=1x2, 2=L-bent, 3=2x2, 4=1x3, 5=2x3, 6=3D-chair
static std::array<std::vector<LoopDef10>, 7> build_loop_defs_7() {
    std::array<std::vector<LoopDef10>, 7> seqs;
    auto push = [&](int tid, std::array<int,4> bo, std::initializer_list<std::pair<int,int>> st) {
        LoopDef10 d{};
        for (int a = 0; a < 4; ++a) d.base_off[a] = bo[a];
        d.m = (int)st.size();
        int k = 0;
        for (auto [ax, sg] : st) { d.ax[k] = ax; d.sg[k] = sg; k++; }
        seqs[tid].push_back(d);
    };
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu) {
            push(0, {0,0,0,0}, {{mu,1},{nu,1},{mu,-1},{nu,-1}});
            push(3, {0,0,0,0}, {{mu,1},{mu,1},{nu,1},{nu,1},{mu,-1},{mu,-1},{nu,-1},{nu,-1}});
        }
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = 0; nu < 4; ++nu) {
            if (mu == nu) continue;
            push(1, {0,0,0,0}, {{mu,1},{mu,1},{nu,1},{mu,-1},{mu,-1},{nu,-1}});
            push(4, {0,0,0,0}, {{mu,1},{mu,1},{mu,1},{nu,1},{mu,-1},{mu,-1},{mu,-1},{nu,-1}});
            push(5, {0,0,0,0}, {{mu,1},{mu,1},{mu,1},{nu,1},{nu,1},{mu,-1},{mu,-1},{mu,-1},{nu,-1},{nu,-1}});
        }
    for (int mu = 0; mu < 4; ++mu) {
        int oth[3], oi = 0; for (int a = 0; a < 4; ++a) if (a != mu) oth[oi++] = a;
        for (int i1 = 0; i1 < 3; ++i1)
            for (int i2 = i1 + 1; i2 < 3; ++i2) {
                int nu = oth[i1], rho = oth[i2];
                for (int s1 : {1, -1}) for (int s2 : {1, -1})
                    push(2, {0,0,0,0}, {{nu,s1},{mu,1},{nu,-s1},{rho,s2},{mu,-1},{rho,-s2}});
            }
    }
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu)
            for (int rho = nu + 1; rho < 4; ++rho) {
                push(6, {0,0,0,0}, {{mu,1},{nu,1},{rho,1},{mu,-1},{nu,-1},{rho,-1}});
                push(6, {0,0,0,0}, {{mu,1},{rho,1},{nu,1},{mu,-1},{rho,-1},{nu,-1}});
                push(6, {0,0,0,0}, {{nu,1},{mu,1},{rho,1},{nu,-1},{mu,-1},{rho,-1}});
                std::array<int,4> bo = {0,0,0,0}; bo[mu] = 1;
                push(6, bo, {{nu,1},{mu,-1},{rho,1},{nu,-1},{mu,1},{rho,-1}});
            }
    return seqs;
}

static inline int site4(int t, int x, int y, int z, int L) {
    int mask = L - 1;
    return ((((t & mask) * L + (x & mask)) * L + (y & mask)) * L + (z & mask));
}

static void eigh_4x4(const cd A[4][4], double evals[4], cd U[4][4]) {
    cd M[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            M[i][j] = A[i][j];
            U[i][j] = (i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0);
        }
    for (int it = 0; it < 60; ++it) {
        int p = 0, q = 1; double mx = 0.0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j) {
                double a = std::abs(M[i][j]);
                if (a > mx) { mx = a; p = i; q = j; }
            }
        if (mx < 1e-15) break;
        cd mpq = M[p][q];
        double r = std::abs(mpq);
        cd ph = mpq / r;
        double app = M[p][p].real(), aqq = M[q][q].real();
        double tau = (aqq - app) / (2.0 * r);
        double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
        double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
        for (int k = 0; k < 4; ++k) {
            if (k == p || k == q) continue;
            cd mkp = M[k][p], mkq = M[k][q];
            M[k][p] = c * mkp - s * std::conj(ph) * mkq;
            M[k][q] = s * ph * mkp + c * mkq;
            M[p][k] = std::conj(M[k][p]);
            M[q][k] = std::conj(M[k][q]);
        }
        M[p][p] = cd(app - t * r, 0.0);
        M[q][q] = cd(aqq + t * r, 0.0);
        M[p][q] = M[q][p] = cd(0.0, 0.0);
        for (int k = 0; k < 4; ++k) {
            cd ukp = U[k][p], ukq = U[k][q];
            U[k][p] = c * ukp - s * std::conj(ph) * ukq;
            U[k][q] = s * ph * ukp + c * ukq;
        }
    }
    int ord[4] = {0, 1, 2, 3};
    std::sort(ord, ord + 4, [&](int a, int b) { return M[a][a].real() < M[b][b].real(); });
    cd Us[4][4];
    for (int j = 0; j < 4; ++j) {
        evals[j] = M[ord[j]][ord[j]].real();
        for (int i = 0; i < 4; ++i) Us[i][j] = U[i][ord[j]];
    }
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) U[i][j] = Us[i][j];
}

static bool solve_real_small(int n, const double A_in[6][6], const double b_in[6], double x_out[6]) {
    double M[6][12];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            M[i][j] = A_in[i][j];
            M[i][n + j] = (i == j) ? 1.0 : 0.0;
        }
    for (int col = 0; col < n; ++col) {
        int piv = col; double mx = std::abs(M[col][col]);
        for (int r = col + 1; r < n; ++r) {
            double v = std::abs(M[r][col]);
            if (v > mx) { mx = v; piv = r; }
        }
        if (mx < 1e-14) return false;
        if (piv != col) for (int j = col; j < 2 * n; ++j) std::swap(M[col][j], M[piv][j]);
        double invp = 1.0 / M[col][col];
        for (int j = col; j < 2 * n; ++j) M[col][j] *= invp;
        for (int r = 0; r < n; ++r) {
            if (r == col) continue;
            double f = M[r][col];
            for (int j = col; j < 2 * n; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < n; ++i) {
        double s = 0.0;
        for (int j = 0; j < n; ++j) s += M[i][n + j] * b_in[j];
        x_out[i] = s;
    }
    return true;
}

extern "C" int compute_s7_chair3d_tree_su2(
    int Lc, double kp_iso, double eta, int n_samp, uint64_t seed, int n_threads, S7Chair3DOut *out
) {
    std::memset(out, 0, sizeof(*out));
    out->Lc = Lc; out->n_samp = n_samp; out->kp_iso = kp_iso;
    if (Lc != 4 && Lc != 8) { out->status = -1; return -1; }
    int Lf = 2 * Lc;
    int Nc = Lc * Lc * Lc * Lc;
    int Nf = Lf * Lf * Lf * Lf;
    double kp_eff = kp_iso / std::sqrt(1.0 + eta * eta);
    out->kp_eff = kp_eff;

    auto seqs = build_loop_defs_7();
    std::array<std::vector<IsoPath>, 4> ISO79;
    for (int mu = 0; mu < 4; ++mu) ISO79[mu] = build_iso79_paths(mu);

    std::vector<std::array<cd, 256>> Q_tab((size_t)Nc);
    std::vector<std::array<cd, 4096>> Hinv_tab((size_t)Nc);
    std::vector<std::array<cd, 16>> K1_tab((size_t)Nc), K1p_tab((size_t)Nc), K1ps_tab((size_t)Nc), DK_tab((size_t)Nc);
    std::vector<std::array<std::array<cd, 16>, 7>> Ks_tab((size_t)Nc);

    double G6[6][6] = {}, v6[6] = {};
    double col_err = 0.0;
    for (int idx = 0; idx < Nc; ++idx) {
        int tmp = idx;
        int n3 = tmp % Lc; tmp /= Lc; int n2 = tmp % Lc; tmp /= Lc; int n1 = tmp % Lc; tmp /= Lc; int n0 = tmp;
        double q[4] = {n0*2.0*PI/Lc, n1*2.0*PI/Lc, n2*2.0*PI/Lc, n3*2.0*PI/Lc};
        cd Q[4][64]; eval_Q_bloch_pt(q, Q);
        cd H[64][64] = {}, Hinv[64][64];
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
                    H[4*ell+i][4*ell+j] = (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
        }
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                cd acc = H[r][c];
                for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                H[r][c] = acc;
            }
        if (!invert_64x64(H, Hinv)) { out->status = -2; return -2; }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) Q_tab[idx][i*64+j] = Q[i][j];
        for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) Hinv_tab[idx][i*64+j] = Hinv[i][j];

        cd HQd[64][4] = {};
        for (int r = 0; r < 64; ++r)
            for (int j = 0; j < 4; ++j) {
                cd s = 0.0; for (int c = 0; c < 64; ++c) s += Hinv[r][c] * std::conj(Q[j][c]);
                HQd[r][j] = s;
            }
        cd K1[4][4] = {};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                cd s = 0.0; for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                K1[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
            }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                cd v = 0.5 * (K1[i][j] + std::conj(K1[j][i]));
                K1[i][j] = v; K1_tab[idx][i*4+j] = v;
            }
        K1p_tab[idx].fill(cd(0.0, 0.0));
        K1ps_tab[idx].fill(cd(0.0, 0.0));
        if (idx == 0) continue;

        double ev[4]; cd U[4][4];
        eigh_4x4(K1, ev, U);
        cd K1p[4][4] = {}, K1ps[4][4] = {};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                for (int k = 1; k < 4; ++k) {
                    K1p[i][j]  += U[i][k] * std::conj(U[j][k]) / ev[k];
                    K1ps[i][j] += U[i][k] * std::conj(U[j][k]) / std::sqrt(ev[k]);
                }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                K1p_tab[idx][i*4+j] = K1p[i][j];
                K1ps_tab[idx][i*4+j] = K1ps[i][j];
            }
        for (int tid = 0; tid < 7; ++tid) {
            Ks_tab[idx][tid].fill(cd(0.0, 0.0));
            for (const auto &ld : seqs[tid]) {
                cd v[4] = {}; int pos[4] = {0, 0, 0, 0};
                for (int k = 0; k < ld.m; ++k) {
                    int ax = ld.ax[k], sg = ld.sg[k];
                    if (sg == 1) {
                        v[ax] += std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                        pos[ax]++;
                    } else {
                        pos[ax]--;
                        v[ax] -= std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                    }
                }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        Ks_tab[idx][tid][i*4+j] += std::conj(v[i]) * v[j];
            }
        }
        // Check exact collinearity K_chair == K_Lb - 8 K_1x1
        for (int k = 0; k < 16; ++k) {
            cd diff = Ks_tab[idx][6][k] - (Ks_tab[idx][2][k] - 8.0 * Ks_tab[idx][0][k]);
            col_err = std::max(col_err, std::abs(diff));
        }
        for (int a = 0; a < 6; ++a) {
            double tr = 0.0;
            for (int i = 0; i < 4; ++i) tr += Ks_tab[idx][a][i*4+i].real();
            v6[a] += tr;
            for (int b = a; b < 6; ++b) {
                cd P[4][4] = {};
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        for (int k = 0; k < 4; ++k)
                            P[i][j] += K1p[i][k] * Ks_tab[idx][b][k*4+j];
                double val = 0.0;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        val += (Ks_tab[idx][a][i*4+j] * P[j][i]).real();
                G6[a][b] += val;
                if (b != a) G6[b][a] += val;
            }
        }
    }
    out->collin_err_S7 = col_err;

    double c6_hat[6] = {};
    if (!solve_real_small(6, G6, v6, c6_hat)) { out->status = -3; return -3; }
    const double IRW6[6] = {1.0, 8.0, 16.0, 16.0, 18.0, 72.0};
    double bir6 = 0.0;
    for (int i = 0; i < 6; ++i) { out->c6_S6[i] = c6_hat[i]; bir6 += IRW6[i] * c6_hat[i]; }
    out->b_ir_S6 = bir6;

    for (int idx = 0; idx < Nc; ++idx) {
        for (int k = 0; k < 16; ++k) {
            cd ks6 = cd(0.0, 0.0);
            if (idx != 0)
                for (int a = 0; a < 6; ++a) ks6 += c6_hat[a] * Ks_tab[idx][a][k];
            DK_tab[idx][k] = K1_tab[idx][k] - ks6;
        }
    }

    auto apply_coarse_op = [&](const std::vector<V3> &X, const std::vector<std::array<cd, 16>> &M_tab, std::vector<V3> &Y) {
        std::vector<cd> buf((size_t)Nc * 12);
        for (int i = 0; i < Nc * 4; ++i) {
            buf[(size_t)i * 3 + 0] = cd(X[i].x, 0.0);
            buf[(size_t)i * 3 + 1] = cd(X[i].y, 0.0);
            buf[(size_t)i * 3 + 2] = cd(X[i].z, 0.0);
        }
        fft4d_inplace(buf, Lc, 12, -1);
        for (int idx = 0; idx < Nc; ++idx) {
            cd out_v[4][3] = {};
            for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    cd m = M_tab[idx][a * 4 + b];
                    for (int c = 0; c < 3; ++c) out_v[a][c] += m * buf[(size_t)(idx * 4 + b) * 3 + c];
                }
            for (int a = 0; a < 4; ++a)
                for (int c = 0; c < 3; ++c) buf[(size_t)(idx * 4 + a) * 3 + c] = out_v[a][c];
        }
        fft4d_inplace(buf, Lc, 12, +1);
        Y.resize((size_t)Nc * 4);
        for (int i = 0; i < Nc * 4; ++i)
            Y[i] = {buf[(size_t)i * 3 + 0].real(), buf[(size_t)i * 3 + 1].real(), buf[(size_t)i * 3 + 2].real()};
    };

    auto apply_a1 = [&](const std::vector<V3> &Ac, std::vector<V3> &a1) {
        std::vector<cd> ch((size_t)Nc * 12);
        for (int i = 0; i < Nc * 4; ++i) {
            ch[(size_t)i * 3 + 0] = cd(Ac[i].x, 0.0);
            ch[(size_t)i * 3 + 1] = cd(Ac[i].y, 0.0);
            ch[(size_t)i * 3 + 2] = cd(Ac[i].z, 0.0);
        }
        fft4d_inplace(ch, Lc, 12, -1);
        std::vector<cd> fh((size_t)Nf * 12, cd(0.0, 0.0));
        for (int idx = 0; idx < Nc; ++idx) {
            int tmp = idx;
            int n3 = tmp % Lc; tmp /= Lc; int n2 = tmp % Lc; tmp /= Lc; int n1 = tmp % Lc; tmp /= Lc; int n0 = tmp;
            cd rhs[64][3] = {}, sol[64][3] = {};
            for (int r = 0; r < 64; ++r)
                for (int m = 0; m < 4; ++m) {
                    cd qd = 4.0 * kp_eff * std::conj(Q_tab[idx][m * 64 + r]);
                    for (int c = 0; c < 3; ++c) rhs[r][c] += qd * ch[(size_t)(idx * 4 + m) * 3 + c];
                }
            for (int r = 0; r < 64; ++r)
                for (int k = 0; k < 64; ++k) {
                    cd h = Hinv_tab[idx][r * 64 + k];
                    for (int c = 0; c < 3; ++c) sol[r][c] += h * rhs[k][c];
                }
            for (int ell = 0; ell < 16; ++ell) {
                int m0 = (n0 + ((ell >> 0) & 1) * Lc) & (Lf - 1);
                int m1 = (n1 + ((ell >> 1) & 1) * Lc) & (Lf - 1);
                int m2 = (n2 + ((ell >> 2) & 1) * Lc) & (Lf - 1);
                int m3 = (n3 + ((ell >> 3) & 1) * Lc) & (Lf - 1);
                int fidx = site4(m0, m1, m2, m3, Lf);
                for (int a = 0; a < 4; ++a)
                    for (int c = 0; c < 3; ++c) fh[(size_t)(fidx * 4 + a) * 3 + c] = sol[4 * ell + a][c];
            }
        }
        fft4d_inplace(fh, Lf, 12, +1);
        a1.resize((size_t)Nf * 4);
        for (int i = 0; i < Nf * 4; ++i)
            a1[i] = {fh[(size_t)i * 3 + 0].real(), fh[(size_t)i * 3 + 1].real(), fh[(size_t)i * 3 + 2].real()};
    };

    auto apply_Q_Hinv = [&](const std::vector<V3> &f_fine, std::vector<V3> &out_c) {
        std::vector<cd> fh((size_t)Nf * 12);
        for (int i = 0; i < Nf * 4; ++i) {
            fh[(size_t)i * 3 + 0] = cd(f_fine[i].x, 0.0);
            fh[(size_t)i * 3 + 1] = cd(f_fine[i].y, 0.0);
            fh[(size_t)i * 3 + 2] = cd(f_fine[i].z, 0.0);
        }
        fft4d_inplace(fh, Lf, 12, -1);
        std::vector<cd> ch((size_t)Nc * 12, cd(0.0, 0.0));
        for (int idx = 0; idx < Nc; ++idx) {
            int tmp = idx;
            int n3 = tmp % Lc; tmp /= Lc; int n2 = tmp % Lc; tmp /= Lc; int n1 = tmp % Lc; tmp /= Lc; int n0 = tmp;
            cd vec[64][3], hv[64][3] = {};
            for (int ell = 0; ell < 16; ++ell) {
                int m0 = (n0 + ((ell >> 0) & 1) * Lc) & (Lf - 1);
                int m1 = (n1 + ((ell >> 1) & 1) * Lc) & (Lf - 1);
                int m2 = (n2 + ((ell >> 2) & 1) * Lc) & (Lf - 1);
                int m3 = (n3 + ((ell >> 3) & 1) * Lc) & (Lf - 1);
                int fidx = site4(m0, m1, m2, m3, Lf);
                for (int a = 0; a < 4; ++a)
                    for (int c = 0; c < 3; ++c) vec[4 * ell + a][c] = fh[(size_t)(fidx * 4 + a) * 3 + c];
            }
            for (int r = 0; r < 64; ++r)
                for (int k = 0; k < 64; ++k) {
                    cd h = Hinv_tab[idx][r * 64 + k];
                    for (int c = 0; c < 3; ++c) hv[r][c] += h * vec[k][c];
                }
            for (int m = 0; m < 4; ++m)
                for (int c = 0; c < 3; ++c) {
                    cd acc = 0.0;
                    for (int r = 0; r < 64; ++r) acc += Q_tab[idx][m * 64 + r] * hv[r][c];
                    ch[(size_t)(idx * 4 + m) * 3 + c] = 0.25 * acc;
                }
        }
        fft4d_inplace(ch, Lc, 12, +1);
        out_c.resize((size_t)Nc * 4);
        for (int i = 0; i < Nc * 4; ++i)
            out_c[i] = {ch[(size_t)i * 3 + 0].real(), ch[(size_t)i * 3 + 1].real(), ch[(size_t)i * 3 + 2].real()};
    };

    auto grad_wilson_cubic = [&](const std::vector<V3> &a, std::vector<V3> &g) {
        g.assign((size_t)Nf * 4, {0.0, 0.0, 0.0});
        for (int t = 0; t < Lf; ++t) for (int x = 0; x < Lf; ++x)
        for (int y = 0; y < Lf; ++y) for (int z = 0; z < Lf; ++z) {
            int s0 = site4(t, x, y, z, Lf);
            for (int mu = 0; mu < 4; ++mu)
                for (int nu = mu + 1; nu < 4; ++nu) {
                    int sm[4] = {t, x, y, z}; sm[mu]++;
                    int sn[4] = {t, x, y, z}; sn[nu]++;
                    int e0 = s0 * 4 + mu;
                    int e1 = site4(sm[0], sm[1], sm[2], sm[3], Lf) * 4 + nu;
                    int e2 = site4(sn[0], sn[1], sn[2], sn[3], Lf) * 4 + mu;
                    int e3 = s0 * 4 + nu;
                    V3 v0 = a[e0], v1 = a[e1], v2 = v3_scl(a[e2], -1.0), v3 = v3_scl(a[e3], -1.0);
                    V3 p1 = v3_add(v3_add(v0, v1), v3_add(v2, v3));
                    V3 p2 = v3_scl(v3_add(v3_add(v3_crs(v0, v1), v3_crs(v0, v2)),
                                   v3_add(v3_add(v3_crs(v0, v3), v3_crs(v1, v2)),
                                          v3_add(v3_crs(v1, v3), v3_crs(v2, v3)))), -1.0);
                    g[e0] = v3_add(g[e0], v3_add(p2, v3_crs(v3_scl(v3_add(v1, v3_add(v2, v3)), -1.0), p1)));
                    g[e1] = v3_add(g[e1], v3_add(p2, v3_crs(v3_sub(v0, v3_add(v2, v3)), p1)));
                    g[e2] = v3_sub(g[e2], v3_add(p2, v3_crs(v3_sub(v3_add(v0, v1), v3), p1)));
                    g[e3] = v3_sub(g[e3], v3_add(p2, v3_crs(v3_add(v0, v3_add(v1, v2)), p1)));
                }
        }
    };

    auto grad_pin_cubic = [&](const std::vector<V3> &a, const std::vector<V3> &Ac, std::vector<V3> &dS_da, std::vector<V3> &dS_dAc) {
        dS_da.assign((size_t)Nf * 4, {0.0, 0.0, 0.0});
        dS_dAc.assign((size_t)Nc * 4, {0.0, 0.0, 0.0});
        for (int t = 0; t < Lc; ++t) for (int x = 0; x < Lc; ++x)
        for (int y = 0; y < Lc; ++y) for (int z = 0; z < Lc; ++z) {
            int cs = site4(t, x, y, z, Lc);
            int x0[4] = {2 * t, 2 * x, 2 * y, 2 * z};
            for (int mu = 0; mu < 4; ++mu) {
                V3 Qa = {0.0, 0.0, 0.0}, Psi2 = {0.0, 0.0, 0.0};
                for (const auto &p : ISO79[mu]) {
                    V3 vs[8]; int m = (int)p.steps.size();
                    V3 p1 = {0.0, 0.0, 0.0};
                    for (int k = 0; k < m; ++k) {
                        const auto &st = p.steps[k];
                        int fs = site4(x0[0]+st.dx[0], x0[1]+st.dx[1], x0[2]+st.dx[2], x0[3]+st.dx[3], Lf);
                        vs[k] = (st.sgn > 0) ? a[fs * 4 + st.dir] : v3_scl(a[fs * 4 + st.dir], -1.0);
                        p1 = v3_add(p1, vs[k]);
                    }
                    Qa = v3_add(Qa, v3_scl(p1, p.w));
                    V3 p2 = {0.0, 0.0, 0.0};
                    for (int j = 0; j < m; ++j)
                        for (int k = j + 1; k < m; ++k) p2 = v3_sub(p2, v3_crs(vs[j], vs[k]));
                    Psi2 = v3_add(Psi2, v3_scl(p2, p.w));
                }
                V3 R = v3_sub(Qa, Ac[cs * 4 + mu]);
                dS_dAc[cs * 4 + mu] = v3_scl(Psi2, -kp_eff);
                for (const auto &p : ISO79[mu]) {
                    V3 vs[8], pref[9]; int e_f[8], sg_f[8];
                    int m = (int)p.steps.size();
                    pref[0] = {0.0, 0.0, 0.0};
                    for (int k = 0; k < m; ++k) {
                        const auto &st = p.steps[k];
                        int fs = site4(x0[0]+st.dx[0], x0[1]+st.dx[1], x0[2]+st.dx[2], x0[3]+st.dx[3], Lf);
                        e_f[k] = fs * 4 + st.dir; sg_f[k] = st.sgn;
                        vs[k] = (st.sgn > 0) ? a[e_f[k]] : v3_scl(a[e_f[k]], -1.0);
                        pref[k + 1] = v3_add(pref[k], vs[k]);
                    }
                    V3 tot = pref[m];
                    for (int k = 0; k < m; ++k) {
                        V3 diff_v = v3_sub(pref[k], v3_sub(tot, pref[k + 1]));
                        V3 gk = v3_scl(v3_add(Psi2, v3_crs(diff_v, R)), kp_eff * p.w * (double)sg_f[k]);
                        dS_da[e_f[k]] = v3_add(dS_da[e_f[k]], gk);
                    }
                }
            }
        }
    };

    auto eval_loops7_grad = [&](const std::vector<V3> &Ac, double ep, std::vector<V3> &gN, std::vector<V3> &gS6) {
        std::vector<Q4> V((size_t)Nc * 4);
        for (int i = 0; i < Nc * 4; ++i) V[i] = q4_exp(v3_scl(Ac[i], ep));
        gN.assign((size_t)Nc * 4, {0.0, 0.0, 0.0});
        gS6.assign((size_t)Nc * 4, {0.0, 0.0, 0.0});
        double wN[7] = {8.0, 0.0, -1.0, 0.0, 0.0, 0.0, 1.0};
        double wS[7] = {c6_hat[0], c6_hat[1], c6_hat[2], c6_hat[3], c6_hat[4], c6_hat[5], 0.0};
        for (int tid = 0; tid < 7; ++tid) {
            double wn = wN[tid], ws = wS[tid];
            if (wn == 0.0 && ws == 0.0) continue;
            for (int t = 0; t < Lc; ++t) for (int x = 0; x < Lc; ++x)
            for (int y = 0; y < Lc; ++y) for (int z = 0; z < Lc; ++z) {
                for (const auto &ld : seqs[tid]) {
                    int pos[4] = {t + ld.base_off[0], x + ld.base_off[1], y + ld.base_off[2], z + ld.base_off[3]};
                    int e_idx[10], is_inv[10];
                    Q4 lk[10], pref[11], suff[11];
                    pref[0] = {1.0, 0.0, 0.0, 0.0};
                    for (int k = 0; k < ld.m; ++k) {
                        int ax = ld.ax[k], sg = ld.sg[k];
                        if (sg == 1) {
                            e_idx[k] = site4(pos[0], pos[1], pos[2], pos[3], Lc) * 4 + ax;
                            is_inv[k] = 0; lk[k] = V[e_idx[k]]; pos[ax]++;
                        } else {
                            pos[ax]--;
                            e_idx[k] = site4(pos[0], pos[1], pos[2], pos[3], Lc) * 4 + ax;
                            is_inv[k] = 1; lk[k] = q4_inv(V[e_idx[k]]);
                        }
                        pref[k + 1] = q4_mul(pref[k], lk[k]);
                    }
                    suff[ld.m] = {1.0, 0.0, 0.0, 0.0};
                    for (int k = ld.m - 1; k >= 0; --k) suff[k] = q4_mul(lk[k], suff[k + 1]);
                    for (int k = 0; k < ld.m; ++k) {
                        Q4 d = is_inv[k] ? q4_mul(q4_mul(suff[k + 1], pref[k]), lk[k])
                                         : q4_mul(q4_mul(lk[k], suff[k + 1]), pref[k]);
                        double sg = is_inv[k] ? -1.0 : 1.0;
                        V3 gk = {sg * d.x, sg * d.y, sg * d.z};
                        if (wn != 0.0) gN[e_idx[k]] = v3_add(gN[e_idx[k]], v3_scl(gk, wn));
                        if (ws != 0.0) gS6[e_idx[k]] = v3_add(gS6[e_idx[k]], v3_scl(gk, ws));
                    }
                }
            }
        }
    };

    // Exact Abelian U(1)/O(2) null check
    {
        std::mt19937_64 rg0(seed ^ 0xABCDEF123456789ULL);
        std::normal_distribution<double> nd(0.0, 1.0);
        std::vector<V3> w0((size_t)Nc * 4), Ac_u1, a1_u1, gW_u1, gPa_u1, gPc_u1, gNp, gNm, gS6p, gS6m;
        for (int i = 0; i < Nc * 4; ++i) w0[i] = {0.0, 0.0, nd(rg0)};
        apply_coarse_op(w0, K1ps_tab, Ac_u1);
        apply_a1(Ac_u1, a1_u1);
        grad_wilson_cubic(a1_u1, gW_u1);
        grad_pin_cubic(a1_u1, Ac_u1, gPa_u1, gPc_u1);
        double ep = 2e-3;
        eval_loops7_grad(Ac_u1, +ep, gNp, gS6p);
        eval_loops7_grad(Ac_u1, -ep, gNm, gS6m);
        double n2_sq = 0.0, c3_mx = 0.0;
        for (int i = 0; i < Nc * 4; ++i) {
            V3 n2 = v3_scl(v3_add(gNp[i], gNm[i]), 1.0 / (2.0 * ep * ep));
            n2_sq += v3_dot(n2, n2);
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gPc_u1[i], gPc_u1[i])));
        }
        for (int i = 0; i < Nf * 4; ++i) {
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gW_u1[i], gW_u1[i])));
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gPa_u1[i], gPa_u1[i])));
        }
        out->abel_n2_rms = std::sqrt(n2_sq / (double)(Nc * 12));
        out->abel_c3_abs = c3_mx;
    }

    // Parallel SU(2) zero-variance sampling
    std::vector<double> den_v(n_samp), t1aw_v(n_samp), t1ap_v(n_samp), t1b_v(n_samp), t1c_v(n_samp), t2_v(n_samp), t3_v(n_samp);
    std::atomic<int> next_s(0);
    double n1_chk_0 = 0.0;
    int nt = std::max(1, std::min(n_threads, 16));

    auto worker_mc = [&]() {
        std::vector<V3> w((size_t)Nc * 4), Ac, a1, da_w, da_p, dAc_p, g_w, g_p, g_eff3, K1_Ac, DK_Ac, K1p_g, DK_K1p_g;
        std::vector<V3> gNp1, gNm1, gNp2, gNm2, gS6p1, gS6m1, gS6p2, gS6m2;
        const double ep = 2e-3;
        while (true) {
            int s = next_s.fetch_add(1);
            if (s >= n_samp) break;
            std::mt19937_64 rg(seed + 0x9E3779B97F4A7C15ULL * (uint64_t)(s + 1));
            std::normal_distribution<double> nd(0.0, 1.0);
            for (int i = 0; i < Nc * 4; ++i) w[i] = {nd(rg), nd(rg), nd(rg)};
            apply_coarse_op(w, K1ps_tab, Ac);
            apply_a1(Ac, a1);
            grad_wilson_cubic(a1, da_w);
            grad_pin_cubic(a1, Ac, da_p, dAc_p);
            apply_Q_Hinv(da_w, g_w);
            apply_Q_Hinv(da_p, g_p);
            g_eff3.resize((size_t)Nc * 4);
            for (int i = 0; i < Nc * 4; ++i) {
                g_w[i] = v3_scl(g_w[i], kp_eff);
                g_p[i] = v3_add(v3_scl(g_p[i], kp_eff), dAc_p[i]);
                g_eff3[i] = v3_add(g_w[i], g_p[i]);
            }
            apply_coarse_op(Ac, K1_tab, K1_Ac);
            apply_coarse_op(Ac, DK_tab, DK_Ac);
            apply_coarse_op(g_eff3, K1p_tab, K1p_g);
            apply_coarse_op(K1p_g, DK_tab, DK_K1p_g);

            eval_loops7_grad(Ac, +ep, gNp1, gS6p1);
            eval_loops7_grad(Ac, -ep, gNm1, gS6m1);
            eval_loops7_grad(Ac, +2.0*ep, gNp2, gS6p2);
            eval_loops7_grad(Ac, -2.0*ep, gNm2, gS6m2);

            double d_acc = 0.0, w_acc = 0.0, p_acc = 0.0, b_acc = 0.0, c_acc = 0.0, t2_acc = 0.0, t3_acc = 0.0, n1_acc = 0.0;
            for (int i = 0; i < Nc * 4; ++i) {
                V3 N2 = v3_scl(v3_sub(v3_scl(v3_add(gNp1[i], gNm1[i]), 2.0), v3_scl(v3_add(gNp2[i], gNm2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 N3 = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 32.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (48.0 * ep * ep * ep));
                V3 S6_2 = v3_scl(v3_sub(v3_scl(v3_add(gS6p1[i], gS6m1[i]), 2.0), v3_scl(v3_add(gS6p2[i], gS6m2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 conn = v3_scl(v3_crs(Ac[i], K1_Ac[i]), -1.0);
                if (s == 0) {
                    V3 N1 = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 8.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (12.0 * ep));
                    n1_acc += v3_dot(N1, N1);
                }
                d_acc  += v3_dot(N2, N2);
                w_acc  += v3_dot(N2, g_w[i]);
                p_acc  += v3_dot(N2, g_p[i]);
                b_acc  -= v3_dot(N2, S6_2);
                c_acc  += v3_dot(N2, conn);
                t2_acc += v3_dot(N3, DK_Ac[i]);
                t3_acc -= v3_dot(N2, DK_K1p_g[i]);
            }
            if (s == 0) n1_chk_0 = std::sqrt(n1_acc / (double)(Nc * 12));
            den_v[s] = d_acc; t1aw_v[s] = w_acc; t1ap_v[s] = p_acc;
            t1b_v[s] = b_acc; t1c_v[s] = c_acc; t2_v[s] = t2_acc; t3_v[s] = t3_acc;
        }
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_mc);
    for (auto &th : ths) th.join();

    double sd = 0, sw = 0, sp = 0, sb = 0, sc = 0, s2 = 0, s3 = 0;
    for (int s = 0; s < n_samp; ++s) {
        sd += den_v[s]; sw += t1aw_v[s]; sp += t1ap_v[s];
        sb += t1b_v[s]; sc += t1c_v[s]; s2 += t2_v[s]; s3 += t3_v[s];
    }
    double stot = sw + sp + sb + sc + s2 + s3;
    out->n1_rms_chk = n1_chk_0;
    out->den_mean = sd / n_samp;
    out->t1a_wilson = sw / sd; out->t1a_pin = sp / sd;
    out->t1b_s6 = sb / sd; out->t1c_conn = sc / sd;
    out->t2_na_quartic = s2 / sd; out->t3_stein = s3 / sd;
    out->c_chair_S7_mean = stot / sd;

    double jk_m = 0.0;
    std::vector<double> jk(n_samp);
    for (int s = 0; s < n_samp; ++s) {
        double num_s = stot - (t1aw_v[s] + t1ap_v[s] + t1b_v[s] + t1c_v[s] + t2_v[s] + t3_v[s]);
        jk[s] = num_s / (sd - den_v[s]);
        jk_m += jk[s];
    }
    jk_m /= n_samp;
    double var = 0.0;
    for (int s = 0; s < n_samp; ++s) var += (jk[s] - jk_m) * (jk[s] - jk_m);
    out->c_chair_S7_se = std::sqrt(((double)(n_samp - 1) / (double)n_samp) * var);
    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 4. EXPORT 3: Exact 1-Loop Radiative Projection & Irrelevant Leakage on S_3, S_4, S_6
// ---------------------------------------------------------------------------
struct RadiativeProjOut {
    int status;
    int step;
    double kp_eff;
    double b_ir_gauss[3];       // S_3, S_4, S_6
    double na_rel_pred[3];      // beta_0 * b_ir_gauss[m]
    double rel_proj_err[3];     // exact check ||G^{-1} dG(K_J) c_hat - c_hat||_inf (should be ~1e-14!)
    double c_s6_gauss[6];       // Gaussian c_hat on S_6
    double dc_s6_rel[6];        // beta_0 * c_hat on S_6
    // Irrelevant 1-loop sensitivity s_gamma^{(m)} for gamma in {1x2-8p, Lb-16p, 2x2-16p, 1x3-18p, 2x3-72p}
    double irr_sens_s3[5];
    double irr_sens_s4[5];
    double irr_sens_s6[5];
    double fit_res_norm[3];     // relative residual ||K_J - K_{S_m}||_{K_J^+} / ||K_J||_{K_J^+}
};

extern "C" int compute_1loop_s6_radiative_projection(
    double kp_eff, int n_steps, RadiativeProjOut *out_steps
) {
    if (n_steps < 1 || n_steps > 6) return -1;
    const int N = 16, N4 = N * N * N * N;
    const int L8 = 8, N8 = L8 * L8 * L8 * L8;
    const double BETA0 = (11.0 / (3.0 * PI * PI)) * std::log(2.0);
    const double IRW6[6] = {1.0, 8.0, 16.0, 16.0, 18.0, 72.0};
    auto seqs = build_loop_defs_7();

    // Initialize K_cur = K_0 on 16^4
    std::vector<cd> K_cur((size_t)N4 * 16, cd(0.0, 0.0));
    for (int idx = 0; idx < N4; ++idx) {
        int tmp = idx;
        int n3 = tmp % N; tmp /= N; int n2 = tmp % N; tmp /= N; int n1 = tmp % N; tmp /= N; int n0 = tmp;
        double k[4] = {n0*2.0*PI/N, n1*2.0*PI/N, n2*2.0*PI/N, n3*2.0*PI/N};
        cd g[4]; double s[4], om = 0.0;
        for (int a = 0; a < 4; ++a) {
            g[a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
            double sk = std::sin(0.5 * k[a]); s[a] = 4.0 * sk * sk; om += s[a];
        }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                K_cur[(size_t)idx * 16 + i*4+j] = (i == j) ? cd(om - s[i], 0.0) : (-g[i] * std::conj(g[j]));
    }

    // Precompute K_0..K_5 on 8^4 coarse grid
    std::vector<std::array<std::array<cd, 16>, 6>> K6_tab((size_t)N8);
    for (int idx = 0; idx < N8; ++idx) {
        int tmp = idx;
        int n3 = tmp % L8; tmp /= L8; int n2 = tmp % L8; tmp /= L8; int n1 = tmp % L8; tmp /= L8; int n0 = tmp;
        double q[4] = {n0*2.0*PI/L8, n1*2.0*PI/L8, n2*2.0*PI/L8, n3*2.0*PI/L8};
        for (int t = 0; t < 6; ++t) {
            K6_tab[idx][t].fill(cd(0.0, 0.0));
            for (const auto &ld : seqs[t]) {
                cd v[4] = {}; int pos[4] = {0, 0, 0, 0};
                for (int k = 0; k < ld.m; ++k) {
                    int ax = ld.ax[k], sg = ld.sg[k];
                    if (sg == 1) {
                        v[ax] += std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                        pos[ax]++;
                    } else {
                        pos[ax]--;
                        v[ax] -= std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                    }
                }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        K6_tab[idx][t][i*4+j] += std::conj(v[i]) * v[j];
            }
        }
    }

    for (int st = 0; st < n_steps; ++st) {
        RadiativeProjOut &o = out_steps[st];
        std::memset(&o, 0, sizeof(o));
        o.step = st + 1; o.kp_eff = kp_eff;

        std::vector<cd> K_next8((size_t)N8 * 16, cd(0.0, 0.0));
        double G6[6][6] = {}, v6[6] = {};
        double dG_rel[6][6] = {};
        double dG_irr[5][6][6] = {}; // 5 canonical irrelevant O(q^4) perturbations!
        double tr_I = 0.0;

        for (int idx = 0; idx < N8; ++idx) {
            int tmp = idx;
            int n3 = tmp % L8; tmp /= L8; int n2 = tmp % L8; tmp /= L8; int n1 = tmp % L8; tmp /= L8; int n0 = tmp;
            double q[4] = {n0*2.0*PI/L8, n1*2.0*PI/L8, n2*2.0*PI/L8, n3*2.0*PI/L8};
            cd Q[4][64]; eval_Q_bloch_pt(q, Q);
            cd H[64][64] = {}, Hinv[64][64], g_arr[16][4];
            for (int ell = 0; ell < 16; ++ell) {
                int m0 = (n0 + ((ell>>0)&1)*8) & 15, m1 = (n1 + ((ell>>1)&1)*8) & 15;
                int m2 = (n2 + ((ell>>2)&1)*8) & 15, m3 = (n3 + ((ell>>3)&1)*8) & 15;
                int fidx = (((m0*16 + m1)*16 + m2)*16 + m3);
                for (int a = 0; a < 4; ++a) {
                    double ka = 0.5*q[a] + (((ell>>a)&1) ? PI : 0.0);
                    g_arr[ell][a] = std::exp(cd(0.0, ka)) - cd(1.0, 0.0);
                }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        H[4*ell+i][4*ell+j] = K_cur[(size_t)fidx * 16 + i*4+j];
            }
            for (int r = 0; r < 64; ++r)
                for (int c = 0; c < 64; ++c) {
                    cd acc = H[r][c];
                    for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                    int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                    double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                    acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                    H[r][c] = acc;
                }
            if (!invert_64x64(H, Hinv)) { o.status = -2; return -2; }
            cd HQd[64][4] = {}, KJ[4][4] = {};
            for (int r = 0; r < 64; ++r)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0; for (int c = 0; c < 64; ++c) s += Hinv[r][c] * std::conj(Q[j][c]);
                    HQd[r][j] = s;
                }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0; for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                    KJ[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
                }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cd v = 0.5 * (KJ[i][j] + std::conj(KJ[j][i]));
                    KJ[i][j] = v; K_next8[(size_t)idx * 16 + i*4+j] = v;
                }
            if (idx == 0) continue;

            double ev[4]; cd U[4][4];
            eigh_4x4(KJ, ev, U);
            cd Kp[4][4] = {};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 1; k < 4; ++k)
                        Kp[i][j] += U[i][k] * std::conj(U[j][k]) / ev[k];
            tr_I += KJ[0][0].real() + KJ[1][1].real() + KJ[2][2].real() + KJ[3][3].real(); // exact <K_J, K_J>_{K_J^+} = Tr(K_J)!

            // Precompute M_a = K_a * Kp for a = 0..5, and Kp * Pi * Kp for Pi = KJ and 5 irrelevant ops!
            cd Ma[6][4][4] = {};
            for (int a = 0; a < 6; ++a)
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0;
                        for (int k = 0; k < 4; ++k) s += K6_tab[idx][a][i*4+k] * Kp[k][j];
                        Ma[a][i][j] = s;
                    }
            auto mul4 = [](const cd A[4][4], const cd B[4][4], cd C[4][4]) {
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0; for (int k = 0; k < 4; ++k) s += A[i][k] * B[k][j];
                        C[i][j] = s;
                    }
            };
            cd Kp_KJ[4][4], Kp_KJ_Kp[4][4];
            mul4(Kp, KJ, Kp_KJ); mul4(Kp_KJ, Kp, Kp_KJ_Kp);

            cd Kp_Pirr_Kp[5][4][4];
            for (int g = 0; g < 5; ++g) {
                cd Pi[4][4];
                int op_id = g + 1; // 1=1x2, 2=Lb, 3=2x2, 4=1x3, 5=2x3
                double w_sub = IRW6[op_id];
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        Pi[i][j] = K6_tab[idx][op_id][i*4+j] - w_sub * K6_tab[idx][0][i*4+j];
                cd tmp4[4][4];
                mul4(Kp, Pi, tmp4); mul4(tmp4, Kp, Kp_Pirr_Kp[g]);
            }

            for (int a = 0; a < 6; ++a) {
                double tr = 0.0;
                for (int i = 0; i < 4; ++i) tr += K6_tab[idx][a][i*4+i].real();
                v6[a] += tr;
                for (int b = a; b < 6; ++b) {
                    // G6[a][b] = Tr(K_a Kp K_b) = Tr(Ma[a] K_b)
                    double gval = 0.0;
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            gval += (Ma[a][i][j] * K6_tab[idx][b][j*4+i]).real();
                    G6[a][b] += gval; if (b != a) G6[b][a] += gval;

                    // dG(Pi)[a][b] = Tr(K_a (Kp Pi Kp) K_b)
                    cd Ka_P[4][4];
                    cd Ka4[4][4];
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) Ka4[i][j] = K6_tab[idx][a][i*4+j];
                    mul4(Ka4, Kp_KJ_Kp, Ka_P);
                    double rval = 0.0;
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            rval += (Ka_P[i][j] * K6_tab[idx][b][j*4+i]).real();
                    dG_rel[a][b] += rval; if (b != a) dG_rel[b][a] += rval;

                    for (int g = 0; g < 5; ++g) {
                        mul4(Ka4, Kp_Pirr_Kp[g], Ka_P);
                        double iv = 0.0;
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j)
                                iv += (Ka_P[i][j] * K6_tab[idx][b][j*4+i]).real();
                        dG_irr[g][a][b] += iv; if (b != a) dG_irr[g][b][a] += iv;
                    }
                }
            }
        }

        // Solve S_3 (n=3), S_4 (n=4), S_6 (n=6)!
        const int ns[3] = {3, 4, 6};
        for (int bi = 0; bi < 3; ++bi) {
            int n = ns[bi];
            double Gm[6][6] = {}, vm[6] = {}, cm[6] = {};
            for (int i = 0; i < n; ++i) {
                vm[i] = v6[i];
                for (int j = 0; j < n; ++j) Gm[i][j] = G6[i][j];
            }
            if (!solve_real_small(n, Gm, vm, cm)) { o.status = -3; return -3; }
            double bir = 0.0;
            for (int i = 0; i < n; ++i) bir += IRW6[i] * cm[i];
            o.b_ir_gauss[bi] = bir;
            o.na_rel_pred[bi] = BETA0 * bir;
            if (bi == 2) {
                for (int i = 0; i < 6; ++i) {
                    o.c_s6_gauss[i] = cm[i];
                    o.dc_s6_rel[i] = BETA0 * cm[i];
                }
            }
            // Exact check of G^{-1} dG(K_J) c_hat == c_hat!
            double rhs_r[6] = {}, sol_r[6] = {};
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) rhs_r[i] += dG_rel[i][j] * cm[j];
            solve_real_small(n, Gm, rhs_r, sol_r);
            double rerr = 0.0;
            for (int i = 0; i < n; ++i) rerr = std::max(rerr, std::abs(sol_r[i] - cm[i]));
            o.rel_proj_err[bi] = rerr;

            // Relative fit residual: ||K_J - K_{S_m}||_{K_J^+}^2 = Tr(P_T) - c^T v = tr_I - c^T v!
            // (Since <K_J, K_J>_{K_J^+} = Tr(K_J K_J^+ K_J K_J^+) = Tr(P_T) = tr_I and <K_{S_m}, K_J> = c^T v = c^T G c!)
            double ctv = 0.0;
            for (int i = 0; i < n; ++i) ctv += cm[i] * vm[i];
            o.fit_res_norm[bi] = std::sqrt(std::max(0.0, tr_I - ctv) / tr_I);

            // Irrelevant 1-loop sensitivity s_gamma^{(m)} = sum_a w_a [G^{-1} dG(Pi_irr) c_hat]_a!
            for (int g = 0; g < 5; ++g) {
                double rhs_i[6] = {}, sol_i[6] = {};
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) rhs_i[i] += dG_irr[g][i][j] * cm[j];
                solve_real_small(n, Gm, rhs_i, sol_i);
                double sw = 0.0;
                for (int i = 0; i < n; ++i) sw += IRW6[i] * sol_i[i];
                if (bi == 0) o.irr_sens_s3[g] = sw;
                else if (bi == 1) o.irr_sens_s4[g] = sw;
                else o.irr_sens_s6[g] = sw;
            }
        }
        o.status = 0;

        // Propagate K_next8 -> K_cur on 16^4 via exact trigonometric interpolation for next step!
        if (st + 1 < n_steps) {
            std::vector<cd> K_rs8 = K_next8;
            fft4d_inplace(K_rs8, L8, 16, +1);
            std::fill(K_cur.begin(), K_cur.end(), cd(0.0, 0.0));
            for (int x0 = -3; x0 <= 4; ++x0) for (int x1 = -3; x1 <= 4; ++x1)
            for (int x2 = -3; x2 <= 4; ++x2) for (int x3 = -3; x3 <= 4; ++x3) {
                double w = ((x0==4)?0.5:1.0)*((x1==4)?0.5:1.0)*((x2==4)?0.5:1.0)*((x3==4)?0.5:1.0);
                int i8 = (((((x0&7)*8)+(x1&7))*8+(x2&7))*8+(x3&7));
                for (int s0 = 0; s0 < ((x0==4)?2:1); ++s0)
                for (int s1 = 0; s1 < ((x1==4)?2:1); ++s1)
                for (int s2 = 0; s2 < ((x2==4)?2:1); ++s2)
                for (int s3 = 0; s3 < ((x3==4)?2:1); ++s3) {
                    int y0 = (s0 ? -4 : x0) & 15, y1 = (s1 ? -4 : x1) & 15;
                    int y2 = (s2 ? -4 : x2) & 15, y3 = (s3 ? -4 : x3) & 15;
                    int i16 = (((y0*16 + y1)*16 + y2)*16 + y3);
                    for (int k = 0; k < 16; ++k) K_cur[(size_t)i16*16 + k] += w * K_rs8[(size_t)i8*16 + k];
                }
            }
            fft4d_inplace(K_cur, N, 16, -1);
        }
    }
    return 0;
}

#ifdef MH4Q_STANDALONE
int main() {
    CoupledNeumannOut n0{}, n4{};
    int rc0 = certify_coupled_neumann_w4(0, 12.0, 3, 8, 0.0, 4, &n0);
    int rc4 = certify_coupled_neumann_w4(4, 12.0, 3, 8, 1e-3, 4, &n4);
    S7Chair3DOut c7{};
    int rcc = compute_s7_chair3d_tree_su2(4, 12.0 * std::sqrt(1.0 + 0.05*0.05), 0.05, 4, 42, 4, &c7);
    RadiativeProjOut rp[2];
    int rcr = compute_1loop_s6_radiative_projection(12.0, 2, rp);
    printf("UBSAN self-test: rc0=%d (bloch=%.2e, M0=%.4f, MQ=%.4f, MQQ=%.4f, K1k=%.4f) | "
           "rc4=%d (bloch=%.2e, Hrem25=%.4f, M0=%.4f, MQ=%.4f) | "
           "rcc=%d (collin=%.2e, abel=%.2e, chair=%.5f) | "
           "rcr=%d (rel_err=%.2e, S6_bir=%.5f, S6_irr0=%.2e)\n",
           rc0, n0.bloch_chk_err, n0.M0[0], n0.MQ[0], n0.MQQ[0], n0.K1k[0],
           rc4, n4.bloch_chk_err, n4.Hrem_25, n4.M0[0], n4.MQ[0],
           rcc, c7.collin_err_S7, c7.abel_n2_rms, c7.c_chair_S7_mean,
           rcr, rp[0].rel_proj_err[2], rp[0].b_ir_gauss[2], rp[0].irr_sens_s6[0]);
    bool ok = (rc0 == 0 && rc4 == 0 && rcc == 0 && rcr == 0
               && n0.bloch_chk_err < 1e-12 && n4.bloch_chk_err < 1e-12
               && c7.collin_err_S7 < 1e-12 && c7.abel_n2_rms < 1e-12
               && rp[0].rel_proj_err[2] < 1e-12);
    printf("MH4Q_UBSAN_OK=%d\n", ok ? 1 : 0);
    return ok ? 0 : 1;
}
#endif
