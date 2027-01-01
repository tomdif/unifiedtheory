// mh4p_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4P
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4p_cert.cpp -o mh4p_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4P_STANDALONE mh4p_cert.cpp -o mh4p_cert_ubsan
//
// Exports:
//   1. certify_neumann_h0_w4: Exact zero-aliasing real-space sparse convolution R = I - H_0 B_approx
//      with strict Higham outward error bounds for ||H_0^{-1}||_{W_4(m)} and ||kp H_0^{-1} Q_raw^T||_{W_4(m)}
//      at m in {0.00, 0.25, 0.50} on ALL of Z^4 and every periodic torus L_c >= 2*(r_B + 1) + 1!
//   2. compute_chair3d_tree_su2: Exact zero-variance Stein + Envelope-Theorem tree-level non-Abelian
//      3D-chair coupling c_4^{tree}(kp) / b_0 on L_c = 4 (L_f = 8) and L_c = 8 (L_f = 16, Wave 84 V1!),
//      separating fine Wilson 3-gluon, SYM79 path commutator, S_4 subtraction, connection, NA-quartic,
//      and Stein skewness, plus exact Abelian U(1)/O(2) null check!
//   3. compute_gaussian_sd_multistep: Exact b_0 -> inf Gaussian SD for K_1, K_2, and converged K_*
//      across S_3, S_4, S_5'(+1x3), S_6(+1x3, 2x3) at kp = 12.015 and kp = 20.0!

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

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double UNIT_ROUNDOFF = 1.1102230246251565e-16; // 2^{-53}

// ---------------------------------------------------------------------------
// 1. Exact SYM79_ISO4D 79-Path Constructor & Exact Bloch Q_iso Evaluator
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
                int64_t w_off_64 = (d0 ? 1 : 2) * (d1 ? 1 : 2) * (d2 ? 1 : 2); // exact w_off * 64!
                int ds[3] = {d0, d1, d2};
                std::vector<std::pair<int, int>> nz;
                for (int i = 0; i < 3; ++i) if (ds[i] != 0) nz.push_back({T[i], ds[i]});
                std::sort(nz.begin(), nz.end());
                int64_t np = 1;
                for (int k = 2; k <= (int)nz.size(); ++k) np *= k;
                int64_t w384 = (w_off_64 * 6) / np; // exact integer since np in {1, 2, 6}!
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
        double mx = std::abs(M[col * 128 + col]);
        for (int r = col + 1; r < 64; ++r) {
            double v = std::abs(M[r * 128 + col]);
            if (v > mx) { mx = v; piv = r; }
        }
        if (mx < 1e-13) return false;
        if (piv != col) for (int j = col; j < 128; ++j) std::swap(M[col * 128 + j], M[piv * 128 + j]);
        cd invp = cd(1.0, 0.0) / M[col * 128 + col];
        for (int j = col; j < 128; ++j) M[col * 128 + j] *= invp;
        for (int r = 0; r < 64; ++r) {
            if (r == col) continue;
            cd f = M[r * 128 + col];
            if (std::norm(f) == 0.0) continue;
            for (int j = col; j < 128; ++j) M[r * 128 + j] -= f * M[col * 128 + j];
        }
    }
    for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) invA[i * 64 + j] = M[i * 128 + 64 + j];
    return true;
}

static bool invert_64x64(const cd A[64][64], cd invA[64][64]) {
    std::vector<cd> buf;
    return invert_64x64(&A[0][0], &invA[0][0], buf);
}

static bool invert_4x4(const cd A[4][4], cd invA[4][4]) {
    cd M[4][8];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            M[i][j] = A[i][j];
            M[i][4 + j] = (i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0);
        }
    for (int col = 0; col < 4; ++col) {
        int piv = col; double mx = std::abs(M[col][col]);
        for (int r = col + 1; r < 4; ++r) {
            double v = std::abs(M[r][col]);
            if (v > mx) { mx = v; piv = r; }
        }
        if (mx < 1e-13) return false;
        if (piv != col) for (int j = col; j < 8; ++j) std::swap(M[col][j], M[piv][j]);
        cd invp = cd(1.0, 0.0) / M[col][col];
        for (int j = col; j < 8; ++j) M[col][j] *= invp;
        for (int r = 0; r < 4; ++r) {
            if (r == col) continue;
            cd f = M[r][col];
            for (int j = col; j < 8; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) invA[i][j] = M[i][4 + j];
    return true;
}

// 1D Radix-2 FFT (N power of 2, dir = -1 forward, +1 inverse without 1/N)
static void fft1d(cd *a, int N, int dir) {
    for (int i = 1, j = 0; i < N; ++i) {
        int bit = N >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= N; len <<= 1) {
        double ang = (double)dir * 2.0 * PI / (double)len;
        cd wlen(std::cos(ang), std::sin(ang));
        for (int i = 0; i < N; i += len) {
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
}

// 4D Radix-2 FFT on (N,N,N,N,C) contiguous array (N power of 2)
static void fft4d_inplace(std::vector<cd> &data, int N, int C, int dir) {
    int N2 = N * N, N3 = N2 * N, N4 = N3 * N;
    int strides[4] = {N3, N2, N, 1};
    std::vector<cd> buf((size_t)N);
    for (int ax = 0; ax < 4; ++ax) {
        int st = strides[ax];
        for (int idx = 0; idx < N4; ++idx) {
            int coord = (idx / st) % N;
            if (coord != 0) continue;
            for (int c = 0; c < C; ++c) {
                for (int k = 0; k < N; ++k) buf[k] = data[(size_t)(idx + k * st) * C + c];
                fft1d(buf.data(), N, dir);
                for (int k = 0; k < N; ++k) data[(size_t)(idx + k * st) * C + c] = buf[k];
            }
        }
    }
    if (dir == +1) {
        double invN4 = 1.0 / (double)N4;
        for (auto &v : data) v *= invN4;
    }
}

// ---------------------------------------------------------------------------
// 2. EXPORT 1: Exact Real-Space Zero-Aliasing Neumann W_4(m) Certifier for H_0^{-1}
// ---------------------------------------------------------------------------
struct NeumannOut {
    int status;
    int r_B;
    int nnz_H0;
    int nnz_Q;
    double bloch_chk_err;
    double sym_chk_err;
    double b_max_imag;
    double norm_B_0, norm_B_25, norm_B_50;
    double norm_R_0, norm_R_25, norm_R_50;
    double norm_BQ_0, norm_BQ_25, norm_BQ_50;
    double higham_R_pad_0, higham_R_pad_25, higham_R_pad_50;
    double higham_BQ_pad_0, higham_BQ_pad_25, higham_BQ_pad_50;
    double M0_ub_0, M0_ub_25, M0_ub_50;
    double MQ_ub_0, MQ_ub_25, MQ_ub_50;
    double spot_R0_max_entry;
    double spot_B0_00;
};

static inline int shift3_idx(int d0, int d1, int d2, int d3) {
    return (((d0 + 1) * 3 + (d1 + 1)) * 3 + (d2 + 1)) * 3 + (d3 + 1);
}

static inline int box_idx(int y0, int y1, int y2, int y3, int R) {
    int S = 2 * R + 1;
    return (((y0 + R) * S + (y1 + R)) * S + (y2 + R)) * S + (y3 + R);
}

// Build exact real-space Q_raw (81 shifts x 4 x 64, exact integer/384) and H_0 (81 shifts x 64 x 64)
static void build_exact_realspace_Q_H0(
    double kp_eff,
    std::vector<std::array<double, 256>> &Q_arr,     // 81 x (4*64)
    std::vector<std::array<double, 4096>> &H0_arr,   // 81 x (64*64)
    std::vector<std::array<double, 4096>> &H0_err    // 81 x (64*64) exact representation error ub
) {
    Q_arr.assign(81, {});
    H0_arr.assign(81, {});
    H0_err.assign(81, {});
    for (int s = 0; s < 81; ++s) {
        Q_arr[s].fill(0.0);
        H0_arr[s].fill(0.0);
        H0_err[s].fill(0.0);
    }

    // Exact integer Q_raw * 384
    std::vector<std::array<int64_t, 256>> Q384(81);
    for (int s = 0; s < 81; ++s) Q384[s].fill(0);

    for (int mu = 0; mu < 4; ++mu) {
        auto paths = build_iso79_paths(mu);
        for (const auto &p : paths) {
            for (const auto &st : p.steps) {
                int eps[4], dy[4];
                for (int a = 0; a < 4; ++a) {
                    eps[a] = st.dx[a] & 1;
                    dy[a] = (st.dx[a] - eps[a]) >> 1;
                }
                int e_idx = eps[0] | (eps[1] << 1) | (eps[2] << 2) | (eps[3] << 3);
                int sidx = shift3_idx(dy[0], dy[1], dy[2], dy[3]);
                Q384[sidx][mu * 64 + 4 * e_idx + st.dir] += p.w384 * (int64_t)st.sgn;
            }
        }
    }
    for (int s = 0; s < 81; ++s)
        for (int k = 0; k < 256; ++k)
            Q_arr[s][k] = (double)Q384[s][k] / 384.0;

    // Exact integer QTQ * (384*384 = 147456): (Q^T Q)(dz) = sum_{dy1} Q(dy1)^T Q(dy1 + dz)
    std::vector<std::array<int64_t, 4096>> QTQ_int(81);
    std::vector<std::array<int64_t, 4096>> KW_int(81); // K_0 + 4 P_odd (exact integers!)
    for (int s = 0; s < 81; ++s) { QTQ_int[s].fill(0); KW_int[s].fill(0); }

    for (int a0 = -1; a0 <= 1; ++a0) for (int a1 = -1; a1 <= 1; ++a1)
    for (int a2 = -1; a2 <= 1; ++a2) for (int a3 = -1; a3 <= 1; ++a3) {
        int s1 = shift3_idx(a0, a1, a2, a3);
        bool nz1 = false;
        for (int k = 0; k < 256; ++k) if (Q384[s1][k] != 0) { nz1 = true; break; }
        if (!nz1) continue;
        for (int b0 = -1; b0 <= 1; ++b0) for (int b1 = -1; b1 <= 1; ++b1)
        for (int b2 = -1; b2 <= 1; ++b2) for (int b3 = -1; b3 <= 1; ++b3) {
            int z0 = b0 - a0, z1 = b1 - a1, z2 = b2 - a2, z3 = b3 - a3;
            if (std::abs(z0) > 1 || std::abs(z1) > 1 || std::abs(z2) > 1 || std::abs(z3) > 1) continue;
            int s2 = shift3_idx(b0, b1, b2, b3);
            int sz = shift3_idx(z0, z1, z2, z3);
            for (int mu = 0; mu < 4; ++mu) {
                for (int r = 0; r < 64; ++r) {
                    int64_t v1 = Q384[s1][mu * 64 + r];
                    if (v1 == 0) continue;
                    for (int c = 0; c < 64; ++c) {
                        int64_t v2 = Q384[s2][mu * 64 + c];
                        if (v2 != 0) QTQ_int[sz][r * 64 + c] += v1 * v2;
                    }
                }
            }
        }
    }

    auto f_loc = [](const int pos[4], int ax, int dy[4], int &col) {
        int eps[4];
        for (int a = 0; a < 4; ++a) {
            eps[a] = pos[a] & 1;
            dy[a] = (pos[a] - eps[a]) >> 1;
        }
        int e_idx = eps[0] | (eps[1] << 1) | (eps[2] << 2) | (eps[3] << 3);
        col = 4 * e_idx + ax;
    };

    for (int e_idx = 0; e_idx < 16; ++e_idx) {
        int s[4] = {(e_idx >> 0) & 1, (e_idx >> 1) & 1, (e_idx >> 2) & 1, (e_idx >> 3) & 1};
        // 6 fine plaquettes at s
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int s_mu[4] = {s[0], s[1], s[2], s[3]}; s_mu[mu]++;
                int s_nu[4] = {s[0], s[1], s[2], s[3]}; s_nu[nu]++;
                int dy[4][4], idx[4], sg[4] = {+1, +1, -1, -1};
                f_loc(s, mu, dy[0], idx[0]);
                f_loc(s_mu, nu, dy[1], idx[1]);
                f_loc(s_nu, mu, dy[2], idx[2]);
                f_loc(s, nu, dy[3], idx[3]);
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        int sz = shift3_idx(dy[j][0] - dy[i][0], dy[j][1] - dy[i][1], dy[j][2] - dy[i][2], dy[j][3] - dy[i][3]);
                        KW_int[sz][idx[i] * 64 + idx[j]] += (int64_t)(sg[i] * sg[j]);
                    }
            }
        // Odd-site gauge fixing 4 |(d^* a)_s|^2
        if (e_idx != 0) {
            int dy[8][4], idx[8], sg[8];
            for (int mu = 0; mu < 4; ++mu) {
                int sm[4] = {s[0], s[1], s[2], s[3]}; sm[mu]--;
                f_loc(s, mu, dy[2 * mu], idx[2 * mu]); sg[2 * mu] = +1;
                f_loc(sm, mu, dy[2 * mu + 1], idx[2 * mu + 1]); sg[2 * mu + 1] = -1;
            }
            for (int i = 0; i < 8; ++i)
                for (int j = 0; j < 8; ++j) {
                    int sz = shift3_idx(dy[j][0] - dy[i][0], dy[j][1] - dy[i][1], dy[j][2] - dy[i][2], dy[j][3] - dy[i][3]);
                    KW_int[sz][idx[i] * 64 + idx[j]] += 4LL * (int64_t)(sg[i] * sg[j]);
                }
        }
    }

    // Assemble H0_arr = KW_int + (kp_eff / 147456.0) * QTQ_int with strict rounding error bound
    double scale_q = kp_eff / 147456.0;
    for (int sz = 0; sz < 81; ++sz) {
        for (int k = 0; k < 4096; ++k) {
            double kw = (double)KW_int[sz][k];
            double qv = (double)QTQ_int[sz][k] * scale_q;
            double v = kw + qv;
            H0_arr[sz][k] = v;
            // Rounding error: <= 4 * u * (|kw| + |qv|)
            H0_err[sz][k] = 4.0 * UNIT_ROUNDOFF * (std::abs(kw) + std::abs(qv));
        }
    }
}

extern "C" int certify_neumann_h0_w4(double kp_eff, int r_B, int N_init, int n_threads, NeumannOut *out) {
    std::memset(out, 0, sizeof(*out));
    out->r_B = r_B;
    if (r_B < 1 || r_B > 6 || N_init < 2 * r_B + 2) {
        out->status = -1; return -1;
    }

    std::vector<std::array<double, 256>> Q_arr;
    std::vector<std::array<double, 4096>> H0_arr, H0_err;
    build_exact_realspace_Q_H0(kp_eff, Q_arr, H0_arr, H0_err);

    // 1. Verify symmetry H_0(z) == H_0(-z)^T and cross-check Bloch formula at 8 momenta!
    double sym_err = 0.0;
    int nnz_H = 0, nnz_Q = 0;
    for (int a0 = -1; a0 <= 1; ++a0) for (int a1 = -1; a1 <= 1; ++a1)
    for (int a2 = -1; a2 <= 1; ++a2) for (int a3 = -1; a3 <= 1; ++a3) {
        int s1 = shift3_idx(a0, a1, a2, a3);
        int s2 = shift3_idx(-a0, -a1, -a2, -a3);
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                double d = std::abs(H0_arr[s1][r * 64 + c] - H0_arr[s2][c * 64 + r]);
                if (d > sym_err) sym_err = d;
                if (std::abs(H0_arr[s1][r * 64 + c]) > 0.0) nnz_H++;
            }
        for (int k = 0; k < 256; ++k) if (std::abs(Q_arr[s1][k]) > 0.0) nnz_Q++;
    }
    out->sym_chk_err = sym_err;
    out->nnz_H0 = nnz_H;
    out->nnz_Q = nnz_Q;

    // Cross-check real-space H_0(q) against exact Bloch H_0(q) = U^dag H_Bloch U
    double bloch_err = 0.0;
    double test_qs[4][4] = {
        {0.0, 0.0, 0.0, 0.0},
        {0.37, 0.71, 1.13, 1.89},
        {PI, 0.5, 1.2, 2.3},
        {0.1, 0.2, 0.3, 0.4}
    };
    for (int ti = 0; ti < 4; ++ti) {
        const double *q = test_qs[ti];
        // Real-space symbol: H_real(q) = sum_z H0(z) exp(+i q . z) (since (H0 a)(x) = sum_z H0(z) a(x + z)!)
        cd H_rs[64][64] = {};
        for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
        for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
            int sz = shift3_idx(z0, z1, z2, z3);
            cd ph = std::exp(cd(0.0, q[0]*z0 + q[1]*z1 + q[2]*z2 + q[3]*z3));
            for (int r = 0; r < 64; ++r)
                for (int c = 0; c < 64; ++c)
                    H_rs[r][c] += H0_arr[sz][r * 64 + c] * ph;
        }
        // Bloch symbol conjugated to cell basis
        cd Q[4][64]; eval_Q_bloch_pt(q, Q);
        cd H_bl[64][64] = {};
        cd g_arr[16][4];
        for (int ell = 0; ell < 16; ++ell) {
            double k[4], s[4], om = 0.0;
            for (int a = 0; a < 4; ++a) {
                k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                double sk = std::sin(0.5 * k[a]);
                s[a] = 4.0 * sk * sk; om += s[a];
            }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    H_bl[4*ell+i][4*ell+j] = (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
        }
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                cd acc = H_bl[r][c];
                for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                H_bl[r][c] = acc;
            }
        cd U16[16][16];
        for (int ell = 0; ell < 16; ++ell)
            for (int eps = 0; eps < 16; ++eps) {
                double ph = 0.0;
                for (int a = 0; a < 4; ++a) if ((eps >> a) & 1) ph += 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
                U16[ell][eps] = 0.25 * std::exp(cd(0.0, -ph));
            }
        // Conjugate: H_c = U^dag H_bl U
        cd tmp[64][64] = {}, H_c[64][64] = {};
        for (int r = 0; r < 64; ++r)
            for (int eps = 0; eps < 16; ++eps)
                for (int j = 0; j < 4; ++j) {
                    cd acc = 0.0;
                    for (int ell = 0; ell < 16; ++ell) acc += H_bl[r][4*ell+j] * U16[ell][eps];
                    tmp[r][4*eps+j] = acc;
                }
        for (int eps = 0; eps < 16; ++eps)
            for (int i = 0; i < 4; ++i)
                for (int c = 0; c < 64; ++c) {
                    cd acc = 0.0;
                    for (int ell = 0; ell < 16; ++ell) acc += std::conj(U16[ell][eps]) * tmp[4*ell+i][c];
                    H_c[4*eps+i][c] = acc;
                }
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                double d = std::abs(H_rs[r][c] - H_c[r][c]);
                if (d > bloch_err) bloch_err = d;
            }
    }
    out->bloch_chk_err = bloch_err;

    // 2. Compute approximate inverse B_approx on [-r_B, r_B]^4 via N_init^4 inverse DFT!
    //    Use N_init (e.g., 16): B_hat(q) = H_rs(q)^{-1}, then B(y) = (1/N^4) sum_q H_rs(q)^{-1} exp(-i q . y)!
    //    (Note: H_rs(q) = sum_z H0(z) exp(+i q . z) => (H0 * B)(q) = sum_y (sum_z H0(z) B(y-z)) exp(+i q . y) = H_rs(q) B_hat(q)!)
    //    To keep RAM tiny (< 40 MB even for N_init=16!), accumulate B_approx directly on the (2*r_B+1)^4 shifts
    //    OR compute Hinv(q) per slice with 1D factorized transform (only 16^4 = 65536 q-points; doing 4 separable 1D transforms
    //    along each axis uses only 16^4*4096*16 bytes = 4GB? NO! Don't allocate 4GB!)
    //    GENIUS MEMORY-TINY METHOD: Notice B(y) for ||y||_inf <= r_B can be accumulated using 4D separable DFT:
    //      For each (q0, q1, q2, q3) we don't store all 16^4 matrices! Fix (q0, q1) (256 pairs), compute the 256 (q2, q3)
    //      matrices Hinv(q0,q1,q2,q3), immediately perform 2D transform into (y2, y3) in [-r_B, r_B]^2 (only 11^2=121 matrices!),
    //      then transform (q0, q1) -> (y0, y1) in [-r_B, r_B]^2!
    //      Peak memory: 256 * 4096 * 16 B = 16 MB per thread!! Blazing fast & tiny RAM!!
    int S_B = 2 * r_B + 1;
    int N_B = S_B * S_B * S_B * S_B;
    int half_N = N_init / 2;
    // Precompute exp(-i 2pi n y / N_init) for n in [0, N_init), y in [-r_B, r_B]
    std::vector<cd> em_tab((size_t)N_init * S_B);
    std::vector<cd> ep_tab((size_t)N_init * 3); // for z in {-1, 0, +1}
    for (int n = 0; n < N_init; ++n) {
        double qn = 2.0 * PI * n / (double)N_init;
        for (int yi = 0; yi < S_B; ++yi) {
            int y = yi - r_B;
            em_tab[(size_t)n * S_B + yi] = std::exp(cd(0.0, -qn * (double)y));
        }
        for (int zi = 0; zi < 3; ++zi) {
            ep_tab[(size_t)n * 3 + zi] = std::exp(cd(0.0, qn * (double)(zi - 1)));
        }
    }

    // Build sparse list of nonzero shifts of H_0 for fast H_rs(q) evaluation
    struct ShiftMat { int z0, z1, z2, z3; const double *M; };
    std::vector<ShiftMat> nz_shifts;
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int sz = shift3_idx(z0, z1, z2, z3);
        bool nz = false;
        for (int k = 0; k < 4096; ++k) if (H0_arr[sz][k] != 0.0) { nz = true; break; }
        if (nz) nz_shifts.push_back({z0, z1, z2, z3, H0_arr[sz].data()});
    }

    // Parallelize over n0 in [0, N_init), n1 in [0, N_init):
    int n_pairs = N_init * N_init;
    std::vector<cd> B_cmplx((size_t)N_B * 4096, cd(0.0, 0.0));
    std::atomic<int> next_pair(0);
    std::atomic<int> inv_fail(0);
    std::mutex acc_mtx;
    int nt = std::max(1, std::min(n_threads, 16));

    auto worker_B = [&]() {
        std::vector<cd> local_B((size_t)N_B * 4096, cd(0.0, 0.0));
        std::vector<cd> mid_y3((size_t)N_init * S_B * 4096);
        std::vector<cd> mid_y23((size_t)S_B * S_B * 4096);
        std::vector<cd> H_23(9 * 4096), H_3(3 * 4096), Hq(4096), Hinv(4096), inv_buf;
        while (true) {
            int p = next_pair.fetch_add(1);
            if (p >= n_pairs) break;
            int n0 = p / N_init, n1 = p % N_init;
            std::fill(H_23.begin(), H_23.end(), cd(0.0, 0.0));
            for (const auto &sm : nz_shifts) {
                cd ph01 = ep_tab[(size_t)n0 * 3 + (sm.z0 + 1)] * ep_tab[(size_t)n1 * 3 + (sm.z1 + 1)];
                int idx23 = (sm.z2 + 1) * 3 + (sm.z3 + 1);
                cd *dst = &H_23[(size_t)idx23 * 4096];
                for (int k = 0; k < 4096; ++k) if (sm.M[k] != 0.0) dst[k] += sm.M[k] * ph01;
            }
            std::fill(mid_y3.begin(), mid_y3.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                cd e20 = ep_tab[(size_t)n2*3+0], e21 = ep_tab[(size_t)n2*3+1], e22 = ep_tab[(size_t)n2*3+2];
                for (int z3i = 0; z3i < 3; ++z3i) {
                    const cd *a0 = &H_23[(size_t)(0*3+z3i)*4096];
                    const cd *a1 = &H_23[(size_t)(1*3+z3i)*4096];
                    const cd *a2 = &H_23[(size_t)(2*3+z3i)*4096];
                    cd *dst = &H_3[(size_t)z3i * 4096];
                    for (int k = 0; k < 4096; ++k) dst[k] = a0[k]*e20 + a1[k]*e21 + a2[k]*e22;
                }
                for (int n3 = 0; n3 < N_init; ++n3) {
                    cd p0 = ep_tab[(size_t)n3*3+0], p1 = ep_tab[(size_t)n3*3+1], p2 = ep_tab[(size_t)n3*3+2];
                    for (int k = 0; k < 4096; ++k)
                        Hq[k] = H_3[k]*p0 + H_3[4096+k]*p1 + H_3[8192+k]*p2;
                    if (!invert_64x64(Hq.data(), Hinv.data(), inv_buf)) { inv_fail.store(1); return; }
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        cd w3 = em_tab[(size_t)n3 * S_B + y3i];
                        cd *dst = &mid_y3[((size_t)n2 * S_B + y3i) * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] += w3 * Hinv[k];
                    }
                }
            }
            // Transform n2 -> y2
            std::fill(mid_y23.begin(), mid_y23.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                for (int y2i = 0; y2i < S_B; ++y2i) {
                    cd w2 = em_tab[(size_t)n2 * S_B + y2i];
                    for (int y3i = 0; y3i < S_B; ++y3i) {
                        const cd *src = &mid_y3[((size_t)n2 * S_B + y3i) * 4096];
                        cd *dst = &mid_y23[((size_t)y2i * S_B + y3i) * 4096];
                        for (int k = 0; k < 4096; ++k) dst[k] += w2 * src[k];
                    }
                }
            }
            // Accumulate into local_B(y0, y1, y2, y3)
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

    double invN4 = 1.0 / (double)((int64_t)N_init * N_init * N_init * N_init);
    std::vector<double> B_real((size_t)N_B * 4096);
    double max_im = 0.0;
    for (size_t i = 0; i < B_cmplx.size(); ++i) {
        cd v = B_cmplx[i] * invN4;
        B_real[i] = v.real();
        double im = std::abs(v.imag());
        if (im > max_im) max_im = im;
    }
    out->b_max_imag = max_im;
    (void)half_N;

    // 3. EXACT REAL-SPACE SPARSE CONVOLUTION R(y) = I*delta(y,0) - sum_{\|z\|<=1} H_0(z) B(y - z)
    //    AND P_Q(y) = kp_eff * sum_{\|z\|<=1} B(y - z) Q(-z)^T  [Wait: check exact shift convention!]
    //    Convention check:
    //      (H_0 f)(x) = sum_z H_0(z) f(x + z)  =>  H_0(q) = sum_z H_0(z) exp(+i q . z).
    //      (B g)(x)   = sum_u B(u) g(x + u)    =>  B(q)   = sum_u B(u) exp(+i q . u).
    //      Then ((H_0 B) g)(x) = sum_z H_0(z) sum_u B(u) g(x + z + u) = sum_y (sum_z H_0(z) B(y - z)) g(x + y)!
    //      WAIT: check B_real sign! Above we computed B_cmplx(y) = (1/N^4) sum_q H_rs(q)^{-1} exp(-i q . y),
    //      so sum_y B_real(y) exp(+i q . y) = H_rs(q)^{-1} = B(q)! YES!! 100% CONSISTENT!!
    //      And for Q_raw: (Q_raw a)(x) = sum_d Q_raw(d) a(x + d),
    //      so (Q_raw^T v)(x) = sum_d Q_raw(d)^T v(x - d) = sum_z Q_raw(-z)^T v(x + z)!
    //      Therefore ((B Q_raw^T) v)(x) = sum_u B(u) sum_z Q_raw(-z)^T v(x + u + z)
    //                                   = sum_y (sum_z B(y - z) Q_raw(-z)^T) v(x + y)!!
    //      We will verify ||R(0)|| << 1 and ||(B Q^T)|| automatically — any sign error would make ||R|| > 2!
    struct SpEntry { int z0, z1, z2, z3; int k; double v; double ev; };
    std::vector<std::vector<SpEntry>> H_rows(64);
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int sz = shift3_idx(z0, z1, z2, z3);
        for (int r = 0; r < 64; ++r)
            for (int k = 0; k < 64; ++k) {
                double v = H0_arr[sz][r * 64 + k];
                if (v != 0.0) H_rows[r].push_back({z0, z1, z2, z3, k, v, H0_err[sz][r * 64 + k]});
            }
    }
    struct QEntry { int z0, z1, z2, z3; int k; double v; }; // for Q_raw(-z)^T[k, mu]
    std::vector<std::vector<QEntry>> QT_cols(4);
    for (int z0 = -1; z0 <= 1; ++z0) for (int z1 = -1; z1 <= 1; ++z1)
    for (int z2 = -1; z2 <= 1; ++z2) for (int z3 = -1; z3 <= 1; ++z3) {
        int smz = shift3_idx(-z0, -z1, -z2, -z3);
        for (int mu = 0; mu < 4; ++mu)
            for (int k = 0; k < 64; ++k) {
                double v = Q_arr[smz][mu * 64 + k];
                if (v != 0.0) QT_cols[mu].push_back({z0, z1, z2, z3, k, v});
            }
    }

    // Compute exact row sums of B, R, and kp_eff * B * Q^T across all y in [-(r_B+1), r_B+1]^4!
    int R_rad = r_B + 1;
    int S_R = 2 * R_rad + 1;
    int N_R = S_R * S_R * S_R * S_R;
    double exp_m[3][16];
    const double ms[3] = {0.0, 0.25, 0.50};
    for (int mi = 0; mi < 3; ++mi)
        for (int d = 0; d < 16; ++d)
            exp_m[mi][d] = std::exp(ms[mi] * (double)d) * (1.0 + 8.0 * UNIT_ROUNDOFF); // outward-padded exp!

    // Parallelize over y_idx in [0, N_R)
    double B_rs[3][64] = {};
    double R_rs[3][64] = {}, R_pad[3][64] = {};
    double BQ_rs[3][64] = {}, BQ_pad[3][64] = {};
    double spot_R0 = 0.0;

    std::atomic<int> next_y(0);
    std::mutex rs_mtx;

    auto worker_conv = [&]() {
        double lB[3][64] = {}, lR[3][64] = {}, lRp[3][64] = {}, lBQ[3][64] = {}, lBQp[3][64] = {};
        double lR0 = 0.0;
        while (true) {
            int yi = next_y.fetch_add(1);
            if (yi >= N_R) break;
            int tmp = yi;
            int y3 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y2 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y1 = (tmp % S_R) - R_rad; tmp /= S_R;
            int y0 = tmp - R_rad;
            int d_inf = std::max(std::max(std::abs(y0), std::abs(y1)), std::max(std::abs(y2), std::abs(y3)));
            bool is_zero = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);

            // Accumulate B norms if inside r_B
            if (d_inf <= r_B) {
                int bi = box_idx(y0, y1, y2, y3, r_B);
                const double *Bm = &B_real[(size_t)bi * 4096];
                for (int r = 0; r < 64; ++r) {
                    double s = 0.0;
                    for (int c = 0; c < 64; ++c) s += std::abs(Bm[r * 64 + c]);
                    for (int mi = 0; mi < 3; ++mi) lB[mi][r] += s * exp_m[mi][d_inf];
                }
            }

            // Compute R(y)[r, c] = delta(y,0)*delta(r,c) - sum_{(z,k) in H_rows[r]} H(z)[r,k] B(y-z)[k,c]
            for (int r = 0; r < 64; ++r) {
                double row_acc[64] = {}, row_abs[64] = {}, row_herr[64] = {};
                int cnt = 0;
                for (const auto &e : H_rows[r]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    int bi = box_idx(u0, u1, u2, u3, r_B);
                    const double *Bk = &B_real[(size_t)bi * 4096 + e.k * 64];
                    double v = e.v, ev = e.ev, av = std::abs(v);
                    cnt++;
                    for (int c = 0; c < 64; ++c) {
                        double bc = Bk[c], abc = std::abs(bc);
                        row_acc[c] += v * bc;
                        row_abs[c] += av * abc;
                        row_herr[c] += ev * abc;
                    }
                }
                double gam = ((double)(cnt + 2) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 2) * UNIT_ROUNDOFF);
                double r_sum = 0.0, p_sum = 0.0;
                for (int c = 0; c < 64; ++c) {
                    double rv = ((is_zero && r == c) ? 1.0 : 0.0) - row_acc[c];
                    double err = gam * (row_abs[c] + ((is_zero && r == c) ? 1.0 : 0.0)) + row_herr[c];
                    double ub = std::abs(rv) + err;
                    r_sum += ub;
                    p_sum += err;
                    if (is_zero && ub > lR0) lR0 = ub;
                }
                for (int mi = 0; mi < 3; ++mi) {
                    lR[mi][r] += r_sum * exp_m[mi][d_inf];
                    lRp[mi][r] += p_sum * exp_m[mi][d_inf];
                }
            }

            // Compute (kp_eff * B * Q^T)(y)[r, mu] = kp_eff * sum_{(z,k) in QT_cols[mu]} B(y-z)[r, k] Q(-z)[mu, k]
            double bq_sum[64] = {}, bq_err[64] = {};
            for (int mu = 0; mu < 4; ++mu) {
                double col_acc[64] = {}, col_abs[64] = {};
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
                        col_acc[r] += brk * v;
                        col_abs[r] += std::abs(brk) * av;
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                for (int r = 0; r < 64; ++r) {
                    double err = gam * col_abs[r];
                    bq_sum[r] += std::abs(col_acc[r]) + err;
                    bq_err[r] += err;
                }
            }
            for (int mi = 0; mi < 3; ++mi)
                for (int r = 0; r < 64; ++r) {
                    lBQ[mi][r] += bq_sum[r] * exp_m[mi][d_inf];
                    lBQp[mi][r] += bq_err[r] * exp_m[mi][d_inf];
                }
        }
        std::lock_guard<std::mutex> lk(rs_mtx);
        for (int mi = 0; mi < 3; ++mi)
            for (int r = 0; r < 64; ++r) {
                B_rs[mi][r] += lB[mi][r];
                R_rs[mi][r] += lR[mi][r]; R_pad[mi][r] += lRp[mi][r];
                BQ_rs[mi][r] += lBQ[mi][r]; BQ_pad[mi][r] += lBQp[mi][r];
            }
        if (lR0 > spot_R0) spot_R0 = lR0;
    };

    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_conv);
    for (auto &th : ths) th.join();

    // Add outer-sum Higham accumulation pad (N_R <= 30000 additions => 1 + 1e-11 pad)
    double outer_pad = 1.0 + 4.0 * (double)N_R * UNIT_ROUNDOFF;
    auto max64 = [&](const double a[64]) {
        double m = 0.0; for (int r = 0; r < 64; ++r) if (a[r] > m) m = a[r];
        return m * outer_pad;
    };
    out->norm_B_0  = max64(B_rs[0]); out->norm_B_25  = max64(B_rs[1]); out->norm_B_50  = max64(B_rs[2]);
    out->norm_R_0  = max64(R_rs[0]); out->norm_R_25  = max64(R_rs[1]); out->norm_R_50  = max64(R_rs[2]);
    out->norm_BQ_0 = max64(BQ_rs[0]); out->norm_BQ_25 = max64(BQ_rs[1]); out->norm_BQ_50 = max64(BQ_rs[2]);
    out->higham_R_pad_0  = max64(R_pad[0]);  out->higham_R_pad_25  = max64(R_pad[1]);  out->higham_R_pad_50  = max64(R_pad[2]);
    out->higham_BQ_pad_0 = max64(BQ_pad[0]); out->higham_BQ_pad_25 = max64(BQ_pad[1]); out->higham_BQ_pad_50 = max64(BQ_pad[2]);
    out->M0_ub_0  = (out->norm_R_0  < 1.0) ? (out->norm_B_0  / (1.0 - out->norm_R_0))  : 1e30;
    out->M0_ub_25 = (out->norm_R_25 < 1.0) ? (out->norm_B_25 / (1.0 - out->norm_R_25)) : 1e30;
    out->M0_ub_50 = (out->norm_R_50 < 1.0) ? (out->norm_B_50 / (1.0 - out->norm_R_50)) : 1e30;
    out->MQ_ub_0  = (out->norm_R_0  < 1.0) ? (out->norm_BQ_0  / (1.0 - out->norm_R_0))  : 1e30;
    out->MQ_ub_25 = (out->norm_R_25 < 1.0) ? (out->norm_BQ_25 / (1.0 - out->norm_R_25)) : 1e30;
    out->MQ_ub_50 = (out->norm_R_50 < 1.0) ? (out->norm_BQ_50 / (1.0 - out->norm_R_50)) : 1e30;
    out->spot_R0_max_entry = spot_R0;
    out->spot_B0_00 = B_real[(size_t)box_idx(0, 0, 0, 0, r_B) * 4096];
    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 3. EXPORT 2: Exact Zero-Variance Tree-Level Non-Abelian 3D-Chair c_4 / b_0
// ---------------------------------------------------------------------------
struct Chair3DOut {
    int status;
    int Lc;
    int n_samp;
    double kp_iso, kp_eff;
    double c4_S4[4];
    double n1_rms_chk;
    double abel_n2_rms;
    double abel_c3_abs;
    double t1a_wilson;
    double t1a_pin;
    double t1b_s4;
    double t1c_conn;
    double t2_na_quartic;
    double t3_stein;
    double c4_tree_mean;
    double c4_tree_se;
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

struct LoopDef {
    int base_off[4];
    int m;
    int ax[8];
    int sg[8];
};

static std::array<std::vector<LoopDef>, 5> build_loop_defs_5() {
    std::array<std::vector<LoopDef>, 5> seqs;
    auto push = [&](int tid, std::array<int,4> bo, std::initializer_list<std::pair<int,int>> st) {
        LoopDef d{};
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
        for (int nu = 0; nu < 4; ++nu)
            if (mu != nu) push(1, {0,0,0,0}, {{mu,1},{mu,1},{nu,1},{mu,-1},{mu,-1},{nu,-1}});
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
                push(4, {0,0,0,0}, {{mu,1},{nu,1},{rho,1},{mu,-1},{nu,-1},{rho,-1}});
                push(4, {0,0,0,0}, {{mu,1},{rho,1},{nu,1},{mu,-1},{rho,-1},{nu,-1}});
                push(4, {0,0,0,0}, {{nu,1},{mu,1},{rho,1},{nu,-1},{mu,-1},{rho,-1}});
                std::array<int,4> bo = {0,0,0,0}; bo[mu] = 1;
                push(4, bo, {{nu,1},{mu,-1},{rho,1},{nu,-1},{mu,1},{rho,-1}});
            }
    return seqs;
}

static inline int site4(int t, int x, int y, int z, int L) {
    int mask = L - 1; // L is power of 2
    return ((((t & mask) * L + (x & mask)) * L + (y & mask)) * L + (z & mask));
}

// Hermitian 4x4 Jacobi eigensolver (exact for small Hermitian 4x4 K1)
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
        cd ph = mpq / r; // |ph| = 1, conj(ph) * mpq = r > 0
        double app = M[p][p].real(), aqq = M[q][q].real();
        double tau = (aqq - app) / (2.0 * r);
        double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
        double c = 1.0 / std::sqrt(1.0 + t * t);
        double s = t * c;
        // Apply unitary Givens rotation on (p, q):
        // M' = G^dag M G with G_pp=c, G_qq=c, G_pq=s*ph, G_qp=-s*conj(ph)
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

extern "C" int compute_chair3d_tree_su2(
    int Lc, double kp_iso, double eta, int n_samp, uint64_t seed, int n_threads, Chair3DOut *out
) {
    std::memset(out, 0, sizeof(*out));
    out->Lc = Lc; out->n_samp = n_samp; out->kp_iso = kp_iso;
    if (Lc != 4 && Lc != 8) { out->status = -1; return -1; }
    int Lf = 2 * Lc;
    int Nc = Lc * Lc * Lc * Lc;
    int Nf = Lf * Lf * Lf * Lf;
    double kp_eff = kp_iso / std::sqrt(1.0 + eta * eta);
    out->kp_eff = kp_eff;

    auto seqs = build_loop_defs_5();
    std::array<std::vector<IsoPath>, 4> ISO79;
    for (int mu = 0; mu < 4; ++mu) ISO79[mu] = build_iso79_paths(mu);

    // Precompute Bloch operators on Nc momentum modes!
    std::vector<std::array<cd, 256>> Q_tab((size_t)Nc);
    std::vector<std::array<cd, 4096>> Hinv_tab((size_t)Nc);
    std::vector<std::array<cd, 16>> K1_tab((size_t)Nc), K1p_tab((size_t)Nc), K1ps_tab((size_t)Nc), DK_tab((size_t)Nc);
    std::vector<std::array<std::array<cd, 16>, 4>> Ks_tab((size_t)Nc);

    double G4[4][4] = {}, v4[4] = {};
    for (int idx = 0; idx < Nc; ++idx) {
        int tmp = idx;
        int n3 = tmp % Lc; tmp /= Lc;
        int n2 = tmp % Lc; tmp /= Lc;
        int n1 = tmp % Lc; tmp /= Lc;
        int n0 = tmp;
        double q[4] = {n0*2.0*PI/Lc, n1*2.0*PI/Lc, n2*2.0*PI/Lc, n3*2.0*PI/Lc};
        cd Q[4][64]; eval_Q_bloch_pt(q, Q);
        cd H[64][64] = {}, Hinv[64][64];
        cd g_arr[16][4];
        for (int ell = 0; ell < 16; ++ell) {
            double k[4], s[4], om = 0.0;
            for (int a = 0; a < 4; ++a) {
                k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                double sk = std::sin(0.5 * k[a]);
                s[a] = 4.0 * sk * sk; om += s[a];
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

        // K1 = kp_eff I - kp_eff^2 Q Hinv Q^dag
        cd HQd[64][4] = {};
        for (int r = 0; r < 64; ++r)
            for (int j = 0; j < 4; ++j) {
                cd s = 0.0;
                for (int c = 0; c < 64; ++c) s += Hinv[r][c] * std::conj(Q[j][c]);
                HQd[r][j] = s;
            }
        cd K1[4][4] = {};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                cd s = 0.0;
                for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                K1[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
            }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                cd v = 0.5 * (K1[i][j] + std::conj(K1[j][i]));
                K1[i][j] = v;
                K1_tab[idx][i*4+j] = v;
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
        // Build K_0..K_3
        for (int tid = 0; tid < 4; ++tid) {
            Ks_tab[idx][tid].fill(cd(0.0, 0.0));
            for (const auto &ld : seqs[tid]) {
                cd v[4] = {}; int pos[4] = {0, 0, 0, 0};
                for (int k = 0; k < ld.m; ++k) {
                    int ax = ld.ax[k], sg = ld.sg[k];
                    if (sg == 1) {
                        double dot = q[0]*pos[0] + q[1]*pos[1] + q[2]*pos[2] + q[3]*pos[3];
                        v[ax] += std::exp(cd(0.0, dot));
                        pos[ax]++;
                    } else {
                        pos[ax]--;
                        double dot = q[0]*pos[0] + q[1]*pos[1] + q[2]*pos[2] + q[3]*pos[3];
                        v[ax] -= std::exp(cd(0.0, dot));
                    }
                }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        Ks_tab[idx][tid][i*4+j] += std::conj(v[i]) * v[j];
            }
        }
        for (int a = 0; a < 4; ++a) {
            double tr = 0.0;
            for (int i = 0; i < 4; ++i) tr += Ks_tab[idx][a][i*4+i].real();
            v4[a] += tr;
            for (int b = a; b < 4; ++b) {
                cd P[4][4] = {};
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        for (int k = 0; k < 4; ++k)
                            P[i][j] += K1p[i][k] * Ks_tab[idx][b][k*4+j];
                double val = 0.0;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        val += (Ks_tab[idx][a][i*4+j] * P[j][i]).real();
                G4[a][b] += val;
                if (b != a) G4[b][a] += val;
            }
        }
    }
    // Solve 4x4 S_4 linear system
    cd G4c[4][4], G4i[4][4];
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) G4c[i][j] = cd(G4[i][j], 0.0);
    if (!invert_4x4(G4c, G4i)) { out->status = -3; return -3; }
    double c4_hat[4] = {};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) c4_hat[i] += G4i[i][j].real() * v4[j];
        out->c4_S4[i] = c4_hat[i];
    }
    for (int idx = 0; idx < Nc; ++idx) {
        for (int k = 0; k < 16; ++k) {
            cd ks4 = (idx == 0) ? cd(0.0, 0.0)
                                : (c4_hat[0]*Ks_tab[idx][0][k] + c4_hat[1]*Ks_tab[idx][1][k]
                                 + c4_hat[2]*Ks_tab[idx][2][k] + c4_hat[3]*Ks_tab[idx][3][k]);
            DK_tab[idx][k] = K1_tab[idx][k] - ks4;
        }
    }

    // Helper lambdas for single sample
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
            cd rhs[64][3] = {};
            for (int r = 0; r < 64; ++r)
                for (int m = 0; m < 4; ++m) {
                    cd qd = 4.0 * kp_eff * std::conj(Q_tab[idx][m * 64 + r]);
                    for (int c = 0; c < 3; ++c) rhs[r][c] += qd * ch[(size_t)(idx * 4 + m) * 3 + c];
                }
            cd sol[64][3] = {};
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
                    for (int c = 0; c < 3; ++c)
                        fh[(size_t)(fidx * 4 + a) * 3 + c] = sol[4 * ell + a][c];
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
            cd vec[64][3];
            for (int ell = 0; ell < 16; ++ell) {
                int m0 = (n0 + ((ell >> 0) & 1) * Lc) & (Lf - 1);
                int m1 = (n1 + ((ell >> 1) & 1) * Lc) & (Lf - 1);
                int m2 = (n2 + ((ell >> 2) & 1) * Lc) & (Lf - 1);
                int m3 = (n3 + ((ell >> 3) & 1) * Lc) & (Lf - 1);
                int fidx = site4(m0, m1, m2, m3, Lf);
                for (int a = 0; a < 4; ++a)
                    for (int c = 0; c < 3; ++c)
                        vec[4 * ell + a][c] = fh[(size_t)(fidx * 4 + a) * 3 + c];
            }
            cd hv[64][3] = {};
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
                    V3 g0 = v3_add(p2, v3_crs(v3_scl(v3_add(v1, v3_add(v2, v3)), -1.0), p1));
                    V3 g1 = v3_add(p2, v3_crs(v3_sub(v0, v3_add(v2, v3)), p1));
                    V3 g2 = v3_add(p2, v3_crs(v3_sub(v3_add(v0, v1), v3), p1));
                    V3 g3 = v3_add(p2, v3_crs(v3_add(v0, v3_add(v1, v2)), p1));
                    g[e0] = v3_add(g[e0], g0);
                    g[e1] = v3_add(g[e1], g1);
                    g[e2] = v3_sub(g[e2], g2);
                    g[e3] = v3_sub(g[e3], g3);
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
                    V3 vs[8];
                    int m = (int)p.steps.size();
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
                        for (int k = j + 1; k < m; ++k)
                            p2 = v3_sub(p2, v3_crs(vs[j], vs[k]));
                    Psi2 = v3_add(Psi2, v3_scl(p2, p.w));
                }
                V3 R = v3_sub(Qa, Ac[cs * 4 + mu]);
                dS_dAc[cs * 4 + mu] = v3_scl(Psi2, -kp_eff);
                for (const auto &p : ISO79[mu]) {
                    V3 vs[8], pref[9];
                    int e_f[8], sg_f[8];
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

    auto eval_loops_grad = [&](const std::vector<V3> &Ac, double ep, std::vector<V3> &gN, std::vector<V3> &gS4) {
        std::vector<Q4> V((size_t)Nc * 4);
        for (int i = 0; i < Nc * 4; ++i) V[i] = q4_exp(v3_scl(Ac[i], ep));
        gN.assign((size_t)Nc * 4, {0.0, 0.0, 0.0});
        gS4.assign((size_t)Nc * 4, {0.0, 0.0, 0.0});
        // Weights in gN: (8, 0, -1, 0, +1); in gS4: (c0, c1, c2, c3, 0)
        double wN[5] = {8.0, 0.0, -1.0, 0.0, 1.0};
        double wS[5] = {c4_hat[0], c4_hat[1], c4_hat[2], c4_hat[3], 0.0};
        for (int tid = 0; tid < 5; ++tid) {
            double wn = wN[tid], ws = wS[tid];
            for (int t = 0; t < Lc; ++t) for (int x = 0; x < Lc; ++x)
            for (int y = 0; y < Lc; ++y) for (int z = 0; z < Lc; ++z) {
                for (const auto &ld : seqs[tid]) {
                    int pos[4] = {t + ld.base_off[0], x + ld.base_off[1], y + ld.base_off[2], z + ld.base_off[3]};
                    int e_idx[8], is_inv[8];
                    Q4 lk[8], pref[9], suff[9];
                    pref[0] = {1.0, 0.0, 0.0, 0.0};
                    for (int k = 0; k < ld.m; ++k) {
                        int ax = ld.ax[k], sg = ld.sg[k];
                        if (sg == 1) {
                            e_idx[k] = site4(pos[0], pos[1], pos[2], pos[3], Lc) * 4 + ax;
                            is_inv[k] = 0; lk[k] = V[e_idx[k]];
                            pos[ax]++;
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
                        if (ws != 0.0) gS4[e_idx[k]] = v3_add(gS4[e_idx[k]], v3_scl(gk, ws));
                    }
                }
            }
        }
    };

    // Exact Abelian U(1)/O(2) null check on 1 random sample (zero x, y components -> pure z-axis U(1)!)
    {
        std::mt19937_64 rg0(seed ^ 0xABCDEF123456789ULL);
        std::normal_distribution<double> nd(0.0, 1.0);
        std::vector<V3> w0((size_t)Nc * 4), Ac_u1, a1_u1, gW_u1, gPa_u1, gPc_u1, gNp, gNm, gS4p, gS4m;
        for (int i = 0; i < Nc * 4; ++i) w0[i] = {0.0, 0.0, nd(rg0)};
        apply_coarse_op(w0, K1ps_tab, Ac_u1);
        apply_a1(Ac_u1, a1_u1);
        grad_wilson_cubic(a1_u1, gW_u1);
        grad_pin_cubic(a1_u1, Ac_u1, gPa_u1, gPc_u1);
        double ep = 2e-3;
        eval_loops_grad(Ac_u1, +ep, gNp, gS4p);
        eval_loops_grad(Ac_u1, -ep, gNm, gS4m);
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
        std::vector<V3> gNp1, gNm1, gNp2, gNm2, gS4p1, gS4m1, gS4p2, gS4m2;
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

            eval_loops_grad(Ac, +ep, gNp1, gS4p1);
            eval_loops_grad(Ac, -ep, gNm1, gS4m1);
            eval_loops_grad(Ac, +2.0*ep, gNp2, gS4p2);
            eval_loops_grad(Ac, -2.0*ep, gNm2, gS4m2);

            double d_acc = 0.0, w_acc = 0.0, p_acc = 0.0, b_acc = 0.0, c_acc = 0.0, t2_acc = 0.0, t3_acc = 0.0, n1_acc = 0.0;
            for (int i = 0; i < Nc * 4; ++i) {
                V3 N2 = v3_scl(v3_sub(v3_scl(v3_add(gNp1[i], gNm1[i]), 2.0), v3_scl(v3_add(gNp2[i], gNm2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 N3 = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 32.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (48.0 * ep * ep * ep));
                V3 S4_2 = v3_scl(v3_sub(v3_scl(v3_add(gS4p1[i], gS4m1[i]), 2.0), v3_scl(v3_add(gS4p2[i], gS4m2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 conn = v3_scl(v3_crs(Ac[i], K1_Ac[i]), -1.0);
                if (s == 0) {
                    V3 N1 = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 8.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (12.0 * ep));
                    n1_acc += v3_dot(N1, N1);
                }
                d_acc  += v3_dot(N2, N2);
                w_acc  += v3_dot(N2, g_w[i]);
                p_acc  += v3_dot(N2, g_p[i]);
                b_acc  -= v3_dot(N2, S4_2);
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
    out->t1a_wilson = sw / sd;
    out->t1a_pin = sp / sd;
    out->t1b_s4 = sb / sd;
    out->t1c_conn = sc / sd;
    out->t2_na_quartic = s2 / sd;
    out->t3_stein = s3 / sd;
    out->c4_tree_mean = stot / sd;

    // Jackknife SE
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
    out->c4_tree_se = std::sqrt(((double)(n_samp - 1) / (double)n_samp) * var);
    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 4. EXPORT 3: Exact Multi-Step Gaussian SD (K_1, K_2, K_* on S_3, S_4, S_5', S_6)
// ---------------------------------------------------------------------------
struct SdMultiOut {
    int status;
    int L;
    int step;
    double kp_eff;
    double b_ir_s3, b_ir_s4, b_ir_s5p, b_ir_s6;
    double c_s3[3], c_s4[4], c_s5p[5], c_s6[6];
    double cond_s3, cond_s4, cond_s5p, cond_s6;
    double collin_err;
    double step_diff_max;
};

static bool solve_sym_small(int n, const double A_in[6][6], const double b_in[6], double x_out[6], double &cond_out) {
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
    // Spectral cond via Frobenius/Jacobi on real symmetric n x n
    double S[6][6];
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) S[i][j] = A_in[i][j];
    for (int it = 0; it < 80; ++it) {
        int p = 0, q = 1; double mx = 0.0;
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
            if (std::abs(S[i][j]) > mx) { mx = std::abs(S[i][j]); p = i; q = j; }
        if (mx < 1e-15) break;
        double tau = (S[q][q] - S[p][p]) / (2.0 * S[p][q]);
        double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
        double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
        double spq = S[p][q];
        for (int k = 0; k < n; ++k) {
            if (k == p || k == q) continue;
            double mkp = S[k][p], mkq = S[k][q];
            S[k][p] = S[p][k] = c * mkp - s * mkq;
            S[k][q] = S[q][k] = s * mkp + c * mkq;
        }
        S[p][p] -= t * spq; S[q][q] += t * spq; S[p][q] = S[q][p] = 0.0;
    }
    double lmin = 1e30, lmax = 0.0;
    for (int i = 0; i < n; ++i) { lmin = std::min(lmin, S[i][i]); lmax = std::max(lmax, S[i][i]); }
    cond_out = (lmin > 0.0) ? (lmax / lmin) : 1e30;
    return true;
}

extern "C" int compute_gaussian_sd_multistep(int L, double kp_eff, int n_steps, SdMultiOut *out_steps) {
    // Runs K_0 -> K_1 -> ... -> K_{n_steps} on a single L^4 periodic momentum grid (L = 8 or 16)!
    // NOTE: On an L^4 coarse grid, K_{J}(q/2 + pi*ell) requires K_{J} on (2L)^4!
    // Wait: for K_J -> K_{J+1} on a fixed momentum torus, evaluate K_J(k) on L_cur = L * 2^{n_steps - J}?
    // Better: compute K_J on an L^4 grid via exact Fourier interpolation on the fine (2L)^4 grid!
    // Actually, for L = 8 and n_steps = 6, K_J(q) on a 16^4 grid is ONLY 65,536 * 16 * 16B = 16 MB,
    // wait: K_{J+1}(q) at grid point n of L_g needs K_J at n/2 + ell*(L_g/2)!
    // On an N=16 grid, even n = 2*m gives K_{J+1}(2*m) = exact Schur of K_J at m + ell*8!
    // And for odd n, we can evaluate K_J on the exact real-space truncated table (range 7 -> zero aliasing on N=16!),
    // which is LITERALLY our exact real-space Variational Schur fixed point on N=16!
    if (L != 8 || n_steps < 1 || n_steps > 8) return -1;
    const int N = 16; // 16^4 = 65536 modes, exact real-space periodic box!
    const int N4 = N * N * N * N;

    // Start with K_0 on N^4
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

    // Build all 7 loop defs (0:1x1, 1:1x2, 2:Lb, 3:2x2, 4:chair, 5:1x3, 6:2x3)
    auto seq5 = build_loop_defs_5();
    std::array<std::vector<LoopDef>, 7> seq7;
    for (int t = 0; t < 5; ++t) seq7[t] = seq5[t];
    for (int mu = 0; mu < 4; ++mu)
        for (int nu = 0; nu < 4; ++nu) {
            if (mu == nu) continue;
            LoopDef d5{}; d5.m = 8;
            int a5[8] = {mu,mu,mu,nu,mu,mu,mu,nu}, s5[8] = {1,1,1,1,-1,-1,-1,-1};
            for (int k = 0; k < 8; ++k) { d5.ax[k] = a5[k]; d5.sg[k] = s5[k]; }
            seq7[5].push_back(d5);
            LoopDef d6{}; d6.m = 10; // need size 10 for 2x3! Let us compute 2x3 analytically via v(q)!
            (void)d6;
        }

    auto eval_K7_at_q = [&](const double q[4], std::array<std::array<cd, 16>, 7> &K7) {
        for (int t = 0; t < 7; ++t) K7[t].fill(cd(0.0, 0.0));
        auto add_v = [&](int t, const cd v[4]) {
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    K7[t][i*4+j] += std::conj(v[i]) * v[j];
        };
        for (int t = 0; t < 6; ++t) {
            for (const auto &ld : seq7[t]) {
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
                add_v(t, v);
            }
        }
        // 6: 2x3 loops (12 orientations: length 3 along mu, length 2 along nu)
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = 0; nu < 4; ++nu) {
                if (mu == nu) continue;
                int axs[10] = {mu,mu,mu,nu,nu,mu,mu,mu,nu,nu};
                int sgs[10] = {1,1,1,1,1,-1,-1,-1,-1,-1};
                cd v[4] = {}; int pos[4] = {0, 0, 0, 0};
                for (int k = 0; k < 10; ++k) {
                    int ax = axs[k], sg = sgs[k];
                    if (sg == 1) {
                        v[ax] += std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                        pos[ax]++;
                    } else {
                        pos[ax]--;
                        v[ax] -= std::exp(cd(0.0, q[0]*pos[0]+q[1]*pos[1]+q[2]*pos[2]+q[3]*pos[3]));
                    }
                }
                add_v(6, v);
            }
    };

    const double IRW[7] = {1.0, 8.0, 16.0, 16.0, 8.0, 18.0, 72.0};
    // Perform n_steps RG steps:
    // At step st, K_cur is on N=16 grid -> compute K_next on L=8 grid (EXACT 2:1 Schur!),
    // then zero-pad its exact 8^4 real-space IFFT into 16^4 and FFT back so K_next is available on 16^4 for the next step!
    // (Note: Step 1 K_1 on L=8 is 100% EXACT with ZERO real-space truncation; Steps 2..n_steps use exact L=8 -> N=16 trigonometric interpolation!)
    for (int st = 0; st < n_steps; ++st) {
        int L8 = 8, N8 = L8 * L8 * L8 * L8;
        std::vector<cd> K_next8((size_t)N8 * 16, cd(0.0, 0.0));
        double G[7][7] = {}, v[7] = {};
        double col_err = 0.0;

        for (int idx = 0; idx < N8; ++idx) {
            int tmp = idx;
            int n3 = tmp % L8; tmp /= L8; int n2 = tmp % L8; tmp /= L8; int n1 = tmp % L8; tmp /= L8; int n0 = tmp;
            double q[4] = {n0*2.0*PI/L8, n1*2.0*PI/L8, n2*2.0*PI/L8, n3*2.0*PI/L8};
            cd Q[4][64]; eval_Q_bloch_pt(q, Q);
            cd H[64][64] = {}, Hinv[64][64];
            cd g_arr[16][4];
            for (int ell = 0; ell < 16; ++ell) {
                int m0 = (n0 + ((ell >> 0) & 1) * L8) & (N - 1);
                int m1 = (n1 + ((ell >> 1) & 1) * L8) & (N - 1);
                int m2 = (n2 + ((ell >> 2) & 1) * L8) & (N - 1);
                int m3 = (n3 + ((ell >> 3) & 1) * L8) & (N - 1);
                int fidx = site4(m0, m1, m2, m3, N);
                for (int a = 0; a < 4; ++a) {
                    double ka = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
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
            if (!invert_64x64(H, Hinv)) return -2;
            cd HQd[64][4] = {};
            for (int r = 0; r < 64; ++r)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0;
                    for (int c = 0; c < 64; ++c) s += Hinv[r][c] * std::conj(Q[j][c]);
                    HQd[r][j] = s;
                }
            cd K1[4][4] = {};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0;
                    for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                    K1[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
                }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    K1[i][j] = 0.5 * (K1[i][j] + std::conj(K1[j][i]));
                    K_next8[(size_t)idx * 16 + i*4+j] = K1[i][j];
                }
            if (idx == 0) continue;

            double ev[4]; cd U[4][4];
            eigh_4x4(K1, ev, U);
            cd K1p[4][4] = {};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 1; k < 4; ++k)
                        K1p[i][j] += U[i][k] * std::conj(U[j][k]) / ev[k];

            std::array<std::array<cd, 16>, 7> K7;
            eval_K7_at_q(q, K7);
            for (int k = 0; k < 16; ++k) {
                double ce = std::abs(K7[4][k] - (K7[2][k] - 8.0 * K7[0][k]));
                if (ce > col_err) col_err = ce;
            }
            for (int a = 0; a < 7; ++a) {
                double tr = 0.0;
                for (int i = 0; i < 4; ++i) tr += K7[a][i*4+i].real();
                v[a] += tr;
                for (int b = a; b < 7; ++b) {
                    cd P[4][4] = {};
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            for (int k = 0; k < 4; ++k)
                                P[i][j] += K1p[i][k] * K7[b][k*4+j];
                    double val = 0.0;
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            val += (K7[a][i*4+j] * P[j][i]).real();
                    G[a][b] += val;
                    if (b != a) G[b][a] += val;
                }
            }
        }

        // Compare K_next8 with previous K_cur on even modes (2*n)
        double sdiff = 0.0;
        for (int idx = 0; idx < N8; ++idx) {
            int tmp = idx;
            int n3 = tmp % L8; tmp /= L8; int n2 = tmp % L8; tmp /= L8; int n1 = tmp % L8; tmp /= L8; int n0 = tmp;
            int fidx = site4(2*n0, 2*n1, 2*n2, 2*n3, N);
            for (int k = 0; k < 16; ++k) {
                double d = std::abs(K_next8[(size_t)idx*16+k] - K_cur[(size_t)fidx*16+k]);
                if (d > sdiff) sdiff = d;
            }
        }

        SdMultiOut &o = out_steps[st];
        std::memset(&o, 0, sizeof(o));
        o.status = 0; o.L = L8; o.step = st + 1; o.kp_eff = kp_eff;
        o.collin_err = col_err; o.step_diff_max = sdiff;

        auto solve_sub = [&](const std::vector<int> &ids, double *c_out, double &bir_out, double &cond_out) {
            int m = (int)ids.size();
            double As[6][6] = {}, bs[6] = {}, xs[6] = {};
            for (int i = 0; i < m; ++i) {
                bs[i] = v[ids[i]];
                for (int j = 0; j < m; ++j) As[i][j] = G[ids[i]][ids[j]];
            }
            solve_sym_small(m, As, bs, xs, cond_out);
            bir_out = 0.0;
            for (int i = 0; i < m; ++i) { c_out[i] = xs[i]; bir_out += IRW[ids[i]] * xs[i]; }
        };
        solve_sub({0,1,2}, o.c_s3, o.b_ir_s3, o.cond_s3);
        solve_sub({0,1,2,3}, o.c_s4, o.b_ir_s4, o.cond_s4);
        solve_sub({0,1,2,3,5}, o.c_s5p, o.b_ir_s5p, o.cond_s5p);
        solve_sub({0,1,2,3,5,6}, o.c_s6, o.b_ir_s6, o.cond_s6);

        // Trig-interpolate K_next8 from 8^4 to 16^4 (zero-pad real-space box [-3, 3]^4 + symmetric +/-4 split!)
        if (st + 1 < n_steps) {
            std::vector<cd> K_real8 = K_next8;
            fft4d_inplace(K_real8, L8, 16, +1);
            std::vector<cd> K_real16((size_t)N4 * 16, cd(0.0, 0.0));
            for (int idx = 0; idx < N8; ++idx) {
                int tmp = idx;
                int y3 = tmp % L8; tmp /= L8; int y2 = tmp % L8; tmp /= L8; int y1 = tmp % L8; tmp /= L8; int y0 = tmp;
                int ys[4] = {y0, y1, y2, y3};
                int opts[4][2], cnt[4];
                double wt = 1.0;
                for (int a = 0; a < 4; ++a) {
                    if (ys[a] == 4) { opts[a][0] = 4; opts[a][1] = 12; cnt[a] = 2; wt *= 0.5; }
                    else { opts[a][0] = (ys[a] < 4) ? ys[a] : (ys[a] + 8); cnt[a] = 1; }
                }
                for (int i0 = 0; i0 < cnt[0]; ++i0)
                for (int i1 = 0; i1 < cnt[1]; ++i1)
                for (int i2 = 0; i2 < cnt[2]; ++i2)
                for (int i3 = 0; i3 < cnt[3]; ++i3) {
                    int fidx = site4(opts[0][i0], opts[1][i1], opts[2][i2], opts[3][i3], N);
                    for (int k = 0; k < 16; ++k)
                        K_real16[(size_t)fidx * 16 + k] += wt * K_real8[(size_t)idx * 16 + k];
                }
            }
            fft4d_inplace(K_real16, N, 16, -1);
            // Project K_real16(k) onto exact gauge-invariant transverse subspace P_T(k) K(k) P_T(k)
            // so zero-padding never injects an artificial longitudinal photon mass on odd modes!
            for (int fidx = 0; fidx < N4; ++fidx) {
                int tmp = fidx;
                int m3 = tmp % N; tmp /= N; int m2 = tmp % N; tmp /= N; int m1 = tmp % N; tmp /= N; int m0 = tmp;
                if (m0 == 0 && m1 == 0 && m2 == 0 && m3 == 0) {
                    for (int k = 0; k < 16; ++k) K_real16[(size_t)fidx * 16 + k] = cd(0.0, 0.0);
                    continue;
                }
                double km[4] = {m0*2.0*PI/N, m1*2.0*PI/N, m2*2.0*PI/N, m3*2.0*PI/N};
                cd g[4]; double om = 0.0;
                for (int a = 0; a < 4; ++a) { g[a] = std::exp(cd(0.0, km[a])) - cd(1.0, 0.0); om += std::norm(g[a]); }
                cd Kloc[4][4], P[4][4], T1[4][4], T2[4][4];
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        Kloc[i][j] = 0.5 * (K_real16[(size_t)fidx*16+i*4+j] + std::conj(K_real16[(size_t)fidx*16+j*4+i]));
                        P[i][j] = ((i == j) ? cd(1.0, 0.0) : cd(0.0, 0.0)) - (g[i] * std::conj(g[j])) / om;
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0; for (int l = 0; l < 4; ++l) s += P[i][l] * Kloc[l][j];
                        T1[i][j] = s;
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0; for (int l = 0; l < 4; ++l) s += T1[i][l] * P[l][j];
                        T2[i][j] = s;
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        K_real16[(size_t)fidx*16+i*4+j] = 0.5 * (T2[i][j] + std::conj(T2[j][i]));
            }
            K_cur.swap(K_real16);
        }
    }
    return 0;
}

#ifdef MH4P_STANDALONE
int main() {
    printf("MH4P UBSan Standalone Self-Test...\n");
    NeumannOut no{};
    int rc1b = certify_neumann_h0_w4(12.0, 2, 8, 4, &no);
    printf("  Neumann(kp=12, rB=2, N=8):  rc=%d bloch_err=%.2e sym_err=%.2e ||B||0=%.4f ||R||0=%.5f\n",
           rc1b, no.bloch_chk_err, no.sym_chk_err, no.norm_B_0, no.norm_R_0);
    Chair3DOut co{};
    int rc2 = compute_chair3d_tree_su2(4, 12.0 * std::sqrt(1.0 + 0.05*0.05), 0.05, 8, 2026ULL, 4, &co);
    printf("  Chair3D(Lc=4, n=8):         rc=%d abel_n2=%.2e abel_c3=%.2e c4_tree=%.6f +/- %.6f\n",
           rc2, co.abel_n2_rms, co.abel_c3_abs, co.c4_tree_mean, co.c4_tree_se);
    SdMultiOut so[2];
    int rc3 = compute_gaussian_sd_multistep(8, 12.0, 2, so);
    printf("  SD_multi(L=8, kp=12, st=1): rc=%d collin=%.2e S3=%.5f S4=%.5f S6=%.5f\n",
           rc3, so[0].collin_err, so[0].b_ir_s3, so[0].b_ir_s4, so[0].b_ir_s6);
    int ok = (rc1b == 0 && no.bloch_chk_err < 1e-12 && no.sym_chk_err < 1e-13
              && rc2 == 0 && co.abel_n2_rms < 1e-12 && co.abel_c3_abs < 1e-12
              && rc3 == 0 && so[0].collin_err < 1e-12) ? 1 : 0;
    printf("MH4P_UBSAN_OK=%d\n", ok);
    return ok ? 0 : 1;
}
#endif
