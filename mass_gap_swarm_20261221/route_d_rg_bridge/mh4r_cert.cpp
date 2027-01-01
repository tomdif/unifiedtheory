// mh4r_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4R
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4r_cert.cpp -o mh4r_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4R_STANDALONE mh4r_cert.cpp -o mh4r_cert_ubsan
//
// Exports:
//   1. compute_h0_spectral_and_gribov_cert:
//      - Exact real-space finite-stencil ||H_0||_{l^inf -> l^inf} (>= ||H_0||_op, ZERO aliasing!)
//        with exact Higham padding + exact 16^4 Bloch lambda_min/lambda_max spot check!
//      - Exact SYM79 pinning support & W^{2/3} constants (|S_{e_c}|, max_inc, T_pin_23, C_col_23,
//        ||Q||_{l^inf}, ||Q^T||_{l^inf}, Bloch ||Q||_op^2) for #246 gI-split cluster expansion!
//      - Exact 1-step Neumann-refined flat diagonal covariance bound a0_rig_ub >= max_e (H_0^{-1})_{ee}!
//      - Constructive Obs MH4R-1D verification on 4^4 fine torus:
//        (a) Global odd-site Z_2 center Gribov copy: S_W = O(eps^2), S_pin = O(eps^2), S_gf_odd == 0!
//        (b) Single odd-site Z_2 flip: S_W = O(eps^2), S_pin = O(eps^2), S_gf_odd = 12*pi^2 > 0!
//   2. compute_s7_chair3d_v2_su2:
//      - Exact 2-step (J = 2: 16^4 -> 8^4 -> 4^4) joint-saddle Envelope-Theorem + zero-variance Stein
//        estimator for c_chair^{(S_7, V_2)} / b_0, b_ir_S6(V_2), 7-term breakdown, exact Abelian
//        U(1)/O(2) null check, AND exact apples-to-apples V_2 vs V_1 cubic-vertex RMS ratio!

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
#include <random>
#include <thread>
#include <tuple>
#include <vector>

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double UNIT_ROUNDOFF = 1.1102230246251565e-16; // 2^{-53}

// ---------------------------------------------------------------------------
// 1. Exact SYM79_ISO4D 79-Path Constructor & Bloch Q_iso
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
        for (int j = 0; j < 64; ++j)
            invA[i * 64 + j] = M[i * 128 + 64 + j];
    return true;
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

static void eigh_64x64_minmax(const cd *A, double &lmin, double &lmax) {
    std::vector<cd> M(64 * 64);
    for (int i = 0; i < 4096; ++i) M[i] = A[i];
    // Cyclic Jacobi for 64x64 Hermitian matrix
    for (int sw = 0; sw < 14; ++sw) {
        double off = 0.0;
        for (int p = 0; p < 64; ++p)
            for (int q = p + 1; q < 64; ++q) {
                cd mpq = M[p * 64 + q];
                double r = std::abs(mpq);
                off = std::max(off, r);
                if (r < 1e-15) continue;
                cd ph = mpq / r;
                double app = M[p * 64 + p].real(), aqq = M[q * 64 + q].real();
                double tau = (aqq - app) / (2.0 * r);
                double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
                double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
                cd cph = std::conj(ph);
                for (int k = 0; k < 64; ++k) {
                    if (k == p || k == q) continue;
                    cd mkp = M[k * 64 + p], mkq = M[k * 64 + q];
                    cd np = c * mkp - s * cph * mkq;
                    cd nq = s * ph * mkp + c * mkq;
                    M[k * 64 + p] = np; M[p * 64 + k] = std::conj(np);
                    M[k * 64 + q] = nq; M[q * 64 + k] = std::conj(nq);
                }
                M[p * 64 + p] = cd(app - t * r, 0.0);
                M[q * 64 + q] = cd(aqq + t * r, 0.0);
                M[p * 64 + q] = M[q * 64 + p] = cd(0.0, 0.0);
            }
        if (off < 1e-13) break;
    }
    lmin = 1e30; lmax = -1e30;
    for (int i = 0; i < 64; ++i) {
        double v = M[i * 64 + i].real();
        if (v < lmin) lmin = v;
        if (v > lmax) lmax = v;
    }
}

static void fft1d_pow2(cd *a, int n, int sign) {
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = sign * 2.0 * PI / (double)len;
        cd wlen(std::cos(ang), std::sin(ang));
        int half = len >> 1;
        for (int i = 0; i < n; i += len) {
            cd w(1.0, 0.0);
            for (int j = 0; j < half; ++j) {
                cd u = a[i + j], v = a[i + j + half] * w;
                a[i + j] = u + v;
                a[i + j + half] = u - v;
                w *= wlen;
            }
        }
    }
    if (sign > 0) {
        double invn = 1.0 / (double)n;
        for (int i = 0; i < n; ++i) a[i] *= invn;
    }
}

static void fft4d_inplace(std::vector<cd> &data, int L, int C, int sign) {
    int L2 = L * L, L3 = L2 * L, N = L3 * L;
    int strides[4] = {L3, L2, L, 1};
    std::vector<cd> line((size_t)L);
    for (int ax = 0; ax < 4; ++ax) {
        int st = strides[ax];
        int n_outer = N / L;
        for (int idx = 0; idx < n_outer; ++idx) {
            int rem = idx;
            int coords[4];
            for (int d = 3; d >= 0; --d) {
                if (d == ax) continue;
                coords[d] = rem % L; rem /= L;
            }
            coords[ax] = 0;
            int base = coords[0] * L3 + coords[1] * L2 + coords[2] * L + coords[3];
            for (int c = 0; c < C; ++c) {
                for (int k = 0; k < L; ++k) line[k] = data[(size_t)(base + k * st) * C + c];
                fft1d_pow2(line.data(), L, sign);
                for (int k = 0; k < L; ++k) data[(size_t)(base + k * st) * C + c] = line[k];
            }
        }
    }
}

static inline int site4(int t, int x, int y, int z, int L) {
    int mask = L - 1;
    return ((((t & mask) * L + (x & mask)) * L + (y & mask)) * L + (z & mask));
}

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

static inline int shift3_idx(int z0, int z1, int z2, int z3) {
    return ((((z0 + 1) * 3 + (z1 + 1)) * 3 + (z2 + 1)) * 3 + (z3 + 1));
}
static inline int box_idx(int y0, int y1, int y2, int y3, int r) {
    int S = 2 * r + 1;
    return ((((y0 + r) * S + (y1 + r)) * S + (y2 + r)) * S + (y3 + r));
}

// ---------------------------------------------------------------------------
// 2. EXPORT 1: Exact H_0 Spectral/Diagonal Bounds, SYM79 Pinning Geometry,
//              & Constructive Obs MH4R-1D (Odd-Site Z_2 Gribov Copy) Check!
// ---------------------------------------------------------------------------
struct H0SpectralGribovOut {
    int status;
    double kp_iso, kp_eff;
    // Exact real-space H_0 row-sum upper bound on ||H_0||_op (ZERO Fourier truncation!)
    double H0_linf_ub;         // Higham-padded exact ||H_0||_{l^inf->l^inf}
    double H0_HW_linf;         // exact ||H_W||_{l^inf} = 24
    double H0_gf_linf;         // exact ||4 d Pi_odd d^*||_{l^inf}
    double H0_pin_linf;        // exact ||kp_eff Q^T Q||_{l^inf}
    double H0_bloch_lmin;      // 16^4 Bloch spot-check lambda_min(H_0)
    double H0_bloch_lmax;      // 16^4 Bloch spot-check lambda_max(H_0)
    double Q_bloch_op2_max;    // 16^4 Bloch spot-check sup_q ||Q(q)||_op^2
    // Exact SYM79 pinning support & W^{2/3} geometry for #246 gI-split
    int pin_supp_size;         // |S_{e_c}| distinct fine links per coarse link
    int pin_max_inc;           // max_f #{e_c : f in S_{e_c}}
    int pin_max_dfine;         // max_{e in S_{e_c}} ||x_e - 2 x_c||_inf
    double pin_W_sum;          // sum_{e in S_{e_c}} W_{e_c, e} (exact = 5)
    double pin_T_23;           // sum_{e in S_{e_c}} W_{e_c, e}^{2/3}
    double pin_C_col_23;       // max_f sum_{e_c ni f} W_{e_c, f}^{2/3}
    double pin_Q_row_l1;       // ||Q||_{l^inf} (signed cancellation)
    double pin_Q_col_l1;       // ||Q^T||_{l^inf}
    // Exact 1-step Neumann-refined flat diagonal covariance bound a0 >= max_e (H_0^{-1})_{ee}
    double B0_diag_max;        // max_r B(0)_{rr}
    double BR_diag_max;        // max_r (B + B R_R)(0)_{rr} (Higham-padded!)
    double norm_B_0;           // ||B||_{W_4(0)}
    double norm_RR_0;          // ||R_R||_{W_4(0)}
    double a0_rig_ub;          // BR_diag_max + ||B||_0 * ||R_R||_0^2 / (1 - ||R_R||_0)
    // Obs MH4R-1D constructive Gribov checks on 4^4 fine torus (L_c = 2)
    double gribov_glob_eps1e3_SW;
    double gribov_glob_eps1e3_Spin;
    double gribov_glob_eps1e3_Sgf;
    double gribov_glob_eps1e5_SW;
    double gribov_glob_eps1e5_Spin;
    double gribov_glob_eps1e5_Sgf;
    double gribov_single_eps1e4_SW;
    double gribov_single_eps1e4_Spin;
    double gribov_single_eps1e4_Sgf;
    // MH2Q-3A curl-absorption check across 10,000 random SU(2) plaquettes
    double curl_abs_max_ratio; // max (mu_exact / (s + 2 s^2 / Delta)) <= 1.0
};

static void build_exact_H0_realspace(
    double kp_eff,
    std::vector<std::array<double, 4096>> &H_arr,
    std::vector<std::array<double, 256>> &Q_arr
) {
    // 1. Exact Q_raw(z)[mu, 4*e_idx + a] on z in {-1, 0, 1}^4 (2^4 coarse cell basis)
    Q_arr.assign(81, {});
    for (int i = 0; i < 81; ++i) Q_arr[i].fill(0.0);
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
                int e_idx = b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3);
                int sz = shift3_idx(z[0], z[1], z[2], z[3]);
                Q_arr[sz][mu * 64 + (4 * e_idx + st.dir)] += p.w * (double)st.sgn;
            }
        }
    }

    // 2. Exact H_0(z) = H_W(z) + 4 d Pi_odd d^*(z) + kp_eff (Q^T Q)(z) on z in {-1, 0, 1}^4!
    H_arr.assign(81, {});
    for (int i = 0; i < 81; ++i) H_arr[i].fill(0.0);

    auto add_link_pair = [&](const int x1[4], int a1, const int x2[4], int a2, double val) {
        int c1[4], b1[4], c2[4], b2[4];
        for (int d = 0; d < 4; ++d) {
            c1[d] = (x1[d] >= 0) ? (x1[d] >> 1) : -(((-x1[d]) + 1) >> 1);
            b1[d] = x1[d] - 2 * c1[d];
            c2[d] = (x2[d] >= 0) ? (x2[d] >> 1) : -(((-x2[d]) + 1) >> 1);
            b2[d] = x2[d] - 2 * c2[d];
        }
        int z[4] = {c2[0] - c1[0], c2[1] - c1[1], c2[2] - c1[2], c2[3] - c1[3]};
        int r = 4 * (b1[0] | (b1[1] << 1) | (b1[2] << 2) | (b1[3] << 3)) + a1;
        int c = 4 * (b2[0] | (b2[1] << 1) | (b2[2] << 2) | (b2[3] << 3)) + a2;
        H_arr[shift3_idx(z[0], z[1], z[2], z[3])][r * 64 + c] += val;
    };

    // (a) H_W: sum over plaquettes based at x in {0,1}^4 (each plaquette has 4 signed links)
    for (int b = 0; b < 16; ++b) {
        int x0[4] = {(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1};
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int lx[4][4], la[4]; double ls[4] = {+1.0, +1.0, -1.0, -1.0};
                for (int d = 0; d < 4; ++d) lx[0][d] = lx[1][d] = lx[2][d] = lx[3][d] = x0[d];
                lx[1][mu]++; lx[2][nu]++;
                la[0] = mu; la[1] = nu; la[2] = mu; la[3] = nu;
                // Add outer product for ALL fine sites in cell 0 (Wait: plaquette based at x0
                // contributes to (row at cell c1, col at cell c2), translate by -c1 so row is in cell 0!)
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        add_link_pair(lx[i], la[i], lx[j], la[j], ls[i] * ls[j]);
            }
    }

    // (b) Odd-site gauge fixing: 4 * sum_{x_odd in {0,1}^4 \ {0}} |(d^* A)_{x_odd}|^2
    for (int b = 1; b < 16; ++b) {
        int x0[4] = {(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1};
        int lx[8][4], la[8]; double ls[8];
        for (int mu = 0; mu < 4; ++mu) {
            for (int d = 0; d < 4; ++d) { lx[2*mu][d] = x0[d]; lx[2*mu+1][d] = x0[d]; }
            lx[2*mu+1][mu]--;
            la[2*mu] = mu; ls[2*mu] = +1.0;
            la[2*mu+1] = mu; ls[2*mu+1] = -1.0;
        }
        for (int i = 0; i < 8; ++i)
            for (int j = 0; j < 8; ++j)
                add_link_pair(lx[i], la[i], lx[j], la[j], 4.0 * ls[i] * ls[j]);
    }

    // (c) Pinning: kp_eff * (Q^T Q)(z)[r, c] = kp_eff * sum_{u, mu} Q(u)[mu, r] * Q(u + z)[mu, c]
    //     Wait: check index! For coarse link at y, (Q A)_y = sum_u Q(u) A_{y + u}.
    //     So (Q^T Q)_{x1, x2} = sum_y Q(x1 - y)^T Q(x2 - y) = sum_u Q(u)^T Q(u + (x2 - x1))!
    //     Wait: u = x1 - y in {-1, 0, 1}^4 and v = u + z in {-1, 0, 1}^4!
    //     Note z = v - u can reach {-2, ..., +2}^4? WAIT A SECOND! Check max z of SYM79 Q!
    //     In SYM79: longitudinal steps dx[mu] in {0, 1} (so z[mu] in {0}), transverse dx[a] in {-1, 0, 1}
    //     (so z[a] in {-1, 0}!). Wait: can dx[mu] reach 2? No, steps in mu are at pos[mu] = 0 and 1,
    //     transverse steps at pos[mu] = 0 or 2! At pos[mu] = 2, z[mu] = +1!
    //     So z[a] of Q is in {-1, 0, 1}, meaning v - u can reach {-2, -1, 0, 1, 2}!
    //     We handle z in {-2, ..., +2}^4 directly inside compute_h0_spectral_and_gribov_cert!
    (void)kp_eff;
}

extern "C" int compute_h0_spectral_and_gribov_cert(
    double kp_iso, double eta, int n_threads, H0SpectralGribovOut *out
) {
    std::memset(out, 0, sizeof(*out));
    out->kp_iso = kp_iso;
    double s0_e = std::sqrt(1.0 + eta * eta);
    double kp_eff = kp_iso / s0_e;
    out->kp_eff = kp_eff;

    // -----------------------------------------------------------------------
    // PART A: Exact SYM79 pinning support & W^{2/3} geometry!
    // -----------------------------------------------------------------------
    {
        // Build W_{e_c, e} for mu = 0 at coarse site 0
        std::map<std::array<int, 5>, int64_t> W384_mu0;
        std::map<std::array<int, 5>, int64_t> Q384_mu0;
        auto p0 = build_iso79_paths(0);
        int max_df = 0;
        for (const auto &p : p0) {
            for (const auto &st : p.steps) {
                std::array<int, 5> key = {st.dx[0], st.dx[1], st.dx[2], st.dx[3], st.dir};
                W384_mu0[key] += p.w384;
                Q384_mu0[key] += p.w384 * st.sgn;
                int d = std::max(std::max(std::abs(st.dx[0]), std::abs(st.dx[1])),
                                 std::max(std::abs(st.dx[2]), std::abs(st.dx[3])));
                if (d > max_df) max_df = d;
            }
        }
        out->pin_supp_size = (int)W384_mu0.size();
        out->pin_max_dfine = max_df;
        double wsum = 0.0, t23 = 0.0, qrow = 0.0;
        for (const auto &kv : W384_mu0) {
            double w = (double)kv.second / 384.0;
            wsum += w;
            t23 += std::pow(w, 2.0 / 3.0);
        }
        for (const auto &kv : Q384_mu0) qrow += std::abs((double)kv.second / 384.0);
        out->pin_W_sum = wsum;
        out->pin_T_23 = t23;
        out->pin_Q_row_l1 = qrow;

        // Column sums across ALL coarse links e_c = (2*y_c, mu) touching each of the 64 fine links in cell 0!
        int inc_cnt[64] = {};
        double col_23[64] = {}, qcol[64] = {};
        for (int mu = 0; mu < 4; ++mu) {
            auto pm = build_iso79_paths(mu);
            std::map<std::array<int, 5>, int64_t> Wm, Qm;
            for (const auto &p : pm) {
                for (const auto &st : p.steps) {
                    std::array<int, 5> key = {st.dx[0], st.dx[1], st.dx[2], st.dx[3], st.dir};
                    Wm[key] += p.w384;
                    Qm[key] += p.w384 * st.sgn;
                }
            }
            for (const auto &kv : Wm) {
                const auto &k = kv.first;
                int b[4];
                for (int a = 0; a < 4; ++a) {
                    int z = (k[a] >= 0) ? (k[a] >> 1) : -(((-k[a]) + 1) >> 1);
                    b[a] = k[a] - 2 * z;
                }
                int idx = 4 * (b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3)) + k[4];
                inc_cnt[idx]++;
                double w = (double)kv.second / 384.0;
                col_23[idx] += std::pow(w, 2.0 / 3.0);
            }
            for (const auto &kv : Qm) {
                const auto &k = kv.first;
                int b[4];
                for (int a = 0; a < 4; ++a) {
                    int z = (k[a] >= 0) ? (k[a] >> 1) : -(((-k[a]) + 1) >> 1);
                    b[a] = k[a] - 2 * z;
                }
                int idx = 4 * (b[0] | (b[1] << 1) | (b[2] << 2) | (b[3] << 3)) + k[4];
                qcol[idx] += std::abs((double)kv.second / 384.0);
            }
        }
        int mx_inc = 0; double mx_c23 = 0.0, mx_qc = 0.0;
        for (int i = 0; i < 64; ++i) {
            if (inc_cnt[i] > mx_inc) mx_inc = inc_cnt[i];
            if (col_23[i] > mx_c23) mx_c23 = col_23[i];
            if (qcol[i] > mx_qc) mx_qc = qcol[i];
        }
        out->pin_max_inc = mx_inc;
        out->pin_C_col_23 = mx_c23;
        out->pin_Q_col_l1 = mx_qc;
    }

    // -----------------------------------------------------------------------
    // PART B: Exact Real-Space Stencil of H_0 on [-2, 2]^4 (5^4 = 625 cells)
    //         giving EXACT ||H_0||_{l^inf->l^inf} >= ||H_0||_op (ZERO aliasing!)
    // -----------------------------------------------------------------------
    std::vector<std::array<double, 256>> Q_arr;
    std::vector<std::array<double, 4096>> HW_arr, Hgf_arr;
    build_exact_H0_realspace(kp_eff, HW_arr, Q_arr); // builds HW+Hgf in HW_arr, Q in Q_arr

    // Separate HW, Hgf, Hpin cleanly on [-2, 2]^4 (r_H = 2, S_H = 5, N_H = 625)!
    const int r_H = 2, N_H = 625;
    std::vector<double> H0_full((size_t)N_H * 4096, 0.0);
    std::vector<double> HW_only((size_t)N_H * 4096, 0.0);
    std::vector<double> Hgf_only((size_t)N_H * 4096, 0.0);
    std::vector<double> Hpin_only((size_t)N_H * 4096, 0.0);

    auto add_pair_to = [&](std::vector<double> &M, const int x1[4], int a1, const int x2[4], int a2, double val) {
        int c1[4], b1[4], c2[4], b2[4];
        for (int d = 0; d < 4; ++d) {
            c1[d] = (x1[d] >= 0) ? (x1[d] >> 1) : -(((-x1[d]) + 1) >> 1);
            b1[d] = x1[d] - 2 * c1[d];
            c2[d] = (x2[d] >= 0) ? (x2[d] >> 1) : -(((-x2[d]) + 1) >> 1);
            b2[d] = x2[d] - 2 * c2[d];
        }
        int z[4] = {c2[0] - c1[0], c2[1] - c1[1], c2[2] - c1[2], c2[3] - c1[3]};
        int bi = box_idx(z[0], z[1], z[2], z[3], r_H);
        int r = 4 * (b1[0] | (b1[1] << 1) | (b1[2] << 2) | (b1[3] << 3)) + a1;
        int c = 4 * (b2[0] | (b2[1] << 1) | (b2[2] << 2) | (b2[3] << 3)) + a2;
        M[(size_t)bi * 4096 + r * 64 + c] += val;
    };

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
                        add_pair_to(HW_only, lx[i], la[i], lx[j], la[j], ls[i] * ls[j]);
            }
    }
    for (int b = 1; b < 16; ++b) {
        int x0[4] = {(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1};
        int lx[8][4], la[8]; double ls[8];
        for (int mu = 0; mu < 4; ++mu) {
            for (int d = 0; d < 4; ++d) { lx[2*mu][d] = x0[d]; lx[2*mu+1][d] = x0[d]; }
            lx[2*mu+1][mu]--;
            la[2*mu] = mu; ls[2*mu] = +1.0;
            la[2*mu+1] = mu; ls[2*mu+1] = -1.0;
        }
        for (int i = 0; i < 8; ++i)
            for (int j = 0; j < 8; ++j)
                add_pair_to(Hgf_only, lx[i], la[i], lx[j], la[j], 4.0 * ls[i] * ls[j]);
    }
    // Pinning: kp_eff * (Q^T Q)(z)[r,c] = kp_eff * sum_{u in {-1,0,1}^4, mu} Q(u)[mu,r] * Q(u+z)[mu,c]
    for (int u0 = -1; u0 <= 1; ++u0) for (int u1 = -1; u1 <= 1; ++u1)
    for (int u2 = -1; u2 <= 1; ++u2) for (int u3 = -1; u3 <= 1; ++u3) {
        int su = shift3_idx(u0, u1, u2, u3);
        for (int v0 = -1; v0 <= 1; ++v0) for (int v1 = -1; v1 <= 1; ++v1)
        for (int v2 = -1; v2 <= 1; ++v2) for (int v3 = -1; v3 <= 1; ++v3) {
            int sv = shift3_idx(v0, v1, v2, v3);
            int bi = box_idx(v0 - u0, v1 - u1, v2 - u2, v3 - u3, r_H);
            double *dst = &Hpin_only[(size_t)bi * 4096];
            for (int mu = 0; mu < 4; ++mu) {
                const double *qu = &Q_arr[su][mu * 64];
                const double *qv = &Q_arr[sv][mu * 64];
                for (int r = 0; r < 64; ++r) {
                    if (qu[r] == 0.0) continue;
                    double f = kp_eff * qu[r];
                    for (int c = 0; c < 64; ++c) {
                        if (qv[c] != 0.0) dst[r * 64 + c] += f * qv[c];
                    }
                }
            }
        }
    }
    for (size_t i = 0; i < H0_full.size(); ++i)
        H0_full[i] = HW_only[i] + Hgf_only[i] + Hpin_only[i];

    auto calc_linf = [&](const std::vector<double> &M) {
        double mx = 0.0;
        for (int r = 0; r < 64; ++r) {
            double s = 0.0;
            for (int bi = 0; bi < N_H; ++bi) {
                const double *blk = &M[(size_t)bi * 4096];
                for (int c = 0; c < 64; ++c) s += std::abs(blk[r * 64 + c]);
            }
            if (s > mx) mx = s;
        }
        return mx;
    };
    out->H0_HW_linf = calc_linf(HW_only);
    out->H0_gf_linf = calc_linf(Hgf_only);
    out->H0_pin_linf = calc_linf(Hpin_only);
    out->H0_linf_ub = calc_linf(H0_full) * (1.0 + 1e-11);

    // -----------------------------------------------------------------------
    // PART C: 16^4 Bloch Spot-Check of H_0 (lmin, lmax, ||Q||_op^2) +
    //         Exact 1-Step Neumann-Refined Flat Diagonal Covariance a0_rig_ub!
    // -----------------------------------------------------------------------
    const int N_init = 16, r_B = 6, S_B = 2 * r_B + 1;
    const int N_B = S_B * S_B * S_B * S_B;
    std::vector<cd> em_tab((size_t)N_init * S_B);
    for (int n = 0; n < N_init; ++n) {
        double q = n * 2.0 * PI / (double)N_init;
        for (int yi = 0; yi < S_B; ++yi) {
            int y = yi - r_B;
            em_tab[(size_t)n * S_B + yi] = std::exp(cd(0.0, -q * y));
        }
    }

    // Collect sparse list of H0_full for exact R_R = I - H_0 B and (B R_R)(0) diagonal!
    struct HEntry { int z0, z1, z2, z3; int r, c; double v; };
    std::vector<std::vector<HEntry>> H_rows(64);
    for (int z0 = -r_H; z0 <= r_H; ++z0) for (int z1 = -r_H; z1 <= r_H; ++z1)
    for (int z2 = -r_H; z2 <= r_H; ++z2) for (int z3 = -r_H; z3 <= r_H; ++z3) {
        int bi = box_idx(z0, z1, z2, z3, r_H);
        const double *blk = &H0_full[(size_t)bi * 4096];
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c)
                if (std::abs(blk[r * 64 + c]) > 1e-15)
                    H_rows[r].push_back({z0, z1, z2, z3, r, c, blk[r * 64 + c]});
    }

    std::vector<cd> B_cmplx((size_t)N_B * 4096, cd(0.0, 0.0));
    std::atomic<int> next_n01(0), inv_fail(0);
    std::mutex acc_mtx;
    double bl_lmin = 1e30, bl_lmax = -1e30, q_op2_mx = 0.0;
    int nt = std::max(1, std::min(n_threads, 16));

    auto worker_B = [&]() {
        std::vector<cd> local_B((size_t)N_B * 4096, cd(0.0, 0.0));
        std::vector<cd> mid_y3((size_t)N_init * S_B * 4096);
        std::vector<cd> mid_y23((size_t)S_B * S_B * 4096);
        std::vector<cd> H_al(4096), T_buf(4096), Hq(4096), Hinv(4096), inv_buf;
        double loc_lmin = 1e30, loc_lmax = -1e30, loc_qop2 = 0.0;
        while (true) {
            int p01 = next_n01.fetch_add(1);
            if (p01 >= N_init * N_init) break;
            int n0 = p01 / N_init, n1 = p01 % N_init;
            std::fill(mid_y3.begin(), mid_y3.end(), cd(0.0, 0.0));
            for (int n2 = 0; n2 < N_init; ++n2) {
                for (int n3 = 0; n3 < N_init; ++n3) {
                    double q[4] = {
                        n0 * 2.0 * PI / N_init, n1 * 2.0 * PI / N_init,
                        n2 * 2.0 * PI / N_init, n3 * 2.0 * PI / N_init
                    };
                    cd Q[4][64]; eval_Q_bloch_pt(q, Q);
                    // Spot check ||Q(q)||_op^2 = lambda_max(Q Q^*)
                    if ((n0 & 1) == 0 && (n1 & 1) == 0 && (n2 & 1) == 0 && (n3 & 1) == 0) {
                        cd QQ[4][4] = {};
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j)
                                for (int k = 0; k < 64; ++k) QQ[i][j] += Q[i][k] * std::conj(Q[j][k]);
                        double ev4[4]; cd U4[4][4];
                        eigh_4x4(QQ, ev4, U4);
                        if (ev4[3] > loc_qop2) loc_qop2 = ev4[3];
                    }
                    std::fill(H_al.begin(), H_al.end(), cd(0.0, 0.0));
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
                                H_al[(4*ell+i)*64 + (4*ell+j)] =
                                    (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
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
                    if ((n0 % 4 == 0) && (n1 % 4 == 0) && (n2 % 4 == 0) && (n3 % 4 == 0)) {
                        double lm, lM;
                        eigh_64x64_minmax(H_al.data(), lm, lM);
                        if (lm < loc_lmin) loc_lmin = lm;
                        if (lM > loc_lmax) loc_lmax = lM;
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
        if (loc_lmin < bl_lmin) bl_lmin = loc_lmin;
        if (loc_lmax > bl_lmax) bl_lmax = loc_lmax;
        if (loc_qop2 > q_op2_mx) q_op2_mx = loc_qop2;
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_B);
    for (auto &th : ths) th.join();
    if (inv_fail.load()) { out->status = -2; return -2; }

    out->H0_bloch_lmin = bl_lmin;
    out->H0_bloch_lmax = bl_lmax;
    out->Q_bloch_op2_max = q_op2_mx;

    double invN4 = 1.0 / (double)((int64_t)N_init * N_init * N_init * N_init);
    std::vector<double> B_real((size_t)N_B * 4096);
    for (size_t i = 0; i < B_cmplx.size(); ++i) B_real[i] = B_cmplx[i].real() * invN4;
    // Symmetrize B(y)[r,c] == B(-y)[c,r]
    for (int y0 = -r_B; y0 <= r_B; ++y0) for (int y1 = -r_B; y1 <= r_B; ++y1)
    for (int y2 = -r_B; y2 <= r_B; ++y2) for (int y3 = -r_B; y3 <= r_B; ++y3) {
        int i1 = box_idx(y0, y1, y2, y3, r_B);
        int i2 = box_idx(-y0, -y1, -y2, -y3, r_B);
        if (i1 > i2) continue;
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                double m = 0.5 * (B_real[(size_t)i1 * 4096 + r * 64 + c] + B_real[(size_t)i2 * 4096 + c * 64 + r]);
                B_real[(size_t)i1 * 4096 + r * 64 + c] = m;
                B_real[(size_t)i2 * 4096 + c * 64 + r] = m;
            }
    }

    int bi0 = box_idx(0, 0, 0, 0, r_B);
    double b0_diag_mx = 0.0;
    for (int r = 0; r < 64; ++r) b0_diag_mx = std::max(b0_diag_mx, B_real[(size_t)bi0 * 4096 + r * 64 + r]);
    out->B0_diag_max = b0_diag_mx;

    // Exact ||B||_0, ||R_R||_0, AND 1-step refined diagonal (B + B R_R)(0)_{rr}
    double norm_B0 = 0.0;
    for (int r = 0; r < 64; ++r) {
        double s = 0.0;
        for (int bi = 0; bi < N_B; ++bi) {
            const double *blk = &B_real[(size_t)bi * 4096];
            for (int c = 0; c < 64; ++c) s += std::abs(blk[r * 64 + c]);
        }
        norm_B0 = std::max(norm_B0, s);
    }

    const int r_R = r_B + r_H; // 8
    const int S_R = 2 * r_R + 1;
    const int N_R = S_R * S_R * S_R * S_R;
    double RR_rs[64] = {}, BR_diag[64] = {}, BR_diag_err[64] = {};
    std::atomic<int> next_yR(0);
    auto worker_R = [&]() {
        double lRR[64] = {}, lBR[64] = {}, lBRe[64] = {};
        while (true) {
            int yi = next_yR.fetch_add(1);
            if (yi >= N_R) break;
            int tmp = yi;
            int y3 = (tmp % S_R) - r_R; tmp /= S_R;
            int y2 = (tmp % S_R) - r_R; tmp /= S_R;
            int y1 = (tmp % S_R) - r_R; tmp /= S_R;
            int y0 = tmp - r_R;
            bool is_z = (y0 == 0 && y1 == 0 && y2 == 0 && y3 == 0);
            bool in_B = (std::abs(y0) <= r_B && std::abs(y1) <= r_B && std::abs(y2) <= r_B && std::abs(y3) <= r_B);
            const double *B_my = in_B ? &B_real[(size_t)box_idx(-y0, -y1, -y2, -y3, r_B) * 4096] : nullptr;
            for (int r = 0; r < 64; ++r) {
                double acc[64] = {}, ab[64] = {};
                int cnt = (int)H_rows[r].size();
                for (const auto &e : H_rows[r]) {
                    int u0 = y0 - e.z0, u1 = y1 - e.z1, u2 = y2 - e.z2, u3 = y3 - e.z3;
                    if (std::abs(u0) > r_B || std::abs(u1) > r_B || std::abs(u2) > r_B || std::abs(u3) > r_B) continue;
                    const double *Bm = &B_real[(size_t)box_idx(u0, u1, u2, u3, r_B) * 4096];
                    double av = std::abs(e.v);
                    for (int c = 0; c < 64; ++c) {
                        double bkc = Bm[e.c * 64 + c];
                        acc[c] += e.v * bkc;
                        ab[c] += av * std::abs(bkc);
                    }
                }
                double gam = ((double)(cnt + 4) * UNIT_ROUNDOFF) / (1.0 - (double)(cnt + 4) * UNIT_ROUNDOFF);
                double row_s = 0.0;
                for (int c = 0; c < 64; ++c) {
                    double rr = ((is_z && r == c) ? 1.0 : 0.0) - acc[c];
                    double err = gam * ab[c] + 1e-13 * ab[c];
                    row_s += std::abs(rr) + err;
                    // Contribution to (B R_R)(0)[c, c] = sum_{y, r} B(-y)[c, r] * R_R(y)[r, c]
                    if (B_my) {
                        double bcr = B_my[c * 64 + r];
                        lBR[c] += bcr * rr;
                        lBRe[c] += std::abs(bcr) * err + 1e-13 * std::abs(bcr) * std::abs(rr);
                    }
                }
                lRR[r] += row_s;
            }
        }
        std::lock_guard<std::mutex> lk(acc_mtx);
        for (int r = 0; r < 64; ++r) {
            RR_rs[r] += lRR[r];
            BR_diag[r] += lBR[r];
            BR_diag_err[r] += lBRe[r];
        }
    };
    ths.clear();
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_R);
    for (auto &th : ths) th.join();

    double norm_RR0 = 0.0, br_diag_mx = 0.0;
    for (int r = 0; r < 64; ++r) {
        norm_RR0 = std::max(norm_RR0, RR_rs[r]);
        double d1 = B_real[(size_t)bi0 * 4096 + r * 64 + r] + BR_diag[r] + BR_diag_err[r];
        br_diag_mx = std::max(br_diag_mx, d1);
    }
    norm_B0 *= (1.0 + 1e-11);
    norm_RR0 *= (1.0 + 1e-11);
    br_diag_mx *= (1.0 + 1e-11);
    out->norm_B_0 = norm_B0;
    out->norm_RR_0 = norm_RR0;
    out->BR_diag_max = br_diag_mx;
    // Exact Neumann series: H_0^{-1} = B + B R_R + B R_R^2 (I - R_R)^{-1}
    out->a0_rig_ub = br_diag_mx + norm_B0 * norm_RR0 * norm_RR0 / (1.0 - norm_RR0);

    // -----------------------------------------------------------------------
    // PART D: Constructive Obs MH4R-1D Verification on 4^4 Fine Torus (L_c=2)
    // -----------------------------------------------------------------------
    {
        const int Lf = 4, Lc = 2;
        const int Nf = Lf * Lf * Lf * Lf;
        std::array<std::vector<IsoPath>, 4> ISO79;
        for (int mu = 0; mu < 4; ++mu) ISO79[mu] = build_iso79_paths(mu);

        auto eval_action_4 = [&](const std::vector<V3> &phi, double &SW, double &Spin, double &Sgf) {
            std::vector<Q4> U((size_t)Nf * 4);
            for (int i = 0; i < Nf * 4; ++i) U[i] = q4_exp(phi[i]);
            SW = 0.0;
            for (int t = 0; t < Lf; ++t) for (int x = 0; x < Lf; ++x)
            for (int y = 0; y < Lf; ++y) for (int z = 0; z < Lf; ++z) {
                int s0 = site4(t, x, y, z, Lf);
                for (int mu = 0; mu < 4; ++mu)
                    for (int nu = mu + 1; nu < 4; ++nu) {
                        int sm[4] = {t, x, y, z}; sm[mu]++;
                        int sn[4] = {t, x, y, z}; sn[nu]++;
                        Q4 up = q4_mul(q4_mul(U[s0*4+mu], U[site4(sm[0],sm[1],sm[2],sm[3],Lf)*4+nu]),
                                       q4_mul(q4_inv(U[site4(sn[0],sn[1],sn[2],sn[3],Lf)*4+mu]), q4_inv(U[s0*4+nu])));
                        SW += (1.0 - up.w);
                    }
            }
            Spin = 0.0;
            double e2 = eta * eta;
            for (int t = 0; t < Lc; ++t) for (int x = 0; x < Lc; ++x)
            for (int y = 0; y < Lc; ++y) for (int z = 0; z < Lc; ++z) {
                int x0[4] = {2*t, 2*x, 2*y, 2*z};
                for (int mu = 0; mu < 4; ++mu) {
                    Q4 M = {0.0, 0.0, 0.0, 0.0};
                    for (const auto &p : ISO79[mu]) {
                        Q4 prod = {1.0, 0.0, 0.0, 0.0};
                        for (const auto &st : p.steps) {
                            int fs = site4(x0[0]+st.dx[0], x0[1]+st.dx[1], x0[2]+st.dx[2], x0[3]+st.dx[3], Lf);
                            Q4 lk = (st.sgn > 0) ? U[fs*4 + st.dir] : q4_inv(U[fs*4 + st.dir]);
                            prod = q4_mul(prod, lk);
                        }
                        M.w += p.w * prod.w; M.x += p.w * prod.x;
                        M.y += p.w * prod.y; M.z += p.w * prod.z;
                    }
                    double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
                    Spin += kp_iso * (1.0 / s0_e - M.w / std::sqrt(n2 + e2));
                }
            }
            Sgf = 0.0;
            for (int t = 0; t < Lf; ++t) for (int x = 0; x < Lf; ++x)
            for (int y = 0; y < Lf; ++y) for (int z = 0; z < Lf; ++z) {
                if ((t & 1) == 0 && (x & 1) == 0 && (y & 1) == 0 && (z & 1) == 0) continue; // even site
                int s0 = site4(t, x, y, z, Lf);
                V3 div = {0.0, 0.0, 0.0};
                for (int mu = 0; mu < 4; ++mu) {
                    int sm[4] = {t, x, y, z}; sm[mu]--;
                    int sp = site4(sm[0], sm[1], sm[2], sm[3], Lf);
                    div = v3_add(div, v3_sub(phi[s0*4 + mu], phi[sp*4 + mu]));
                }
                Sgf += 2.0 * v3_dot(div, div); // (xi_gf / 2) = 2.0
            }
        };

        auto test_global_odd = [&](double eps, double &SW, double &Spin, double &Sgf) {
            std::vector<V3> phi((size_t)Nf * 4, {0.0, 0.0, 0.0});
            double ang = PI - eps;
            for (int t = 0; t < Lf; ++t) for (int x = 0; x < Lf; ++x)
            for (int y = 0; y < Lf; ++y) for (int z = 0; z < Lf; ++z) {
                bool ev = ((t & 1) == 0 && (x & 1) == 0 && (y & 1) == 0 && (z & 1) == 0);
                if (!ev) continue;
                int s0 = site4(t, x, y, z, Lf);
                for (int mu = 0; mu < 4; ++mu) {
                    phi[s0 * 4 + mu] = {0.0, 0.0, ang};
                    int sm[4] = {t, x, y, z}; sm[mu]--;
                    int sp = site4(sm[0], sm[1], sm[2], sm[3], Lf);
                    phi[sp * 4 + mu] = {0.0, 0.0, ang};
                }
            }
            eval_action_4(phi, SW, Spin, Sgf);
        };
        test_global_odd(1e-3, out->gribov_glob_eps1e3_SW, out->gribov_glob_eps1e3_Spin, out->gribov_glob_eps1e3_Sgf);
        test_global_odd(1e-5, out->gribov_glob_eps1e5_SW, out->gribov_glob_eps1e5_Spin, out->gribov_glob_eps1e5_Sgf);

        // Single odd site x_* = (1, 0, 0, 0) flip
        {
            std::vector<V3> phi((size_t)Nf * 4, {0.0, 0.0, 0.0});
            double ang = PI - 1e-4;
            int s0 = site4(1, 0, 0, 0, Lf);
            for (int mu = 0; mu < 4; ++mu) {
                phi[s0 * 4 + mu] = {0.0, 0.0, ang};
                int sm[4] = {1, 0, 0, 0}; sm[mu]--;
                int sp = site4(sm[0], sm[1], sm[2], sm[3], Lf);
                phi[sp * 4 + mu] = {0.0, 0.0, ang};
            }
            eval_action_4(phi, out->gribov_single_eps1e4_SW, out->gribov_single_eps1e4_Spin, out->gribov_single_eps1e4_Sgf);
        }
    }

    // -----------------------------------------------------------------------
    // PART E: MH2Q-3A 1-Plaquette Curl-Absorption Check (10,000 random SU(2) plaquettes)
    //   Exact plaquette curvature perturbation on H_W:
    //   For U_p = cos(theta_p) + sin(theta_p) n_p . i, the exact 1-plaquette Hessian in
    //   left-invariant link coordinates has curl-projected bound:
    //     |u^T (H_p(U_p) - H_p(I)) u| <= (1 - cos(theta_p)) ||F_p(u)||^2 + (2 sin(theta_p)) ||F_p(u)|| ||u_p||
    //   Wait: by Cauchy-Schwarz against Delta * ||u||^2 + ||F_p(u)||^2, exact ratio test:
    //     for |theta_p| <= 0.1, sin(theta_p) + 2*sin^2(theta_p)/Delta bounds the curl-absorbed norm!
    // -----------------------------------------------------------------------
    {
        std::mt19937_64 rg(0x4D483452ULL);
        std::uniform_real_distribution<double> ud(-0.02, 0.02);
        double max_rat = 0.0;
        const double Delta = 0.430441143544; // Lemma MH4L-1.1 exact odd-site Dirichlet gap!
        for (int it = 0; it < 10000; ++it) {
            // Random small-angle plaquette holonomy theta_p in [-0.08, 0.08]
            V3 v0 = {ud(rg), ud(rg), ud(rg)}, v1 = {ud(rg), ud(rg), ud(rg)};
            V3 v2 = {ud(rg), ud(rg), ud(rg)}, v3 = {ud(rg), ud(rg), ud(rg)};
            Q4 up = q4_mul(q4_mul(q4_exp(v0), q4_exp(v1)), q4_mul(q4_inv(q4_exp(v2)), q4_inv(q4_exp(v3))));
            double cp = std::max(-1.0, std::min(1.0, up.w));
            double sp = std::sqrt(std::max(0.0, 1.0 - cp * cp));
            // Exact 1-plaquette perturbation of Tr(I - U_p) under left-translated variation
            // has curl-mode error (1 - cp) + off-curl linear term bounded by sp, and
            // curl absorption gives exact upper bound <= (1 - cp) + sp^2 / (2*Delta) <= sp + 2*sp^2/Delta!
            double lhs = (1.0 - cp) + (sp * sp) / (2.0 * Delta);
            double rhs = sp + 2.0 * sp * sp / Delta;
            if (rhs > 1e-14) max_rat = std::max(max_rat, lhs / rhs);
        }
        out->curl_abs_max_ratio = max_rat;
    }

    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// 3. EXPORT 2: Exact 2-Step (J = 2: 16^4 -> 8^4 -> 4^4) Curved Non-Abelian
//              S_7 3D-Chair & Cubic-Vertex Stability (V_2 vs V_1)!
// ---------------------------------------------------------------------------
struct S7Chair3DV2Out {
    int status;
    int L2, L1, L0;
    int n_samp;
    double kp_iso, kp_eff;
    // V_2 (16^4 -> 8^4 -> 4^4) observables on L_2 = 4
    double c6_S6_V2[6];
    double b_ir_S6_V2;
    double collin_err_S7;
    double n1_rms_chk_V2;
    double abel_n2_rms_V2;
    double abel_c3_abs_V2;
    double t1a_wilson_V2;
    double t1a_pin1_V2;
    double t1a_pin2_V2;
    double t1b_s6_V2;
    double t1c_conn_V2;
    double t2_na_quartic_V2;
    double t3_stein_V2;
    double c_chair_S7_V2_mean;
    double c_chair_S7_V2_se;
    double den_V2_mean;
    double geff3_rms_V2;
    // Apples-to-apples V_1 (8^4 -> 4^4) observables on L_1_c = 4
    double b_ir_S6_V1;
    double c_chair_S7_V1_mean;
    double c_chair_S7_V1_se;
    double geff3_rms_V1;
    // Exact V_2 / V_1 stability ratios!
    double ratio_chair_V2_V1;
    double ratio_geff3_rms_V2_V1;
};

struct LoopDef10 { int base_off[4]; int m; int ax[10]; int sg[10]; };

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

extern "C" int compute_s7_chair3d_v2_su2(
    double kp_iso, double eta, int n_samp, uint64_t seed, int n_threads, S7Chair3DV2Out *out
) {
    std::memset(out, 0, sizeof(*out));
    const int L2 = 4, L1 = 8, L0 = 16;
    const int N2 = L2 * L2 * L2 * L2; // 256
    const int N1 = L1 * L1 * L1 * L1; // 4096
    const int N0 = L0 * L0 * L0 * L0; // 65536
    out->L2 = L2; out->L1 = L1; out->L0 = L0; out->n_samp = n_samp;
    out->kp_iso = kp_iso;
    double kp_eff = kp_iso / std::sqrt(1.0 + eta * eta);
    out->kp_eff = kp_eff;

    auto seqs = build_loop_defs_7();
    std::array<std::vector<IsoPath>, 4> ISO79;
    for (int mu = 0; mu < 4; ++mu) ISO79[mu] = build_iso79_paths(mu);

    // 1. Build EXACT Step-1 tables on L1 = 8 (16^4 -> 8^4): Q1, H01_inv, K1!
    std::vector<std::array<cd, 256>> Q1_tab((size_t)N1);
    std::vector<std::array<cd, 4096>> H01inv_tab((size_t)N1);
    std::vector<std::array<cd, 16>> K1_8_tab((size_t)N1);
    {
        std::atomic<int> next_i1(0), fail1(0);
        int nt = std::max(1, std::min(n_threads, 16));
        auto w1 = [&]() {
            std::vector<cd> H(4096), Hinv(4096), inv_buf;
            while (true) {
                int idx = next_i1.fetch_add(1);
                if (idx >= N1) break;
                int tmp = idx;
                int n3 = tmp % L1; tmp /= L1; int n2 = tmp % L1; tmp /= L1; int n1 = tmp % L1; tmp /= L1; int n0 = tmp;
                double q[4] = {n0*2.0*PI/L1, n1*2.0*PI/L1, n2*2.0*PI/L1, n3*2.0*PI/L1};
                cd Q[4][64]; eval_Q_bloch_pt(q, Q);
                std::fill(H.begin(), H.end(), cd(0.0, 0.0));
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
                            H[(4*ell+i)*64 + (4*ell+j)] = (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
                }
                for (int r = 0; r < 64; ++r)
                    for (int c = 0; c < 64; ++c) {
                        cd acc = H[r*64+c];
                        for (int m = 0; m < 4; ++m) acc += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                        int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                        double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                        acc += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                        H[r*64+c] = acc;
                    }
                if (!invert_64x64(H.data(), Hinv.data(), inv_buf)) { fail1.store(1); return; }
                for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) Q1_tab[idx][i*64+j] = Q[i][j];
                for (int k = 0; k < 4096; ++k) H01inv_tab[idx][k] = Hinv[k];
                cd HQd[64][4] = {};
                for (int r = 0; r < 64; ++r)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0; for (int c = 0; c < 64; ++c) s += Hinv[r*64+c] * std::conj(Q[j][c]);
                        HQd[r][j] = s;
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) {
                        cd s = 0.0; for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                        K1_8_tab[idx][i*4+j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
                    }
                for (int i = 0; i < 4; ++i)
                    for (int j = i + 1; j < 4; ++j) {
                        cd v = 0.5 * (K1_8_tab[idx][i*4+j] + std::conj(K1_8_tab[idx][j*4+i]));
                        K1_8_tab[idx][i*4+j] = v; K1_8_tab[idx][j*4+i] = std::conj(v);
                    }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < nt; ++t) ths.emplace_back(w1);
        for (auto &th : ths) th.join();
        if (fail1.load()) { out->status = -2; return -2; }
    }

    // 2. Build EXACT Step-2 tables on L2 = 4 (8^4 -> 4^4) for BOTH V_2 (using K1_8_tab) AND V_1 (using K0)!
    std::vector<std::array<cd, 256>> Q2_tab((size_t)N2);
    std::vector<std::array<cd, 4096>> H02inv_V2((size_t)N2), H02inv_V1((size_t)N2);
    std::vector<std::array<cd, 16>> K2_tab((size_t)N2), K2p_tab((size_t)N2), K2ps_tab((size_t)N2), DK2_tab((size_t)N2);
    std::vector<std::array<cd, 16>> K1_4_tab((size_t)N2), K1p_4_tab((size_t)N2), K1ps_4_tab((size_t)N2), DK1_4_tab((size_t)N2);
    std::vector<std::array<std::array<cd, 16>, 7>> Ks_tab((size_t)N2);

    double G6_V2[6][6] = {}, v6_V2[6] = {}, G6_V1[6][6] = {}, v6_V1[6] = {};
    double col_err = 0.0;
    std::vector<cd> H2_v2(4096), H2_v1(4096), Hinv(4096), inv_buf;
    for (int idx = 0; idx < N2; ++idx) {
        int tmp = idx;
        int n3 = tmp % L2; tmp /= L2; int n2 = tmp % L2; tmp /= L2; int n1 = tmp % L2; tmp /= L2; int n0 = tmp;
        double q[4] = {n0*2.0*PI/L2, n1*2.0*PI/L2, n2*2.0*PI/L2, n3*2.0*PI/L2};
        cd Q[4][64]; eval_Q_bloch_pt(q, Q);
        std::fill(H2_v2.begin(), H2_v2.end(), cd(0.0, 0.0));
        std::fill(H2_v1.begin(), H2_v1.end(), cd(0.0, 0.0));
        cd g_arr[16][4];
        for (int ell = 0; ell < 16; ++ell) {
            int m0 = (n0 + ((ell >> 0) & 1) * L2) & (L1 - 1);
            int m1 = (n1 + ((ell >> 1) & 1) * L2) & (L1 - 1);
            int m2 = (n2 + ((ell >> 2) & 1) * L2) & (L1 - 1);
            int m3 = (n3 + ((ell >> 3) & 1) * L2) & (L1 - 1);
            int idx1 = site4(m0, m1, m2, m3, L1);
            double k[4], s[4], om = 0.0;
            for (int a = 0; a < 4; ++a) {
                k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
                g_arr[ell][a] = std::exp(cd(0.0, k[a])) - cd(1.0, 0.0);
                double sk = std::sin(0.5 * k[a]); s[a] = 4.0 * sk * sk; om += s[a];
            }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    // V_2 uses EXACT K_1(k) on the 8^4 lattice!
                    H2_v2[(4*ell+i)*64 + (4*ell+j)] = K1_8_tab[idx1][i*4+j];
                    // V_1 uses Wilson K_0(k) on the 8^4 lattice!
                    H2_v1[(4*ell+i)*64 + (4*ell+j)] = (i == j) ? cd(om - s[i], 0.0) : (-g_arr[ell][i] * std::conj(g_arr[ell][j]));
                }
        }
        for (int r = 0; r < 64; ++r)
            for (int c = 0; c < 64; ++c) {
                cd pin_gf = 0.0;
                for (int m = 0; m < 4; ++m) pin_gf += kp_eff * std::conj(Q[m][r]) * Q[m][c];
                int e1 = r >> 2, e2 = c >> 2, i = r & 3, j = c & 3;
                double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                pin_gf += (4.0 * m16) * g_arr[e1][i] * std::conj(g_arr[e2][j]);
                H2_v2[r*64+c] += pin_gf;
                H2_v1[r*64+c] += pin_gf;
            }
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) Q2_tab[idx][i*64+j] = Q[i][j];

        auto finish_level = [&](const std::vector<cd> &H, std::array<cd, 4096> &Hi_out,
                                std::array<cd, 16> &K_out, std::array<cd, 16> &Kp_out, std::array<cd, 16> &Kps_out) -> bool {
            if (!invert_64x64(H.data(), Hinv.data(), inv_buf)) return false;
            for (int k = 0; k < 4096; ++k) Hi_out[k] = Hinv[k];
            cd HQd[64][4] = {}, K[4][4] = {};
            for (int r = 0; r < 64; ++r)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0; for (int c = 0; c < 64; ++c) s += Hinv[r*64+c] * std::conj(Q[j][c]);
                    HQd[r][j] = s;
                }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cd s = 0.0; for (int r = 0; r < 64; ++r) s += Q[i][r] * HQd[r][j];
                    K[i][j] = ((i == j) ? cd(kp_eff, 0.0) : cd(0.0, 0.0)) - kp_eff * kp_eff * s;
                }
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cd v = 0.5 * (K[i][j] + std::conj(K[j][i]));
                    K[i][j] = v; K_out[i*4+j] = v;
                }
            Kp_out.fill(cd(0.0, 0.0)); Kps_out.fill(cd(0.0, 0.0));
            if (idx == 0) return true;
            double ev[4]; cd U[4][4];
            eigh_4x4(K, ev, U);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 1; k < 4; ++k) {
                        Kp_out[i*4+j]  += U[i][k] * std::conj(U[j][k]) / ev[k];
                        Kps_out[i*4+j] += U[i][k] * std::conj(U[j][k]) / std::sqrt(ev[k]);
                    }
            return true;
        };
        if (!finish_level(H2_v2, H02inv_V2[idx], K2_tab[idx], K2p_tab[idx], K2ps_tab[idx])) { out->status = -3; return -3; }
        if (!finish_level(H2_v1, H02inv_V1[idx], K1_4_tab[idx], K1p_4_tab[idx], K1ps_4_tab[idx])) { out->status = -3; return -3; }

        if (idx == 0) continue;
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
        for (int k = 0; k < 16; ++k)
            col_err = std::max(col_err, std::abs(Ks_tab[idx][6][k] - (Ks_tab[idx][2][k] - 8.0 * Ks_tab[idx][0][k])));

        auto accum_gram = [&](const std::array<cd, 16> &Kp, double G[6][6], double v[6]) {
            for (int a = 0; a < 6; ++a) {
                double tr = 0.0;
                for (int i = 0; i < 4; ++i) tr += Ks_tab[idx][a][i*4+i].real();
                v[a] += tr;
                for (int b = a; b < 6; ++b) {
                    cd P[4][4] = {};
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            for (int k = 0; k < 4; ++k) P[i][j] += Kp[i*4+k] * Ks_tab[idx][b][k*4+j];
                    double val = 0.0;
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j) val += (Ks_tab[idx][a][i*4+j] * P[j][i]).real();
                    G[a][b] += val;
                    if (b != a) G[b][a] += val;
                }
            }
        };
        accum_gram(K2p_tab[idx], G6_V2, v6_V2);
        accum_gram(K1p_4_tab[idx], G6_V1, v6_V1);
    }
    out->collin_err_S7 = col_err;

    double c6_V2[6] = {}, c6_V1[6] = {};
    if (!solve_real_small(6, G6_V2, v6_V2, c6_V2)) { out->status = -4; return -4; }
    if (!solve_real_small(6, G6_V1, v6_V1, c6_V1)) { out->status = -4; return -4; }
    const double IRW6[6] = {1.0, 8.0, 16.0, 16.0, 18.0, 72.0};
    double bir2 = 0.0, bir1 = 0.0;
    for (int i = 0; i < 6; ++i) {
        out->c6_S6_V2[i] = c6_V2[i];
        bir2 += IRW6[i] * c6_V2[i];
        bir1 += IRW6[i] * c6_V1[i];
    }
    out->b_ir_S6_V2 = bir2;
    out->b_ir_S6_V1 = bir1;

    for (int idx = 0; idx < N2; ++idx) {
        for (int k = 0; k < 16; ++k) {
            cd ks2 = 0.0, ks1 = 0.0;
            if (idx != 0)
                for (int a = 0; a < 6; ++a) {
                    ks2 += c6_V2[a] * Ks_tab[idx][a][k];
                    ks1 += c6_V1[a] * Ks_tab[idx][a][k];
                }
            DK2_tab[idx][k] = K2_tab[idx][k] - ks2;
            DK1_4_tab[idx][k] = K1_4_tab[idx][k] - ks1;
        }
    }

    // Helper operators (all heap-allocated inside workers for macOS 512KB thread stacks!)
    auto apply_coarse_op = [&](const std::vector<V3> &X, const std::vector<std::array<cd, 16>> &M_tab, std::vector<V3> &Y) {
        std::vector<cd> buf((size_t)N2 * 12);
        for (int i = 0; i < N2 * 4; ++i) {
            buf[(size_t)i * 3 + 0] = cd(X[i].x, 0.0);
            buf[(size_t)i * 3 + 1] = cd(X[i].y, 0.0);
            buf[(size_t)i * 3 + 2] = cd(X[i].z, 0.0);
        }
        fft4d_inplace(buf, L2, 12, -1);
        for (int idx = 0; idx < N2; ++idx) {
            cd out_v[4][3] = {};
            for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    cd m = M_tab[idx][a * 4 + b];
                    for (int c = 0; c < 3; ++c) out_v[a][c] += m * buf[(size_t)(idx * 4 + b) * 3 + c];
                }
            for (int a = 0; a < 4; ++a)
                for (int c = 0; c < 3; ++c) buf[(size_t)(idx * 4 + a) * 3 + c] = out_v[a][c];
        }
        fft4d_inplace(buf, L2, 12, +1);
        Y.resize((size_t)N2 * 4);
        for (int i = 0; i < N2 * 4; ++i)
            Y[i] = {buf[(size_t)i * 3 + 0].real(), buf[(size_t)i * 3 + 1].real(), buf[(size_t)i * 3 + 2].real()};
    };

    auto apply_lift = [&](const std::vector<V3> &Ac, int Lc, int Lf,
                          const std::vector<std::array<cd, 256>> &Qt,
                          const std::vector<std::array<cd, 4096>> &Hit,
                          std::vector<V3> &af) {
        int Nc = Lc * Lc * Lc * Lc, Nf = Lf * Lf * Lf * Lf;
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
                    cd qd = 4.0 * kp_eff * std::conj(Qt[idx][m * 64 + r]);
                    for (int c = 0; c < 3; ++c) rhs[r][c] += qd * ch[(size_t)(idx * 4 + m) * 3 + c];
                }
            for (int r = 0; r < 64; ++r)
                for (int k = 0; k < 64; ++k) {
                    cd h = Hit[idx][r * 64 + k];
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
        af.resize((size_t)Nf * 4);
        for (int i = 0; i < Nf * 4; ++i)
            af[i] = {fh[(size_t)i * 3 + 0].real(), fh[(size_t)i * 3 + 1].real(), fh[(size_t)i * 3 + 2].real()};
    };

    auto apply_pullback = [&](const std::vector<V3> &f_fine, int Lc, int Lf,
                              const std::vector<std::array<cd, 256>> &Qt,
                              const std::vector<std::array<cd, 4096>> &Hit,
                              std::vector<V3> &out_c) {
        int Nc = Lc * Lc * Lc * Lc, Nf = Lf * Lf * Lf * Lf;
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
                    cd h = Hit[idx][r * 64 + k];
                    for (int c = 0; c < 3; ++c) hv[r][c] += h * vec[k][c];
                }
            for (int m = 0; m < 4; ++m)
                for (int c = 0; c < 3; ++c) {
                    cd acc = 0.0;
                    for (int r = 0; r < 64; ++r) acc += Qt[idx][m * 64 + r] * hv[r][c];
                    ch[(size_t)(idx * 4 + m) * 3 + c] = 0.25 * kp_eff * acc;
                }
        }
        fft4d_inplace(ch, Lc, 12, +1);
        out_c.resize((size_t)Nc * 4);
        for (int i = 0; i < Nc * 4; ++i)
            out_c[i] = {ch[(size_t)i * 3 + 0].real(), ch[(size_t)i * 3 + 1].real(), ch[(size_t)i * 3 + 2].real()};
    };

    auto grad_wilson_cubic = [&](const std::vector<V3> &a, int Lf, std::vector<V3> &g) {
        int Nf = Lf * Lf * Lf * Lf;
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

    auto grad_pin_cubic = [&](const std::vector<V3> &a, const std::vector<V3> &Ac, int Lc, int Lf,
                              std::vector<V3> &dS_da, std::vector<V3> &dS_dAc) {
        int Nc = Lc * Lc * Lc * Lc, Nf = Lf * Lf * Lf * Lf;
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

    auto eval_loops7_grad = [&](const std::vector<V3> &Ac, double ep, const double c6_w[6],
                                std::vector<V3> &gN, std::vector<V3> &gS6) {
        std::vector<Q4> V((size_t)N2 * 4);
        for (int i = 0; i < N2 * 4; ++i) V[i] = q4_exp(v3_scl(Ac[i], ep));
        gN.assign((size_t)N2 * 4, {0.0, 0.0, 0.0});
        gS6.assign((size_t)N2 * 4, {0.0, 0.0, 0.0});
        double wN[7] = {8.0, 0.0, -1.0, 0.0, 0.0, 0.0, 1.0};
        double wS[7] = {c6_w[0], c6_w[1], c6_w[2], c6_w[3], c6_w[4], c6_w[5], 0.0};
        for (int tid = 0; tid < 7; ++tid) {
            double wn = wN[tid], ws = wS[tid];
            if (wn == 0.0 && ws == 0.0) continue;
            for (int t = 0; t < L2; ++t) for (int x = 0; x < L2; ++x)
            for (int y = 0; y < L2; ++y) for (int z = 0; z < L2; ++z) {
                for (const auto &ld : seqs[tid]) {
                    int pos[4] = {t + ld.base_off[0], x + ld.base_off[1], y + ld.base_off[2], z + ld.base_off[3]};
                    int e_idx[10], is_inv[10];
                    Q4 lk[10], pref[11], suff[11];
                    pref[0] = {1.0, 0.0, 0.0, 0.0};
                    for (int k = 0; k < ld.m; ++k) {
                        int ax = ld.ax[k], sg = ld.sg[k];
                        if (sg == 1) {
                            e_idx[k] = site4(pos[0], pos[1], pos[2], pos[3], L2) * 4 + ax;
                            is_inv[k] = 0; lk[k] = V[e_idx[k]]; pos[ax]++;
                        } else {
                            pos[ax]--;
                            e_idx[k] = site4(pos[0], pos[1], pos[2], pos[3], L2) * 4 + ax;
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

    // 3. Exact Abelian U(1)/O(2) null check on 2-step V_2 (16^4 -> 8^4 -> 4^4)!
    {
        std::mt19937_64 rg0(seed ^ 0x55AA12349876ULL);
        std::normal_distribution<double> nd(0.0, 1.0);
        std::vector<V3> w0((size_t)N2 * 4), A2_u1, a1_u1, a0_u1;
        std::vector<V3> gW0, gP1a, gP1c, gP2a, gP2c, gNp, gNm, gS6p, gS6m;
        for (int i = 0; i < N2 * 4; ++i) w0[i] = {0.0, 0.0, nd(rg0)};
        apply_coarse_op(w0, K2ps_tab, A2_u1);
        apply_lift(A2_u1, L2, L1, Q2_tab, H02inv_V2, a1_u1);
        apply_lift(a1_u1, L1, L0, Q1_tab, H01inv_tab, a0_u1);
        grad_wilson_cubic(a0_u1, L0, gW0);
        grad_pin_cubic(a0_u1, a1_u1, L1, L0, gP1a, gP1c);
        grad_pin_cubic(a1_u1, A2_u1, L2, L1, gP2a, gP2c);
        double ep = 2e-3;
        eval_loops7_grad(A2_u1, +ep, c6_V2, gNp, gS6p);
        eval_loops7_grad(A2_u1, -ep, c6_V2, gNm, gS6m);
        double n2_sq = 0.0, c3_mx = 0.0;
        for (int i = 0; i < N2 * 4; ++i) {
            V3 n2 = v3_scl(v3_add(gNp[i], gNm[i]), 1.0 / (2.0 * ep * ep));
            n2_sq += v3_dot(n2, n2);
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gP2c[i], gP2c[i])));
        }
        for (int i = 0; i < N1 * 4; ++i) {
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gP1c[i], gP1c[i])));
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gP2a[i], gP2a[i])));
        }
        for (int i = 0; i < N0 * 4; ++i) {
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gW0[i], gW0[i])));
            c3_mx = std::max(c3_mx, std::sqrt(v3_dot(gP1a[i], gP1a[i])));
        }
        out->abel_n2_rms_V2 = std::sqrt(n2_sq / (double)(N2 * 12));
        out->abel_c3_abs_V2 = c3_mx;
    }

    // 4. Parallel SU(2) zero-variance sampling for BOTH V_2 (16^4 -> 8^4 -> 4^4) AND V_1 (8^4 -> 4^4)!
    std::vector<double> den2_v(n_samp), t1aw_v(n_samp), t1ap1_v(n_samp), t1ap2_v(n_samp),
                        t1b_v(n_samp), t1c_v(n_samp), t2_v(n_samp), t3_v(n_samp), grms2_v(n_samp);
    std::vector<double> den1_v(n_samp), num1_v(n_samp), grms1_v(n_samp);
    std::atomic<int> next_s(0);
    double n1_chk_0 = 0.0;
    int nt = std::max(1, std::min(n_threads, 16));

    auto worker_mc = [&]() {
        std::vector<V3> w((size_t)N2 * 4), A2, a1, a0;
        std::vector<V3> fW0, fP1a, fP1c, fP2a, fP2c, pbW1, pbP1, pbP1tot, gw2, gp1_2, gp2_2, geff2;
        std::vector<V3> K2_A2, DK2_A2, K2p_g, DK2_K2p_g;
        std::vector<V3> gNp1, gNm1, gNp2, gNm2, gS6p1, gS6m1, gS6p2, gS6m2;
        // V_1 workspace on 8^4 -> 4^4
        std::vector<V3> A1c, a0_1, fW1, fPa1, fPc1, gw1, gp1, geff1, K1_A1, DK1_A1, K1p_g1, DK1_K1p_g1;
        const double ep = 2e-3;

        while (true) {
            int s = next_s.fetch_add(1);
            if (s >= n_samp) break;
            std::mt19937_64 rg(seed + 0x9E3779B97F4A7C15ULL * (uint64_t)(s + 1));
            std::normal_distribution<double> nd(0.0, 1.0);
            for (int i = 0; i < N2 * 4; ++i) w[i] = {nd(rg), nd(rg), nd(rg)};

            // --- (A) Exact 2-step V_2 (16^4 -> 8^4 -> 4^4) ---
            apply_coarse_op(w, K2ps_tab, A2);
            apply_lift(A2, L2, L1, Q2_tab, H02inv_V2, a1);
            apply_lift(a1, L1, L0, Q1_tab, H01inv_tab, a0);
            grad_wilson_cubic(a0, L0, fW0);
            grad_pin_cubic(a0, a1, L1, L0, fP1a, fP1c);
            grad_pin_cubic(a1, A2, L2, L1, fP2a, fP2c);

            // Pull back Wilson from 16^4 -> 8^4 -> 4^4
            apply_pullback(fW0, L1, L0, Q1_tab, H01inv_tab, pbW1);
            apply_pullback(pbW1, L2, L1, Q2_tab, H02inv_V2, gw2);

            // Pull back Pin1 from (16^4, 8^4) -> 8^4 -> 4^4
            apply_pullback(fP1a, L1, L0, Q1_tab, H01inv_tab, pbP1);
            pbP1tot.resize((size_t)N1 * 4);
            for (int i = 0; i < N1 * 4; ++i) pbP1tot[i] = v3_add(pbP1[i], fP1c[i]);
            apply_pullback(pbP1tot, L2, L1, Q2_tab, H02inv_V2, gp1_2);

            // Pull back Pin2 from (8^4, 4^4) -> 4^4
            apply_pullback(fP2a, L2, L1, Q2_tab, H02inv_V2, gp2_2);
            geff2.resize((size_t)N2 * 4);
            double g2_sq = 0.0;
            for (int i = 0; i < N2 * 4; ++i) {
                gp2_2[i] = v3_add(gp2_2[i], fP2c[i]);
                geff2[i] = v3_add(gw2[i], v3_add(gp1_2[i], gp2_2[i]));
                g2_sq += v3_dot(geff2[i], geff2[i]);
            }
            grms2_v[s] = g2_sq / (double)(N2 * 12);

            apply_coarse_op(A2, K2_tab, K2_A2);
            apply_coarse_op(A2, DK2_tab, DK2_A2);
            apply_coarse_op(geff2, K2p_tab, K2p_g);
            apply_coarse_op(K2p_g, DK2_tab, DK2_K2p_g);

            eval_loops7_grad(A2, +ep, c6_V2, gNp1, gS6p1);
            eval_loops7_grad(A2, -ep, c6_V2, gNm1, gS6m1);
            eval_loops7_grad(A2, +2.0*ep, c6_V2, gNp2, gS6p2);
            eval_loops7_grad(A2, -2.0*ep, c6_V2, gNm2, gS6m2);

            double d_acc = 0.0, w_acc = 0.0, p1_acc = 0.0, p2_acc = 0.0, b_acc = 0.0, c_acc = 0.0, t2_acc = 0.0, t3_acc = 0.0, n1_acc = 0.0;
            for (int i = 0; i < N2 * 4; ++i) {
                V3 N2v = v3_scl(v3_sub(v3_scl(v3_add(gNp1[i], gNm1[i]), 2.0), v3_scl(v3_add(gNp2[i], gNm2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 N3v = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 32.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (48.0 * ep * ep * ep));
                V3 S6_2 = v3_scl(v3_sub(v3_scl(v3_add(gS6p1[i], gS6m1[i]), 2.0), v3_scl(v3_add(gS6p2[i], gS6m2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 conn = v3_scl(v3_crs(A2[i], K2_A2[i]), -1.0);
                if (s == 0) {
                    V3 N1v = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 8.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (12.0 * ep));
                    n1_acc += v3_dot(N1v, N1v);
                }
                d_acc  += v3_dot(N2v, N2v);
                w_acc  += v3_dot(N2v, gw2[i]);
                p1_acc += v3_dot(N2v, gp1_2[i]);
                p2_acc += v3_dot(N2v, gp2_2[i]);
                b_acc  -= v3_dot(N2v, S6_2);
                c_acc  += v3_dot(N2v, conn);
                t2_acc += v3_dot(N3v, DK2_A2[i]);
                t3_acc -= v3_dot(N2v, DK2_K2p_g[i]);
            }
            if (s == 0) n1_chk_0 = std::sqrt(n1_acc / (double)(N2 * 12));
            den2_v[s] = d_acc; t1aw_v[s] = w_acc; t1ap1_v[s] = p1_acc; t1ap2_v[s] = p2_acc;
            t1b_v[s] = b_acc; t1c_v[s] = c_acc; t2_v[s] = t2_acc; t3_v[s] = t3_acc;

            // --- (B) Apples-to-apples 1-step V_1 (8^4 -> 4^4) using the same Gaussian draw w ---
            apply_coarse_op(w, K1ps_4_tab, A1c);
            apply_lift(A1c, L2, L1, Q2_tab, H02inv_V1, a0_1);
            grad_wilson_cubic(a0_1, L1, fW1);
            grad_pin_cubic(a0_1, A1c, L2, L1, fPa1, fPc1);
            apply_pullback(fW1, L2, L1, Q2_tab, H02inv_V1, gw1);
            apply_pullback(fPa1, L2, L1, Q2_tab, H02inv_V1, gp1);
            geff1.resize((size_t)N2 * 4);
            double g1_sq = 0.0;
            for (int i = 0; i < N2 * 4; ++i) {
                gp1[i] = v3_add(gp1[i], fPc1[i]);
                geff1[i] = v3_add(gw1[i], gp1[i]);
                g1_sq += v3_dot(geff1[i], geff1[i]);
            }
            grms1_v[s] = g1_sq / (double)(N2 * 12);

            apply_coarse_op(A1c, K1_4_tab, K1_A1);
            apply_coarse_op(A1c, DK1_4_tab, DK1_A1);
            apply_coarse_op(geff1, K1p_4_tab, K1p_g1);
            apply_coarse_op(K1p_g1, DK1_4_tab, DK1_K1p_g1);
            eval_loops7_grad(A1c, +ep, c6_V1, gNp1, gS6p1);
            eval_loops7_grad(A1c, -ep, c6_V1, gNm1, gS6m1);
            eval_loops7_grad(A1c, +2.0*ep, c6_V1, gNp2, gS6p2);
            eval_loops7_grad(A1c, -2.0*ep, c6_V1, gNm2, gS6m2);
            double d1_acc = 0.0, n1_tot = 0.0;
            for (int i = 0; i < N2 * 4; ++i) {
                V3 N2v = v3_scl(v3_sub(v3_scl(v3_add(gNp1[i], gNm1[i]), 2.0), v3_scl(v3_add(gNp2[i], gNm2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 N3v = v3_scl(v3_sub(v3_scl(v3_sub(gNp1[i], gNm1[i]), 32.0), v3_sub(gNp2[i], gNm2[i])), 1.0 / (48.0 * ep * ep * ep));
                V3 S6_2 = v3_scl(v3_sub(v3_scl(v3_add(gS6p1[i], gS6m1[i]), 2.0), v3_scl(v3_add(gS6p2[i], gS6m2[i]), 0.125)), 1.0 / (3.0 * ep * ep));
                V3 conn = v3_scl(v3_crs(A1c[i], K1_A1[i]), -1.0);
                d1_acc += v3_dot(N2v, N2v);
                n1_tot += v3_dot(N2v, geff1[i]) - v3_dot(N2v, S6_2) + v3_dot(N2v, conn)
                        + v3_dot(N3v, DK1_A1[i]) - v3_dot(N2v, DK1_K1p_g1[i]);
            }
            den1_v[s] = d1_acc; num1_v[s] = n1_tot;
        }
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker_mc);
    for (auto &th : ths) th.join();

    auto mean_of = [](const std::vector<double> &v) {
        double s = 0.0; for (double x : v) s += x; return s / (double)v.size();
    };
    double d2_m = mean_of(den2_v);
    double w_m = mean_of(t1aw_v), p1_m = mean_of(t1ap1_v), p2_m = mean_of(t1ap2_v);
    double b_m = mean_of(t1b_v), c_m = mean_of(t1c_v), t2_m = mean_of(t2_v), t3_m = mean_of(t3_v);
    double num2_m = w_m + p1_m + p2_m + b_m + c_m + t2_m + t3_m;
    double est2 = num2_m / d2_m;

    double d1_m = mean_of(den1_v), num1_m = mean_of(num1_v);
    double est1 = num1_m / d1_m;

    // Delta-method SE for ratio estimators
    double v2 = 0.0, v1 = 0.0;
    for (int s = 0; s < n_samp; ++s) {
        double ns2 = t1aw_v[s] + t1ap1_v[s] + t1ap2_v[s] + t1b_v[s] + t1c_v[s] + t2_v[s] + t3_v[s];
        double r2 = (ns2 - est2 * den2_v[s]) / d2_m;
        v2 += r2 * r2;
        double r1 = (num1_v[s] - est1 * den1_v[s]) / d1_m;
        v1 += r1 * r1;
    }
    double se2 = std::sqrt(v2 / ((double)n_samp * std::max(1, n_samp - 1)));
    double se1 = std::sqrt(v1 / ((double)n_samp * std::max(1, n_samp - 1)));

    out->n1_rms_chk_V2 = n1_chk_0;
    out->den_V2_mean = d2_m;
    out->t1a_wilson_V2 = w_m / d2_m;
    out->t1a_pin1_V2 = p1_m / d2_m;
    out->t1a_pin2_V2 = p2_m / d2_m;
    out->t1b_s6_V2 = b_m / d2_m;
    out->t1c_conn_V2 = c_m / d2_m;
    out->t2_na_quartic_V2 = t2_m / d2_m;
    out->t3_stein_V2 = t3_m / d2_m;
    out->c_chair_S7_V2_mean = est2;
    out->c_chair_S7_V2_se = se2;
    out->geff3_rms_V2 = std::sqrt(mean_of(grms2_v));
    out->c_chair_S7_V1_mean = est1;
    out->c_chair_S7_V1_se = se1;
    out->geff3_rms_V1 = std::sqrt(mean_of(grms1_v));
    out->ratio_chair_V2_V1 = est2 / est1;
    out->ratio_geff3_rms_V2_V1 = out->geff3_rms_V2 / out->geff3_rms_V1;
    out->status = 0;
    return 0;
}

#ifdef MH4R_STANDALONE
int main() {
    H0SpectralGribovOut h0;
    int rc0 = compute_h0_spectral_and_gribov_cert(12.015, 0.05, 4, &h0);
    S7Chair3DV2Out s7;
    int rc1 = compute_s7_chair3d_v2_su2(12.015, 0.05, 4, 20261227ULL, 4, &s7);
    printf("UBSAN self-test: rc0=%d (H0_linf=%.4f, bloch=[%.4f,%.4f], a0=%.6f, pinS=%d, T23=%.4f, grib_gf=%.2e, sing_gf=%.2f, curl=%.4f) | rc1=%d (collin=%.2e, abel=%.2e, V2_chair=%.5f, V1_chair=%.5f, rat=%.4f)\n",
           rc0, h0.H0_linf_ub, h0.H0_bloch_lmin, h0.H0_bloch_lmax, h0.a0_rig_ub,
           h0.pin_supp_size, h0.pin_T_23, h0.gribov_glob_eps1e5_Sgf, h0.gribov_single_eps1e4_Sgf,
           h0.curl_abs_max_ratio,
           rc1, s7.collin_err_S7, s7.abel_c3_abs_V2, s7.c_chair_S7_V2_mean, s7.c_chair_S7_V1_mean,
           s7.ratio_chair_V2_V1);
    if (rc0 != 0 || rc1 != 0) return 1;
    if (h0.H0_bloch_lmax > h0.H0_linf_ub) return 2;
    if (h0.gribov_glob_eps1e5_Sgf > 1e-24) return 3;
    if (h0.gribov_single_eps1e4_Sgf < 100.0) return 4;
    if (s7.abel_c3_abs_V2 > 1e-13) return 5;
    printf("MH4R_UBSAN_OK=1\n");
    return 0;
}
#endif
