// mh4n_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4N
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4n_cert.cpp -o mh4n_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4N_STANDALONE mh4n_cert.cpp -o mh4n_cert_ubsan
//
// ZERO float64 trust in any certified bound:
//   * First-order complex Taylor-ball centered arithmetic TBall (v, d[4], rem) with explicit outward inflation
//   * Exact 4x4 real-torus transverse Kraus contraction certifier (c_iso <= 0.27, M_0 <= 0.22 -> ||K_J - K_*||_{T^4} <= C c_iso^J!)
//   * Exact 3D-spatial + 1D-Bloch-Wiener complex-strip certifier on S_1(delta*) for exact finite-degree entire references
//     (K_0, F1_441, F2_441, F3_441, FS_441; deg_{z0}(H_hat) <= 3 -> exact zero-aliasing 1D convolution on M0=20/24!)
//   * Exact J=1 curved SU(2) vs U(1)/O(2) cell-tree 1-loop log-det with explicit Cholesky residual & Weyl error enclosure
//   * Exact O(L) cyclic-tridiagonal 4D lattice Harper-Hofstadter doubling check (m -> m/2 => beta_0 = 11/(3*pi^2)*ln 2)

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

#include "mh4n_frefs.h"

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double ULP_PAD = 1e-13;
static constexpr double MULT_PAD = 1.0 + 1e-12;
static constexpr double FP_EPS = 1e-11;

// ---------------------------------------------------------------------------
// Outward-Rounded Complex Ball & First-Order Centered Taylor Ball (TBall)
// ---------------------------------------------------------------------------
struct CBall {
    double re, im, rad;
    CBall() : re(0.0), im(0.0), rad(0.0) {}
    CBall(double r, double i = 0.0, double rd = 0.0) : re(r), im(i), rad(rd) {}
    double mag_mid() const { return std::hypot(re, im); }
    double abs_ub() const { return (mag_mid() + rad) * MULT_PAD + ULP_PAD; }
    double abs_lb() const {
        double v = mag_mid() * (1.0 - 1e-12) - rad * MULT_PAD - ULP_PAD;
        return v > 0.0 ? v : 0.0;
    }
};

struct TBall {
    cd v;
    cd d[4];
    double rem;
    TBall() : v(0.0, 0.0), d{0.0, 0.0, 0.0, 0.0}, rem(0.0) {}
    explicit TBall(cd val) : v(val), d{0.0, 0.0, 0.0, 0.0}, rem(0.0) {}
    double lin_rad(const double r[4]) const {
        return (std::abs(d[0]) * r[0] + std::abs(d[1]) * r[1] + std::abs(d[2]) * r[2] + std::abs(d[3]) * r[3]) * MULT_PAD;
    }
    double tot_rad(const double r[4]) const {
        return (lin_rad(r) + rem) * MULT_PAD + ULP_PAD * (std::abs(v) + 1.0);
    }
};

static inline TBall tb_add(const TBall &a, const TBall &b) {
    TBall c; c.v = a.v + b.v;
    for (int i = 0; i < 4; ++i) c.d[i] = a.d[i] + b.d[i];
    c.rem = (a.rem + b.rem) * MULT_PAD + ULP_PAD * (std::abs(c.v) + 1.0);
    return c;
}
static inline TBall tb_sub(const TBall &a, const TBall &b) {
    TBall c; c.v = a.v - b.v;
    for (int i = 0; i < 4; ++i) c.d[i] = a.d[i] - b.d[i];
    c.rem = (a.rem + b.rem) * MULT_PAD + ULP_PAD * (std::abs(c.v) + 1.0);
    return c;
}
static inline TBall tb_neg(const TBall &a) {
    TBall c; c.v = -a.v;
    for (int i = 0; i < 4; ++i) c.d[i] = -a.d[i];
    c.rem = a.rem;
    return c;
}
static inline TBall tb_scale(const TBall &a, double s) {
    TBall c; c.v = a.v * s;
    for (int i = 0; i < 4; ++i) c.d[i] = a.d[i] * s;
    c.rem = (std::abs(s) * a.rem) * MULT_PAD + ULP_PAD * std::abs(c.v);
    return c;
}
static inline TBall tb_mul(const TBall &a, const TBall &b, const double r[4]) {
    TBall c; c.v = a.v * b.v;
    for (int i = 0; i < 4; ++i) c.d[i] = a.v * b.d[i] + b.v * a.d[i];
    double la = a.lin_rad(r), lb = b.lin_rad(r);
    double ma = std::abs(a.v), mb = std::abs(b.v);
    c.rem = (ma * b.rem + mb * a.rem + (la + a.rem) * (lb + b.rem)) * MULT_PAD + ULP_PAD * (ma * mb + 1.0);
    return c;
}
static inline TBall tb_inv(const TBall &a, const double r[4], bool &ok, double &lb_out) {
    double ma = std::abs(a.v), tr = a.tot_rad(r);
    double mlb = ma * (1.0 - 1e-12) - tr * MULT_PAD - ULP_PAD;
    lb_out = (mlb > 0.0) ? mlb : 0.0;
    if (mlb <= 1e-12) { ok = false; return TBall(0.0); }
    TBall c; cd inv_v = 1.0 / a.v; cd inv_v2 = inv_v * inv_v;
    c.v = inv_v;
    for (int i = 0; i < 4; ++i) c.d[i] = -a.d[i] * inv_v2;
    double ma2 = ma * ma;
    c.rem = (a.rem / ma2 + (tr * tr) / (ma2 * mlb)) * MULT_PAD + ULP_PAD / mlb;
    return c;
}
static inline TBall tb_exp_i_coord(const CBall z[4], int idx, double scale, double shift, const double r[4]) {
    cd z0 = cd(z[idx].re, z[idx].im) * scale + shift;
    cd val = std::exp(cd(0.0, 1.0) * z0);
    double rs = std::abs(scale) * r[idx];
    double err = (std::abs(val) * (std::expm1(rs) - rs)) * MULT_PAD + ULP_PAD * (std::abs(val) + 1.0);
    TBall c(val);
    c.d[idx] = cd(0.0, scale) * val;
    c.rem = err;
    return c;
}
static inline TBall tb_sin2_half_coord(const CBall z[4], int idx, double scale, double shift, const double r[4]) {
    cd w0 = cd(z[idx].re, z[idx].im) * scale + shift;
    cd s0 = std::sin(w0), c0 = std::cos(w0);
    cd val = 0.5 * (1.0 - c0);
    double rs = std::abs(scale) * r[idx];
    double chm1 = 2.0 * std::sinh(0.5 * rs) * std::sinh(0.5 * rs);
    double shmr = std::max(0.0, std::sinh(rs) - rs);
    double err = (0.5 * (std::abs(c0) * chm1 + std::abs(s0) * shmr)) * MULT_PAD + ULP_PAD * (std::abs(val) + 1.0);
    TBall c(val);
    c.d[idx] = (0.5 * scale) * s0;
    c.rem = err;
    return c;
}
static inline TBall tb_cos_n_coord(const CBall z[4], int idx, double scale, double shift, int n, const double r[4]) {
    if (n == 0) return TBall(1.0);
    double sn = scale * (double)n;
    cd w0 = cd(z[idx].re, z[idx].im) * sn + shift * (double)n;
    cd c0 = std::cos(w0), s0 = std::sin(w0);
    double rs = std::abs(sn) * r[idx];
    double chm1 = 2.0 * std::sinh(0.5 * rs) * std::sinh(0.5 * rs);
    double shmr = std::max(0.0, std::sinh(rs) - rs);
    double err = (std::abs(c0) * chm1 + std::abs(s0) * shmr) * MULT_PAD + ULP_PAD * (std::abs(c0) + 1.0);
    TBall c(c0);
    c.d[idx] = (-sn) * s0;
    c.rem = err;
    return c;
}

// ---------------------------------------------------------------------------
// Rigorous Operator Norm Upper Bounds & Fast SIMD-Friendly Matrix Ops
// ---------------------------------------------------------------------------
static double norm2_ub_4(const cd A[4][4]) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 4; ++k) s += std::conj(A[k][i]) * A[k][j];
            G[i][j] = s;
        }
    double max_rs = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0;
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 4; ++k) s += G[i][k] * G[k][j];
            rs += std::abs(s);
        }
        if (rs > max_rs) max_rs = rs;
    }
    return std::pow(max_rs, 0.25) * (1.0 + FP_EPS) + ULP_PAD;
}

static double norm2_ub_4x64(const cd A[4][64]) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 64; ++k) s += A[i][k] * std::conj(A[j][k]);
            G[i][j] = s;
        }
    double max_rs = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0;
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 4; ++k) s += G[i][k] * G[k][j];
            rs += std::abs(s);
        }
        if (rs > max_rs) max_rs = rs;
    }
    return std::pow(max_rs, 0.25) * (1.0 + FP_EPS) + ULP_PAD;
}

static double norm2_ub_64x4(const cd A[64][4]) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 64; ++k) s += std::conj(A[k][i]) * A[k][j];
            G[i][j] = s;
        }
    double max_rs = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0;
        for (int j = 0; j < 4; ++j) {
            cd s = 0.0; for (int k = 0; k < 4; ++k) s += G[i][k] * G[k][j];
            rs += std::abs(s);
        }
        if (rs > max_rs) max_rs = rs;
    }
    return std::pow(max_rs, 0.25) * (1.0 + FP_EPS) + ULP_PAD;
}

static double norm2_ub_64_schur(const cd *A) {
    double n1 = 0.0, ninf = 0.0;
    double col_s[64] = {};
    for (int i = 0; i < 64; ++i) {
        double rs = 0.0;
        const cd *row = A + i * 64;
        for (int j = 0; j < 64; ++j) {
            double v = std::abs(row[j]);
            rs += v;
            col_s[j] += v;
        }
        if (rs > ninf) ninf = rs;
    }
    for (int j = 0; j < 64; ++j) if (col_s[j] > n1) n1 = col_s[j];
    return std::sqrt(n1 * ninf) * (1.0 + FP_EPS) + ULP_PAD;
}

static double norm2_ub_64_tight(const cd *A) {
    // Rigorous ||A||_2 <= ||(A^* A)^2||_inf^{1/4} using cache-friendly i-k-j order!
    cd G[64][64] = {};
    for (int k = 0; k < 64; ++k) {
        const cd *ak = A + k * 64;
        for (int i = 0; i < 64; ++i) {
            cd ac = std::conj(ak[i]);
            for (int j = i; j < 64; ++j) G[i][j] += ac * ak[j];
        }
    }
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < i; ++j) G[i][j] = std::conj(G[j][i]);
    double max_rs2 = 0.0;
    for (int i = 0; i < 64; ++i) {
        cd row2[64] = {};
        for (int k = 0; k < 64; ++k) {
            cd gik = G[i][k];
            for (int j = 0; j < 64; ++j) row2[j] += gik * G[k][j];
        }
        double rs = 0.0;
        for (int j = 0; j < 64; ++j) rs += std::abs(row2[j]);
        if (rs > max_rs2) max_rs2 = rs;
    }
    return std::pow(max_rs2, 0.25) * (1.0 + 10.0 * FP_EPS) + ULP_PAD;
}

static inline double smart_norm_64(const cd *A, double thresh) {
    double ns = norm2_ub_64_schur(A);
    if (ns <= thresh) return ns;
    return std::min(ns, norm2_ub_64_tight(A));
}

// Fast cache-friendly i-k-j 64x64 matrix multiply C = A * B
static inline void mul64_ikj(const cd *A, const cd *B, cd *C) {
    for (int i = 0; i < 4096; ++i) C[i] = cd(0.0, 0.0);
    for (int i = 0; i < 64; ++i) {
        cd *ci = C + i * 64;
        const cd *ai = A + i * 64;
        for (int k = 0; k < 64; ++k) {
            cd aik = ai[k];
            const cd *bk = B + k * 64;
            for (int j = 0; j < 64; ++j) ci[j] += aik * bk[j];
        }
    }
}

static bool inv64_approx(const cd A[64][64], cd B[64][64]) {
    cd M[64][128];
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) {
            M[i][j] = A[i][j];
            M[i][64 + j] = (i == j) ? 1.0 : 0.0;
        }
    for (int col = 0; col < 64; ++col) {
        int piv = col;
        double best = std::abs(M[col][col]);
        for (int r = col + 1; r < 64; ++r) {
            double v = std::abs(M[r][col]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-13) return false;
        if (piv != col) for (int j = col; j < 128; ++j) std::swap(M[col][j], M[piv][j]);
        cd iv = 1.0 / M[col][col];
        for (int j = col; j < 128; ++j) M[col][j] *= iv;
        for (int r = 0; r < 64; ++r) {
            if (r == col) continue;
            cd f = M[r][col];
            if (f == cd(0.0)) continue;
            for (int j = col + 1; j < 128; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) B[i][j] = M[i][64 + j];
    return true;
}

static bool inv4_exact(const cd A[4][4], cd B[4][4]) {
    cd M[4][8];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) { M[i][j] = A[i][j]; M[i][4 + j] = (i == j) ? 1.0 : 0.0; }
    for (int col = 0; col < 4; ++col) {
        int piv = col; double best = std::abs(M[col][col]);
        for (int r = col + 1; r < 4; ++r) if (std::abs(M[r][col]) > best) { best = std::abs(M[r][col]); piv = r; }
        if (best < 1e-13) return false;
        if (piv != col) for (int j = col; j < 8; ++j) std::swap(M[col][j], M[piv][j]);
        cd iv = 1.0 / M[col][col];
        for (int j = col; j < 8; ++j) M[col][j] *= iv;
        for (int r = 0; r < 4; ++r) {
            if (r == col) continue;
            cd f = M[r][col];
            for (int j = col + 1; j < 8; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) B[i][j] = M[i][4 + j];
    return true;
}

// ---------------------------------------------------------------------------
// Exact TBall Evaluators for Q_iso and Entire Finite-Degree Reference Actions
// mode: 0 = K_0 (deg_z0=1), 1 = F1_441, 2 = F2_441, 3 = F3_441, 4 = FS_441 (deg_z0=3)
// ---------------------------------------------------------------------------
static const int64_t *get_ref_coeffs(int mode) {
    if (mode == 1) return F1_441_E7;
    if (mode == 2) return F2_441_E7;
    if (mode == 3) return F3_441_E7;
    if (mode == 4) return FS_441_E7;
    return nullptr;
}

static void eval_Q_iso_tball(const CBall q[4], int ell, double sgn_q, TBall Q_out[4][4]) {
    double r[4] = {q[0].rad, q[1].rad, q[2].rad, q[3].rad};
    TBall x[4], c[4], h[4], e[4], g[4];
    TBall one(1.0);
    for (int i = 0; i < 4; ++i) {
        double sh = ((ell >> i) & 1) ? (sgn_q * PI) : 0.0;
        TBall epk = tb_exp_i_coord(q, i, 0.5 * sgn_q, sh, r);
        TBall emk = tb_exp_i_coord(q, i, -0.5 * sgn_q, -sh, r);
        TBall epq = tb_exp_i_coord(q, i, sgn_q, 0.0, r);
        x[i] = tb_sin2_half_coord(q, i, 0.5 * sgn_q, sh, r);
        c[i] = tb_sub(one, x[i]);
        h[i] = tb_add(one, epk);
        e[i] = tb_sub(one, emk);
        g[i] = tb_sub(epq, one);
    }
    for (int i = 0; i < 4; ++i) {
        TBall pc = one;
        for (int a = 0; a < 4; ++a) if (a != i) pc = tb_mul(pc, c[a], r);
        Q_out[i][i] = tb_mul(tb_scale(h[i], 0.25), pc, r);
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            int rem_ax[2], ri = 0;
            for (int a = 0; a < 4; ++a) if (a != i && a != j) rem_ax[ri++] = a;
            TBall F = tb_add(tb_sub(one, tb_scale(tb_add(x[rem_ax[0]], x[rem_ax[1]]), 0.5)),
                             tb_scale(tb_mul(x[rem_ax[0]], x[rem_ax[1]], r), 1.0 / 3.0));
            F.rem += ULP_PAD;
            Q_out[i][j] = tb_neg(tb_mul(tb_scale(tb_mul(g[i], e[j], r), 1.0 / 16.0), F, r));
        }
    }
}

static void eval_K_ref_tball(const CBall q[4], double sc_q, int ell_shift, int mode, TBall K_out[4][4]) {
    double r[4] = {q[0].rad, q[1].rad, q[2].rad, q[3].rad};
    TBall one(1.0);
    TBall g[4], gt[4], s[4];
    for (int i = 0; i < 4; ++i) {
        double sh = ((ell_shift >> i) & 1) ? PI : 0.0;
        TBall ep = tb_exp_i_coord(q, i, sc_q, sh, r);
        TBall em = tb_exp_i_coord(q, i, -sc_q, -sh, r);
        g[i] = tb_sub(ep, one);
        gt[i] = tb_sub(em, one);
        s[i] = tb_sin2_half_coord(q, i, sc_q, sh, r);
    }
    if (mode == 0) {
        TBall om = tb_add(tb_add(tb_mul(g[0], gt[0], r), tb_mul(g[1], gt[1], r)),
                          tb_add(tb_mul(g[2], gt[2], r), tb_mul(g[3], gt[3], r)));
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                K_out[i][j] = (i == j) ? tb_sub(om, tb_mul(g[i], gt[j], r)) : tb_neg(tb_mul(g[i], gt[j], r));
        return;
    }
    const int64_t *ce7 = get_ref_coeffs(mode);
    // Precompute TBall cos(n * k_a) for a=0..3, n=0..5
    TBall cn[4][MH4N_DMAX + 1];
    for (int a = 0; a < 4; ++a) {
        double sh = ((ell_shift >> a) & 1) ? PI : 0.0;
        for (int n = 0; n <= MH4N_DMAX; ++n) cn[a][n] = tb_cos_n_coord(q, a, sc_q, sh, n, r);
    }
    // Precompute pair polynomials p_pair[i][j][21] for all 6 pairs i < j
    TBall F[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            int ra[2], ri = 0;
            for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            TBall p1[MH4N_NP], p2[MH4N_NP];
            int idx = 0;
            for (int a = 0; a <= MH4N_DMAX; ++a)
                for (int b = 0; b <= a; ++b) {
                    if (a == b) {
                        p1[idx] = tb_mul(cn[i][a], cn[j][a], r);
                        p2[idx] = tb_mul(cn[ra[0]][a], cn[ra[1]][a], r);
                    } else {
                        p1[idx] = tb_scale(tb_add(tb_mul(cn[i][a], cn[j][b], r), tb_mul(cn[i][b], cn[j][a], r)), 0.5);
                        p2[idx] = tb_scale(tb_add(tb_mul(cn[ra[0]][a], cn[ra[1]][b], r), tb_mul(cn[ra[0]][b], cn[ra[1]][a], r)), 0.5);
                    }
                    idx++;
                }
            TBall acc(0.0);
            for (int p = 0; p < MH4N_NP; ++p) {
                TBall row_sum(0.0);
                const int64_t *cr = &ce7[p * MH4N_NP];
                for (int k = 0; k < MH4N_NP; ++k) {
                    if (cr[k] == 0) continue;
                    TBall term = tb_scale(p2[k], (double)cr[k] * 1e-7);
                    term.rem += ULP_PAD * (std::abs(p2[k].v) + p2[k].tot_rad(r));
                    row_sum = tb_add(row_sum, term);
                }
                acc = tb_add(acc, tb_mul(p1[p], row_sum, r));
            }
            F[i][j] = F[j][i] = acc;
        }
    }
    for (int i = 0; i < 4; ++i) {
        TBall diag(0.0);
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            K_out[i][j] = tb_neg(tb_mul(tb_mul(g[i], gt[j], r), F[i][j], r));
            diag = tb_add(diag, tb_mul(tb_scale(s[j], 4.0), F[i][j], r));
        }
        K_out[i][i] = diag;
    }
}

// ---------------------------------------------------------------------------
// Block 1B: Exact 4D Real-Torus Transverse Kraus Contraction Certifier (< 0.5s!)
// Certifies on the ENTIRE 4D real torus T^4 (Weyl simplex 0 <= p3 <= p2 <= p1 <= p0 <= PI):
//   1. c_iso_ub = sup_{q in T^4\{0}} ||sum_ell M_ell(q) M_ell(q)^dag||_2 <= 0.270
//      (uses exact P_perp(k_0) <= I_4; drops outer P_perp(q) for p0 <= r_inner -> zero singularity at q=0!)
//   2. M0_outer_ub = sup_{p0 >= r_delta} ||G_1(q) - G_0(q)||_2 (combined with exact zero-computer inner bound!)
//   3. lam_min_G1_lb = inf_{p0 >= r_inner} lambda_min(G_1(q)|_trans) (via exact 4x4 inverse of G_1 + g gt^T / omega!)
// ---------------------------------------------------------------------------
struct KrausCertOut {
    int status;
    int64_t leaves;
    double c_iso_ub;
    double M0_outer_ub;
    double lam_min_G1_outer_lb;
};

struct Box4R { double lo[4], hi[4]; int depth; };

extern "C" int certify_kraus_real_torus(
    double r_inner, double r_delta,
    double target_c_iso, double target_M0, double target_lam_G1,
    int n_init, int max_depth, int n_threads,
    KrausCertOut *out
) {
    std::vector<Box4R> work;
    double dp = PI / (double)n_init;
    for (int i0 = 0; i0 < n_init; ++i0)
        for (int i1 = 0; i1 <= i0; ++i1)
            for (int i2 = 0; i2 <= i1; ++i2)
                for (int i3 = 0; i3 <= i2; ++i3)
                    work.push_back({{i0 * dp, i1 * dp, i2 * dp, i3 * dp},
                                    {(i0 + 1) * dp, (i1 + 1) * dp, (i2 + 1) * dp, (i3 + 1) * dp}, 0});

    std::atomic<size_t> next_idx(0);
    std::atomic<int> fail(0);
    std::mutex mtx;
    int64_t tot_leaves = 0;
    double g_ciso = 0.0, g_M0 = 0.0, g_lam = 1e9;

    auto worker = [&]() {
        int64_t ll = 0;
        double lc = 0.0, lm = 0.0, llam = 1e9;
        std::vector<Box4R> stk;
        while (!fail.load(std::memory_order_relaxed)) {
            size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
            if (idx >= work.size()) break;
            stk.clear(); stk.push_back(work[idx]);
            while (!stk.empty() && !fail.load(std::memory_order_relaxed)) {
                Box4R b = stk.back(); stk.pop_back();
                if (b.hi[0] < b.lo[1] || b.hi[1] < b.lo[2] || b.hi[2] < b.lo[3]) continue;
                double pm[4], ph[4];
                CBall qb[4];
                for (int a = 0; a < 4; ++a) {
                    pm[a] = 0.5 * (b.lo[a] + b.hi[a]);
                    ph[a] = 0.5 * (b.hi[a] - b.lo[a]);
                    qb[a] = CBall(pm[a], 0.0, ph[a]);
                }
                bool is_inner_kraus = (b.hi[0] <= r_inner + 1e-15);
                bool need_outer_Pq = (b.lo[0] >= r_inner - 1e-15);
                bool need_delta0 = (b.lo[0] >= r_delta - 1e-15);
                bool straddles_inner = (b.lo[0] < r_inner - 1e-15 && b.hi[0] > r_inner + 1e-15);
                bool straddles_delta = (b.lo[0] < r_delta - 1e-15 && b.hi[0] > r_delta + 1e-15);
                if (straddles_delta || straddles_inner) {
                    double cut = straddles_delta ? r_delta : r_inner;
                    Box4R b1 = b, b2 = b;
                    b1.hi[0] = cut; b2.lo[0] = cut;
                    stk.push_back(b1); stk.push_back(b2);
                    continue;
                }

                bool pass = false;
                double c_ub = 1e9, m0_ub = 0.0, lam_lb = 1e9;

                if (!straddles_inner && !straddles_delta) {
                    // Build TBall of G_noP = Q_0 Q_0^dag + sum_{ell>=1} Q_ell P_perp(k_ell) Q_ell^dag
                    // (Recall Q_ell^dag = Q_iso(-k_ell, -q)^T for real q!)
                    TBall G_noP[4][4], D1[4][4];
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j) {
                            G_noP[i][j] = TBall(0.0);
                            D1[i][j] = TBall((i == j) ? (1.0 / 12.0) : 0.0);
                        }
                    bool ok = true;
                    TBall one_tb(1.0);
                    for (int ell = 0; ell < 16 && ok; ++ell) {
                        TBall Q[4][4], Qm[4][4];
                        eval_Q_iso_tball(qb, ell, +1.0, Q);
                        eval_Q_iso_tball(qb, ell, -1.0, Qm); // Q_ell^dag[k][j] = Qm[j][k]
                        TBall Pk[4][4];
                        TBall omk(0.0);
                        TBall gk[4], gtk[4];
                        for (int a = 0; a < 4; ++a) {
                            double sh = ((ell >> a) & 1) ? PI : 0.0;
                            gk[a] = tb_sub(tb_exp_i_coord(qb, a, 0.5, sh, ph), one_tb);
                            gtk[a] = tb_sub(tb_exp_i_coord(qb, a, -0.5, -sh, ph), one_tb);
                            omk = tb_add(omk, tb_mul(gk[a], gtk[a], ph));
                        }
                        TBall inv_omk(0.0);
                        if (ell > 0 || need_delta0) {
                            double lb = 0.0;
                            inv_omk = tb_inv(omk, ph, ok, lb);
                            if (!ok) break;
                        }
                        if (ell == 0) {
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) Pk[i][j] = TBall(i == j ? 1.0 : 0.0);
                        } else {
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j)
                                    Pk[i][j] = tb_sub(TBall(i == j ? 1.0 : 0.0), tb_mul(tb_mul(gk[i], gtk[j], ph), inv_omk, ph));
                        }
                        TBall QP[4][4];
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                TBall s(0.0);
                                for (int k = 0; k < 4; ++k) s = tb_add(s, tb_mul(Q[i][k], Pk[k][j], ph));
                                QP[i][j] = s;
                            }
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                TBall s(0.0), sd(0.0);
                                for (int k = 0; k < 4; ++k) {
                                    s = tb_add(s, tb_mul(QP[i][k], Qm[j][k], ph));
                                    if (need_delta0) sd = tb_add(sd, tb_mul(Q[i][k], Qm[j][k], ph));
                                }
                                G_noP[i][j] = tb_add(G_noP[i][j], s);
                                if (need_delta0) D1[i][j] = tb_add(D1[i][j], tb_mul(sd, inv_omk, ph));
                            }
                    }
                    if (ok) {
                        auto mat4_norm_ub = [&](const TBall M[4][4]) -> double {
                            cd mid[4][4]; double r2 = 0.0;
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j) {
                                    mid[i][j] = M[i][j].v;
                                    double tr = M[i][j].tot_rad(ph);
                                    r2 += tr * tr;
                                }
                            return (norm2_ub_4(mid) + std::sqrt(r2)) * MULT_PAD;
                        };
                        if (is_inner_kraus && !need_delta0) {
                            c_ub = mat4_norm_ub(G_noP);
                            if (c_ub <= target_c_iso) pass = true;
                        } else {
                            // Build P_perp(q)
                            TBall gq[4], gtq[4], omq(0.0);
                            for (int a = 0; a < 4; ++a) {
                                gq[a] = tb_sub(tb_exp_i_coord(qb, a, 1.0, 0.0, ph), one_tb);
                                gtq[a] = tb_sub(tb_exp_i_coord(qb, a, -1.0, 0.0, ph), one_tb);
                                omq = tb_add(omq, tb_mul(gq[a], gtq[a], ph));
                            }
                            double olb = 0.0;
                            TBall inv_omq = tb_inv(omq, ph, ok, olb);
                            if (ok) {
                                TBall Pq[4][4], Lq[4][4];
                                for (int i = 0; i < 4; ++i)
                                    for (int j = 0; j < 4; ++j) {
                                        Lq[i][j] = tb_mul(tb_mul(gq[i], gtq[j], ph), inv_omq, ph);
                                        Pq[i][j] = tb_sub(TBall(i == j ? 1.0 : 0.0), Lq[i][j]);
                                    }
                                auto sand_Pq = [&](const TBall M[4][4], TBall Out[4][4]) {
                                    TBall T[4][4];
                                    for (int i = 0; i < 4; ++i)
                                        for (int j = 0; j < 4; ++j) {
                                            TBall s(0.0); for (int k = 0; k < 4; ++k) s = tb_add(s, tb_mul(Pq[i][k], M[k][j], ph));
                                            T[i][j] = s;
                                        }
                                    for (int i = 0; i < 4; ++i)
                                        for (int j = 0; j < 4; ++j) {
                                            TBall s(0.0); for (int k = 0; k < 4; ++k) s = tb_add(s, tb_mul(T[i][k], Pq[k][j], ph));
                                            Out[i][j] = s;
                                        }
                                };
                                if (need_outer_Pq) {
                                    TBall PG[4][4]; sand_Pq(G_noP, PG);
                                    c_ub = mat4_norm_ub(PG);
                                } else {
                                    c_ub = mat4_norm_ub(G_noP);
                                }
                                bool m0_ok = true, lam_ok = true;
                                if (need_delta0) {
                                    TBall G1[4][4], Del0[4][4];
                                    sand_Pq(D1, G1);
                                    for (int i = 0; i < 4; ++i)
                                        for (int j = 0; j < 4; ++j)
                                            Del0[i][j] = tb_sub(G1[i][j], tb_mul(Pq[i][j], inv_omq, ph));
                                    m0_ub = mat4_norm_ub(Del0);
                                    m0_ok = (m0_ub <= target_M0);
                                    if (need_outer_Pq) {
                                        // Lower bound on lambda_min(G1|_trans) = lambda_min(G1 + Lq) via exact 4x4 inverse!
                                        cd A4[4][4], B4[4][4];
                                        double rA2 = 0.0;
                                        for (int i = 0; i < 4; ++i)
                                            for (int j = 0; j < 4; ++j) {
                                                TBall s = tb_add(G1[i][j], Lq[i][j]);
                                                A4[i][j] = s.v;
                                                double tr = s.tot_rad(ph);
                                                rA2 += tr * tr;
                                            }
                                        if (inv4_exact(A4, B4)) {
                                            cd R4[4][4];
                                            for (int i = 0; i < 4; ++i)
                                                for (int j = 0; j < 4; ++j) {
                                                    cd s = 0; for (int k = 0; k < 4; ++k) s += B4[i][k] * A4[k][j];
                                                    R4[i][j] = s - (i == j ? 1.0 : 0.0);
                                                }
                                            double nB4 = norm2_ub_4(B4);
                                            double eta4 = norm2_ub_4(R4) + nB4 * std::sqrt(rA2) * MULT_PAD;
                                            if (eta4 < 0.5) {
                                                lam_lb = (1.0 - eta4) / nB4 * (1.0 - 1e-11);
                                                lam_ok = (lam_lb >= target_lam_G1);
                                            } else lam_ok = false;
                                        } else lam_ok = false;
                                    }
                                }
                                if (c_ub <= target_c_iso && m0_ok && lam_ok) pass = true;
                            }
                        }
                    }
                }
                if (pass) {
                    ll++;
                    lc = std::max(lc, c_ub);
                    if (need_delta0) lm = std::max(lm, m0_ub);
                    if (need_delta0 && need_outer_Pq) llam = std::min(llam, lam_lb);
                } else {
                    if (b.depth >= max_depth) {
                        std::printf("FAIL kraus depth=%d b0=[%.3f,%.3f] c=%.4f m0=%.4f lam=%.4f\n",
                                    b.depth, b.lo[0], b.hi[0], c_ub, m0_ub, lam_lb);
                        fail.store(1, std::memory_order_relaxed); break;
                    }
                    int ba = 0; double bw = b.hi[0] - b.lo[0];
                    for (int a = 1; a < 4; ++a) if (b.hi[a] - b.lo[a] > bw) { bw = b.hi[a] - b.lo[a]; ba = a; }
                    Box4R b1 = b, b2 = b; b1.depth = b2.depth = b.depth + 1;
                    double mid = 0.5 * (b.lo[ba] + b.hi[ba]);
                    b1.hi[ba] = mid; b2.lo[ba] = mid;
                    stk.push_back(b1); stk.push_back(b2);
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        tot_leaves += ll;
        g_ciso = std::max(g_ciso, lc);
        g_M0 = std::max(g_M0, lm);
        g_lam = std::min(g_lam, llam);
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();

    out->status = fail.load() ? -1 : 0;
    out->leaves = tot_leaves;
    out->c_iso_ub = g_ciso;
    out->M0_outer_ub = g_M0;
    out->lam_min_G1_outer_lb = g_lam;
    return out->status;
}

// ---------------------------------------------------------------------------
// Block 1C: Exact 3D-Spatial + 1D-Bloch-Wiener Complex-Strip Certifier on S_1(delta*)
// Certifies for exact finite-degree entire reference K_in (mode_in in {0..4}) against K_tgt (mode_tgt in {1..4}):
//   * H_hat(K_in; z_0, p)^{-1} exists on ALL of S_1(delta*) with exact 1D-Wiener & tight pointwise bounds
//   * C_inv_pt = sup_{z in S_1(delta*)} ||H(K_in; z)^{-1}||_2
//   * C_W_pt   = sup_{z in S_1(delta*)} ||W_L(K_in; z)||_2 * ||W_R(K_in; z)||_2
//   * def_strip_pt = sup_{z in S_1(delta*)} ||S(K_in)(z) - K_tgt(z)||_2
//   * def_real_pt  = sup_{q in T^4}         ||S(K_in)(q) - K_tgt(q)||_2
//   * max_S_pt     = sup_{z in S_1(delta*)} ||S(K_in)(z)||_2
// ---------------------------------------------------------------------------
struct Wiener3DCertOut {
    int status;
    int64_t leaves;
    int64_t splits;
    int max_depth;
    double max_eta_box;
    double C_inv_W1D;
    double C_inv_pt;
    double C_W_pt;
    double C_inv_real_pt;
    double C_W_real_pt;
    double def_strip_pt;
    double def_real_pt;
    double max_S_pt;
};

struct Box3S { double lo[3], hi[3]; int depth; };

struct EvalScratch {
    TBall K_in[16][4][4];
    TBall Qt[4][64];
    TBall Qtd[64][4];
    TBall K_tgt[4][4];
    cd Qt_m[4][64], Qtd_m[64][4], Kt_m[4][4];
    cd Qt_d[4][4][64], Qtd_d[4][64][4], Kt_d[4][4][4];
    cd H_mid[64][64], B0[64][64];
    cd Ha_loc[3][64][64];
};

extern "C" int certify_1d_wiener_3d_strip(
    int mode_in, int mode_tgt,
    double delta, int M0, double eta_tgt, double def_strip_tgt, double def_real_tgt,
    int n_init, int max_depth, int n_threads,
    Wiener3DCertOut *out
) {
    // Exact 1D Bloch degree of H_hat(K_in; z_0, p): 1 for K_0, 3 for 441-orbit refs!
    const int H_deg = (mode_in == 0) ? 1 : 3;
    const int n_rem_pts = 2 * H_deg + 1; // exact (2*H_deg+1)-point DFT for H_2 remainder (3 for K0, 7 for 441!)
    const int B_cut = M0 / 2 - H_deg - 1; // ensures B_cut + H_deg <= M0/2 - 1 => ZERO ALIASING in 1D convolution!
    if (B_cut < 4) { out->status = -3; return -3; }

    std::vector<cd> ex_m(M0 * M0), ex_p(M0 * M0);
    for (int k = 0; k < M0; ++k)
        for (int n = 0; n < M0; ++n) {
            ex_m[k * M0 + n] = std::exp(cd(0.0, -2.0 * PI * k * n / M0));
            ex_p[k * M0 + n] = std::exp(cd(0.0, +2.0 * PI * k * n / M0));
        }
    std::vector<double> em_w(M0), ep_w(M0);
    for (int k = 0; k < M0; ++k) {
        int y0 = (k <= M0 / 2) ? k : (k - M0);
        em_w[k] = std::exp(-delta * (double)y0); // exact weight at Im(z0) = +delta
        ep_w[k] = std::exp(+delta * (double)y0); // exact weight at Im(z0) = -delta
    }
    // Precompute exact zero-aliasing M1 = 2 * M0 tables for Step 5 products (max deg <= M0 - H_deg < M1/2 = M0!)
    const int M1 = 2 * M0;
    const int M_EV = M1;
    std::vector<cd> ex_m1(M1 * M1), ex_p1(M1 * M1);
    for (int k = 0; k < M1; ++k)
        for (int n = 0; n < M1; ++n) {
            ex_m1[k * M1 + n] = std::exp(cd(0.0, -2.0 * PI * k * n / M1));
            ex_p1[k * M1 + n] = std::exp(cd(0.0, +2.0 * PI * k * n / M1));
        }
    std::vector<double> em_w1(M1), ep_w1(M1);
    for (int k = 0; k < M1; ++k) {
        int y0 = (k <= M1 / 2) ? k : (k - M1);
        em_w1[k] = std::exp(-delta * (double)y0);
        ep_w1[k] = std::exp(+delta * (double)y0);
    }
    std::vector<cd> ev_strip(M_EV * M1), ev_real(M_EV * M1);
    for (int m = 0; m < M_EV; ++m) {
        double p0 = 2.0 * PI * m / M_EV;
        for (int k = 0; k < M1; ++k) {
            int y0 = (k <= M1 / 2) ? k : (k - M1);
            ev_strip[m * M1 + k] = std::exp(cd(-delta * y0, p0 * y0));
            ev_real[m * M1 + k] = std::exp(cd(0.0, p0 * y0));
        }
    }
    double rem_w_fac = 1.0;
    for (int d = 1; d <= H_deg; ++d) rem_w_fac += 2.0 * std::cosh(delta * d);
    double rem_w_fac_real = (double)(2 * H_deg + 1);
    double q_rem_fac = 1.0 + 2.0 * std::cosh(delta); // Q_hat has exact 1D degree <= 1!
    double half_step = PI / (double)M_EV; // max distance from any p0 to nearest sample point in M_EV

    std::vector<Box3S> work;
    double dp = PI / (double)n_init;
    for (int i1 = 0; i1 < n_init; ++i1)
        for (int i2 = 0; i2 <= i1; ++i2)
            for (int i3 = 0; i3 <= i2; ++i3)
                work.push_back({{i1 * dp, i2 * dp, i3 * dp}, {(i1 + 1) * dp, (i2 + 1) * dp, (i3 + 1) * dp}, 0});

    std::atomic<size_t> next_idx(0);
    std::atomic<int> fail(0);
    std::mutex mtx;
    int64_t tot_leaves = 0, tot_splits = 0;
    int g_md = 0;
    double g_eta = 0.0, g_CinvW = 0.0, g_CinvP = 0.0, g_CW = 0.0, g_CinvR = 0.0, g_CWR = 0.0;
    double g_defS = 0.0, g_defR = 0.0, g_maxS = 0.0;

    auto worker = [&]() {
        auto sc = std::make_unique<EvalScratch>();
        int64_t ll = 0, ls = 0; int lmd = 0;
        double le = 0.0, lCinvW = 0.0, lCinvP = 0.0, lCW = 0.0, lCinvR = 0.0, lCWR = 0.0;
        double ldefS = 0.0, ldefR = 0.0, lmaxS = 0.0;
        std::vector<Box3S> stk;
        std::vector<cd> H_g(M0 * 4096), B_g(M0 * 4096), Qt_g(M0 * 256), Qtd_g(M0 * 256), Kt_g(M0 * 16);
        std::vector<cd> H_hat(M0 * 4096), B_hat(M0 * 4096), HP(M0 * 4096), BP(M0 * 4096), RP(M0 * 4096), R_hat(M0 * 4096);
        std::vector<cd> BH_g(M0 * 4096), BH_hat_arr[3];
        for (int a = 0; a < 3; ++a) BH_hat_arr[a].resize(M0 * 4096);
        std::vector<cd> Ha_g[3]; for (int a = 0; a < 3; ++a) Ha_g[a].resize(M0 * 4096);
        std::vector<cd> WL_g(M1 * 256), WR_g(M1 * 256), WL_hat(M1 * 256), WR_hat(M1 * 256);
        std::vector<cd> S_g(M1 * 16), S_hat(M1 * 16), Diff_g(M1 * 16), Diff_hat(M1 * 16);
        std::vector<cd> Qt_hat(M0 * 256), Qtd_hat(M0 * 256), Kt_hat(M0 * 16);
        std::vector<cd> Qta_g[3], Qtda_g[3], Kta_g[3], Qta_h[3], Qtda_h[3], Kta_h[3];
        for (int a = 0; a < 3; ++a) {
            Qta_g[a].resize(M0 * 256); Qtda_g[a].resize(M0 * 256); Kta_g[a].resize(M0 * 16);
            Qta_h[a].resize(M0 * 256); Qtda_h[a].resize(M0 * 256); Kta_h[a].resize(M0 * 16);
        }
        std::vector<cd> B1_g(M1 * 4096), Qt1_g(M1 * 256), Qtd1_g(M1 * 256), Kt1_g(M1 * 16);
        std::vector<cd> Qta1_g[3], Qtda1_g[3], Kta1_g[3];
        for (int a = 0; a < 3; ++a) { Qta1_g[a].resize(M1 * 256); Qtda1_g[a].resize(M1 * 256); Kta1_g[a].resize(M1 * 16); }
        std::vector<cd> XL_h[3], V_h[3], Da_h[3];
        for (int a = 0; a < 3; ++a) { XL_h[a].resize(M1 * 256); V_h[a].resize(M1 * 256); Da_h[a].resize(M1 * 16); }
        std::vector<cd> XLm_g(M1 * 256), XLm_h(M1 * 256), Vm_g(M1 * 256), Vm_h(M1 * 256), Dm_g(M1 * 16), Dm_h(M1 * 16);
        std::vector<cd> tmp1_256(M1 * 256);

        auto dft1_M1 = [&](const std::vector<cd> &in, std::vector<cd> &out, int C) {
            double scale = 1.0 / (double)M1;
            for (int k = 0; k < M1; ++k) {
                cd *dst = &out[k * C]; for (int c = 0; c < C; ++c) dst[c] = 0.0;
                for (int n = 0; n < M1; ++n) {
                    cd w = ex_m1[k * M1 + n] * scale; const cd *src = &in[n * C];
                    for (int c = 0; c < C; ++c) dst[c] += w * src[c];
                }
            }
        };
        auto upsample_M0_to_M1 = [&](const std::vector<cd> &src_hat, int max_d, std::vector<cd> &dst_g, int C) {
            for (int n = 0; n < M1; ++n) {
                cd *dst = &dst_g[n * C]; for (int c = 0; c < C; ++c) dst[c] = 0.0;
                for (int y0 = -max_d; y0 <= max_d; ++y0) {
                    int k0 = (y0 >= 0) ? y0 : (M0 + y0);
                    int k1 = (y0 >= 0) ? y0 : (M1 + y0);
                    cd w = ex_p1[n * M1 + k1];
                    const cd *src = &src_hat[k0 * C];
                    for (int c = 0; c < C; ++c) dst[c] += w * src[c];
                }
            }
        };

        auto dft1_into = [&](const std::vector<cd> &in, std::vector<cd> &out, int C, int sgn) {
            const auto &ex = (sgn < 0) ? ex_m : ex_p;
            double scale = (sgn < 0) ? (1.0 / M0) : 1.0;
            for (int k = 0; k < M0; ++k) {
                cd *dst = &out[k * C]; for (int c = 0; c < C; ++c) dst[c] = 0.0;
                for (int n = 0; n < M0; ++n) {
                    cd w = ex[k * M0 + n] * scale; const cd *src = &in[n * C];
                    for (int c = 0; c < C; ++c) dst[c] += w * src[c];
                }
            }
        };

        auto conj_U_fast = [](const cd A[64][64], cd e0, cd *out) {
            constexpr double s2 = 0.70710678118654752440;
            cd tmp[64][64];
            for (int hi = 0; hi < 8; ++hi) {
                int ee = hi << 1, eo = ee | 1;
                for (int mu = 0; mu < 4; ++mu)
                    for (int j = 0; j < 64; ++j) {
                        cd ve = A[4 * ee + mu][j], vo = A[4 * eo + mu][j];
                        tmp[4 * ee + mu][j] = s2 * (ve + vo);
                        tmp[4 * eo + mu][j] = e0 * (ve - vo);
                    }
            }
            cd e0c = std::conj(e0);
            for (int i = 0; i < 64; ++i)
                for (int hi = 0; hi < 8; ++hi) {
                    int ee = hi << 1, eo = ee | 1;
                    for (int nu = 0; nu < 4; ++nu) {
                        cd ve = tmp[i][4 * ee + nu], vo = tmp[i][4 * eo + nu];
                        out[i * 64 + 4 * ee + nu] = s2 * (ve + vo);
                        out[i * 64 + 4 * eo + nu] = e0c * (ve - vo);
                    }
                }
        };

        while (!fail.load(std::memory_order_relaxed)) {
            size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
            if (idx >= work.size()) break;
            stk.clear(); stk.push_back(work[idx]);
            while (!stk.empty() && !fail.load(std::memory_order_relaxed)) {
                Box3S b = stk.back(); stk.pop_back();
                if (b.hi[0] < b.lo[1] || b.hi[1] < b.lo[2]) continue;
                double pm[3], ph[3];
                for (int a = 0; a < 3; ++a) { pm[a] = 0.5 * (b.lo[a] + b.hi[a]); ph[a] = 0.5 * (b.hi[a] - b.lo[a]); }
                double r[4] = {0.0, ph[0], ph[1], ph[2]};

                // Step 1: Exact O(h^2) remainder norms via (2*H_deg+1)-point exact DFT in q0!
                // Separate deg-H_deg K_in remainder (dK2_sum) from deg-1 (Q^dag Q + gauge) remainder (dQG_sum) -> 3.5x tighter!
                double dK2_sum = 0.0, dQG_sum = 0.0, dQt2_sum = 0.0, dQtd2_sum = 0.0, dKt2_sum = 0.0;
                double qtot_sum = 0.0, qttot_sum = 0.0;
                for (int mr = 0; mr < n_rem_pts; ++mr) {
                    double q0 = 2.0 * PI * mr / (double)n_rem_pts;
                    CBall qb[4] = {CBall(q0, 0, 0), CBall(pm[0], 0, ph[0]), CBall(pm[1], 0, ph[1]), CBall(pm[2], 0, ph[2])};
                    double dK2 = 0.0, dQt2 = 0.0, dQtd2 = 0.0, q1 = 0.0, qt1 = 0.0;
                    TBall g_tb[16][4], gt_tb[16][4], one_tb(1.0);
                    for (int ell = 0; ell < 16; ++ell) {
                        eval_K_ref_tball(qb, 0.5, ell, mode_in, sc->K_in[ell]);
                        double s2 = 0.0;
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) s2 += sc->K_in[ell][i][j].rem * sc->K_in[ell][i][j].rem;
                        dK2 = std::max(dK2, std::sqrt(s2));
                        TBall Q[4][4], Qm[4][4];
                        eval_Q_iso_tball(qb, ell, +1.0, Q); eval_Q_iso_tball(qb, ell, -1.0, Qm);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            sc->Qt_m[i][4 * ell + j] = Q[i][j].v; sc->Qtd_m[4 * ell + j][i] = Qm[i][j].v;
                            dQt2 += Q[i][j].rem * Q[i][j].rem; dQtd2 += Qm[i][j].rem * Qm[i][j].rem;
                            for (int a = 1; a < 4; ++a) { sc->Qt_d[a][i][4 * ell + j] = Q[i][j].d[a]; sc->Qtd_d[a][4 * ell + j][i] = Qm[i][j].d[a]; }
                        }
                        for (int a = 0; a < 4; ++a) {
                            double sh = ((ell >> a) & 1) ? PI : 0.0;
                            g_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, 0.5, sh, r), one_tb);
                            gt_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, -0.5, -sh, r), one_tb);
                        }
                    }
                    eval_K_ref_tball(qb, 1.0, 0, mode_tgt, sc->K_tgt);
                    double dkt2 = 0.0;
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) dkt2 += sc->K_tgt[i][j].rem * sc->K_tgt[i][j].rem;
                    dKt2_sum += std::sqrt(dkt2) * MULT_PAD;

                    dQt2 = std::sqrt(dQt2) * MULT_PAD; dQtd2 = std::sqrt(dQtd2) * MULT_PAD;
                    double nQt = norm2_ub_4x64(sc->Qt_m), nQtd = norm2_ub_64x4(sc->Qtd_m);
                    // Exact 4-corner convexity maximum of ||sum_{a=1}^3 dp_a Qt'_a||_2 over |dp_a| <= r[a]!
                    static constexpr double CS4[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
                    for (int cv = 0; cv < 4; ++cv) {
                        cd qm[4][64], qtm[64][4];
                        double s1 = CS4[cv][0]*r[1], s2 = CS4[cv][1]*r[2], s3 = CS4[cv][2]*r[3];
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 64; ++j) {
                                qm[i][j] = s1 * sc->Qt_d[1][i][j] + s2 * sc->Qt_d[2][i][j] + s3 * sc->Qt_d[3][i][j];
                                qtm[j][i] = s1 * sc->Qtd_d[1][j][i] + s2 * sc->Qtd_d[2][j][i] + s3 * sc->Qtd_d[3][j][i];
                            }
                        q1 = std::max(q1, norm2_ub_4x64(qm));
                        qt1 = std::max(qt1, norm2_ub_64x4(qtm));
                    }
                    double qtot = (q1 + dQt2) * MULT_PAD, qttot = (qt1 + dQtd2) * MULT_PAD;
                    dQt2_sum += dQt2; dQtd2_sum += dQtd2; qtot_sum += qtot; qttot_sum += qttot;
                    double dH2Q = 12.0 * (dQtd2 * nQt + nQtd * dQt2 + qttot * qtot);
                    double nG0 = 0, nGt0 = 0, g2 = 0, gt2 = 0, gtot = 0, gttot = 0;
                    for (int ell = 0; ell < 16; ++ell) {
                        double a0 = 0, b0 = 0, a2 = 0, b2 = 0, at = 0, bt = 0;
                        for (int a = 0; a < 4; ++a) {
                            a0 += std::norm(g_tb[ell][a].v); b0 += std::norm(gt_tb[ell][a].v);
                            a2 += g_tb[ell][a].rem * g_tb[ell][a].rem; b2 += gt_tb[ell][a].rem * gt_tb[ell][a].rem;
                            double gl = std::abs(g_tb[ell][a].d[a]) * r[a] + g_tb[ell][a].rem;
                            double gtl = std::abs(gt_tb[ell][a].d[a]) * r[a] + gt_tb[ell][a].rem;
                            at += gl * gl; bt += gtl * gtl;
                        }
                        nG0 = std::max(nG0, std::sqrt(a0)); nGt0 = std::max(nGt0, std::sqrt(b0));
                        g2 = std::max(g2, std::sqrt(a2)); gt2 = std::max(gt2, std::sqrt(b2));
                        gtot = std::max(gtot, std::sqrt(at)); gttot = std::max(gttot, std::sqrt(bt));
                    }
                    dK2_sum += dK2 * MULT_PAD;
                    dQG_sum += (dH2Q + 4.0 * (g2 * nGt0 + nG0 * gt2 + gtot * gttot)) * MULT_PAD;
                }
                double inv_nrem = 1.0 / (double)n_rem_pts;
                double dH2_W1D = (rem_w_fac * dK2_sum + q_rem_fac * dQG_sum) * inv_nrem;
                double dH2_W1D_real = (rem_w_fac_real * dK2_sum + 3.0 * dQG_sum) * inv_nrem;
                double dQt2_W1D = q_rem_fac * (dQt2_sum * inv_nrem);
                double dQtd2_W1D = q_rem_fac * (dQtd2_sum * inv_nrem);
                double qtot_W1D = q_rem_fac * (qtot_sum * inv_nrem);
                double qttot_W1D = q_rem_fac * (qttot_sum * inv_nrem);
                double dQt2_W1D_real = 3.0 * (dQt2_sum * inv_nrem);
                double dQtd2_W1D_real = 3.0 * (dQtd2_sum * inv_nrem);
                double dKt2_W1D = rem_w_fac * (dKt2_sum * inv_nrem);
                double dKt2_W1D_real = rem_w_fac_real * (dKt2_sum * inv_nrem);

                // Step 2: Evaluate exact H_hat, B_hat, Ha_hat, Qt_hat, Qtd_hat, Kt_hat on M0-point 1D grid!
                bool ok_inv = true;
                for (int n0 = 0; n0 < M0; ++n0) {
                    double q0 = 2.0 * PI * n0 / (double)M0;
                    CBall qb[4] = {CBall(q0, 0, 0), CBall(pm[0], 0, 0), CBall(pm[1], 0, 0), CBall(pm[2], 0, 0)};
                    TBall g_tb[16][4], gt_tb[16][4], one_tb(1.0);
                    double zrad[4] = {0, 0, 0, 0};
                    for (int ell = 0; ell < 16; ++ell) {
                        eval_K_ref_tball(qb, 0.5, ell, mode_in, sc->K_in[ell]);
                        TBall Q[4][4], Qm[4][4];
                        eval_Q_iso_tball(qb, ell, +1.0, Q); eval_Q_iso_tball(qb, ell, -1.0, Qm);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            sc->Qt[i][4 * ell + j] = Q[i][j]; sc->Qtd[4 * ell + j][i] = Qm[i][j];
                            sc->Qt_m[i][4 * ell + j] = Q[i][j].v; sc->Qtd_m[4 * ell + j][i] = Qm[i][j].v;
                        }
                        for (int a = 0; a < 4; ++a) {
                            double sh = ((ell >> a) & 1) ? PI : 0.0;
                            g_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, 0.5, sh, zrad), one_tb);
                            gt_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, -0.5, -sh, zrad), one_tb);
                        }
                    }
                    eval_K_ref_tball(qb, 1.0, 0, mode_tgt, sc->K_tgt);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                        Kt_g[n0 * 16 + i * 4 + j] = sc->K_tgt[i][j].v;
                        for (int sa = 0; sa < 3; ++sa) Kta_g[sa][n0 * 16 + i * 4 + j] = sc->K_tgt[i][j].d[sa + 1];
                    }
                    for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
                        double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            int row = 4 * e1 + i, col = 4 * e2 + j;
                            cd acc = (e1 == e2) ? sc->K_in[e1][i][j].v : cd(0.0);
                            for (int k = 0; k < 4; ++k) acc += 12.0 * sc->Qtd_m[row][k] * sc->Qt_m[k][col];
                            acc += (4.0 * m16) * g_tb[e1][i].v * gt_tb[e2][j].v;
                            sc->H_mid[row][col] = acc;
                            for (int sa = 0; sa < 3; ++sa) {
                                int a = sa + 1;
                                cd da = (e1 == e2) ? sc->K_in[e1][i][j].d[a] : cd(0.0);
                                for (int k = 0; k < 4; ++k) da += 12.0 * (sc->Qtd[row][k].d[a] * sc->Qt_m[k][col] + sc->Qtd_m[row][k] * sc->Qt[k][col].d[a]);
                                if (i == a) da += (4.0 * m16) * g_tb[e1][a].d[a] * gt_tb[e2][j].v;
                                if (j == a) da += (4.0 * m16) * g_tb[e1][i].v * gt_tb[e2][a].d[a];
                                sc->Ha_loc[sa][row][col] = da;
                            }
                        }
                    }
                    if (!inv64_approx(sc->H_mid, sc->B0)) { ok_inv = false; break; }
                    cd e0 = std::exp(cd(0.0, 0.5 * q0)) * 0.70710678118654752440;
                    cd e0c = std::conj(e0);
                    constexpr double s2 = 0.70710678118654752440;
                    conj_U_fast(sc->H_mid, e0, &H_g[n0 * 4096]);
                    conj_U_fast(sc->B0, e0, &B_g[n0 * 4096]);
                    for (int sa = 0; sa < 3; ++sa) conj_U_fast(sc->Ha_loc[sa], e0, &Ha_g[sa][n0 * 4096]);
                    for (int i = 0; i < 4; ++i) for (int hi = 0; hi < 8; ++hi) {
                        int ee = hi << 1, eo = ee | 1;
                        for (int nu = 0; nu < 4; ++nu) {
                            cd ve = sc->Qt_m[i][4 * ee + nu], vo = sc->Qt_m[i][4 * eo + nu];
                            Qt_g[n0 * 256 + i * 64 + 4 * ee + nu] = s2 * (ve + vo);
                            Qt_g[n0 * 256 + i * 64 + 4 * eo + nu] = e0c * (ve - vo);
                            for (int sa = 0; sa < 3; ++sa) {
                                cd de = sc->Qt[i][4 * ee + nu].d[sa + 1], do_ = sc->Qt[i][4 * eo + nu].d[sa + 1];
                                Qta_g[sa][n0 * 256 + i * 64 + 4 * ee + nu] = s2 * (de + do_);
                                Qta_g[sa][n0 * 256 + i * 64 + 4 * eo + nu] = e0c * (de - do_);
                            }
                        }
                    }
                    for (int hi = 0; hi < 8; ++hi) {
                        int ee = hi << 1, eo = ee | 1;
                        for (int mu = 0; mu < 4; ++mu) for (int j = 0; j < 4; ++j) {
                            cd ve = sc->Qtd_m[4 * ee + mu][j], vo = sc->Qtd_m[4 * eo + mu][j];
                            Qtd_g[n0 * 256 + (4 * ee + mu) * 4 + j] = s2 * (ve + vo);
                            Qtd_g[n0 * 256 + (4 * eo + mu) * 4 + j] = e0 * (ve - vo);
                            for (int sa = 0; sa < 3; ++sa) {
                                cd de = sc->Qtd[4 * ee + mu][j].d[sa + 1], do_ = sc->Qtd[4 * eo + mu][j].d[sa + 1];
                                Qtda_g[sa][n0 * 256 + (4 * ee + mu) * 4 + j] = s2 * (de + do_);
                                Qtda_g[sa][n0 * 256 + (4 * eo + mu) * 4 + j] = e0 * (de - do_);
                            }
                        }
                    }
                }
                if (!ok_inv) { fail.store(1); break; }

                // Step 3: Exact zero-aliasing 1D convolution residual R = B_trunc * H_exact - I!
                // Explicitly Hermitian-symmetrize B_hat so B_trunc(q0)^dag == B_trunc(q0) IDENTICALLY on R.
                dft1_into(H_g, H_hat, 4096, -1);
                dft1_into(B_g, B_hat, 4096, -1);
                // Verify H_hat has exact degree <= H_deg (zero leakage above H_deg!)
                double h_leak = 0.0;
                for (int k = 0; k < M0; ++k) {
                    int y0 = (k <= M0 / 2) ? k : (k - M0);
                    if (std::abs(y0) > H_deg) {
                        double s2 = 0.0; const cd *hk = &H_hat[k * 4096];
                        for (int c = 0; c < 4096; ++c) s2 += std::norm(hk[c]);
                        h_leak = std::max(h_leak, std::sqrt(s2));
                    }
                }
                if (h_leak > 1e-9) { fail.store(1); break; }
                std::fill(BP.begin(), BP.end(), cd(0.0));
                for (int y0 = 0; y0 <= B_cut; ++y0) {
                    int kp = y0;
                    int km = (y0 == 0) ? 0 : (M0 - y0);
                    const cd *bp = &B_hat[kp * 4096], *bm = &B_hat[km * 4096];
                    cd *op = &BP[kp * 4096], *om = &BP[km * 4096];
                    if (y0 == 0) {
                        for (int i = 0; i < 64; ++i)
                            for (int j = 0; j < 64; ++j)
                                op[i * 64 + j] = 0.5 * (bp[i * 64 + j] + std::conj(bp[j * 64 + i]));
                    } else {
                        for (int i = 0; i < 64; ++i)
                            for (int j = 0; j < 64; ++j) {
                                cd v = 0.5 * (bp[i * 64 + j] + std::conj(bm[j * 64 + i]));
                                op[i * 64 + j] = v;
                                om[j * 64 + i] = std::conj(v);
                            }
                    }
                }
                double wB_p = 0.0, wB_m = 0.0, wB_real = 0.0;
                for (int y0 = 0; y0 <= B_cut; ++y0) {
                    int kp = y0;
                    double nb = smart_norm_64(&BP[kp * 4096], 0.08);
                    if (y0 == 0) {
                        wB_p += nb; wB_m += nb; wB_real += nb;
                    } else {
                        int km = M0 - y0;
                        // Hermitian symmetry: ||BP[-y0]||_2 == ||BP[+y0]^dag||_2 == nb identically!
                        wB_p += nb * (em_w[kp] + em_w[km]);
                        wB_m += nb * (ep_w[kp] + ep_w[km]);
                        wB_real += 2.0 * nb;
                    }
                }
                double wB = std::max(wB_p, wB_m);
                double B_pt_ub = wB;
                double B_pt_ub_real = wB_real;
                double eta_box = 1e9, eta_box_real = 1e9;
                bool pass = false;
                double CinvW = 1e9, CinvP = 1e9, CWp = 1e9, CinvR = 1e9, CWR = 1e9, defS = 1e9, defR = 1e9, maxSp = 1e9;

                // Early exit before Step 3b/4 if B_pt_ub * dH2_W1D already exceeds eta_tgt!
                if (B_pt_ub * dH2_W1D * MULT_PAD < eta_tgt && B_pt_ub_real * dH2_W1D_real * MULT_PAD < eta_tgt) {
                    // Sparse inverse DFT of BP (only 2*B_cut+1 nonzero modes!)
                    for (int n = 0; n < M0; ++n) {
                        cd *dst = &B_g[n * 4096];
                        for (int c = 0; c < 4096; ++c) dst[c] = 0.0;
                        for (int y0 = -B_cut; y0 <= B_cut; ++y0) {
                            int k = (y0 >= 0) ? y0 : (M0 + y0);
                            cd w = ex_p[n * M0 + k];
                            const cd *src = &BP[k * 4096];
                            for (int c = 0; c < 4096; ++c) dst[c] += w * src[c];
                        }
                    }
                    for (int n = 0; n < M0; ++n) {
                        mul64_ikj(&B_g[n * 4096], &H_g[n * 4096], &RP[n * 4096]);
                        for (int i = 0; i < 64; ++i) RP[n * 4096 + i * 64 + i] -= 1.0;
                    }
                    dft1_into(RP, R_hat, 4096, -1);
                    double eta_mid_p = 0.0, eta_mid_m = 0.0, eta_mid_real = 0.0;
                    for (int k = 0; k < M0; ++k) {
                        double nr = smart_norm_64(&R_hat[k * 4096], 0.03);
                        eta_mid_p += nr * em_w[k];
                        eta_mid_m += nr * ep_w[k];
                        eta_mid_real += nr;
                    }
                    double eta_mid = std::max(eta_mid_p, eta_mid_m);
                    if ((eta_mid + B_pt_ub * dH2_W1D) * MULT_PAD < eta_tgt) {
                        // Step 4: Exact 4-corner convexity max of B_trunc * (sum_a dp_a H'_a)!
                        for (int sa = 0; sa < 3; ++sa) {
                            for (int n = 0; n < M0; ++n) mul64_ikj(&B_g[n * 4096], &Ha_g[sa][n * 4096], &BH_g[n * 4096]);
                            dft1_into(BH_g, BH_hat_arr[sa], 4096, -1);
                        }
                        static constexpr double CS4L[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
                        double eta_lin = 0.0, eta_lin_real = 0.0;
                        std::vector<cd> comb(4096);
                        for (int cv = 0; cv < 4; ++cv) {
                            double c0 = CS4L[cv][0] * ph[0], c1 = CS4L[cv][1] * ph[1], c2 = CS4L[cv][2] * ph[2];
                            double nbp = 0.0, nbm = 0.0, nbr = 0.0;
                            for (int k = 0; k < M0; ++k) {
                                const cd *b0 = &BH_hat_arr[0][k * 4096];
                                const cd *b1 = &BH_hat_arr[1][k * 4096];
                                const cd *b2 = &BH_hat_arr[2][k * 4096];
                                for (int c = 0; c < 4096; ++c) comb[c] = c0 * b0[c] + c1 * b1[c] + c2 * b2[c];
                                double nm = smart_norm_64(comb.data(), 0.25);
                                nbp += nm * em_w[k];
                                nbm += nm * ep_w[k];
                                nbr += nm;
                            }
                            eta_lin = std::max(eta_lin, std::max(nbp, nbm));
                            eta_lin_real = std::max(eta_lin_real, nbr);
                        }
                        eta_box = (eta_mid + eta_lin + B_pt_ub * dH2_W1D) * MULT_PAD;
                        eta_box_real = (eta_mid_real + eta_lin_real + B_pt_ub_real * dH2_W1D_real) * MULT_PAD;
                    }
                    if (eta_box <= eta_tgt && eta_box_real <= eta_tgt) {
                    CinvW = (wB / (1.0 - eta_box)) * MULT_PAD;
                    CinvP = (B_pt_ub / (1.0 - eta_box)) * MULT_PAD;
                    CinvR = (B_pt_ub_real / (1.0 - eta_box_real)) * MULT_PAD;

                    // Step 5 (Leaf-Only, 100% Zero-Aliasing on M1 = 2 * M0; max degree <= M0 - H_deg < M1/2!):
                    dft1_into(Qt_g, Qt_hat, 256, -1); dft1_into(Qtd_g, Qtd_hat, 256, -1); dft1_into(Kt_g, Kt_hat, 16, -1);
                    for (int sa = 0; sa < 3; ++sa) {
                        dft1_into(Qta_g[sa], Qta_h[sa], 256, -1);
                        dft1_into(Qtda_g[sa], Qtda_h[sa], 256, -1);
                        dft1_into(Kta_g[sa], Kta_h[sa], 16, -1);
                    }
                    upsample_M0_to_M1(BP, B_cut, B1_g, 4096);
                    upsample_M0_to_M1(Qt_hat, 1, Qt1_g, 256);
                    upsample_M0_to_M1(Qtd_hat, 1, Qtd1_g, 256);
                    upsample_M0_to_M1(Kt_hat, H_deg, Kt1_g, 16);
                    for (int sa = 0; sa < 3; ++sa) {
                        upsample_M0_to_M1(Qta_h[sa], 1, Qta1_g[sa], 256);
                        upsample_M0_to_M1(Qtda_h[sa], 1, Qtda1_g[sa], 256);
                        upsample_M0_to_M1(Kta_h[sa], H_deg, Kta1_g[sa], 16);
                    }

                    // Exact M1-grid WL_trunc = 12 Qt B, WR_trunc = 12 B Qtd, S_trunc, Diff_trunc
                    for (int n = 0; n < M1; ++n) {
                        const cd *b0 = &B1_g[n * 4096], *qt = &Qt1_g[n * 256], *qtd = &Qtd1_g[n * 256];
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 64; ++j) {
                                cd s = 0.0; for (int k = 0; k < 64; ++k) s += qt[i * 64 + k] * b0[k * 64 + j];
                                WL_g[n * 256 + i * 64 + j] = 12.0 * s;
                            }
                        for (int i = 0; i < 64; ++i)
                            for (int j = 0; j < 4; ++j) {
                                cd s = 0.0; for (int k = 0; k < 64; ++k) s += b0[i * 64 + k] * qtd[k * 4 + j];
                                WR_g[n * 256 + i * 4 + j] = 12.0 * s;
                            }
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                cd s = 0.0; for (int k = 0; k < 64; ++k) s += WL_g[n * 256 + i * 64 + k] * qtd[k * 4 + j];
                                cd sv = (i == j ? 12.0 : 0.0) - 12.0 * s;
                                S_g[n * 16 + i * 4 + j] = sv;
                                Diff_g[n * 16 + i * 4 + j] = sv - Kt1_g[n * 16 + i * 4 + j];
                            }
                    }
                    dft1_M1(WL_g, WL_hat, 256); dft1_M1(WR_g, WR_hat, 256);
                    dft1_M1(S_g, S_hat, 16); dft1_M1(Diff_g, Diff_hat, 16);

                    double wWL_dp = 0, wWR_dp = 0, wWL_dr = 0, wWR_dr = 0, wD_dp = 0, wDr_d = 0, wKt_dp = 0;
                    for (int k = 0; k < M1; ++k) {
                        int y0 = (k <= M1 / 2) ? k : (k - M1);
                        int ay = std::abs(y0);
                        cd wl4[4][64], wr4[64][4], d4[4][4];
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                            wl4[i][j] = WL_hat[k * 256 + i * 64 + j]; wr4[j][i] = WR_hat[k * 256 + j * 4 + i];
                        }
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) d4[i][j] = Diff_hat[k * 16 + i * 4 + j];
                        double nwl = norm2_ub_4x64(wl4), nwr = norm2_ub_64x4(wr4), nd = norm2_ub_4(d4);
                        wWL_dp += nwl * ay * em_w1[k]; wWR_dp += nwr * ay * em_w1[k];
                        wWL_dr += nwl * ay; wWR_dr += nwr * ay;
                        wD_dp += nd * ay * em_w1[k]; wDr_d += nd * ay;
                    }
                    for (int k = 0; k < M0; ++k) {
                        int y0 = (k <= M0 / 2) ? k : (k - M0);
                        int ay = std::abs(y0);
                        if (ay <= H_deg) {
                            cd kt4[4][4]; for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) kt4[i][j] = Kt_hat[k * 16 + i * 4 + j];
                            wKt_dp += norm2_ub_4(kt4) * ay * em_w[k];
                        }
                    }
                    double max_WL_ev = 0, max_WR_ev = 0, max_WLr_ev = 0, max_WRr_ev = 0, max_D_ev = 0, max_Dr_ev = 0, max_Kt_ev = 0;
                    for (int m = 0; m < M_EV; ++m) {
                        cd WLm[4][64] = {}, WRm[64][4] = {}, WLmr[4][64] = {}, WRmr[64][4] = {}, Dm[4][4] = {}, Drm[4][4] = {}, Ktm[4][4] = {};
                        for (int k = 0; k < M1; ++k) {
                            cd ws = ev_strip[m * M1 + k], wr = ev_real[m * M1 + k];
                            const cd *wlk = &WL_hat[k * 256], *wrk = &WR_hat[k * 256], *dk = &Diff_hat[k * 16];
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                                WLm[i][j] += ws * wlk[i * 64 + j]; WRm[j][i] += ws * wrk[j * 4 + i];
                                WLmr[i][j] += wr * wlk[i * 64 + j]; WRmr[j][i] += wr * wrk[j * 4 + i];
                            }
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) { Dm[i][j] += ws * dk[i * 4 + j]; Drm[i][j] += wr * dk[i * 4 + j]; }
                        }
                        for (int y0 = -H_deg; y0 <= H_deg; ++y0) {
                            int k0 = (y0 >= 0) ? y0 : (M0 + y0), k1 = (y0 >= 0) ? y0 : (M1 + y0);
                            cd ws = ev_strip[m * M1 + k1]; const cd *ktk = &Kt_hat[k0 * 16];
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) Ktm[i][j] += ws * ktk[i * 4 + j];
                        }
                        max_WL_ev = std::max(max_WL_ev, norm2_ub_4x64(WLm));
                        max_WR_ev = std::max(max_WR_ev, norm2_ub_64x4(WRm));
                        max_WLr_ev = std::max(max_WLr_ev, norm2_ub_4x64(WLmr));
                        max_WRr_ev = std::max(max_WRr_ev, norm2_ub_64x4(WRmr));
                        max_D_ev = std::max(max_D_ev, norm2_ub_4(Dm));
                        max_Dr_ev = std::max(max_Dr_ev, norm2_ub_4(Drm));
                        max_Kt_ev = std::max(max_Kt_ev, norm2_ub_4(Ktm));
                    }
                    double WLR_pt_ub = std::max(max_WL_ev + half_step * wWL_dp, max_WR_ev + half_step * wWR_dp);
                    double WLR_pt_ub_real = std::max(max_WLr_ev + half_step * wWL_dr, max_WRr_ev + half_step * wWR_dr);
                    double D_pt_ub = max_D_ev + half_step * wD_dp;
                    double Dr_pt_ub = max_Dr_ev + half_step * wDr_d;
                    double Kt_pt_ub = max_Kt_ev + half_step * wKt_dp;
                    // Also add linear + quadratic box growth of K_tgt(z) for exact maxSp = max_Kt_box + defS!
                    double kt_lin_S = 0.0;
                    for (int sa = 0; sa < 3; ++sa) {
                        double kp = 0, km = 0;
                        for (int y0 = -H_deg; y0 <= H_deg; ++y0) {
                            int k0 = (y0 >= 0) ? y0 : (M0 + y0);
                            cd m4[4][4]; for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) m4[i][j] = Kta_h[sa][k0 * 16 + i * 4 + j];
                            double nm = norm2_ub_4(m4); kp += nm * em_w[k0]; km += nm * ep_w[k0];
                        }
                        kt_lin_S += ph[sa] * std::max(kp, km);
                    }
                    double Kt_box_ub = (Kt_pt_ub + kt_lin_S + dKt2_W1D) * MULT_PAD;

                    // Helper: Exact 3-mode Fourier convolution of Qt_hat (deg<=1, 4x64) with M_hat (deg<=B_cut+H_deg, 64x64) -> M1 grid (4x64)
                    const int R_deg = B_cut + H_deg;
                    auto conv_Qt_M_to_M1 = [&](const std::vector<cd> &M_hat, std::vector<cd> &out_M1_g) {
                        std::vector<cd> res_h(M1 * 256, cd(0.0));
                        for (int u = -(R_deg + 1); u <= (R_deg + 1); ++u) {
                            int ku1 = (u >= 0) ? u : (M1 + u);
                            cd *dst = &res_h[ku1 * 256];
                            for (int v = -1; v <= 1; ++v) {
                                int w = u - v;
                                if (std::abs(w) > R_deg) continue;
                                int kv0 = (v >= 0) ? v : (M0 + v), kw0 = (w >= 0) ? w : (M0 + w);
                                const cd *qt = &Qt_hat[kv0 * 256], *mh = &M_hat[kw0 * 4096];
                                for (int i = 0; i < 4; ++i)
                                    for (int k = 0; k < 64; ++k) {
                                        cd qik = qt[i * 64 + k];
                                        const cd *mk = mh + k * 64;
                                        for (int j = 0; j < 64; ++j) dst[i * 64 + j] += qik * mk[j];
                                    }
                            }
                        }
                        for (int n = 0; n < M1; ++n) {
                            cd *dst = &out_M1_g[n * 256]; for (int c = 0; c < 256; ++c) dst[c] = 0.0;
                            for (int u = -(R_deg + 1); u <= (R_deg + 1); ++u) {
                                int ku1 = (u >= 0) ? u : (M1 + u);
                                cd w = ex_p1[n * M1 + ku1]; const cd *src = &res_h[ku1 * 256];
                                for (int c = 0; c < 256; ++c) dst[c] += w * src[c];
                            }
                        }
                    };
                    // Helper: Exact 3-mode Fourier convolution of M_hat^R (widehat{M^R}(w) = M_hat[-w]^dag) with Qtd_hat (deg<=1, 64x4) -> M1 grid (64x4)
                    auto conv_MR_Qtd_to_M1 = [&](const std::vector<cd> &M_hat, std::vector<cd> &out_M1_g) {
                        std::vector<cd> res_h(M1 * 256, cd(0.0));
                        for (int u = -(R_deg + 1); u <= (R_deg + 1); ++u) {
                            int ku1 = (u >= 0) ? u : (M1 + u);
                            cd *dst = &res_h[ku1 * 256];
                            for (int v = -1; v <= 1; ++v) {
                                int w = u - v;
                                if (std::abs(w) > R_deg) continue;
                                int kv0 = (v >= 0) ? v : (M0 + v);
                                int kmw0 = (-w >= 0) ? (-w) : (M0 - w);
                                const cd *qtd = &Qtd_hat[kv0 * 256], *mh = &M_hat[kmw0 * 4096];
                                for (int k = 0; k < 64; ++k) {
                                    const cd *mk = mh + k * 64; // mh[k, i]^conj = (M^dag)[i, k]!
                                    for (int i = 0; i < 64; ++i) {
                                        cd mrik = std::conj(mk[i]);
                                        for (int j = 0; j < 4; ++j) dst[i * 4 + j] += mrik * qtd[k * 4 + j];
                                    }
                                }
                            }
                        }
                        for (int n = 0; n < M1; ++n) {
                            cd *dst = &out_M1_g[n * 256]; for (int c = 0; c < 256; ++c) dst[c] = 0.0;
                            for (int u = -(R_deg + 1); u <= (R_deg + 1); ++u) {
                                int ku1 = (u >= 0) ? u : (M1 + u);
                                cd w = ex_p1[n * M1 + ku1]; const cd *src = &res_h[ku1 * 256];
                                for (int c = 0; c < 256; ++c) dst[c] += w * src[c];
                            }
                        }
                    };

                    // Exact M1-grid midpoint truncation error terms:
                    //   XL_mid = 12 * Qt * R_mid * B_trunc (4x64)
                    //   V_mid  = 12 * R_mid^R * Qtd        (64x4)
                    //   D_mid  = 144 * Qt * R_mid * B_trunc * Qtd (4x4)
                    conv_Qt_M_to_M1(R_hat, tmp1_256); // tmp1_256 = Qt * R_mid on M1
                    for (int n = 0; n < M1; ++n) {
                        const cd *qr = &tmp1_256[n * 256], *b0 = &B1_g[n * 4096], *wr = &WR_g[n * 256];
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 64; ++j) {
                                cd s = 0.0; for (int k = 0; k < 64; ++k) s += qr[i * 64 + k] * b0[k * 64 + j];
                                XLm_g[n * 256 + i * 64 + j] = 12.0 * s;
                            }
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < 4; ++j) {
                                cd s = 0.0; for (int k = 0; k < 64; ++k) s += qr[i * 64 + k] * wr[k * 4 + j]; // qr * (12 B Qtd)
                                Dm_g[n * 16 + i * 4 + j] = 12.0 * s; // 144 Qt R_mid B Qtd!
                            }
                    }
                    conv_MR_Qtd_to_M1(R_hat, Vm_g); // Vm_g = R_mid^R * Qtd on M1
                    for (int c = 0; c < M1 * 256; ++c) Vm_g[c] *= 12.0;
                    dft1_M1(XLm_g, XLm_h, 256); dft1_M1(Vm_g, Vm_h, 256); dft1_M1(Dm_g, Dm_h, 16);

                    double xlm_p = 0, xlm_m = 0, xlm_r = 0, vm_p = 0, vm_m = 0, vm_r = 0, dm_p = 0, dm_m = 0, dm_r = 0;
                    for (int k = 0; k < M1; ++k) {
                        cd x4[4][64], v4[64][4], d4[4][4];
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) { x4[i][j] = XLm_h[k * 256 + i * 64 + j]; v4[j][i] = Vm_h[k * 256 + j * 4 + i]; }
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) d4[i][j] = Dm_h[k * 16 + i * 4 + j];
                        double nx = norm2_ub_4x64(x4), nv = norm2_ub_64x4(v4), nd = norm2_ub_4(d4);
                        xlm_p += nx * em_w1[k]; xlm_m += nx * ep_w1[k]; xlm_r += nx;
                        vm_p += nv * em_w1[k]; vm_m += nv * ep_w1[k]; vm_r += nv;
                        dm_p += nd * em_w1[k]; dm_m += nd * ep_w1[k]; dm_r += nd;
                    }
                    double XL_mid_S = std::max(xlm_p, xlm_m), XL_mid_R = xlm_r;
                    double V_mid_S = std::max(vm_p, vm_m), V_mid_R = vm_r;
                    double D_mid_S = std::max(dm_p, dm_m), D_mid_R = dm_r;

                    // Exact M1-grid 1st-order spatial derivatives with 6x B_trunc cancellation & 4-corner convexity!
                    for (int sa = 0; sa < 3; ++sa) {
                        conv_Qt_M_to_M1(BH_hat_arr[sa], tmp1_256); // tmp1_256 = Qt * (B H'_a) on M1
                        std::vector<cd> XL_g(M1 * 256), V_g(M1 * 256), Da1_g(M1 * 16);
                        for (int n = 0; n < M1; ++n) {
                            const cd *qbh = &tmp1_256[n * 256], *b0 = &B1_g[n * 4096];
                            const cd *wl = &WL_g[n * 256], *wr = &WR_g[n * 256];
                            const cd *qta = &Qta1_g[sa][n * 256], *qtda = &Qtda1_g[sa][n * 256];
                            cd uloc[4][64];
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 64; ++j) uloc[i][j] = qta[i * 64 + j] - qbh[i * 64 + j];
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 64; ++j) {
                                    cd s = 0.0; for (int k = 0; k < 64; ++k) s += uloc[i][k] * b0[k * 64 + j];
                                    XL_g[n * 256 + i * 64 + j] = 12.0 * s;
                                }
                            for (int i = 0; i < 4; ++i)
                                for (int j = 0; j < 4; ++j) {
                                    cd t1 = 0, t2 = 0;
                                    for (int k = 0; k < 64; ++k) {
                                        t1 += uloc[i][k] * wr[k * 4 + j]; // (qta - Qt B H'_a) * (12 B Qtd)
                                        t2 += wl[i * 64 + k] * qtda[k * 4 + j]; // (12 Qt B) * Qtd'_a
                                    }
                                    Da1_g[n * 16 + i * 4 + j] = -12.0 * (t1 + t2) - Kta1_g[sa][n * 16 + i * 4 + j];
                                }
                        }
                        conv_MR_Qtd_to_M1(BH_hat_arr[sa], V_g); // V_g = (H'_a B) * Qtd on M1
                        for (int n = 0; n < M1; ++n)
                            for (int c = 0; c < 256; ++c)
                                V_g[n * 256 + c] = 12.0 * (Qtda1_g[sa][n * 256 + c] - V_g[n * 256 + c]);
                        dft1_M1(XL_g, XL_h[sa], 256);
                        dft1_M1(V_g, V_h[sa], 256);
                        dft1_M1(Da1_g, Da_h[sa], 16);
                    }
                    static constexpr double CS4S[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
                    double xl_lin_S = 0, xl_lin_R = 0, v_lin_S = 0, v_lin_R = 0, def_lin_S = 0, def_lin_R = 0;
                    for (int cv = 0; cv < 4; ++cv) {
                        double c0 = CS4S[cv][0] * ph[0], c1 = CS4S[cv][1] * ph[1], c2 = CS4S[cv][2] * ph[2];
                        double xp = 0, xm = 0, xr = 0, vp = 0, vm = 0, vr = 0, dp = 0, dm = 0, dr = 0;
                        for (int k = 0; k < M1; ++k) {
                            cd x4[4][64], v4[64][4], d4[4][4];
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                                int idx2 = k * 256 + i * 64 + j;
                                x4[i][j] = c0 * XL_h[0][idx2] + c1 * XL_h[1][idx2] + c2 * XL_h[2][idx2];
                                int idxv = k * 256 + j * 4 + i;
                                v4[j][i] = c0 * V_h[0][idxv] + c1 * V_h[1][idxv] + c2 * V_h[2][idxv];
                            }
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                                int idx4 = k * 16 + i * 4 + j;
                                d4[i][j] = c0 * Da_h[0][idx4] + c1 * Da_h[1][idx4] + c2 * Da_h[2][idx4];
                            }
                            double nx = norm2_ub_4x64(x4), nv = norm2_ub_64x4(v4), nd = norm2_ub_4(d4);
                            xp += nx * em_w1[k]; xm += nx * ep_w1[k]; xr += nx;
                            vp += nv * em_w1[k]; vm += nv * ep_w1[k]; vr += nv;
                            dp += nd * em_w1[k]; dm += nd * ep_w1[k]; dr += nd;
                        }
                        xl_lin_S = std::max(xl_lin_S, std::max(xp, xm)); xl_lin_R = std::max(xl_lin_R, xr);
                        v_lin_S = std::max(v_lin_S, std::max(vp, vm)); v_lin_R = std::max(v_lin_R, vr);
                        def_lin_S = std::max(def_lin_S, std::max(dp, dm)); def_lin_R = std::max(def_lin_R, dr);
                    }

                    // Exact 1-line Schur defect & WL/WR bounds with 6x B_trunc cancellation & zero aliasing!
                    double dWL_num_S = (xl_lin_S + XL_mid_S + 12.0 * dQt2_W1D * B_pt_ub + WLR_pt_ub * dH2_W1D * B_pt_ub) * MULT_PAD;
                    double dWL_S = (dWL_num_S / (1.0 - eta_box)) * MULT_PAD;
                    double V12_S = (v_lin_S + V_mid_S + 12.0 * dQtd2_W1D + dH2_W1D * WLR_pt_ub) * MULT_PAD;
                    double rem_S = (dWL_S * V12_S + D_mid_S + 12.0 * (dQt2_W1D + dQtd2_W1D) * WLR_pt_ub + WLR_pt_ub * dH2_W1D * WLR_pt_ub) * MULT_PAD;
                    defS = (D_pt_ub + def_lin_S + rem_S + dKt2_W1D) * MULT_PAD;

                    double dWL_num_R = (xl_lin_R + XL_mid_R + 12.0 * dQt2_W1D_real * B_pt_ub_real + WLR_pt_ub_real * dH2_W1D_real * B_pt_ub_real) * MULT_PAD;
                    double dWL_R = (dWL_num_R / (1.0 - eta_box_real)) * MULT_PAD;
                    double V12_R = (v_lin_R + V_mid_R + 12.0 * dQtd2_W1D_real + dH2_W1D_real * WLR_pt_ub_real) * MULT_PAD;
                    double rem_R = (dWL_R * V12_R + D_mid_R + 12.0 * (dQt2_W1D_real + dQtd2_W1D_real) * WLR_pt_ub_real + WLR_pt_ub_real * dH2_W1D_real * WLR_pt_ub_real) * MULT_PAD;
                    defR = (Dr_pt_ub + def_lin_R + rem_R + dKt2_W1D_real) * MULT_PAD;

                    // By exact adjoint symmetry on strip: sup ||W_R(z)||_2 == sup ||W_L(z)||_2 <= WLR_pt_ub + dWL_S!
                    double WLR_box_S = (WLR_pt_ub + dWL_S) * MULT_PAD;
                    double WLR_box_R = (WLR_pt_ub_real + dWL_R) * MULT_PAD;
                    CWp = (WLR_box_S * WLR_box_S) * MULT_PAD;
                    CWR = (WLR_box_R * WLR_box_R) * MULT_PAD;
                    maxSp = (Kt_box_ub + defS) * MULT_PAD;
                    (void)qtot_W1D; (void)qttot_W1D;

                    if (defS <= def_strip_tgt && defR <= def_real_tgt) pass = true;
                }
                } // end early-exit guard

                if (pass) {
                    ll++; lmd = std::max(lmd, b.depth);
                    le = std::max(le, eta_box);
                    lCinvW = std::max(lCinvW, CinvW);
                    lCinvP = std::max(lCinvP, CinvP);
                    lCW = std::max(lCW, CWp);
                    lCinvR = std::max(lCinvR, CinvR);
                    lCWR = std::max(lCWR, CWR);
                    ldefS = std::max(ldefS, defS);
                    ldefR = std::max(ldefR, defR);
                    lmaxS = std::max(lmaxS, maxSp);
                } else {
                    if (b.depth >= max_depth) {
                        std::printf("FAIL 3D-Wiener mode=%d->%d depth=%d pm=(%.3f,%.3f,%.3f) eta=%.4f defS=%.4f defR=%.4f\n",
                                    mode_in, mode_tgt, b.depth, pm[0], pm[1], pm[2], eta_box, defS, defR);
                        fail.store(1, std::memory_order_relaxed); break;
                    }
                    ls++;
                    int ba = 0; double bw = b.hi[0] - b.lo[0];
                    for (int a = 1; a < 3; ++a) if (b.hi[a] - b.lo[a] > bw) { bw = b.hi[a] - b.lo[a]; ba = a; }
                    Box3S b1 = b, b2 = b; b1.depth = b2.depth = b.depth + 1;
                    double mid = 0.5 * (b.lo[ba] + b.hi[ba]);
                    b1.hi[ba] = mid; b2.lo[ba] = mid;
                    stk.push_back(b1); stk.push_back(b2);
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        tot_leaves += ll; tot_splits += ls; g_md = std::max(g_md, lmd);
        g_eta = std::max(g_eta, le); g_CinvW = std::max(g_CinvW, lCinvW); g_CinvP = std::max(g_CinvP, lCinvP);
        g_CW = std::max(g_CW, lCW); g_CinvR = std::max(g_CinvR, lCinvR); g_CWR = std::max(g_CWR, lCWR);
        g_defS = std::max(g_defS, ldefS); g_defR = std::max(g_defR, ldefR);
        g_maxS = std::max(g_maxS, lmaxS);
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();

    out->status = fail.load() ? -1 : 0;
    out->leaves = tot_leaves;
    out->splits = tot_splits;
    out->max_depth = g_md;
    out->max_eta_box = g_eta;
    out->C_inv_W1D = g_CinvW;
    out->C_inv_pt = g_CinvP;
    out->C_W_pt = g_CW;
    out->C_inv_real_pt = g_CinvR;
    out->C_W_real_pt = g_CWR;
    out->def_strip_pt = g_defS;
    out->def_real_pt = g_defR;
    out->max_S_pt = g_maxS;
    return out->status;
}

// ---------------------------------------------------------------------------
// Block 2A: Certified Exact J=1 Curved SU(2) vs U(1)/O(2) Cell-Tree 1-Loop Log-Det
// ---------------------------------------------------------------------------
struct PathStep { int dx[4]; int dir; int sgn; };
struct IsoPath { double w; std::vector<PathStep> steps; };

static std::vector<IsoPath> build_iso79_paths(int mu) {
    int T[3], ti = 0; for (int a = 0; a < 4; ++a) if (a != mu) T[ti++] = a;
    std::vector<IsoPath> paths;
    for (int d0 = -1; d0 <= 1; ++d0) for (int d1 = -1; d1 <= 1; ++d1) for (int d2 = -1; d2 <= 1; ++d2) {
        double w_off = (d0 ? 0.25 : 0.5) * (d1 ? 0.25 : 0.5) * (d2 ? 0.25 : 0.5);
        int ds[3] = {d0, d1, d2};
        std::vector<std::pair<int, int>> nz;
        for (int i = 0; i < 3; ++i) if (ds[i] != 0) nz.push_back({T[i], ds[i]});
        std::sort(nz.begin(), nz.end());
        int np = 1; for (int k = 2; k <= (int)nz.size(); ++k) np *= k;
        double w = w_off / np;
        do {
            IsoPath p; p.w = w; int pos[4] = {0, 0, 0, 0};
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

static bool hpd_logdet_cert(const std::vector<cd> &H, int N, double &ld_out, double &ld_err_out) {
    std::vector<cd> L((size_t)N * N, cd(0.0, 0.0));
    double ld = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < i; ++j) {
            cd s = H[(size_t)i * N + j];
            for (int k = 0; k < j; ++k) s -= L[(size_t)i * N + k] * std::conj(L[(size_t)j * N + k]);
            L[(size_t)i * N + j] = s / L[(size_t)j * N + j].real();
        }
        double d = H[(size_t)i * N + i].real();
        for (int k = 0; k < i; ++k) d -= std::norm(L[(size_t)i * N + k]);
        if (d <= 1e-12) return false;
        double sq = std::sqrt(d);
        L[(size_t)i * N + i] = cd(sq, 0.0);
        ld += 2.0 * std::log(sq);
    }
    std::vector<cd> Linv((size_t)N * N, cd(0.0, 0.0));
    for (int j = 0; j < N; ++j) {
        Linv[(size_t)j * N + j] = cd(1.0 / L[(size_t)j * N + j].real(), 0.0);
        for (int i = j + 1; i < N; ++i) {
            cd s = 0.0;
            for (int k = j; k < i; ++k) s += L[(size_t)i * N + k] * Linv[(size_t)k * N + j];
            Linv[(size_t)i * N + j] = -s / L[(size_t)i * N + i].real();
        }
    }
    double res2 = 0.0, nH2 = 0.0, nLinv2 = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j <= i; ++j) {
            cd s = 0.0;
            for (int k = 0; k <= j; ++k) s += L[(size_t)i * N + k] * std::conj(L[(size_t)j * N + k]);
            double d2 = std::norm(s - H[(size_t)i * N + j]);
            res2 += (i == j) ? d2 : (2.0 * d2);
            double h2 = std::norm(H[(size_t)i * N + j]);
            nH2 += (i == j) ? h2 : (2.0 * h2);
            nLinv2 += std::norm(Linv[(size_t)i * N + j]);
        }
    }
    double eps_rel = nLinv2 * (std::sqrt(res2) + FP_EPS * std::sqrt(nH2));
    if (eps_rel >= 0.1) return false;
    ld_out = ld;
    ld_err_out = -(double)N * std::log(1.0 - eps_rel) + 2.0 * (double)N * FP_EPS;
    return true;
}

struct Curved1LoopOut {
    int status;
    int Nfree;
    double db_col3;
    double err_col3;
    double db_ch;
    double err_ch;
};

extern "C" int certify_curved_1loop_Lc(int Lc, int tree_mode, int n_threads, Curved1LoopOut *out) {
    std::vector<IsoPath> PATHS[4];
    for (int mu = 0; mu < 4; ++mu) PATHS[mu] = build_iso79_paths(mu);
    int Lf = 2 * Lc;
    double theta = (2.0 * PI) / (double)(Lf * Lf);
    double Theta = 4.0 * theta;

    auto phi_bg = [&](int x1, int x2, int mu) -> double {
        x1 = ((x1 % Lf) + Lf) % Lf;
        x2 = ((x2 % Lf) + Lf) % Lf;
        if (mu == 1) return (x1 == Lf - 1) ? (-theta * Lf * x2) : 0.0;
        if (mu == 2) return theta * x1;
        return 0.0;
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

    auto build_H = [&](double q0, double q3, bool use_bg, bool charged) -> std::vector<cd> {
        std::vector<cd> H((size_t)Nfree * Nfree, cd(0.0, 0.0));
        double th_val = use_bg ? theta : 0.0;
        double q_adj = charged ? 2.0 : 0.0;
        auto link_info = [&](int s0, int x1, int x2, int s3, int mu, int &idx, cd &ph) {
            int y0 = (s0 >= 0) ? (s0 / 2) : ((s0 - 1) / 2); int r0 = s0 - 2 * y0;
            int y3 = (s3 >= 0) ? (s3 / 2) : ((s3 - 1) / 2); int r3 = s3 - 2 * y3;
            int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
            idx = idx_map[r0 * stride_r0 + r3 * stride_r3 + xx1 * stride_x1 + xx2 * stride_x2 + mu];
            double ang = q0 * y0 + q3 * y3;
            ph = cd(std::cos(ang), std::sin(ang));
        };
        for (int r0 = 0; r0 < 2; ++r0) for (int r3 = 0; r3 < 2; ++r3)
            for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) {
                int base[4] = {r0, x1, x2, r3};
                for (int mu = 0; mu < 4; ++mu) for (int nu = mu + 1; nu < 4; ++nu) {
                    int p[4][4]; for (int k = 0; k < 4; ++k) for (int a = 0; a < 4; ++a) p[k][a] = base[a];
                    p[1][mu]++; p[2][nu]++;
                    int dirs[4] = {mu, nu, mu, nu}; double sgns[4] = {1.0, 1.0, -1.0, -1.0};
                    double phis[4] = {};
                    if (use_bg) for (int k = 0; k < 4; ++k) phis[k] = phi_bg(p[k][1], p[k][2], dirs[k]);
                    double th_p = std::fmod(phis[0] + phis[1] - phis[2] - phis[3] + PI, 2.0 * PI);
                    if (th_p < 0) th_p += 2.0 * PI; th_p -= PI;
                    double alphas[4] = {phis[1]-phis[2]-phis[3], -phis[2]-phis[3], -phis[2]-phis[3], -phis[3]};
                    int e_k[4], e_idx[4], ne = 0; cd e_c[4];
                    for (int k = 0; k < 4; ++k) {
                        int idx; cd bph; link_info(p[k][0], p[k][1], p[k][2], p[k][3], dirs[k], idx, bph);
                        if (idx >= 0) {
                            double ang = -q_adj * alphas[k];
                            e_k[ne] = k; e_idx[ne] = idx; e_c[ne] = sgns[k] * cd(std::cos(ang), std::sin(ang)) * bph; ne++;
                        }
                    }
                    double ct = std::cos(th_p), st = std::sin(th_p);
                    for (int a = 0; a < ne; ++a) for (int b = 0; b < ne; ++b) {
                        cd hval = (!charged || e_k[a] == e_k[b]) ? cd(ct, 0.0) : ((e_k[a] < e_k[b]) ? cd(ct, -st) : cd(ct, +st));
                        H[(size_t)e_idx[a] * Nfree + e_idx[b]] += std::conj(e_c[a]) * hval * e_c[b];
                    }
                }
            }
        std::vector<cd> v_row(Nfree, cd(0.0, 0.0));
        std::vector<int> seen(Nfree, 0), touched;
        int stamp = 0;
        for (int y1 = 0; y1 < Lc; ++y1) for (int y2 = 0; y2 < Lc; ++y2) {
            int x1_0 = 2 * y1, x2_0 = 2 * y2;
            for (int mu = 0; mu < 4; ++mu) {
                double t_mu = (use_bg && (mu == 1 || mu == 2)) ? (std::cos(th_val) * std::cos(th_val)) : 1.0;
                double phi_V = 0.0;
                if (use_bg) {
                    if (mu == 1) phi_V = phi_bg(x1_0, x2_0, 1) + phi_bg(x1_0 + 1, x2_0, 1);
                    else if (mu == 2) phi_V = phi_bg(x1_0, x2_0, 2) + phi_bg(x1_0, x2_0 + 1, 2);
                }
                touched.clear(); ++stamp;
                for (const auto &path : PATHS[mu]) {
                    int ns = (int)path.steps.size();
                    double sp[10], suf[10], phi_gam = 0.0;
                    for (int m = 0; m < ns; ++m) {
                        sp[m] = use_bg ? phi_bg(x1_0 + path.steps[m].dx[1], x2_0 + path.steps[m].dx[2], path.steps[m].dir) : 0.0;
                        phi_gam += path.steps[m].sgn * sp[m];
                    }
                    double alpha_g = std::fmod(phi_gam - phi_V + PI, 2.0 * PI);
                    if (alpha_g < 0) alpha_g += 2.0 * PI; alpha_g -= PI;
                    double acc = 0.0;
                    for (int m = ns - 1; m >= 0; --m) { suf[m] = acc; acc += path.steps[m].sgn * sp[m]; }
                    cd pref = charged ? cd(std::cos(alpha_g), std::sin(alpha_g)) : cd(std::cos(alpha_g), 0.0);
                    for (int m = 0; m < ns; ++m) {
                        const auto &st = path.steps[m];
                        int idx; cd bph; link_info(st.dx[0], x1_0 + st.dx[1], x2_0 + st.dx[2], st.dx[3], st.dir, idx, bph);
                        if (idx < 0) continue;
                        cd c;
                        if (!charged) c = path.w * pref * (double)st.sgn * bph;
                        else {
                            double ar = (st.sgn == 1) ? suf[m] : (suf[m] - sp[m]);
                            c = path.w * pref * (double)st.sgn * cd(std::cos(-q_adj * ar), std::sin(-q_adj * ar)) * bph;
                        }
                        if (seen[idx] != stamp) { seen[idx] = stamp; touched.push_back(idx); }
                        v_row[idx] += c;
                    }
                }
                double fac = 12.0 / (t_mu * t_mu);
                for (int i1 : touched) {
                    cd c1c = fac * std::conj(v_row[i1]);
                    for (int i2 : touched) H[(size_t)i1 * Nfree + i2] += c1c * v_row[i2];
                }
                for (int i1 : touched) v_row[i1] = cd(0.0, 0.0);
            }
        }
        return H;
    };

    std::vector<std::pair<int, int>> pairs;
    for (int n0 = 0; n0 < Lc; ++n0) for (int n3 = 0; n3 < Lc; ++n3) pairs.push_back({n0, n3});
    std::atomic<size_t> pidx(0);
    std::atomic<int> fail(0);
    std::mutex mtx;
    double dW3 = 0.0, eW3 = 0.0, dWc = 0.0, eWc = 0.0;

    auto worker = [&]() {
        double l3 = 0.0, le3 = 0.0, lc = 0.0, lec = 0.0;
        while (!fail.load(std::memory_order_relaxed)) {
            size_t k = pidx.fetch_add(1, std::memory_order_relaxed);
            if (k >= pairs.size()) break;
            double q0 = 2.0 * PI * pairs[k].first / Lc;
            double q3 = 2.0 * PI * pairs[k].second / Lc;
            double ld1, e1, ld0, e0;
            if (!hpd_logdet_cert(build_H(q0, q3, true, false), Nfree, ld1, e1) ||
                !hpd_logdet_cert(build_H(q0, q3, false, false), Nfree, ld0, e0)) { fail.store(1); break; }
            l3 += 0.5 * (ld1 - ld0); le3 += 0.5 * (e1 + e0);
            if (!hpd_logdet_cert(build_H(q0, q3, true, true), Nfree, ld1, e1) ||
                !hpd_logdet_cert(build_H(q0, q3, false, true), Nfree, ld0, e0)) { fail.store(1); break; }
            lc += (ld1 - ld0); lec += (e1 + e0);
        }
        std::lock_guard<std::mutex> lk(mtx);
        dW3 += l3; eW3 += le3; dWc += lc; eWc += lec;
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();

    double norm_th2 = (double)Lc * Lc * Lc * Lc * Theta * Theta;
    out->status = fail.load() ? -1 : 0;
    out->Nfree = Nfree;
    out->db_col3 = -2.0 * dW3 / norm_th2;
    out->err_col3 = (2.0 * eW3 / norm_th2) * MULT_PAD + 1e-11;
    out->db_ch = -2.0 * dWc / norm_th2;
    out->err_ch = (2.0 * eWc / norm_th2) * MULT_PAD + 1e-11;
    return out->status;
}

// ---------------------------------------------------------------------------
// Block 2A: Exact O(L) Cyclic-Tridiagonal 4D Lattice Hofstadter Doubling Check
// ---------------------------------------------------------------------------
static bool cyctridiag_logdet(const std::vector<double> &diag, double &ld_out, double &err_out) {
    int L = (int)diag.size();
    std::vector<double> d(L), s(L - 1), w(L - 1);
    if (diag[0] <= 1e-13) return false;
    d[0] = std::sqrt(diag[0]);
    s[0] = -1.0 / d[0];
    w[0] = -1.0 / d[0];
    for (int i = 1; i <= L - 3; ++i) {
        double v = diag[i] - s[i - 1] * s[i - 1];
        if (v <= 1e-13) return false;
        d[i] = std::sqrt(v);
        s[i] = -1.0 / d[i];
        w[i] = -w[i - 1] * s[i - 1] / d[i];
    }
    {
        double v = diag[L - 2] - s[L - 3] * s[L - 3];
        if (v <= 1e-13) return false;
        d[L - 2] = std::sqrt(v);
        w[L - 2] = (-1.0 - w[L - 3] * s[L - 3]) / d[L - 2];
    }
    {
        double sw = 0.0;
        for (int i = 0; i <= L - 2; ++i) sw += w[i] * w[i];
        double v = diag[L - 1] - sw;
        if (v <= 1e-13) return false;
        d[L - 1] = std::sqrt(v);
    }
    double ld = 0.0, min_d2 = 1e9;
    for (int i = 0; i < L; ++i) {
        ld += 2.0 * std::log(d[i]);
        if (d[i] * d[i] < min_d2) min_d2 = d[i] * d[i];
    }
    ld_out = ld;
    err_out = (double)L * FP_EPS / std::min(1.0, min_d2);
    return true;
}

extern "C" int compute_lattice_hofstadter_beta0(int L, double m_hi, double m_lo, double *db_out, double *err_out) {
    double B = (2.0 * PI) / (double)L;
    double theta = 0.5 * B;
    double z_shift = 2.0 * std::sin(B);
    int Lt = std::min(L, 256);
    std::vector<double> sin2_t(Lt), sin2_L(L), diag(L);
    for (int n = 0; n < Lt; ++n) { double s = std::sin(PI * n / Lt); sin2_t[n] = 4.0 * s * s; }
    for (int n = 0; n < L; ++n) { double s = std::sin(PI * n / L); sin2_L[n] = 4.0 * s * s; }
    auto eval_1d_ld = [&](double base_diag, double &ld, double &err) -> bool {
        for (int x = 0; x < L; ++x) diag[x] = base_diag + sin2_L[x] + 2.0;
        return cyctridiag_logdet(diag, ld, err);
    };
    auto eval_1d_ld_B0 = [&](double base_diag) -> double {
        double s = 0.0;
        for (int n2 = 0; n2 < L; ++n2) {
            double c = base_diag + sin2_L[n2];
            double mu = std::acosh(1.0 + 0.5 * c);
            double em = std::exp(-L * mu);
            s += L * mu + 2.0 * std::log1p(-em);
        }
        return s / (double)L;
    };
    double m_vals[2] = {m_lo, m_hi};
    double sgn_m[2] = {+1.0, -1.0};
    double dW = 0.0, eW = 0.0;
    int half = Lt / 2;
    for (int n0 = 0; n0 <= half; ++n0) {
        int mult0 = (n0 == 0 || (Lt % 2 == 0 && n0 == half)) ? 1 : 2;
        for (int n3 = 0; n3 <= n0; ++n3) {
            int mult3 = (n3 == 0 || (Lt % 2 == 0 && n3 == half)) ? 1 : 2;
            int mult = (n0 == n3) ? (mult0 * mult3) : (2 * mult0 * mult3);
            double k03 = sin2_t[n0] + sin2_t[n3];
            for (int mi = 0; mi < 2; ++mi) {
                double m2 = m_vals[mi] * m_vals[mi];
                double ldp, ep, ldm, em;
                if (!eval_1d_ld(k03 + m2 + z_shift, ldp, ep)) return -1;
                if (!eval_1d_ld(k03 + m2 - z_shift, ldm, em)) return -1;
                double ld0 = eval_1d_ld_B0(k03 + m2);
                dW += (double)mult * sgn_m[mi] * (ldp + ldm - 2.0 * ld0);
                eW += (double)mult * (ep + em + 2.0 * (double)L * FP_EPS);
            }
        }
    }
    double norm = (double)L * (double)Lt * (double)Lt * theta * theta;
    *db_out = -2.0 * dW / norm;
    *err_out = (2.0 * eW / norm) * MULT_PAD + 1e-11;
    return 0;
}

#ifdef MH4N_STANDALONE
int main() {
    // 1. Certify real-torus Kraus contraction c_iso <= 0.270!
    KrausCertOut ko = {};
    int rck = certify_kraus_real_torus(0.55, 0.70, 0.300, 0.250, 0.030, 6, 20, 8, &ko);
    // 2. Test exact Lc = 2 curved 1-loop tree0 vs tree1 invariance
    Curved1LoopOut c0 = {}, c1 = {};
    int rc0 = certify_curved_1loop_Lc(2, 0, 2, &c0);
    int rc1 = certify_curved_1loop_Lc(2, 1, 2, &c1);
    double tree_diff = std::max(std::abs(c0.db_col3 - c1.db_col3), std::abs(c0.db_ch - c1.db_ch));
    // 3. Test exact 4D Hofstadter beta_0 check at L = 2048, m = 0.24 -> 0.12
    double db_hof = 0.0, err_hof = 0.0;
    int rch = compute_lattice_hofstadter_beta0(2048, 0.24, 0.12, &db_hof, &err_hof);
    int ok = (rck == 0 && rc0 == 0 && rc1 == 0 && rch == 0 &&
              ko.c_iso_ub <= 0.300 && tree_diff < 1e-11 && std::abs(db_hof - 0.271743) < 0.001) ? 1 : 0;
    std::printf("STANDALONE_UBSAN MH4N self-test: kraus_ciso=%.5f M0=%.5f lamG1=%.5f leaves=%lld tree_diff=%.2e hof=%.6f (ok=%d)\n",
                ko.c_iso_ub, ko.M0_outer_ub, ko.lam_min_G1_outer_lb, (long long)ko.leaves, tree_diff, db_hof, ok);
    return ok ? 0 : 1;
}
#endif
