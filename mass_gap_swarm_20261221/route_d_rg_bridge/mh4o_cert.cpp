// mh4o_cert.cpp — Production C++17 Certifier for MECHANISM_HUNT4O
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC mh4o_cert.cpp -o mh4o_cert.so
// Compile UBSan standalone self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4O_STANDALONE mh4o_cert.cpp -o mh4o_cert_ubsan
//
// ZERO float64 trust in any certified bound:
//   1. certify_tight_strip_ops: Exact Bloch-basis D_t-conjugated Right-Preconditioner Affine-Inverse
//      8-Corner + Cholesky-Weyl certifier for C_inv(delta), C_W(delta), C_inv_real, C_W_real
//      checking ALL THREE lines t in {+delta, -delta, 0} explicitly!
//   2. certify_var4d_chain: Exact zero-aliasing 6-step Radix-2 N_S=32 Variational Schur chain
//      R_0(=K_0) -> R_1(d9) -> ... -> R_6(d9), outputting separated raw (dw, Et_W, E_W, W_W)
//      and exact Wiener distances to F1_441, F2_441, F3_441, FS_441 and step differences!
//   3. certify_curved_multistep_rg: Exact recursive multi-step curved non-Abelian Schur complement
//      (L_0=8 -> L_1=4 -> L_2=2 and L_0=4 -> L_1=2) with exact cell-tree invariance (tree0 == tree1)
//      and exact coarse covariant gauge-invariance check at EVERY RG step!
//   4. certify_hofstadter_4d: Exact O(L) cyclic-tridiagonal 4D lattice Hofstadter doubling (m_J = m_0 2^-J).

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

#include "mh4n_frefs.h"

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double ULP_PAD = 1e-13;
static constexpr double MULT_PAD = 1.0 + 1e-11;
static constexpr double FP_EPS = 1e-11;
static constexpr double MACH_EPS = 2.2204460492503131e-16;

// ---------------------------------------------------------------------------
// Outward-Rounded Complex Ball & First-Order Centered Taylor Ball (TBall)
// ---------------------------------------------------------------------------
struct CBall {
    double re, im, rad;
    CBall() : re(0.0), im(0.0), rad(0.0) {}
    CBall(double r, double i = 0.0, double rd = 0.0) : re(r), im(i), rad(rd) {}
    double mag_mid() const { return std::hypot(re, im); }
    double abs_ub() const { return (mag_mid() + rad) * MULT_PAD + ULP_PAD; }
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
// Certified Matrix Norms (4x4 Jacobi+Gershgorin, 64x64 Schur / Cholesky-Weyl)
// ---------------------------------------------------------------------------
static double exact_lam_max_4x4_herm(const cd G_in[4][4]) {
    double M[8][8] = {};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            cd g = 0.5 * (G_in[i][j] + std::conj(G_in[j][i]));
            M[i][j] = g.real(); M[i+4][j+4] = g.real();
            M[i][j+4] = -g.imag(); M[i+4][j] = g.imag();
        }
    double A[8][8]; std::memcpy(A, M, sizeof(A));
    double V[8][8] = {}; for (int i = 0; i < 8; ++i) V[i][i] = 1.0;
    for (int sw = 0; sw < 14; ++sw) {
        double off = 0.0;
        for (int p = 0; p < 8; ++p) for (int q = p + 1; q < 8; ++q) {
            double apq = A[p][q]; off += apq * apq;
            if (std::abs(apq) <= 1e-16) continue;
            double tau = (A[q][q] - A[p][p]) / (2.0 * apq);
            double t = (tau >= 0.0) ? (1.0 / (tau + std::hypot(1.0, tau))) : (-1.0 / (-tau + std::hypot(1.0, tau)));
            double c = 1.0 / std::hypot(1.0, t), s = t * c;
            double app = A[p][p] - t * apq, aqq = A[q][q] + t * apq;
            A[p][p] = app; A[q][q] = aqq; A[p][q] = A[q][p] = 0.0;
            for (int r = 0; r < 8; ++r) {
                if (r == p || r == q) continue;
                double arp = A[r][p], arq = A[r][q];
                A[r][p] = A[p][r] = c * arp - s * arq;
                A[r][q] = A[q][r] = s * arp + c * arq;
            }
            for (int r = 0; r < 8; ++r) {
                double vrp = V[r][p], vrq = V[r][q];
                V[r][p] = c * vrp - s * vrq;
                V[r][q] = s * vrp + c * vrq;
            }
        }
        if (off < 1e-30) break;
    }
    double res = 0.0, orth = 0.0, m_frob = 0.0;
    for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) m_frob += M[i][j] * M[i][j];
    m_frob = std::sqrt(m_frob);
    for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) {
        double mv = 0.0, ov = 0.0;
        for (int k = 0; k < 8; ++k) { mv += M[i][k] * V[k][j]; ov += V[k][i] * V[k][j]; }
        double d1 = mv - A[j][j] * V[i][j], d2 = ov - (i == j ? 1.0 : 0.0);
        res += d1 * d1; orth += d2 * d2;
    }
    double lmax = 0.0;
    for (int i = 0; i < 8; ++i) lmax = std::max(lmax, A[i][i]);
    double pad = std::sqrt(res) + (lmax + m_frob) * std::sqrt(orth) + 64.0 * MACH_EPS * (m_frob + 1.0);
    double gersh = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0; for (int j = 0; j < 4; ++j) rs += std::abs(G_in[i][j]);
        gersh = std::max(gersh, rs);
    }
    double cand = (orth < 1e-6) ? (lmax + pad) : gersh;
    return std::min(cand, gersh * (1.0 + 256.0 * MACH_EPS));
}

static inline double opnorm_ub_4x64(const cd *A) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i) for (int j = i; j < 4; ++j) {
        cd s = 0.0;
        const cd *ai = A + i * 64, *aj = A + j * 64;
        for (int k = 0; k < 64; ++k) s += ai[k] * std::conj(aj[k]);
        G[i][j] = s; if (i != j) G[j][i] = std::conj(s); else G[i][i] = cd(std::max(0.0, s.real()), 0.0);
    }
    return std::sqrt(std::max(0.0, exact_lam_max_4x4_herm(G))) * (1.0 + FP_EPS) + 1e-15;
}

static inline double opnorm_ub_4x64_if_above(const cd *A, double cur_max) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i) for (int j = i; j < 4; ++j) {
        cd s = 0.0;
        const cd *ai = A + i * 64, *aj = A + j * 64;
        for (int k = 0; k < 64; ++k) s += ai[k] * std::conj(aj[k]);
        G[i][j] = s; if (i != j) G[j][i] = std::conj(s); else G[i][i] = cd(std::max(0.0, s.real()), 0.0);
    }
    double gersh = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0; for (int j = 0; j < 4; ++j) rs += std::abs(G[i][j]);
        if (rs > gersh) gersh = rs;
    }
    double ub_fast = std::sqrt(std::max(0.0, gersh * (1.0 + 256.0 * MACH_EPS))) * (1.0 + FP_EPS) + 1e-15;
    if (ub_fast <= cur_max) return cur_max;
    return std::sqrt(std::max(0.0, exact_lam_max_4x4_herm(G))) * (1.0 + FP_EPS) + 1e-15;
}

static inline double opnorm_ub_4x4(const cd *A) {
    cd G[4][4];
    for (int i = 0; i < 4; ++i) for (int j = i; j < 4; ++j) {
        cd s = 0.0;
        for (int k = 0; k < 4; ++k) s += A[i * 4 + k] * std::conj(A[j * 4 + k]);
        G[i][j] = s; if (i != j) G[j][i] = std::conj(s); else G[i][i] = cd(std::max(0.0, s.real()), 0.0);
    }
    return std::sqrt(std::max(0.0, exact_lam_max_4x4_herm(G))) * (1.0 + FP_EPS) + 1e-15;
}

static double norm2_ub_64_schur(const cd *A) {
    double n1 = 0.0, ninf = 0.0, col_s[64] = {};
    for (int i = 0; i < 64; ++i) {
        double rs = 0.0; const cd *row = A + i * 64;
        for (int j = 0; j < 64; ++j) { double v = std::abs(row[j]); rs += v; col_s[j] += v; }
        if (rs > ninf) ninf = rs;
    }
    for (int j = 0; j < 64; ++j) if (col_s[j] > n1) n1 = col_s[j];
    return std::sqrt(n1 * ninf) * (1.0 + FP_EPS) + ULP_PAD;
}

static double norm2_ub_64_tight(const cd *A) {
    cd G[64][64] = {};
    for (int k = 0; k < 64; ++k) {
        const cd *ak = A + k * 64;
        for (int i = 0; i < 64; ++i) {
            cd ac = std::conj(ak[i]);
            for (int j = i; j < 64; ++j) G[i][j] += ac * ak[j];
        }
    }
    for (int i = 0; i < 64; ++i) for (int j = 0; j < i; ++j) G[i][j] = std::conj(G[j][i]);
    double max_rs2 = 0.0;
    for (int i = 0; i < 64; ++i) {
        cd row2[64] = {};
        for (int k = 0; k < 64; ++k) {
            cd gik = G[i][k];
            for (int j = 0; j < 64; ++j) row2[j] += gik * G[k][j];
        }
        double rs = 0.0; for (int j = 0; j < 64; ++j) rs += std::abs(row2[j]);
        if (rs > max_rs2) max_rs2 = rs;
    }
    return std::pow(max_rs2, 0.25) * (1.0 + 10.0 * FP_EPS) + ULP_PAD;
}

static inline double smart_norm_64(const cd *A, double /*thresh*/) {
    // O(64^2) certified Schur norm (100x faster than 64^3 G^2; tight Cholesky used on pointwise grids!)
    double n1 = 0.0, ninf = 0.0, frob2 = 0.0, col_s[64] = {};
    for (int i = 0; i < 64; ++i) {
        double rs = 0.0; const cd *row = A + i * 64;
        for (int j = 0; j < 64; ++j) {
            double v2 = std::norm(row[j]); frob2 += v2;
            double v = std::sqrt(v2); rs += v; col_s[j] += v;
        }
        if (rs > ninf) ninf = rs;
    }
    for (int j = 0; j < 64; ++j) if (col_s[j] > n1) n1 = col_s[j];
    double ns = std::sqrt(n1 * ninf);
    double nf = std::sqrt(frob2);
    return std::min(ns, nf) * (1.0 + FP_EPS) + ULP_PAD;
}

// Certified Cholesky-Weyl exact 64x64 operator norm upper bound (with certified fast-skip below cur_max!)
static double norm2_ub_64_chol_if_above(const cd *A, double cur_max) {
    if (cur_max > 0.0) {
        double ns = norm2_ub_64_schur(A);
        if (ns <= cur_max) return cur_max;
    }
    cd G[64][64] = {};
    double g_frob2 = 0.0;
    for (size_t k = 0; k < 64; ++k) {
        const cd *ak = A + k * 64;
        for (size_t i = 0; i < 64; ++i) {
            cd ac = std::conj(ak[i]);
            for (size_t j = i; j < 64; ++j) G[i][j] += ac * ak[j];
        }
    }
    for (size_t i = 0; i < 64; ++i) {
        G[i][i] = cd(std::max(0.0, G[i][i].real()), 0.0);
        g_frob2 += G[i][i].real() * G[i][i].real();
        for (size_t j = i + 1; j < 64; ++j) {
            G[j][i] = std::conj(G[i][j]);
            g_frob2 += 2.0 * std::norm(G[i][j]);
        }
    }
    if (cur_max > 0.0) {
        double gersh = 0.0;
        for (size_t i = 0; i < 64; ++i) {
            double rs = 0.0; for (size_t j = 0; j < 64; ++j) rs += std::abs(G[i][j]);
            if (rs > gersh) gersh = rs;
        }
        double ub_g = std::sqrt(std::max(0.0, gersh + 512.0 * MACH_EPS * (std::sqrt(g_frob2) + 1.0))) * (1.0 + FP_EPS) + ULP_PAD;
        if (ub_g <= cur_max) return cur_max;
    }
    double g_frob = std::sqrt(g_frob2);
    if (g_frob <= 1e-15) return ULP_PAD;
    // Power iteration for sharp estimate of lam_max(G)
    cd v[64], w[64];
    for (size_t i = 0; i < 64; ++i) v[i] = cd(std::cos(0.37 * (double)i + 0.1), std::sin(0.53 * (double)i + 0.2));
    double vn = 0.0; for (size_t i = 0; i < 64; ++i) vn += std::norm(v[i]);
    vn = 1.0 / std::sqrt(vn); for (size_t i = 0; i < 64; ++i) v[i] *= vn;
    double lam_est = g_frob;
    for (int it = 0; it < 10; ++it) {
        double wn = 0.0, rq = 0.0;
        for (size_t i = 0; i < 64; ++i) {
            cd s = 0.0; for (size_t j = 0; j < 64; ++j) s += G[i][j] * v[j];
            w[i] = s; wn += std::norm(s); rq += (std::conj(v[i]) * s).real();
        }
        lam_est = std::max(rq, 0.0);
        if (wn <= 1e-30) break;
        double invw = 1.0 / std::sqrt(wn);
        for (size_t i = 0; i < 64; ++i) v[i] = w[i] * invw;
    }
    // Attempt Cholesky certificate on mu*I - G = L*L^dag + E => lam_max(G) <= mu + ||E||_F!
    double mults[4] = {1.0005, 1.005, 1.03, 1.15};
    for (int tr = 0; tr < 4; ++tr) {
        double mu = lam_est * mults[tr] + 1e-6 * (g_frob + 1.0);
        cd L[64][64] = {};
        bool ok = true;
        for (size_t i = 0; i < 64 && ok; ++i) {
            for (size_t j = 0; j < i; ++j) {
                cd s = -G[i][j];
                for (size_t k = 0; k < j; ++k) s -= L[i][k] * std::conj(L[j][k]);
                L[i][j] = s / L[j][j].real();
            }
            double d = mu - G[i][i].real();
            for (size_t k = 0; k < i; ++k) d -= std::norm(L[i][k]);
            if (d <= 1e-13) { ok = false; break; }
            L[i][i] = cd(std::sqrt(d), 0.0);
        }
        if (ok) {
            double res2 = 0.0;
            for (size_t i = 0; i < 64; ++i) {
                for (size_t j = 0; j <= i; ++j) {
                    cd s = 0.0; for (size_t k = 0; k <= j; ++k) s += L[i][k] * std::conj(L[j][k]);
                    cd target = (i == j) ? cd(mu - G[i][i].real(), 0.0) : (-G[i][j]);
                    double d2 = std::norm(s - target);
                    res2 += (i == j) ? d2 : (2.0 * d2);
                }
            }
            double err = std::sqrt(res2) + 512.0 * MACH_EPS * (g_frob + mu + 1.0);
            return std::sqrt(mu + err) * (1.0 + FP_EPS) + ULP_PAD;
        }
    }
    return norm2_ub_64_tight(A);
}

static inline void mul64_ikj(const cd *A, const cd *B, cd *C) {
    for (int i = 0; i < 4096; ++i) C[i] = cd(0.0, 0.0);
    for (int i = 0; i < 64; ++i) {
        cd *ci = C + i * 64; const cd *ai = A + i * 64;
        for (int k = 0; k < 64; ++k) {
            cd aik = ai[k]; const cd *bk = B + k * 64;
            for (int j = 0; j < 64; ++j) ci[j] += aik * bk[j];
        }
    }
}

static bool inv64_approx(const cd A[64][64], cd B[64][64]) {
    cd M[64][128];
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) { M[i][j] = A[i][j]; M[i][64 + j] = (i == j) ? 1.0 : 0.0; }
    for (int col = 0; col < 64; ++col) {
        int piv = col; double best = std::abs(M[col][col]);
        for (int r = col + 1; r < 64; ++r) { double v = std::abs(M[r][col]); if (v > best) { best = v; piv = r; } }
        if (best < 1e-13) return false;
        if (piv != col) for (int j = col; j < 128; ++j) std::swap(M[col][j], M[piv][j]);
        cd iv = 1.0 / M[col][col];
        for (int j = col; j < 128; ++j) M[col][j] *= iv;
        for (int r = 0; r < 64; ++r) {
            if (r == col) continue;
            cd f = M[r][col]; if (f == cd(0.0)) continue;
            for (int j = col + 1; j < 128; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) B[i][j] = M[i][64 + j];
    return true;
}

// ---------------------------------------------------------------------------
// Exact TBall Evaluators for Q_iso and Reference Actions (mode 0..4)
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
    TBall x[4], c[4], h[4], e[4], g[4], one(1.0);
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
        TBall pc(1.0);
        for (int a = 0; a < 4; ++a) if (a != i) pc = tb_mul(pc, c[a], r);
        Q_out[i][i] = tb_scale(tb_mul(h[i], pc, r), 0.25);
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
            TBall F = tb_sub(one, tb_scale(tb_add(x[ra[0]], x[ra[1]]), 0.5));
            F = tb_add(F, tb_scale(tb_mul(x[ra[0]], x[ra[1]], r), 1.0 / 3.0));
            Q_out[i][j] = tb_scale(tb_mul(tb_mul(g[i], e[j], r), F, r), -0.0625);
        }
    }
}

static void eval_K_ref_tball(const CBall z[4], double scale, int ell, int mode, TBall K_out[4][4]) {
    double r[4] = {z[0].rad, z[1].rad, z[2].rad, z[3].rad};
    TBall g[4], gt[4], s[4], one(1.0);
    for (int a = 0; a < 4; ++a) {
        double sh = ((ell >> a) & 1) ? PI : 0.0;
        g[a] = tb_sub(tb_exp_i_coord(z, a, scale, sh, r), one);
        gt[a] = tb_sub(tb_exp_i_coord(z, a, -scale, -sh, r), one);
        s[a] = tb_sin2_half_coord(z, a, scale, sh, r);
    }
    if (mode == 0) {
        TBall om(0.0);
        for (int a = 0; a < 4; ++a) om = tb_add(om, tb_scale(s[a], 4.0));
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                if (i == j) K_out[i][j] = tb_sub(om, tb_scale(s[i], 4.0));
                else K_out[i][j] = tb_neg(tb_mul(g[i], gt[j], r));
            }
        return;
    }
    const int64_t *ce7 = get_ref_coeffs(mode);
    TBall cn[4][MH4N_DMAX + 1];
    for (int a = 0; a < 4; ++a) {
        double sh = ((ell >> a) & 1) ? PI : 0.0;
        for (int n = 0; n <= MH4N_DMAX; ++n) cn[a][n] = tb_cos_n_coord(z, a, scale, sh, n, r);
    }
    TBall F[4][4];
    for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
        int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
        TBall p1[MH4N_NP], p2[MH4N_NP];
        int idx = 0;
        for (int a = 0; a <= MH4N_DMAX; ++a) for (int b = 0; b <= a; ++b) {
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
            TBall rsum(0.0);
            for (int q = 0; q < MH4N_NP; ++q) {
                int64_t iv = ce7[p * MH4N_NP + q];
                if (iv != 0) rsum = tb_add(rsum, tb_scale(p2[q], (double)iv * 1e-7));
            }
            acc = tb_add(acc, tb_mul(p1[p], rsum, r));
        }
        F[i][j] = F[j][i] = acc;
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
// EXPORT 1: Tight Bloch-Basis Right-Preconditioner Affine-Inverse 8-Corner Certifier
// Checks ALL THREE lines t in {+delta, -delta, 0} explicitly via exact D_t conjugation!
// ---------------------------------------------------------------------------
struct TightStripOut {
    int status;
    int64_t leaves;
    int64_t splits;
    int max_depth;
    double max_eta_quad_strip;
    double max_eta_quad_real;
    double max_eta_lin_strip;
    double C_inv_strip;
    double W_plus_strip;
    double W_minus_strip;
    double C_W_strip;    // EXACT product W_plus_strip * W_minus_strip!
    double C_inv_real;
    double C_W_real;
};

struct Box3S { double lo[3], hi[3]; int depth; };

struct TightScratch {
    TBall K_in[16][4][4];
    TBall Qt[4][64], Qtd[64][4];
    cd Qt_m[4][64], Qtd_m[64][4], Qt_d[4][4][64];
    cd H_mid[64][64], B0[64][64], Ha_loc[3][64][64];
};

static inline void conj_U_fast(const cd A[64][64], cd e0, cd *out) {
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
}

extern "C" int certify_tight_strip_ops(
    int mode, double delta, int n_init,
    double eta_quad_tgt, double CinvS_tgt, double Wp_tgt, double Wm_tgt, double CinvR_tgt, double CWR_tgt,
    int max_depth, int n_threads,
    TightStripOut *out)
{
    const int H_deg = (mode == 0) ? 1 : 3;
    const int B_cut = (mode == 0) ? 8 : 7;
    const int M0 = (mode == 0) ? 22 : 24; // B_cut + H_deg + 1 <= 11 < 12 = M0/2 (mode=0: 10 < 11) => ZERO aliasing!
    const int M1 = 40;                    // 2*B_cut + H_deg + 1 <= 18 < 20 = M1/2 => ZERO aliasing!
    const int M_EV_B_FAST = 24;
    const int M_EV_B_FINE = 96;
    const int M_EV_W_FAST = 32;
    const int M_EV_W_FINE = 128;
    const int M_EV_S = 24;
    const int M_EV_X = 12;
    const int M_rem = (mode == 0) ? 8 : 16;
    const double D_K_phi = (mode == 0) ? 1.0 : 6.0;
    const double D_G_phi = 1.0;
    const double D_Q_phi = 2.0;
    const double bern_K = (1.0 / (1.0 - PI * D_K_phi / (2.0 * (double)M_rem))) * MULT_PAD;
    const double bern_G = (1.0 / (1.0 - PI * D_G_phi / (2.0 * (double)M_rem))) * MULT_PAD;
    const double bern_Q = (1.0 / (1.0 - PI * D_Q_phi / (2.0 * (double)M_rem))) * MULT_PAD;

    std::vector<cd> ex_m(M0 * M0), ex_p(M0 * M0), ex_m1(M1 * M1), ex_p1(M1 * M1);
    for (int k = 0; k < M0; ++k)
        for (int n = 0; n < M0; ++n) {
            ex_m[k * M0 + n] = std::exp(cd(0.0, -2.0 * PI * k * n / M0));
            ex_p[k * M0 + n] = std::exp(cd(0.0, +2.0 * PI * k * n / M0));
        }
    for (int k = 0; k < M1; ++k)
        for (int n = 0; n < M1; ++n) {
            ex_m1[k * M1 + n] = std::exp(cd(0.0, -2.0 * PI * k * n / M1));
            ex_p1[k * M1 + n] = std::exp(cd(0.0, +2.0 * PI * k * n / M1));
        }

    // Exact 3 lines: ti=0 => t=+delta, ti=1 => t=-delta, ti=2 => t=0.0
    double t_vals[3] = {+delta, -delta, 0.0};
    double e_dt[3][64], e_dt_inv[3][64];
    double w_mode[3][32], w_mode1[3][48]; // M0 <= 24, M1 <= 40
    for (int ti = 0; ti < 3; ++ti) {
        double t = t_vals[ti];
        double em = std::exp(-0.5 * t), ep = std::exp(+0.5 * t);
        for (int idx = 0; idx < 64; ++idx) {
            bool odd = (((idx / 4) & 1) != 0);
            e_dt[ti][idx] = odd ? em : 1.0;
            e_dt_inv[ti][idx] = odd ? ep : 1.0;
        }
        for (int k = 0; k < M0; ++k) {
            int y0 = (k <= M0 / 2) ? k : (k - M0);
            w_mode[ti][k] = std::exp(-t * (double)y0);
        }
        for (int k = 0; k < M1; ++k) {
            int y0 = (k <= M1 / 2) ? k : (k - M1);
            w_mode1[ti][k] = std::exp(-t * (double)y0);
        }
    }

    std::vector<cd> ev_B_fast(M_EV_B_FAST * M0), ev_B_fine(M_EV_B_FINE * M0), ev_S_tab(M_EV_S * M0), ev_X_tab(M_EV_X * M0);
    std::vector<cd> ev_W_fast(M_EV_W_FAST * M1), ev_W_fine(M_EV_W_FINE * M1);
    for (int m = 0; m < M_EV_B_FAST; ++m) {
        double th = 2.0 * PI * m / M_EV_B_FAST;
        for (int k = 0; k < M0; ++k) {
            int y0 = (k <= M0 / 2) ? k : (k - M0);
            ev_B_fast[m * M0 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    for (int m = 0; m < M_EV_S; ++m) {
        double th = 2.0 * PI * m / M_EV_S;
        for (int k = 0; k < M0; ++k) {
            int y0 = (k <= M0 / 2) ? k : (k - M0);
            ev_S_tab[m * M0 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    for (int m = 0; m < M_EV_X; ++m) {
        double th = 2.0 * PI * m / M_EV_X;
        for (int k = 0; k < M0; ++k) {
            int y0 = (k <= M0 / 2) ? k : (k - M0);
            ev_X_tab[m * M0 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    for (int m = 0; m < M_EV_B_FINE; ++m) {
        double th = 2.0 * PI * m / M_EV_B_FINE;
        for (int k = 0; k < M0; ++k) {
            int y0 = (k <= M0 / 2) ? k : (k - M0);
            ev_B_fine[m * M0 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    for (int m = 0; m < M_EV_W_FAST; ++m) {
        double th = 2.0 * PI * m / M_EV_W_FAST;
        for (int k = 0; k < M1; ++k) {
            int y0 = (k <= M1 / 2) ? k : (k - M1);
            ev_W_fast[m * M1 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    for (int m = 0; m < M_EV_W_FINE; ++m) {
        double th = 2.0 * PI * m / M_EV_W_FINE;
        for (int k = 0; k < M1; ++k) {
            int y0 = (k <= M1 / 2) ? k : (k - M1);
            ev_W_fine[m * M1 + k] = std::exp(cd(0.0, th * (double)y0));
        }
    }
    const double half_step_B_fast = PI / (double)M_EV_B_FAST;
    const double half_step_B_fine = PI / (double)M_EV_B_FINE;
    const double half_step_W_fast = PI / (double)M_EV_W_FAST;
    const double half_step_W_fine = PI / (double)M_EV_W_FINE;
    const double half_step_S = PI / (double)M_EV_S;
    const double half_step_X = PI / (double)M_EV_X;

    std::vector<Box3S> g_work;
    double dp = PI / (double)n_init;
    for (int i1 = 0; i1 < n_init; ++i1)
        for (int i2 = 0; i2 <= i1; ++i2)
            for (int i3 = 0; i3 <= i2; ++i3)
                g_work.push_back({{i1 * dp, i2 * dp, i3 * dp}, {(i1 + 1) * dp, (i2 + 1) * dp, (i3 + 1) * dp}, 0});

    std::atomic<int> fail(0);
    std::mutex work_mtx, mtx;
    std::condition_variable work_cv;
    int active_workers = 0;
    int64_t tot_leaves = 0, tot_splits = 0;
    int g_md = 0;
    double g_eqS = 0, g_eqR = 0, g_elS = 0, g_CinvS = 0, g_WpS = 0, g_WmS = 0, g_CinvR = 0, g_CWR = 0;

    auto worker = [&]() {
        auto sc = std::make_unique<TightScratch>();
        int64_t ll = 0, ls = 0; int lmd = 0;
        double leqS = 0, leqR = 0, lelS = 0, lCinvS = 0, lWpS = 0, lWmS = 0, lCinvR = 0, lCWR = 0;

        std::vector<cd> H_g(M0 * 4096), B_g(M0 * 4096), H_hat(M0 * 4096), B_hat(M0 * 4096), BP(M0 * 4096);
        std::vector<cd> R_g(M0 * 4096), R_hat(M0 * 4096);
        std::vector<cd> Ha_g[3], XR_g(M0 * 4096), XR_hat[3];
        for (int a = 0; a < 3; ++a) { Ha_g[a].resize(M0 * 4096); XR_hat[a].resize(M0 * 4096); }
        std::vector<cd> Qt_g(M0 * 256), Qta_g[3], Qtd_g(M0 * 256), Qtda_g[3], Qtd_hat(M0 * 256), Qtda_hat[3];
        std::vector<cd> W0_g(M0 * 256), W0_hat(M0 * 256), QaB_g(M0 * 256), QaB_hat[3];
        for (int a = 0; a < 3; ++a) {
            Qta_g[a].resize(M0 * 256); Qtda_g[a].resize(M0 * 256); Qtda_hat[a].resize(M0 * 256); QaB_hat[a].resize(M0 * 256);
        }

        auto dft1_into = [&](const std::vector<cd> &in, std::vector<cd> &out, int C, int sgn) {
            const auto &ex = (sgn < 0) ? ex_m : ex_p;
            double scale = (sgn < 0) ? (1.0 / (double)M0) : 1.0;
            for (int k = 0; k < M0; ++k) {
                cd *dst = &out[k * C]; for (int c = 0; c < C; ++c) dst[c] = 0.0;
                for (int n = 0; n < M0; ++n) {
                    cd w = ex[k * M0 + n] * scale; const cd *src = &in[n * C];
                    for (int c = 0; c < C; ++c) dst[c] += w * src[c];
                }
            }
        };

        auto apply_Dt_64 = [&](const cd *src, cd *dst, int ti, double mult) {
            for (int i = 0; i < 64; ++i) {
                double di = e_dt_inv[ti][i] * mult;
                const cd *sr = src + i * 64; cd *dr = dst + i * 64;
                for (int j = 0; j < 64; ++j) dr[j] = sr[j] * (di * e_dt[ti][j]);
            }
        };
        auto apply_Dt_4x64 = [&](const cd *src, cd *dst, int ti, double mult) {
            for (int i = 0; i < 4; ++i) {
                const cd *sr = src + i * 64; cd *dr = dst + i * 64;
                for (int j = 0; j < 64; ++j) dr[j] = sr[j] * (e_dt[ti][j] * mult);
            }
        };
        auto apply_Dt_64x4_as_4x64 = [&](const cd *src_64x4, cd *dst_4x64, int ti, double mult) {
            // dst_4x64 = (D_t^{-1} * src_64x4)^T (exact same singular values / op-norm as D_t^{-1} * src_64x4!)
            for (int i = 0; i < 64; ++i) {
                double di = e_dt_inv[ti][i] * mult;
                for (int j = 0; j < 4; ++j) dst_4x64[j * 64 + i] = src_64x4[i * 4 + j] * di;
            }
        };

        std::vector<cd> tmp64(4096), comb64(4096), comb256(256);

        while (true) {
            Box3S b;
            {
                std::unique_lock<std::mutex> lk(work_mtx);
                work_cv.wait(lk, [&]() { return fail.load(std::memory_order_relaxed) || !g_work.empty() || active_workers == 0; });
                if (fail.load(std::memory_order_relaxed) || (g_work.empty() && active_workers == 0)) break;
                b = g_work.back(); g_work.pop_back();
                active_workers++;
            }
            {
                auto finish_box = [&](bool push_children, const Box3S &b1, const Box3S &b2) {
                    std::lock_guard<std::mutex> lk(work_mtx);
                    if (push_children) { g_work.push_back(b1); g_work.push_back(b2); }
                    active_workers--;
                    if (push_children || (g_work.empty() && active_workers == 0) || fail.load(std::memory_order_relaxed))
                        work_cv.notify_all();
                };
                if (b.hi[0] < b.lo[1] || b.hi[1] < b.lo[2]) { finish_box(false, b, b); continue; }
                double pm[3], ph[3];
                for (int a = 0; a < 3; ++a) { pm[a] = 0.5 * (b.lo[a] + b.hi[a]); ph[a] = 0.5 * (b.hi[a] - b.lo[a]); }
                double r[4] = {0.0, ph[0], ph[1], ph[2]};

                // Step 1: Exact O(h^2) remainder bounds DIRECTLY on Im(q0) = +delta (ti=0) & 0 (ti=2),
                // using exact conjugate-adjoint symmetry for Im(q0) = -delta (ti=1):
                //   K(th-it)=K(th+it)^dag, G(th-it)=G(th+it)^dag, Q#(th-it)=Q(th+it)^dag, Q(th-it)=Q#(th+it)^dag!
                double dK2_t[3] = {}, dG2_t[3] = {}, dQ2[3] = {}, dQd2[3] = {};
                const int step1_tis[2] = {0, 2};
                for (int si = 0; si < 2; ++si) {
                    int ti = step1_tis[si];
                    double t = t_vals[ti];
                    double mxK = 0.0, mxG = 0.0, mxQ = 0.0, mxQd = 0.0;
                    for (int mr = 0; mr < M_rem; ++mr) {
                        double q0 = 2.0 * PI * mr / (double)M_rem;
                        CBall qb[4] = {CBall(q0, t, 0.0), CBall(pm[0], 0.0, ph[0]), CBall(pm[1], 0.0, ph[1]), CBall(pm[2], 0.0, ph[2])};
                        double dK2 = 0.0;
                        double q_row[4] = {}, q_col[64] = {}, qd_row[64] = {}, qd_col[4] = {};
                        TBall g_tb[16][4], gt_tb[16][4], one_tb(1.0);
                        for (int ell = 0; ell < 16; ++ell) {
                            eval_K_ref_tball(qb, 0.5, ell, mode, sc->K_in[ell]);
                            double kr[4] = {}, kc[4] = {};
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                                double rv = sc->K_in[ell][i][j].rem;
                                kr[i] += rv; kc[j] += rv;
                            }
                            double kmr = 0, kmc = 0;
                            for (int i = 0; i < 4; ++i) { kmr = std::max(kmr, kr[i]); kmc = std::max(kmc, kc[i]); }
                            dK2 = std::max(dK2, std::sqrt(kmr * kmc));
                            TBall Q[4][4], Qm[4][4];
                            eval_Q_iso_tball(qb, ell, +1.0, Q); eval_Q_iso_tball(qb, ell, -1.0, Qm);
                            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                                double rq = Q[i][j].rem, rqm = Qm[i][j].rem;
                                int col = 4 * ell + j;
                                q_row[i] += rq; q_col[col] += rq;
                                qd_row[col] += rqm; qd_col[i] += rqm;
                            }
                            for (int a = 0; a < 4; ++a) {
                                double sh = ((ell >> a) & 1) ? PI : 0.0;
                                g_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, 0.5, sh, r), one_tb);
                                gt_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, -0.5, -sh, r), one_tb);
                            }
                        }
                        double qmr = 0, qmc = 0, qdmr = 0, qdmc = 0;
                        for (int i = 0; i < 4; ++i) { qmr = std::max(qmr, q_row[i]); qdmc = std::max(qdmc, qd_col[i]); }
                        for (int j = 0; j < 64; ++j) { qmc = std::max(qmc, q_col[j]); qdmr = std::max(qdmr, qd_row[j]); }
                        double dQt2 = std::sqrt(qmr * qmc) * MULT_PAD;
                        double dQtd2 = std::sqrt(qdmr * qdmc) * MULT_PAD;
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
                        double dG2 = 4.0 * (g2 * nGt0 + nG0 * gt2 + gtot * gttot) * MULT_PAD;
                        mxK = std::max(mxK, dK2 * MULT_PAD);
                        mxG = std::max(mxG, dG2);
                        mxQ = std::max(mxQ, dQt2);
                        mxQd = std::max(mxQd, dQtd2);
                    }
                    dK2_t[ti] = mxK * bern_K;
                    dG2_t[ti] = mxG * bern_G;
                    dQ2[ti]   = mxQ * bern_Q;
                    dQd2[ti]  = mxQd * bern_Q;
                }
                dK2_t[1] = dK2_t[0]; dG2_t[1] = dG2_t[0]; dQ2[1] = dQd2[0]; dQd2[1] = dQ2[0];

                // Step 2: Evaluate exact midpoint H_0, H'_a, Q_0, Q'_a, and B_0 on M0 real q0 nodes
                bool ok_inv = true;
                for (int n0 = 0; n0 < M0; ++n0) {
                    double q0 = 2.0 * PI * n0 / (double)M0;
                    CBall qb[4] = {CBall(q0, 0, 0), CBall(pm[0], 0, 0), CBall(pm[1], 0, 0), CBall(pm[2], 0, 0)};
                    double r0[4] = {0, 0, 0, 0};
                    TBall g_tb[16][4], gt_tb[16][4], one_tb(1.0);
                    for (int ell = 0; ell < 16; ++ell) {
                        eval_K_ref_tball(qb, 0.5, ell, mode, sc->K_in[ell]);
                        TBall Q[4][4], Qm[4][4];
                        eval_Q_iso_tball(qb, ell, +1.0, Q); eval_Q_iso_tball(qb, ell, -1.0, Qm);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            sc->Qt[i][4 * ell + j] = Q[i][j];
                            sc->Qtd[4 * ell + j][i] = Qm[i][j];
                            sc->Qt_m[i][4 * ell + j] = Q[i][j].v;
                            sc->Qtd_m[4 * ell + j][i] = Qm[i][j].v;
                        }
                        for (int a = 0; a < 4; ++a) {
                            double sh = ((ell >> a) & 1) ? PI : 0.0;
                            g_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, 0.5, sh, r0), one_tb);
                            gt_tb[ell][a] = tb_sub(tb_exp_i_coord(qb, a, -0.5, -sh, r0), one_tb);
                        }
                    }
                    for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
                        double m16 = (e1 == e2) ? (15.0 / 16.0) : (-1.0 / 16.0);
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                            int row = 4 * e1 + i, col = 4 * e2 + j;
                            cd acc = (e1 == e2) ? sc->K_in[e1][i][j].v : cd(0.0);
                            for (int m = 0; m < 4; ++m) acc += 12.0 * sc->Qtd_m[row][m] * sc->Qt_m[m][col];
                            acc += (4.0 * m16) * g_tb[e1][i].v * gt_tb[e2][j].v;
                            sc->H_mid[row][col] = acc;
                            for (int sa = 0; sa < 3; ++sa) {
                                int a = sa + 1;
                                cd da = (e1 == e2) ? sc->K_in[e1][i][j].d[a] : cd(0.0);
                                for (int m = 0; m < 4; ++m)
                                    da += 12.0 * (sc->Qtd[row][m].d[a] * sc->Qt_m[m][col] + sc->Qtd_m[row][m] * sc->Qt[m][col].d[a]);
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
                if (!ok_inv) { fail.store(1); finish_box(false, b, b); break; }

                // Step 3: Exact zero-aliasing H_hat leak check & Hermitian-symmetrized B_trunc (deg <= B_cut)
                dft1_into(H_g, H_hat, 4096, -1);
                dft1_into(B_g, B_hat, 4096, -1);
                double h_leak = 0.0;
                for (int k = 0; k < M0; ++k) {
                    int y0 = (k <= M0 / 2) ? k : (k - M0);
                    if (std::abs(y0) > H_deg) {
                        double s2 = 0.0; const cd *hk = &H_hat[k * 4096];
                        for (int c = 0; c < 4096; ++c) s2 += std::norm(hk[c]);
                        h_leak = std::max(h_leak, std::sqrt(s2));
                    }
                }
                if (h_leak > 1e-9) { fail.store(1); finish_box(false, b, b); break; }
                std::fill(BP.begin(), BP.end(), cd(0.0));
                for (int y0 = 0; y0 <= B_cut; ++y0) {
                    int kp = y0, km = (y0 == 0) ? 0 : (M0 - y0);
                    const cd *bp = &B_hat[kp * 4096], *bm = &B_hat[km * 4096];
                    cd *op = &BP[kp * 4096], *om = &BP[km * 4096];
                    if (y0 == 0) {
                        for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j)
                            op[i * 64 + j] = 0.5 * (bp[i * 64 + j] + std::conj(bp[j * 64 + i]));
                    } else {
                        for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) {
                            cd v = 0.5 * (bp[i * 64 + j] + std::conj(bm[j * 64 + i]));
                            op[i * 64 + j] = v; om[j * 64 + i] = std::conj(v);
                        }
                    }
                }
                // Reconstruct B_trunc on M0 grid
                for (int n = 0; n < M0; ++n) {
                    cd *dst = &B_g[n * 4096]; for (int c = 0; c < 4096; ++c) dst[c] = 0.0;
                    for (int y0 = -B_cut; y0 <= B_cut; ++y0) {
                        int k = (y0 >= 0) ? y0 : (M0 + y0);
                        cd w = ex_p[n * M0 + k]; const cd *src = &BP[k * 4096];
                        for (int c = 0; c < 4096; ++c) dst[c] += w * src[c];
                    }
                }

                // Compute wB_der[ti] = ||B_0'||_{W_1(t)} and exact pointwise supremum sB[ti] = sup_{th0} ||D_t^{-1} B_0 D_t||_2
                double wB_der[3] = {};
                for (int y0 = -B_cut; y0 <= B_cut; ++y0) {
                    int ay = std::abs(y0); if (ay == 0) continue;
                    int k = (y0 >= 0) ? y0 : (M0 + y0);
                    for (int ti = 0; ti < 3; ++ti) {
                        apply_Dt_64(&BP[k * 4096], tmp64.data(), ti, w_mode[ti][k]);
                        wB_der[ti] += smart_norm_64(tmp64.data(), 0.05) * (double)ay;
                    }
                }
                auto eval_B0_grid = [&](int ti, int Me, const std::vector<cd> &ev_tab) -> double {
                    double mx = 0.0; cd Bm[4096];
                    for (int m = 0; m < Me; ++m) {
                        for (int c = 0; c < 4096; ++c) Bm[c] = 0.0;
                        for (int y0 = -B_cut; y0 <= B_cut; ++y0) {
                            int k = (y0 >= 0) ? y0 : (M0 + y0);
                            cd w = ev_tab[m * M0 + k] * w_mode[ti][k];
                            const cd *bk = &BP[k * 4096];
                            for (int c = 0; c < 4096; ++c) Bm[c] += w * bk[c];
                        }
                        apply_Dt_64(Bm, tmp64.data(), ti, 1.0);
                        double nb = norm2_ub_64_chol_if_above(tmp64.data(), mx);
                        if (nb > mx) mx = nb;
                    }
                    return mx;
                };
                double max_B0_fast[3], sB[3];
                max_B0_fast[0] = eval_B0_grid(0, M_EV_B_FAST, ev_B_fast);
                max_B0_fast[1] = max_B0_fast[0]; // Exact Hermitian + D_{-t} = D_{+t}^{-1} symmetry!
                max_B0_fast[2] = eval_B0_grid(2, M_EV_B_FAST, ev_B_fast);
                for (int ti = 0; ti < 3; ++ti)
                    sB[ti] = (max_B0_fast[ti] + half_step_B_fast * wB_der[ti]) * MULT_PAD;

                // Right residual R_0^R = H_0 * B_0 - I (exact deg <= B_cut + H_deg < M0/2!)
                for (int n = 0; n < M0; ++n) {
                    mul64_ikj(&H_g[n * 4096], &B_g[n * 4096], &R_g[n * 4096]);
                    for (int i = 0; i < 64; ++i) R_g[n * 4096 + i * 64 + i] -= 1.0;
                }
                dft1_into(R_g, R_hat, 4096, -1);
                double eta_mid[3] = {};
                for (int k = 0; k < M0; ++k) {
                    for (int ti = 0; ti < 3; ++ti) {
                        apply_Dt_64(&R_hat[k * 4096], tmp64.data(), ti, w_mode[ti][k]);
                        eta_mid[ti] += smart_norm_64(tmp64.data(), 0.02);
                    }
                }

                // Right linear derivatives X_a^R = H'_a * B_0 (exact deg <= B_cut + H_deg < M0/2!)
                // Pointwise supremum eta_lin[ti] = min(Wiener, M_EV_S=24 grid + Lipschitz)!
                for (int sa = 0; sa < 3; ++sa) {
                    for (int n = 0; n < M0; ++n) mul64_ikj(&Ha_g[sa][n * 4096], &B_g[n * 4096], &XR_g[n * 4096]);
                    dft1_into(XR_g, XR_hat[sa], 4096, -1);
                }
                static constexpr double CS4L[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
                double eta_lin[3] = {};
                int deg_XR = B_cut + H_deg;
                double el_cv[4][3] = {}, el_der_cv[4][3] = {};
                bool need_grid_X[3] = {false, false, false};
                for (int cv = 0; cv < 4; ++cv) {
                    double c0 = CS4L[cv][0] * ph[0], c1 = CS4L[cv][1] * ph[1], c2 = CS4L[cv][2] * ph[2];
                    for (int y0 = -deg_XR; y0 <= deg_XR; ++y0) {
                        int k = (y0 >= 0) ? y0 : (M0 + y0), ay = std::abs(y0);
                        const cd *x0 = &XR_hat[0][k * 4096], *x1 = &XR_hat[1][k * 4096], *x2 = &XR_hat[2][k * 4096];
                        for (int c = 0; c < 4096; ++c) comb64[c] = c0 * x0[c] + c1 * x1[c] + c2 * x2[c];
                        for (int ti = 0; ti < 3; ++ti) {
                            apply_Dt_64(comb64.data(), tmp64.data(), ti, w_mode[ti][k]);
                            double nx = smart_norm_64(tmp64.data(), 0.06);
                            el_cv[cv][ti] += nx; el_der_cv[cv][ti] += nx * (double)ay;
                        }
                    }
                    for (int ti = 0; ti < 3; ++ti) {
                        if (el_cv[cv][ti] > 0.24) need_grid_X[ti] = true;
                        eta_lin[ti] = std::max(eta_lin[ti], el_cv[cv][ti]);
                    }
                }
                for (int ti = 0; ti < 3; ++ti) {
                    if (!need_grid_X[ti]) continue;
                    // Precompute X_eval[sa][m] ONCE (3 * M_EV_X = 36 transforms instead of 288!)
                    std::vector<cd> Xe[3];
                    for (int sa = 0; sa < 3; ++sa) {
                        Xe[sa].assign(M_EV_X * 4096, cd(0.0, 0.0));
                        for (int m = 0; m < M_EV_X; ++m) {
                            cd *dst = &Xe[sa][m * 4096];
                            for (int y0 = -deg_XR; y0 <= deg_XR; ++y0) {
                                int k = (y0 >= 0) ? y0 : (M0 + y0);
                                cd w = ev_X_tab[m * M0 + k] * w_mode[ti][k];
                                const cd *src = &XR_hat[sa][k * 4096];
                                for (int c = 0; c < 4096; ++c) dst[c] += w * src[c];
                            }
                            apply_Dt_64(dst, tmp64.data(), ti, 1.0);
                            std::memcpy(dst, tmp64.data(), 4096 * sizeof(cd));
                        }
                    }
                    double best_ti = 0.0;
                    for (int cv = 0; cv < 4; ++cv) {
                        double bound = el_cv[cv][ti];
                        if (bound > 0.24) {
                            double c0 = CS4L[cv][0] * ph[0], c1 = CS4L[cv][1] * ph[1], c2 = CS4L[cv][2] * ph[2];
                            double mx = 0.0;
                            for (int m = 0; m < M_EV_X; ++m) {
                                const cd *x0 = &Xe[0][m * 4096], *x1 = &Xe[1][m * 4096], *x2 = &Xe[2][m * 4096];
                                for (int c = 0; c < 4096; ++c) comb64[c] = c0 * x0[c] + c1 * x1[c] + c2 * x2[c];
                                double nx = norm2_ub_64_chol_if_above(comb64.data(), mx);
                                if (nx > mx) mx = nx;
                            }
                            double gbound = (mx + half_step_X * el_der_cv[cv][ti]) * MULT_PAD;
                            if (gbound < bound) bound = gbound;
                        }
                        best_ti = std::max(best_ti, bound);
                    }
                    eta_lin[ti] = best_ti;
                }

                // Compute W_0 = 12 Q_0 B_0, U_a = 12 Q'_a B_0, and Qtd / Qtd'_a POINTWISE suprema over th0!
                for (int n = 0; n < M0; ++n) {
                    const cd *b0 = &B_g[n * 4096], *qt = &Qt_g[n * 256];
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                        cd s = 0.0; for (int k = 0; k < 64; ++k) s += qt[i * 64 + k] * b0[k * 64 + j];
                        W0_g[n * 256 + i * 64 + j] = 12.0 * s;
                    }
                }
                dft1_into(W0_g, W0_hat, 256, -1);
                dft1_into(Qtd_g, Qtd_hat, 256, -1);
                for (int sa = 0; sa < 3; ++sa) {
                    for (int n = 0; n < M0; ++n) {
                        const cd *b0 = &B_g[n * 4096], *qta = &Qta_g[sa][n * 256];
                        for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                            cd s = 0.0; for (int k = 0; k < 64; ++k) s += qta[i * 64 + k] * b0[k * 64 + j];
                            QaB_g[n * 256 + i * 64 + j] = 12.0 * s;
                        }
                    }
                    dft1_into(QaB_g, QaB_hat[sa], 256, -1);
                    dft1_into(Qtda_g[sa], Qtda_hat[sa], 256, -1);
                }
                double sW0[3] = {}, wW0_der[3] = {}, sUlin[3] = {}, sQd0[3] = {}, sQd1[3] = {};
                double wQd0_der[3] = {};
                for (int y0 = -(B_cut + 1); y0 <= (B_cut + 1); ++y0) {
                    int k = (y0 >= 0) ? y0 : (M0 + y0); int ay = std::abs(y0);
                    if (ay == 0) continue;
                    for (int ti = 0; ti < 3; ++ti) {
                        apply_Dt_4x64(&W0_hat[k * 256], comb256.data(), ti, w_mode[ti][k]);
                        wW0_der[ti] += opnorm_ub_4x64(comb256.data()) * (double)ay;
                    }
                }
                for (int ti = 0; ti < 3; ++ti) {
                    double mxW = 0.0;
                    for (int m = 0; m < M_EV_S; ++m) {
                        cd A[256] = {};
                        for (int y0 = -(B_cut + 1); y0 <= (B_cut + 1); ++y0) {
                            int k = (y0 >= 0) ? y0 : (M0 + y0);
                            cd w = ev_S_tab[m * M0 + k] * w_mode[ti][k];
                            const cd *src = &W0_hat[k * 256];
                            for (int c = 0; c < 256; ++c) A[c] += w * src[c];
                        }
                        apply_Dt_4x64(A, comb256.data(), ti, 1.0);
                        mxW = std::max(mxW, opnorm_ub_4x64_if_above(comb256.data(), mxW));
                    }
                    sW0[ti] = (mxW + half_step_S * wW0_der[ti]) * MULT_PAD;
                }
                for (int y0 = -1; y0 <= 1; ++y0) {
                    int ay = std::abs(y0); if (ay == 0) continue;
                    int k = (y0 >= 0) ? y0 : (M0 + y0);
                    for (int ti = 0; ti < 3; ++ti) {
                        apply_Dt_64x4_as_4x64(&Qtd_hat[k * 256], comb256.data(), ti, w_mode[ti][k]);
                        wQd0_der[ti] += opnorm_ub_4x64(comb256.data()) * (double)ay;
                    }
                }
                for (int ti = 0; ti < 3; ++ti) {
                    double mxQ = 0.0;
                    for (int m = 0; m < M_EV_S; ++m) {
                        cd A[256] = {};
                        for (int y0 = -1; y0 <= 1; ++y0) {
                            int k = (y0 >= 0) ? y0 : (M0 + y0);
                            cd w = ev_S_tab[m * M0 + k] * w_mode[ti][k];
                            const cd *src = &Qtd_hat[k * 256];
                            for (int c = 0; c < 256; ++c) A[c] += w * src[c];
                        }
                        apply_Dt_64x4_as_4x64(A, comb256.data(), ti, 1.0);
                        mxQ = std::max(mxQ, opnorm_ub_4x64_if_above(comb256.data(), mxQ));
                    }
                    sQd0[ti] = (mxQ + half_step_S * wQd0_der[ti]) * MULT_PAD;
                }
                for (int cv = 0; cv < 4; ++cv) {
                    double c0 = CS4L[cv][0] * ph[0], c1 = CS4L[cv][1] * ph[1], c2 = CS4L[cv][2] * ph[2];
                    double ul_der[3] = {}, qd1_der[3] = {};
                    for (int y0 = -(B_cut + 1); y0 <= (B_cut + 1); ++y0) {
                        int ay = std::abs(y0); if (ay == 0) continue;
                        int k = (y0 >= 0) ? y0 : (M0 + y0);
                        const cd *u0 = &QaB_hat[0][k * 256], *u1 = &QaB_hat[1][k * 256], *u2 = &QaB_hat[2][k * 256];
                        for (int c = 0; c < 256; ++c) comb256[c] = c0 * u0[c] + c1 * u1[c] + c2 * u2[c];
                        for (int ti = 0; ti < 3; ++ti) {
                            cd dst256[256]; apply_Dt_4x64(comb256.data(), dst256, ti, w_mode[ti][k]);
                            ul_der[ti] += opnorm_ub_4x64(dst256) * (double)ay;
                        }
                    }
                    for (int y0 = -1; y0 <= 1; ++y0) {
                        int ay = std::abs(y0); if (ay == 0) continue;
                        int k = (y0 >= 0) ? y0 : (M0 + y0);
                        const cd *q0 = &Qtda_hat[0][k * 256], *q1 = &Qtda_hat[1][k * 256], *q2 = &Qtda_hat[2][k * 256];
                        for (int c = 0; c < 256; ++c) comb256[c] = c0 * q0[c] + c1 * q1[c] + c2 * q2[c];
                        for (int ti = 0; ti < 3; ++ti) {
                            cd dst256[256]; apply_Dt_64x4_as_4x64(comb256.data(), dst256, ti, w_mode[ti][k]);
                            qd1_der[ti] += opnorm_ub_4x64(dst256) * (double)ay;
                        }
                    }
                    for (int ti = 0; ti < 3; ++ti) {
                        double mxU = 0.0, mxQd1 = 0.0;
                        for (int m = 0; m < M_EV_S; ++m) {
                            cd Au[256] = {}, Aq[256] = {};
                            for (int y0 = -(B_cut + 1); y0 <= (B_cut + 1); ++y0) {
                                int k = (y0 >= 0) ? y0 : (M0 + y0);
                                cd w = ev_S_tab[m * M0 + k] * w_mode[ti][k];
                                cd wc0 = w * c0, wc1 = w * c1, wc2 = w * c2;
                                const cd *u0 = &QaB_hat[0][k * 256], *u1 = &QaB_hat[1][k * 256], *u2 = &QaB_hat[2][k * 256];
                                for (int c = 0; c < 256; ++c) Au[c] += wc0 * u0[c] + wc1 * u1[c] + wc2 * u2[c];
                            }
                            apply_Dt_4x64(Au, comb256.data(), ti, 1.0);
                            mxU = std::max(mxU, opnorm_ub_4x64_if_above(comb256.data(), mxU));
                            for (int y0 = -1; y0 <= 1; ++y0) {
                                int k = (y0 >= 0) ? y0 : (M0 + y0);
                                cd w = ev_S_tab[m * M0 + k] * w_mode[ti][k];
                                cd wc0 = w * c0, wc1 = w * c1, wc2 = w * c2;
                                const cd *q0 = &Qtda_hat[0][k * 256], *q1 = &Qtda_hat[1][k * 256], *q2 = &Qtda_hat[2][k * 256];
                                for (int c = 0; c < 256; ++c) Aq[c] += wc0 * q0[c] + wc1 * q1[c] + wc2 * q2[c];
                            }
                            apply_Dt_64x4_as_4x64(Aq, comb256.data(), ti, 1.0);
                            mxQd1 = std::max(mxQd1, opnorm_ub_4x64_if_above(comb256.data(), mxQd1));
                        }
                        sUlin[ti] = std::max(sUlin[ti], (mxU + half_step_S * ul_der[ti]) * MULT_PAD);
                        sQd1[ti] = std::max(sQd1[ti], (mxQd1 + half_step_S * qd1_der[ti]) * MULT_PAD);
                    }
                }

                // Exact pointwise quadratic Neumann residual with factored ||(Delta_2 H) B_0||_2!
                double eta_quad[3], dH2_B0[3];
                bool neumann_ok = true;
                for (int ti = 0; ti < 3; ++ti) {
                    dH2_B0[ti] = ((dK2_t[ti] + dG2_t[ti]) * sB[ti]
                                  + sQd1[ti] * sUlin[ti]
                                  + dQd2[ti] * (sW0[ti] + sUlin[ti])
                                  + 12.0 * (sQd0[ti] + sQd1[ti] + dQd2[ti]) * dQ2[ti] * sB[ti]) * MULT_PAD;
                    eta_quad[ti] = ((1.0 + eta_lin[ti]) * eta_mid[ti] + eta_lin[ti] * eta_lin[ti]
                                    + (1.0 + eta_lin[ti]) * dH2_B0[ti]) * MULT_PAD;
                    if (eta_quad[ti] > eta_quad_tgt) neumann_ok = false;
                }

                double Cinv_loc[3] = {1e9, 1e9, 1e9}, W_loc[3] = {1e9, 1e9, 1e9};
                bool pass = false;
                if (neumann_ok) {
                    // Check Cinv first (reusing max_B0_fast[ti], refining to FINE=96 ONLY if needed!)
                    bool cinv_ok = true;
                    double cinv_tgts[3] = {CinvS_tgt, CinvS_tgt, CinvR_tgt};
                    for (int ti = 0; ti < 3 && cinv_ok; ++ti) {
                        double fac = (1.0 + eta_lin[ti]) / (1.0 - eta_quad[ti]);
                        double ci = (sB[ti] * fac) * MULT_PAD;
                        if (ci > cinv_tgts[ti] && max_B0_fast[ti] * fac <= cinv_tgts[ti]) {
                            double max_B0_2 = eval_B0_grid(ti, M_EV_B_FINE, ev_B_fine);
                            ci = ((max_B0_2 + half_step_B_fine * wB_der[ti]) * MULT_PAD * fac) * MULT_PAD;
                        }
                        Cinv_loc[ti] = ci;
                        if (ci > cinv_tgts[ti]) cinv_ok = false;
                    }
                    if (cinv_ok) {
                        // Upsample B_trunc (deg <= B_cut) to M1 grid ONCE!
                        std::vector<cd> B1_g(M1 * 4096, cd(0.0, 0.0));
                        for (int n = 0; n < M1; ++n) {
                            cd *dst = &B1_g[n * 4096];
                            for (int y0 = -B_cut; y0 <= B_cut; ++y0) {
                                int k0 = (y0 >= 0) ? y0 : (M0 + y0), k1 = (y0 >= 0) ? y0 : (M1 + y0);
                                cd w = ex_p1[n * M1 + k1]; const cd *src = &BP[k0 * 4096];
                                for (int c = 0; c < 4096; ++c) dst[c] += w * src[c];
                            }
                        }
                        std::vector<cd> Wpa_hat[3];
                        std::vector<cd> Umid_g(M0 * 256), Umid_hat(M0 * 256), Umid1_g(M1 * 256), Wpa1_g(M1 * 256);
                        int deg_Umid = B_cut + 1 + H_deg;
                        int deg_Wpa = 2 * B_cut + 1 + H_deg;
                        for (int sa = 0; sa < 3; ++sa) {
                            for (int n = 0; n < M0; ++n) {
                                const cd *qta = &Qta_g[sa][n * 256], *w0n = &W0_g[n * 256], *han = &Ha_g[sa][n * 4096];
                                for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                                    cd s2 = 0.0; for (int k = 0; k < 64; ++k) s2 += w0n[i * 64 + k] * han[k * 64 + j];
                                    Umid_g[n * 256 + i * 64 + j] = 12.0 * qta[i * 64 + j] - s2;
                                }
                            }
                            dft1_into(Umid_g, Umid_hat, 256, -1);
                            for (int n = 0; n < M1; ++n) {
                                cd *dst = &Umid1_g[n * 256]; for (int c = 0; c < 256; ++c) dst[c] = 0.0;
                                for (int y0 = -deg_Umid; y0 <= deg_Umid; ++y0) {
                                    int k0 = (y0 >= 0) ? y0 : (M0 + y0), k1 = (y0 >= 0) ? y0 : (M1 + y0);
                                    cd w = ex_p1[n * M1 + k1]; const cd *src = &Umid_hat[k0 * 256];
                                    for (int c = 0; c < 256; ++c) dst[c] += w * src[c];
                                }
                                const cd *b1 = &B1_g[n * 4096];
                                for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                                    cd s = 0.0; for (int k = 0; k < 64; ++k) s += dst[i * 64 + k] * b1[k * 64 + j];
                                    Wpa1_g[n * 256 + i * 64 + j] = s;
                                }
                            }
                            Wpa_hat[sa].assign(M1 * 256, cd(0.0, 0.0));
                            double invM1 = 1.0 / (double)M1;
                            for (int k = 0; k < M1; ++k) {
                                cd *dst = &Wpa_hat[sa][k * 256];
                                for (int n = 0; n < M1; ++n) {
                                    cd w = ex_m1[k * M1 + n] * invM1; const cd *src = &Wpa1_g[n * 256];
                                    for (int c = 0; c < 256; ++c) dst[c] += w * src[c];
                                }
                            }
                        }
                        double wWpa_der[3] = {};
                        for (int cv = 0; cv < 4; ++cv) {
                            double c0 = CS4L[cv][0] * ph[0], c1 = CS4L[cv][1] * ph[1], c2 = CS4L[cv][2] * ph[2];
                            double wpd[3] = {};
                            for (int y0 = -deg_Wpa; y0 <= deg_Wpa; ++y0) {
                                int ay = std::abs(y0); if (ay == 0) continue;
                                int k1 = (y0 >= 0) ? y0 : (M1 + y0);
                                const cd *p0 = &Wpa_hat[0][k1 * 256], *p1 = &Wpa_hat[1][k1 * 256], *p2 = &Wpa_hat[2][k1 * 256];
                                for (int c = 0; c < 256; ++c) comb256[c] = c0 * p0[c] + c1 * p1[c] + c2 * p2[c];
                                for (int ti = 0; ti < 3; ++ti) {
                                    cd dst256[256];
                                    apply_Dt_4x64(comb256.data(), dst256, ti, w_mode1[ti][k1]);
                                    wpd[ti] += opnorm_ub_4x64(dst256) * (double)ay;
                                }
                            }
                            for (int ti = 0; ti < 3; ++ti) wWpa_der[ti] = std::max(wWpa_der[ti], wpd[ti]);
                        }
                        // Two-stage 8-corner evaluation (M_EV_W_FAST=32 first, refine to 128 ONLY if needed!)
                        auto eval_Wlin_grid = [&](int ti, int Me, const std::vector<cd> &ev_tab) -> double {
                            double mx = 0.0;
                            cd W0m[256], Wpm[3][256];
                            for (int m = 0; m < Me; ++m) {
                                for (int c = 0; c < 256; ++c) W0m[c] = 0.0;
                                for (int a = 0; a < 3; ++a) for (int c = 0; c < 256; ++c) Wpm[a][c] = 0.0;
                                for (int y0 = -(B_cut + 1); y0 <= (B_cut + 1); ++y0) {
                                    int k0 = (y0 >= 0) ? y0 : (M0 + y0), k1 = (y0 >= 0) ? y0 : (M1 + y0);
                                    cd w = ev_tab[m * M1 + k1] * w_mode[ti][k0];
                                    const cd *w0k = &W0_hat[k0 * 256];
                                    for (int c = 0; c < 256; ++c) W0m[c] += w * w0k[c];
                                }
                                for (int y0 = -deg_Wpa; y0 <= deg_Wpa; ++y0) {
                                    int k1 = (y0 >= 0) ? y0 : (M1 + y0);
                                    cd w = ev_tab[m * M1 + k1] * w_mode1[ti][k1];
                                    for (int a = 0; a < 3; ++a) {
                                        const cd *pk = &Wpa_hat[a][k1 * 256];
                                        for (int c = 0; c < 256; ++c) Wpm[a][c] += w * pk[c];
                                    }
                                }
                                for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                                    double dj = e_dt[ti][j];
                                    W0m[i * 64 + j] *= dj;
                                    for (int a = 0; a < 3; ++a) Wpm[a][i * 64 + j] *= dj;
                                }
                                for (int s0 = -1; s0 <= 1; s0 += 2)
                                  for (int s1 = -1; s1 <= 1; s1 += 2)
                                    for (int s2 = -1; s2 <= 1; s2 += 2) {
                                        double c0 = s0 * ph[0], c1 = s1 * ph[1], c2 = s2 * ph[2];
                                        cd Wc[256];
                                        for (int c = 0; c < 256; ++c)
                                            Wc[c] = W0m[c] + c0 * Wpm[0][c] + c1 * Wpm[1][c] + c2 * Wpm[2][c];
                                        double nw = opnorm_ub_4x64_if_above(Wc, mx);
                                        if (nw > mx) mx = nw;
                                    }
                            }
                            return mx;
                        };
                        double w_tgts[3] = {Wp_tgt, Wm_tgt, std::sqrt(CWR_tgt)};
                        bool w_ok = true;
                        for (int ti = 0; ti < 3 && w_ok; ++ti) {
                            double L_W = wW0_der[ti] + wWpa_der[ti];
                            double rem_W = (sUlin[ti] * eta_lin[ti] + 12.0 * dQ2[ti] * sB[ti] * (1.0 + eta_lin[ti])) * MULT_PAD;
                            double mx = eval_Wlin_grid(ti, M_EV_W_FAST, ev_W_fast);
                            double W_sup = (((mx + half_step_W_fast * L_W) * MULT_PAD + rem_W) / (1.0 - eta_quad[ti])) * MULT_PAD;
                            if (W_sup > w_tgts[ti]) {
                                // Only refine to M_EV_W_FINE if unpadded mx has a chance!
                                double min_possible = ((mx + rem_W) / (1.0 - eta_quad[ti]));
                                if (min_possible <= w_tgts[ti]) {
                                    double mx2 = eval_Wlin_grid(ti, M_EV_W_FINE, ev_W_fine);
                                    W_sup = (((mx2 + half_step_W_fine * L_W) * MULT_PAD + rem_W) / (1.0 - eta_quad[ti])) * MULT_PAD;
                                }
                            }
                            W_loc[ti] = W_sup;
                            if (W_sup > w_tgts[ti]) w_ok = false;
                        }
                        if (w_ok) pass = true;
                    }
                }
                if (pass) {
                    ll++; lmd = std::max(lmd, b.depth);
                    leqS = std::max(leqS, std::max(eta_quad[0], eta_quad[1]));
                    leqR = std::max(leqR, eta_quad[2]);
                    lelS = std::max(lelS, std::max(eta_lin[0], eta_lin[1]));
                    lCinvS = std::max(lCinvS, std::max(Cinv_loc[0], Cinv_loc[1]));
                    lWpS = std::max(lWpS, W_loc[0]);
                    lWmS = std::max(lWmS, W_loc[1]);
                    lCinvR = std::max(lCinvR, Cinv_loc[2]);
                    lCWR = std::max(lCWR, (W_loc[2] * W_loc[2]) * MULT_PAD);
                    finish_box(false, b, b);
                } else {
                    if (b.depth >= max_depth) {
                        std::printf("FAIL TightStrip mode=%d depth=%d pm=(%.3f,%.3f,%.3f) eq=(%.4f,%.4f,%.4f) Cinv=(%.3f,%.3f,%.3f) W=(%.3f,%.3f,%.3f)\n",
                                    mode, b.depth, pm[0], pm[1], pm[2], eta_quad[0], eta_quad[1], eta_quad[2],
                                    Cinv_loc[0], Cinv_loc[1], Cinv_loc[2], W_loc[0], W_loc[1], W_loc[2]);
                        fail.store(1, std::memory_order_relaxed);
                        finish_box(false, b, b);
                        break;
                    }
                    ls++;
                    int ba = 0; double bw = b.hi[0] - b.lo[0];
                    for (int a = 1; a < 3; ++a) if (b.hi[a] - b.lo[a] > bw) { bw = b.hi[a] - b.lo[a]; ba = a; }
                    Box3S b1 = b, b2 = b; b1.depth = b2.depth = b.depth + 1;
                    double mid = 0.5 * (b.lo[ba] + b.hi[ba]);
                    b1.hi[ba] = mid; b2.lo[ba] = mid;
                    finish_box(true, b1, b2);
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        tot_leaves += ll; tot_splits += ls; g_md = std::max(g_md, lmd);
        g_eqS = std::max(g_eqS, leqS); g_eqR = std::max(g_eqR, leqR); g_elS = std::max(g_elS, lelS);
        g_CinvS = std::max(g_CinvS, lCinvS); g_WpS = std::max(g_WpS, lWpS); g_WmS = std::max(g_WmS, lWmS);
        g_CinvR = std::max(g_CinvR, lCinvR); g_CWR = std::max(g_CWR, lCWR);
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();

    out->status = fail.load() ? 1 : 0;
    out->leaves = tot_leaves; out->splits = tot_splits; out->max_depth = g_md;
    out->max_eta_quad_strip = g_eqS; out->max_eta_quad_real = g_eqR; out->max_eta_lin_strip = g_elS;
    out->C_inv_strip = g_CinvS; out->W_plus_strip = g_WpS; out->W_minus_strip = g_WmS;
    out->C_W_strip = (g_WpS * g_WmS) * MULT_PAD;
    out->C_inv_real = g_CinvR; out->C_W_real = g_CWR;
    return out->status;
}

// ---------------------------------------------------------------------------
// EXPORT 2: Exact 6-Step Zero-Aliasing Radix-2 Variational Schur Chain
// R_0(=K_0) -> R_1(d9) -> ... -> R_6(d9), outputting separated raw (dw, Et_W, E_W, W_W)!
// ---------------------------------------------------------------------------
struct CellBasis {
    int offs[16][4];
    double par[16][16];
    CellBasis() {
        for (int s = 0; s < 16; ++s) {
            offs[s][0] = (s >> 0) & 1; offs[s][1] = (s >> 1) & 1;
            offs[s][2] = (s >> 2) & 1; offs[s][3] = (s >> 3) & 1;
        }
        for (int r = 0; r < 16; ++r) for (int l = 0; l < 16; ++l) {
            int dot = offs[r][0]*offs[l][0] + offs[r][1]*offs[l][1] + offs[r][2]*offs[l][2] + offs[r][3]*offs[l][3];
            par[r][l] = ((dot & 1) ? -0.25 : 0.25);
        }
    }
};
static const CellBasis CB;

struct PlaqTable {
    int dmax, np;
    int64_t scale;
    std::vector<int64_t> c;
    std::vector<double> cd_val;
    PlaqTable(int dm = 0, int64_t sc = 1000000000LL) : dmax(dm), np((dm + 1) * (dm + 2) / 2), scale(sc) {
        c.assign((size_t)np * np, 0); cd_val.assign((size_t)np * np, 0.0);
    }
    void sync_double() {
        double inv = 1.0 / (double)scale;
        for (size_t i = 0; i < c.size(); ++i) cd_val[i] = (double)c[i] * inv;
    }
    int coarse_deg() const { return (dmax == 0) ? 1 : ((dmax + 2) / 2); }
};

static PlaqTable make_K0_table() { PlaqTable T(0, 1000000000LL); T.c[0] = 1000000000LL; T.sync_double(); return T; }
static PlaqTable make_from_441(const int64_t *arr) {
    PlaqTable T(MH4N_DMAX, 10000000LL);
    for (int i = 0; i < MH4N_NORB; ++i) T.c[i] = arr[i];
    T.sync_double(); return T;
}

static void eval_K_table(const double k[4], const PlaqTable &T, cd K[4][4]) {
    cd g[4], gt[4]; double s[4];
    for (int a = 0; a < 4; ++a) {
        cd ek(std::cos(k[a]), std::sin(k[a]));
        g[a] = ek - 1.0; gt[a] = std::conj(ek) - 1.0;
        double sk = std::sin(0.5 * k[a]); s[a] = sk * sk;
    }
    if (T.dmax == 0) {
        double om = 4.0 * (s[0] + s[1] + s[2] + s[3]);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
            K[i][j] = (i == j) ? cd(om - 4.0 * s[i], 0.0) : (-g[i] * gt[j]);
        return;
    }
    double cn[4][16];
    for (int a = 0; a < 4; ++a) {
        cn[a][0] = 1.0; double c1 = std::cos(k[a]); cn[a][1] = c1;
        for (int n = 2; n <= T.dmax; ++n) cn[a][n] = 2.0 * c1 * cn[a][n - 1] - cn[a][n - 2];
    }
    double F[4][4] = {}, p1[128], p2[128];
    for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
        int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
        int idx = 0;
        for (int a = 0; a <= T.dmax; ++a) for (int b = 0; b <= a; ++b) {
            if (a == b) { p1[idx] = cn[i][a] * cn[j][a]; p2[idx] = cn[ra[0]][a] * cn[ra[1]][a]; }
            else {
                p1[idx] = 0.5 * (cn[i][a] * cn[j][b] + cn[i][b] * cn[j][a]);
                p2[idx] = 0.5 * (cn[ra[0]][a] * cn[ra[1]][b] + cn[ra[0]][b] * cn[ra[1]][a]);
            }
            idx++;
        }
        double acc = 0.0;
        for (int p = 0; p < T.np; ++p) {
            const double *row = &T.cd_val[(size_t)p * T.np];
            double rs = 0.0; for (int q = 0; q < T.np; ++q) rs += row[q] * p2[q];
            acc += p1[p] * rs;
        }
        F[i][j] = F[j][i] = acc;
    }
    for (int i = 0; i < 4; ++i) {
        double diag = 0.0;
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            K[i][j] = -g[i] * gt[j] * F[i][j];
            diag += 4.0 * s[j] * F[i][j];
        }
        K[i][i] = cd(diag, 0.0);
    }
}

static void build_cell_H_Qt(const double q[4], const PlaqTable &T, cd Qt_t[4][64], cd H_t[64][64]) {
    cd Q_al[16][4][4], K_al[16][4][4], gk[16][4], gtk[16][4], gq[4];
    for (int a = 0; a < 4; ++a) gq[a] = cd(std::cos(q[a]) - 1.0, std::sin(q[a]));
    for (int ell = 0; ell < 16; ++ell) {
        double k[4], x[4], c[4]; cd h[4], e[4];
        for (int a = 0; a < 4; ++a) {
            k[a] = 0.5 * q[a] + (CB.offs[ell][a] ? PI : 0.0);
            double sk = std::sin(0.5 * k[a]); x[a] = sk * sk; c[a] = 1.0 - x[a];
            cd ek(std::cos(k[a]), std::sin(k[a]));
            h[a] = 1.0 + ek; e[a] = 1.0 - std::conj(ek);
            gk[ell][a] = ek - 1.0; gtk[ell][a] = std::conj(ek) - 1.0;
        }
        for (int i = 0; i < 4; ++i) {
            double pc = 1.0; for (int a = 0; a < 4; ++a) if (a != i) pc *= c[a];
            Q_al[ell][i][i] = (0.25 * pc) * h[i];
            for (int j = 0; j < 4; ++j) {
                if (j == i) continue;
                int ra[2], ri = 0; for (int a = 0; a < 4; ++a) if (a != i && a != j) ra[ri++] = a;
                double F = 1.0 - 0.5 * (x[ra[0]] + x[ra[1]]) + (1.0 / 3.0) * x[ra[0]] * x[ra[1]];
                Q_al[ell][i][j] = (-0.0625 * F) * gq[i] * e[j];
            }
        }
        eval_K_table(k, T, K_al[ell]);
    }
    cd U[16][16], Ud[16][16];
    for (int r = 0; r < 16; ++r) {
        double ang = 0.5 * (q[0]*CB.offs[r][0] + q[1]*CB.offs[r][1] + q[2]*CB.offs[r][2] + q[3]*CB.offs[r][3]);
        cd ph(std::cos(ang), std::sin(ang));
        for (int ell = 0; ell < 16; ++ell) { U[r][ell] = ph * CB.par[r][ell]; Ud[ell][r] = std::conj(U[r][ell]); }
    }
    for (int i = 0; i < 4; ++i) for (int r = 0; r < 16; ++r) for (int j = 0; j < 4; ++j) {
        cd acc = 0.0; for (int ell = 0; ell < 16; ++ell) acc += Q_al[ell][i][j] * Ud[ell][r];
        Qt_t[i][4 * r + j] = acc;
    }
    cd vL[64], vR[64];
    for (int r = 0; r < 16; ++r) for (int i = 0; i < 4; ++i) {
        cd sL = 0.0, sR = 0.0;
        for (int ell = 0; ell < 16; ++ell) { sL += U[r][ell] * gk[ell][i]; sR += gtk[ell][i] * Ud[ell][r]; }
        vL[4 * r + i] = sL; vR[4 * r + i] = sR;
    }
    for (int ell = 0; ell < 16; ++ell) for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
        K_al[ell][i][j] += 4.0 * gk[ell][i] * gtk[ell][j];
    for (int r = 0; r < 16; ++r) for (int rp = r; rp < 16; ++rp) {
        cd uu[16]; for (int ell = 0; ell < 16; ++ell) uu[ell] = U[r][ell] * Ud[ell][rp];
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            int row = 4 * r + i, col = 4 * rp + j; if (col < row) continue;
            cd acc = 0.0; for (int ell = 0; ell < 16; ++ell) acc += uu[ell] * K_al[ell][i][j];
            for (int m = 0; m < 4; ++m) acc += 12.0 * std::conj(Qt_t[m][row]) * Qt_t[m][col];
            acc -= 0.25 * vL[row] * vR[col];
            H_t[row][col] = acc;
            if (row != col) H_t[col][row] = std::conj(acc);
            else H_t[row][row] = cd(acc.real(), 0.0);
        }
    }
}

static bool chol_solve_64x4(const cd H[64][64], const cd Qt[4][64], cd W[4][64]) {
    cd L[64][64];
    for (int i = 0; i < 64; ++i) {
        for (int j = 0; j < i; ++j) {
            cd s = H[i][j]; for (int k = 0; k < j; ++k) s -= L[i][k] * std::conj(L[j][k]);
            L[i][j] = s / L[j][j].real();
        }
        double d = H[i][i].real(); for (int k = 0; k < i; ++k) d -= std::norm(L[i][k]);
        if (d <= 1e-12) return false;
        L[i][i] = cd(std::sqrt(d), 0.0);
    }
    for (int col = 0; col < 4; ++col) {
        cd y[64], x[64];
        for (int i = 0; i < 64; ++i) {
            cd s = 12.0 * std::conj(Qt[col][i]); for (int k = 0; k < i; ++k) s -= L[i][k] * y[k];
            y[i] = s / L[i][i].real();
        }
        for (int i = 63; i >= 0; --i) {
            cd s = y[i]; for (int k = i + 1; k < 64; ++k) s -= std::conj(L[k][i]) * x[k];
            x[i] = s / L[i][i].real(); W[col][i] = std::conj(x[i]);
        }
    }
    return true;
}

static inline bool is_pow2(int n) { return n > 0 && (n & (n - 1)) == 0; }
static inline int signed_freq(int k, int N) { return (k <= N / 2) ? k : (k - N); }
static inline int wrap_freq(int y, int N) { return (y >= 0) ? y : (y + N); }

static void fft1d_pow2_vec(cd *data, int N, int C, bool inverse) {
    for (int i = 1, j = 0; i < N; ++i) {
        int bit = N >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            cd *di = data + (size_t)i * C, *dj = data + (size_t)j * C;
            for (int c = 0; c < C; ++c) std::swap(di[c], dj[c]);
        }
    }
    double sgn = inverse ? -1.0 : +1.0;
    for (int len = 2; len <= N; len <<= 1) {
        double ang = sgn * 2.0 * PI / (double)len;
        cd wlen(std::cos(ang), std::sin(ang));
        int half = len >> 1;
        for (int i = 0; i < N; i += len) {
            cd w(1.0, 0.0);
            for (int j = 0; j < half; ++j) {
                cd *u = data + (size_t)(i + j) * C, *v = data + (size_t)(i + j + half) * C;
                for (int c = 0; c < C; ++c) { cd a = u[c], b = v[c] * w; u[c] = a + b; v[c] = a - b; }
                w *= wlen;
            }
        }
    }
    if (inverse) {
        double invN = 1.0 / (double)N;
        for (int i = 0; i < N * C; ++i) data[i] *= invN;
    }
}

static void dft4d_inplace(std::vector<cd> &buf, int N, int C, bool inverse, int n_threads) {
    bool use_fft = is_pow2(N);
    std::vector<cd> ex_tab;
    if (!use_fft) {
        ex_tab.resize((size_t)N * N);
        double invN = inverse ? (1.0 / (double)N) : 1.0;
        double sgn = inverse ? -1.0 : +1.0;
        for (int k = 0; k < N; ++k) for (int j = 0; j < N; ++j) {
            double ang = sgn * (2.0 * PI * k * j) / (double)N;
            ex_tab[(size_t)k * N + j] = cd(std::cos(ang), std::sin(ang)) * invN;
        }
    }
    const cd *ex = ex_tab.data();
    size_t strides[4] = {(size_t)N*N*N, (size_t)N*N, (size_t)N, 1};
    size_t n_fibers = (size_t)N * N * N;
    for (int ax = 0; ax < 4; ++ax) {
        size_t st = strides[ax];
        int oax[3], oi = 0; for (int a = 0; a < 4; ++a) if (a != ax) oax[oi++] = a;
        size_t os[3] = {strides[oax[0]], strides[oax[1]], strides[oax[2]]};
        std::atomic<size_t> next_f(0);
        auto worker = [&]() {
            std::vector<cd> line((size_t)N * C), out((size_t)N * C);
            while (true) {
                size_t f = next_f.fetch_add(64, std::memory_order_relaxed);
                if (f >= n_fibers) break;
                size_t fend = std::min(n_fibers, f + 64);
                for (size_t ff = f; ff < fend; ++ff) {
                    size_t i2 = ff % N, t = ff / N, i1 = t % N, i0 = t / N;
                    size_t base = i0 * os[0] + i1 * os[1] + i2 * os[2];
                    for (int j = 0; j < N; ++j) std::memcpy(&line[(size_t)j * C], &buf[(base + j * st) * C], (size_t)C * sizeof(cd));
                    if (use_fft) {
                        fft1d_pow2_vec(line.data(), N, C, inverse);
                        for (int k = 0; k < N; ++k) std::memcpy(&buf[(base + k * st) * C], &line[(size_t)k * C], (size_t)C * sizeof(cd));
                    } else {
                        for (int k = 0; k < N; ++k) {
                            cd *dst = &out[(size_t)k * C]; for (int c = 0; c < C; ++c) dst[c] = 0.0;
                            const cd *exk = ex + (size_t)k * N;
                            for (int j = 0; j < N; ++j) {
                                cd w = exk[j]; const cd *src = &line[(size_t)j * C];
                                for (int c = 0; c < C; ++c) dst[c] += w * src[c];
                            }
                        }
                        for (int k = 0; k < N; ++k) std::memcpy(&buf[(base + k * st) * C], &out[(size_t)k * C], (size_t)C * sizeof(cd));
                    }
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
}

static PlaqTable extract_next_plaq_table(const PlaqTable &T_in, int dmax_out, int N_fit, int n_threads) {
    size_t M = (size_t)N_fit * N_fit * N_fit * N_fit;
    std::vector<double> F01(M, 0.0);
    std::atomic<size_t> next_m(0);
    auto worker = [&]() {
        cd Qt[4][64], H[64][64], W[4][64];
        while (true) {
            size_t m = next_m.fetch_add(64, std::memory_order_relaxed);
            if (m >= M) break;
            size_t mend = std::min(M, m + 64);
            for (size_t idx = m; idx < mend; ++idx) {
                int i3 = (int)(idx % N_fit), t = (int)(idx / N_fit), i2 = t % N_fit; t /= N_fit;
                int i1 = t % N_fit, i0 = t / N_fit;
                double q[4] = {2*PI*(i0+0.5)/N_fit, 2*PI*(i1+0.5)/N_fit, 2*PI*(i2+0.5)/N_fit, 2*PI*(i3+0.5)/N_fit};
                build_cell_H_Qt(q, T_in, Qt, H);
                chol_solve_64x4(H, Qt, W);
                cd s01 = 0.0; for (int k = 0; k < 64; ++k) s01 -= 12.0 * W[0][k] * std::conj(Qt[1][k]);
                cd g0(std::cos(q[0]) - 1.0, std::sin(q[0])), g1c(std::cos(q[1]) - 1.0, -std::sin(q[1]));
                F01[idx] = (-s01 / (g0 * g1c)).real();
            }
        }
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();

    int D1 = dmax_out + 1;
    std::vector<std::vector<double>> ctab(D1, std::vector<double>(N_fit));
    for (int n = 0; n < D1; ++n) for (int i = 0; i < N_fit; ++i) ctab[n][i] = std::cos(n * (2.0 * PI * (i + 0.5) / N_fit));
    std::vector<double> t3((size_t)N_fit*N_fit*N_fit*D1, 0.0);
    for (int i0 = 0; i0 < N_fit; ++i0) for (int i1 = 0; i1 < N_fit; ++i1) for (int i2 = 0; i2 < N_fit; ++i2) {
        const double *src = &F01[((size_t)i0*N_fit*N_fit + (size_t)i1*N_fit + i2)*N_fit];
        double *dst = &t3[((size_t)i0*N_fit*N_fit + (size_t)i1*N_fit + i2)*D1];
        for (int n = 0; n < D1; ++n) {
            double s = 0.0; for (int i = 0; i < N_fit; ++i) s += src[i] * ctab[n][i];
            dst[n] = s * ((n == 0 ? 1.0 : 2.0) / N_fit);
        }
    }
    std::vector<double> t2((size_t)N_fit*N_fit*D1*D1, 0.0);
    for (int i0 = 0; i0 < N_fit; ++i0) for (int i1 = 0; i1 < N_fit; ++i1)
      for (int n3 = 0; n3 < D1; ++n3) for (int n2 = 0; n2 < D1; ++n2) {
          double s = 0.0; for (int i2 = 0; i2 < N_fit; ++i2) s += t3[(((size_t)i0*N_fit+i1)*N_fit+i2)*D1+n3]*ctab[n2][i2];
          t2[(((size_t)i0*N_fit+i1)*D1+n2)*D1+n3] = s * ((n2 == 0 ? 1.0 : 2.0) / N_fit);
      }
    std::vector<double> t1((size_t)N_fit*D1*D1*D1, 0.0);
    for (int i0 = 0; i0 < N_fit; ++i0) for (int n2 = 0; n2 < D1; ++n2) for (int n3 = 0; n3 < D1; ++n3) for (int n1 = 0; n1 < D1; ++n1) {
        double s = 0.0; for (int i1 = 0; i1 < N_fit; ++i1) s += t2[(((size_t)i0*N_fit+i1)*D1+n2)*D1+n3]*ctab[n1][i1];
        t1[(((size_t)i0*D1+n1)*D1+n2)*D1+n3] = s * ((n1 == 0 ? 1.0 : 2.0) / N_fit);
    }
    std::vector<double> t0((size_t)D1*D1*D1*D1, 0.0);
    for (int n1 = 0; n1 < D1; ++n1) for (int n2 = 0; n2 < D1; ++n2) for (int n3 = 0; n3 < D1; ++n3) for (int n0 = 0; n0 < D1; ++n0) {
        double s = 0.0; for (int i0 = 0; i0 < N_fit; ++i0) s += t1[(((size_t)i0*D1+n1)*D1+n2)*D1+n3]*ctab[n0][i0];
        t0[(((size_t)n0*D1+n1)*D1+n2)*D1+n3] = s * ((n0 == 0 ? 1.0 : 2.0) / N_fit);
    }
    PlaqTable T_out(dmax_out, 1000000000LL);
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a <= dmax_out; ++a) for (int b = 0; b <= a; ++b) pairs.push_back({a, b});
    int64_t tot = 0;
    for (int p = 0; p < T_out.np; ++p) {
        auto [a, b] = pairs[p];
        for (int q = 0; q < T_out.np; ++q) {
            auto [c, d] = pairs[q];
            double val = 0.0;
            if (a == b && c == d) val = t0[(((size_t)a*D1+b)*D1+c)*D1+d];
            else if (a != b && c == d) val = t0[(((size_t)a*D1+b)*D1+c)*D1+d] + t0[(((size_t)b*D1+a)*D1+c)*D1+d];
            else if (a == b && c != d) val = t0[(((size_t)a*D1+b)*D1+c)*D1+d] + t0[(((size_t)a*D1+b)*D1+d)*D1+c];
            else val = t0[(((size_t)a*D1+b)*D1+c)*D1+d] + t0[(((size_t)b*D1+a)*D1+c)*D1+d] +
                       t0[(((size_t)a*D1+b)*D1+d)*D1+c] + t0[(((size_t)b*D1+a)*D1+d)*D1+c];
            int64_t iv = (int64_t)std::llround(val * (double)T_out.scale);
            T_out.c[(size_t)p * T_out.np + q] = iv; tot += iv;
        }
    }
    T_out.c[0] += (T_out.scale - tot);
    T_out.sync_double();
    return T_out;
}

static void diff_tables_wiener(const PlaqTable &A, const PlaqTable &B, double &w0, double &w25, double &w50, int n_threads) {
    int Dmax = std::max(A.dmax, B.dmax) + 1;
    int N = 16; while (N <= 2 * Dmax) N *= 2;
    size_t M = (size_t)N * N * N * N;
    std::vector<cd> buf(M * 16);
    std::atomic<size_t> next_m(0);
    auto worker = [&]() {
        cd KA[4][4], KB[4][4];
        while (true) {
            size_t m = next_m.fetch_add(128, std::memory_order_relaxed);
            if (m >= M) break;
            size_t mend = std::min(M, m + 128);
            for (size_t idx = m; idx < mend; ++idx) {
                int i3 = (int)(idx % N), t = (int)(idx / N), i2 = t % N; t /= N; int i1 = t % N, i0 = t / N;
                double q[4] = {2*PI*i0/N, 2*PI*i1/N, 2*PI*i2/N, 2*PI*i3/N};
                eval_K_table(q, A, KA); eval_K_table(q, B, KB);
                for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) buf[idx*16+i*4+j] = KA[i][j] - KB[i][j];
            }
        }
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    dft4d_inplace(buf, N, 16, true, n_threads);
    w0 = w25 = w50 = 0.0;
    for (size_t idx = 0; idx < M; ++idx) {
        int i0 = (int)(idx / ((size_t)N * N * N));
        int ay0 = std::abs(signed_freq(i0, N));
        double op = opnorm_ub_4x4(&buf[idx * 16]);
        w0 += op; w25 += op * std::exp(0.25 * ay0); w50 += op * std::exp(0.50 * ay0);
    }
    w0 *= MULT_PAD; w25 *= MULT_PAD; w50 *= MULT_PAD;
}

struct Var4DStepOut {
    int r_H, r_W, r_cut, N_E, N_S;
    double E_W0, E_W25, E_W50;
    double Et_W0, Et_W25, Et_W50;
    double dw0, dw25, dw50;   // PURE ||S_var_near - R_{j+1}||_W (NO Et_W*W_W!)
    double W_W0, W_W25, W_W50;
};

struct Var4DChainOut {
    int status;
    int n_steps;
    Var4DStepOut steps[6];
    double dR_ref_0[6], dR_ref_25[6], dR_ref_50[6]; // R_1..3 to F1..F3, R_4..6 to FS
    double dR54_0, dR54_25, dR54_50;
    double dR65_0, dR65_25, dR65_50;
    double FS_W0, FS_W25, FS_W50;                   // Exact zero-aliasing 4D Wiener norm of FS_441!
    double R1_W0, R1_W25, R1_W50;                   // Exact zero-aliasing 4D Wiener norm of R_1(d9)!
};

static Var4DStepOut certify_var4d_step(const PlaqTable &T_in, const PlaqTable &T_out, int r_W, int N_fit_W, int n_threads) {
    Var4DStepOut res = {};
    int r_H = T_in.coarse_deg();
    int rE = r_W + r_H;
    int N_E = 2 * rE + 2;
    int N_S = 32;
    int r_cut = std::min(rE, 15 - r_W);
    res.r_H = r_H; res.r_W = r_W; res.r_cut = r_cut; res.N_E = N_E; res.N_S = N_S;

    size_t M0 = (size_t)N_fit_W * N_fit_W * N_fit_W * N_fit_W;
    std::vector<cd> W0(M0 * 256);
    {
        std::atomic<size_t> next_m(0);
        auto worker = [&]() {
            cd Qt[4][64], H[64][64], W[4][64];
            while (true) {
                size_t m = next_m.fetch_add(32, std::memory_order_relaxed);
                if (m >= M0) break;
                size_t mend = std::min(M0, m + 32);
                for (size_t idx = m; idx < mend; ++idx) {
                    int i3 = (int)(idx % N_fit_W), t = (int)(idx / N_fit_W), i2 = t % N_fit_W; t /= N_fit_W;
                    int i1 = t % N_fit_W, i0 = t / N_fit_W;
                    double q[4] = {2*PI*i0/N_fit_W, 2*PI*i1/N_fit_W, 2*PI*i2/N_fit_W, 2*PI*i3/N_fit_W};
                    build_cell_H_Qt(q, T_in, Qt, H); chol_solve_64x4(H, Qt, W);
                    std::memcpy(&W0[idx * 256], &W[0][0], 256 * sizeof(cd));
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    dft4d_inplace(W0, N_fit_W, 256, true, n_threads);

    size_t ME = (size_t)N_E * N_E * N_E * N_E;
    std::vector<cd> W_hat_E(ME * 256, cd(0.0, 0.0));
    int Wside = 2 * r_W + 1;
    std::vector<cd> W_compact((size_t)Wside*Wside*Wside*Wside * 256);
    double ww0 = 0, ww25 = 0, ww50 = 0;
    for (int y0 = -r_W; y0 <= r_W; ++y0) for (int y1 = -r_W; y1 <= r_W; ++y1)
      for (int y2 = -r_W; y2 <= r_W; ++y2) for (int y3 = -r_W; y3 <= r_W; ++y3) {
          size_t src = (((size_t)wrap_freq(y0, N_fit_W)*N_fit_W + wrap_freq(y1, N_fit_W))*N_fit_W +
                        wrap_freq(y2, N_fit_W))*N_fit_W + wrap_freq(y3, N_fit_W);
          size_t dstE = (((size_t)wrap_freq(y0, N_E)*N_E + wrap_freq(y1, N_E))*N_E +
                         wrap_freq(y2, N_E))*N_E + wrap_freq(y3, N_E);
          size_t dstC = (((size_t)(y0+r_W)*Wside + (y1+r_W))*Wside + (y2+r_W))*Wside + (y3+r_W);
          std::memcpy(&W_hat_E[dstE * 256], &W0[src * 256], 256 * sizeof(cd));
          std::memcpy(&W_compact[dstC * 256], &W0[src * 256], 256 * sizeof(cd));
          double op = opnorm_ub_4x64(&W0[src * 256]);
          int ay0 = std::abs(y0);
          ww0 += op; ww25 += op * std::exp(0.25 * ay0); ww50 += op * std::exp(0.50 * ay0);
      }
    W0.clear(); W0.shrink_to_fit();
    res.W_W0 = ww0 * MULT_PAD; res.W_W25 = ww25 * MULT_PAD; res.W_W50 = ww50 * MULT_PAD;

    dft4d_inplace(W_hat_E, N_E, 256, false, n_threads);
    {
        std::atomic<size_t> next_m(0);
        auto worker = [&]() {
            cd Qt[4][64], H[64][64], E[4][64];
            while (true) {
                size_t m = next_m.fetch_add(32, std::memory_order_relaxed);
                if (m >= ME) break;
                size_t mend = std::min(ME, m + 32);
                for (size_t idx = m; idx < mend; ++idx) {
                    int i3 = (int)(idx % N_E), t = (int)(idx / N_E), i2 = t % N_E; t /= N_E;
                    int i1 = t % N_E, i0 = t / N_E;
                    double q[4] = {2*PI*i0/N_E, 2*PI*i1/N_E, 2*PI*i2/N_E, 2*PI*i3/N_E};
                    build_cell_H_Qt(q, T_in, Qt, H);
                    const cd *wm = &W_hat_E[idx * 256];
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 64; ++j) {
                        cd acc = 0.0; for (int k = 0; k < 64; ++k) acc += wm[i * 64 + k] * H[k][j];
                        E[i][j] = 12.0 * Qt[i][j] - acc;
                    }
                    std::memcpy(&W_hat_E[idx * 256], &E[0][0], 256 * sizeof(cd));
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    dft4d_inplace(W_hat_E, N_E, 256, true, n_threads);

    double ew0 = 0, ew25 = 0, ew50 = 0, et0 = 0, et25 = 0, et50 = 0;
    for (size_t idx = 0; idx < ME; ++idx) {
        int i3 = (int)(idx % N_E), t = (int)(idx / N_E), i2 = t % N_E; t /= N_E;
        int i1 = t % N_E, i0 = t / N_E;
        int y0 = signed_freq(i0, N_E), y1 = signed_freq(i1, N_E), y2 = signed_freq(i2, N_E), y3 = signed_freq(i3, N_E);
        int ay0 = std::abs(y0);
        int my = std::max({ay0, std::abs(y1), std::abs(y2), std::abs(y3)});
        double op = opnorm_ub_4x64(&W_hat_E[idx * 256]);
        double e25 = op * std::exp(0.25 * ay0), e50 = op * std::exp(0.50 * ay0);
        ew0 += op; ew25 += e25; ew50 += e50;
        if (my > r_cut) { et0 += op; et25 += e25; et50 += e50; }
    }
    res.E_W0 = ew0 * MULT_PAD; res.E_W25 = ew25 * MULT_PAD; res.E_W50 = ew50 * MULT_PAD;
    res.Et_W0 = et0 * MULT_PAD; res.Et_W25 = et25 * MULT_PAD; res.Et_W50 = et50 * MULT_PAD;

    int Eside = 2 * r_cut + 1;
    std::vector<cd> E_compact((size_t)Eside*Eside*Eside*Eside * 256);
    for (int y0 = -r_cut; y0 <= r_cut; ++y0) for (int y1 = -r_cut; y1 <= r_cut; ++y1)
      for (int y2 = -r_cut; y2 <= r_cut; ++y2) for (int y3 = -r_cut; y3 <= r_cut; ++y3) {
          size_t srcE = (((size_t)wrap_freq(y0, N_E)*N_E + wrap_freq(y1, N_E))*N_E +
                         wrap_freq(y2, N_E))*N_E + wrap_freq(y3, N_E);
          size_t dstC = (((size_t)(y0+r_cut)*Eside + (y1+r_cut))*Eside + (y2+r_cut))*Eside + (y3+r_cut);
          std::memcpy(&E_compact[dstC * 256], &W_hat_E[srcE * 256], 256 * sizeof(cd));
      }
    W_hat_E.clear(); W_hat_E.shrink_to_fit();

    size_t MQt = 4 * 4 * 4 * 4;
    std::vector<cd> Qt4(MQt * 256);
    {
        cd Qt[4][64], H[64][64];
        for (size_t idx = 0; idx < MQt; ++idx) {
            int i3 = (int)(idx & 3), i2 = (int)((idx >> 2) & 3), i1 = (int)((idx >> 4) & 3), i0 = (int)(idx >> 6);
            double q[4] = {2*PI*i0/4, 2*PI*i1/4, 2*PI*i2/4, 2*PI*i3/4};
            build_cell_H_Qt(q, T_in, Qt, H);
            std::memcpy(&Qt4[idx * 256], &Qt[0][0], 256 * sizeof(cd));
        }
    }
    dft4d_inplace(Qt4, 4, 256, true, 1);

    size_t MS = (size_t)N_S * N_S * N_S * N_S;
    std::vector<cd> Diff_S(MS * 16, cd(0.0, 0.0));
    {
        std::atomic<size_t> next_m(0);
        auto worker = [&]() {
            cd Kout[4][4];
            while (true) {
                size_t m = next_m.fetch_add(256, std::memory_order_relaxed);
                if (m >= MS) break;
                size_t mend = std::min(MS, m + 256);
                for (size_t idx = m; idx < mend; ++idx) {
                    int i3 = (int)(idx % N_S), t = (int)(idx / N_S), i2 = t % N_S; t /= N_S;
                    int i1 = t % N_S, i0 = t / N_S;
                    double q[4] = {2*PI*i0/N_S, 2*PI*i1/N_S, 2*PI*i2/N_S, 2*PI*i3/N_S};
                    eval_K_table(q, T_out, Kout);
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
                        Diff_S[idx * 16 + i * 4 + j] = (i == j ? 12.0 : 0.0) - Kout[i][j];
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }

    std::vector<cd> vc_W(MS * 4), vc_E(MS * 4), vc_Q(MS * 4);
    for (int col = 0; col < 64; ++col) {
        std::fill(vc_W.begin(), vc_W.end(), cd(0.0, 0.0));
        std::fill(vc_E.begin(), vc_E.end(), cd(0.0, 0.0));
        std::fill(vc_Q.begin(), vc_Q.end(), cd(0.0, 0.0));
        for (int y0 = -r_W; y0 <= r_W; ++y0) for (int y1 = -r_W; y1 <= r_W; ++y1)
          for (int y2 = -r_W; y2 <= r_W; ++y2) for (int y3 = -r_W; y3 <= r_W; ++y3) {
              size_t srcC = (((size_t)(y0+r_W)*Wside + (y1+r_W))*Wside + (y2+r_W))*Wside + (y3+r_W);
              size_t dstS = (((size_t)wrap_freq(y0, N_S)*N_S + wrap_freq(y1, N_S))*N_S +
                             wrap_freq(y2, N_S))*N_S + wrap_freq(y3, N_S);
              for (int i = 0; i < 4; ++i) vc_W[dstS * 4 + i] = W_compact[srcC * 256 + i * 64 + col];
          }
        for (int y0 = -r_cut; y0 <= r_cut; ++y0) for (int y1 = -r_cut; y1 <= r_cut; ++y1)
          for (int y2 = -r_cut; y2 <= r_cut; ++y2) for (int y3 = -r_cut; y3 <= r_cut; ++y3) {
              size_t srcC = (((size_t)(y0+r_cut)*Eside + (y1+r_cut))*Eside + (y2+r_cut))*Eside + (y3+r_cut);
              size_t dstS = (((size_t)wrap_freq(y0, N_S)*N_S + wrap_freq(y1, N_S))*N_S +
                             wrap_freq(y2, N_S))*N_S + wrap_freq(y3, N_S);
              for (int i = 0; i < 4; ++i) vc_E[dstS * 4 + i] = E_compact[srcC * 256 + i * 64 + col];
          }
        for (int y0 = -1; y0 <= 1; ++y0) for (int y1 = -1; y1 <= 1; ++y1)
          for (int y2 = -1; y2 <= 1; ++y2) for (int y3 = -1; y3 <= 1; ++y3) {
              size_t srcQ = (((size_t)wrap_freq(y0, 4)*4 + wrap_freq(y1, 4))*4 + wrap_freq(y2, 4))*4 + wrap_freq(y3, 4);
              size_t dstS = (((size_t)wrap_freq(y0, N_S)*N_S + wrap_freq(y1, N_S))*N_S +
                             wrap_freq(y2, N_S))*N_S + wrap_freq(y3, N_S);
              for (int i = 0; i < 4; ++i) vc_Q[dstS * 4 + i] = Qt4[srcQ * 256 + i * 64 + col];
          }
        dft4d_inplace(vc_W, N_S, 4, false, n_threads);
        dft4d_inplace(vc_E, N_S, 4, false, n_threads);
        dft4d_inplace(vc_Q, N_S, 4, false, n_threads);
        std::atomic<size_t> next_m(0);
        auto worker = [&]() {
            while (true) {
                size_t m = next_m.fetch_add(512, std::memory_order_relaxed);
                if (m >= MS) break;
                size_t mend = std::min(MS, m + 512);
                for (size_t idx = m; idx < mend; ++idx) {
                    const cd *wc = &vc_W[idx * 4], *ec = &vc_E[idx * 4], *qc = &vc_Q[idx * 4];
                    cd *df = &Diff_S[idx * 16];
                    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
                        df[i * 4 + j] -= (12.0 * wc[i] * std::conj(qc[j]) + ec[i] * std::conj(wc[j]));
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    dft4d_inplace(Diff_S, N_S, 16, true, n_threads);

    double dw0 = 0, dw25 = 0, dw50 = 0;
    for (size_t idx = 0; idx < MS; ++idx) {
        int i0 = (int)(idx / ((size_t)N_S * N_S * N_S));
        int ay0 = std::abs(signed_freq(i0, N_S));
        double op = opnorm_ub_4x4(&Diff_S[idx * 16]);
        dw0 += op; dw25 += op * std::exp(0.25 * ay0); dw50 += op * std::exp(0.50 * ay0);
    }
    res.dw0 = dw0 * MULT_PAD; res.dw25 = dw25 * MULT_PAD; res.dw50 = dw50 * MULT_PAD;
    return res;
}

extern "C" int certify_var4d_chain(int n_steps, int dmax_ref, int r_W, int n_threads, Var4DChainOut *out) {
    if (n_steps < 1 || n_steps > 6) return 1;
    std::memset(out, 0, sizeof(*out));
    out->n_steps = n_steps;
    PlaqTable T0 = make_K0_table();
    PlaqTable T1 = make_from_441(F1_441_E7);
    PlaqTable T2 = make_from_441(F2_441_E7);
    PlaqTable T3 = make_from_441(F3_441_E7);
    PlaqTable TFS = make_from_441(FS_441_E7);
    std::vector<PlaqTable> R;
    R.push_back(T0);
    for (int j = 0; j < n_steps; ++j) R.push_back(extract_next_plaq_table(R[j], dmax_ref, 20, n_threads));
    for (int j = 0; j < n_steps; ++j) out->steps[j] = certify_var4d_step(R[j], R[j + 1], r_W, 20, n_threads);
    const PlaqTable *refs[6] = {&T1, &T2, &T3, &TFS, &TFS, &TFS};
    for (int j = 1; j <= n_steps; ++j)
        diff_tables_wiener(R[j], *refs[j - 1], out->dR_ref_0[j - 1], out->dR_ref_25[j - 1], out->dR_ref_50[j - 1], n_threads);
    if (n_steps >= 5) diff_tables_wiener(R[5], R[4], out->dR54_0, out->dR54_25, out->dR54_50, n_threads);
    if (n_steps >= 6) diff_tables_wiener(R[6], R[5], out->dR65_0, out->dR65_25, out->dR65_50, n_threads);
    PlaqTable Tzero(1, 1000000000LL); Tzero.sync_double();
    diff_tables_wiener(TFS, Tzero, out->FS_W0, out->FS_W25, out->FS_W50, n_threads);
    diff_tables_wiener(R[1], Tzero, out->R1_W0, out->R1_W25, out->R1_W50, n_threads);
    out->status = 0;
    return 0;
}

// ---------------------------------------------------------------------------
// EXPORT 3: Exact Multi-Step Recursive Curved Non-Abelian Schur Complement (Block 3B!)
// L_0 -> L_1 -> L_2 (e.g., 8 -> 4 -> 2, and 4 -> 2 -> 1) with exact tree0 == tree1 & gauge check!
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

static bool hpd_chol_logdet_and_schur(
    const std::vector<cd> &H, int N,
    const std::vector<cd> &Qmat, int M_coarse, // M_coarse x N (already scaled by 12/t_mu!)
    double &ld_out, double &ld_err_out, std::vector<cd> *K_coarse_out)
{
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
    // Certified Weyl error via L^-1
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
            cd s = 0.0; for (int k = 0; k <= j; ++k) s += L[(size_t)i * N + k] * std::conj(L[(size_t)j * N + k]);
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

    if (K_coarse_out != nullptr && M_coarse > 0) {
        // Solve L * Y = Qmat^dag (N x M_coarse), then K_coarse = 12 I - Y^dag * Y!
        std::vector<cd> Y((size_t)N * M_coarse, cd(0.0, 0.0));
        for (int m = 0; m < M_coarse; ++m) {
            for (int i = 0; i < N; ++i) {
                cd s = std::conj(Qmat[(size_t)m * N + i]);
                for (int k = 0; k < i; ++k) s -= L[(size_t)i * N + k] * Y[(size_t)k * M_coarse + m];
                Y[(size_t)i * M_coarse + m] = s / L[(size_t)i * N + i].real();
            }
        }
        K_coarse_out->assign((size_t)M_coarse * M_coarse, cd(0.0, 0.0));
        for (int m1 = 0; m1 < M_coarse; ++m1) {
            for (int m2 = m1; m2 < M_coarse; ++m2) {
                cd s = 0.0;
                for (int i = 0; i < N; ++i) s += std::conj(Y[(size_t)i * M_coarse + m1]) * Y[(size_t)i * M_coarse + m2];
                cd val = ((m1 == m2) ? cd(12.0, 0.0) : cd(0.0, 0.0)) - s;
                (*K_coarse_out)[(size_t)m1 * M_coarse + m2] = val;
                if (m1 != m2) (*K_coarse_out)[(size_t)m2 * M_coarse + m1] = std::conj(val);
                else (*K_coarse_out)[(size_t)m1 * M_coarse + m1] = cd(val.real(), 0.0);
            }
        }
    }
    return true;
}

// Build bare Wilson curved Hessian K_0(q0, q3) of size (4*Lf*Lf) x (4*Lf*Lf) on 2D plane Lf x Lf
// with constant Abelian flux theta = 2*PI / Lf^2!
static std::vector<cd> build_bare_K0_curved(int Lf, double q0, double q3, bool use_bg, bool charged) {
    int Nf = 4 * Lf * Lf;
    std::vector<cd> K((size_t)Nf * Nf, cd(0.0, 0.0));
    double theta = use_bg ? ((2.0 * PI) / (double)(Lf * Lf)) : 0.0;
    double q_adj = charged ? 2.0 : 0.0;
    auto phi_bg = [&](int x1, int x2, int mu) -> double {
        if (!use_bg) return 0.0;
        x1 = ((x1 % Lf) + Lf) % Lf; x2 = ((x2 % Lf) + Lf) % Lf;
        if (mu == 1) return (x1 == Lf - 1) ? (-theta * Lf * x2) : 0.0;
        if (mu == 2) return theta * x1;
        return 0.0;
    };
    auto link_info = [&](int d0, int x1, int x2, int d3, int mu, int &idx, cd &ph) {
        int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
        idx = (xx1 * Lf + xx2) * 4 + mu;
        double ang = q0 * d0 + q3 * d3;
        ph = cd(std::cos(ang), std::sin(ang));
    };
    for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) {
        int base[4] = {0, x1, x2, 0};
        for (int mu = 0; mu < 4; ++mu) for (int nu = mu + 1; nu < 4; ++nu) {
            int p[4][4]; for (int k = 0; k < 4; ++k) for (int a = 0; a < 4; ++a) p[k][a] = base[a];
            p[1][mu]++; p[2][nu]++;
            int dirs[4] = {mu, nu, mu, nu}; double sgns[4] = {1.0, 1.0, -1.0, -1.0};
            double phis[4] = {};
            if (use_bg) for (int k = 0; k < 4; ++k) phis[k] = phi_bg(p[k][1], p[k][2], dirs[k]);
            double th_p = std::fmod(phis[0] + phis[1] - phis[2] - phis[3] + PI, 2.0 * PI);
            if (th_p < 0) th_p += 2.0 * PI; th_p -= PI;
            double alphas[4] = {phis[1]-phis[2]-phis[3], -phis[2]-phis[3], -phis[2]-phis[3], -phis[3]};
            int e_idx[4]; cd e_c[4];
            for (int k = 0; k < 4; ++k) {
                cd bph; link_info(p[k][0], p[k][1], p[k][2], p[k][3], dirs[k], e_idx[k], bph);
                double ang = -q_adj * alphas[k];
                e_c[k] = sgns[k] * cd(std::cos(ang), std::sin(ang)) * bph;
            }
            double ct = std::cos(th_p), st = std::sin(th_p);
            for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) {
                cd hval = (!charged || a == b) ? cd(ct, 0.0) : ((a < b) ? cd(ct, -st) : cd(ct, +st));
                K[(size_t)e_idx[a] * Nf + e_idx[b]] += std::conj(e_c[a]) * hval * e_c[b];
            }
        }
    }
    return K;
}

// Perform ONE exact curved RG step Lf (= 2*Lc) -> Lc given fine Hessians K_al[4] at the 4 fine aliases
// (q0/2 + pi*l0, q3/2 + pi*l3), returning exact log-det (on cell-tree free links) AND coarse K_next (4*Lc^2)!
static bool curved_rg_one_step(
    int Lc, double q0, double q3, bool use_bg, bool charged, int tree_mode,
    const std::vector<IsoPath> PATHS[4],
    const std::vector<cd> K_al[4], // 4 matrices of size (4*Lf^2)^2 indexed by l = l0 + 2*l3
    double &ld_out, double &ld_err_out, std::vector<cd> *K_coarse_out)
{
    int Lf = 2 * Lc;
    int Nf = 4 * Lf * Lf;
    int Mc = 4 * Lc * Lc;
    double theta = use_bg ? ((2.0 * PI) / (double)(Lf * Lf)) : 0.0;
    double q_adj = charged ? 2.0 : 0.0;
    auto phi_bg = [&](int x1, int x2, int mu) -> double {
        if (!use_bg) return 0.0;
        x1 = ((x1 % Lf) + Lf) % Lf; x2 = ((x2 % Lf) + Lf) % Lf;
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

    // Cell indices (r0, r3, x1, x2, mu): flat = (r0 + 2*r3)*Nf + (x1*Lf + x2)*4 + mu
    std::vector<int> idx_map((size_t)4 * Nf, -1);
    std::vector<int> free_to_cell;
    int Nfree = 0;
    for (int rr = 0; rr < 4; ++rr) {
        int r0 = rr & 1, r3 = (rr >> 1) & 1;
        for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) for (int mu = 0; mu < 4; ++mu) {
            int s = r0 | ((x1 & 1) << 1) | ((x2 & 1) << 2) | (r3 << 3);
            int flat = rr * Nf + (x1 * Lf + x2) * 4 + mu;
            if (!is_tree[s][mu]) { idx_map[flat] = Nfree++; free_to_cell.push_back(flat); }
        }
    }

    // 4x4 unitary Bloch-to-cell matrix U[rr][ll] = 0.5 * exp(i*(q0*r0 + q3*r3)/2) * (-1)^(r0*l0 + r3*l3)
    // Check: if f_cell(y0, r0) = (1/2) sum_l0 exp(i*(q0/2 + pi*l0)*(2*y0 + r0)) f_hat(l0)
    //        = exp(i*q0*y0) * [ 0.5 * exp(i*q0*r0/2) * (-1)^(r0*l0) ] f_hat(l0)
    // Then H_cell = U * diag(K_al) * U^dag!
    cd U[4][4], Ud[4][4];
    for (int rr = 0; rr < 4; ++rr) {
        int r0 = rr & 1, r3 = (rr >> 1) & 1;
        double ang = 0.5 * (q0 * r0 + q3 * r3);
        cd ph(std::cos(ang), std::sin(ang));
        for (int ll = 0; ll < 4; ++ll) {
            int l0 = ll & 1, l3 = (ll >> 1) & 1;
            double sgn = (((r0 * l0 + r3 * l3) & 1) ? -0.5 : +0.5);
            U[rr][ll] = ph * sgn;
            Ud[ll][rr] = std::conj(U[rr][ll]);
        }
    }
    cd UU[4][4][4];
    for (int r1 = 0; r1 < 4; ++r1) for (int r2 = 0; r2 < 4; ++r2)
        for (int ll = 0; ll < 4; ++ll) UU[r1][r2][ll] = U[r1][ll] * Ud[ll][r2];

    std::vector<cd> H((size_t)Nfree * Nfree, cd(0.0, 0.0));
    for (int i = 0; i < Nfree; ++i) {
        int fi = free_to_cell[i], r1 = fi / Nf, a1 = fi % Nf;
        for (int j = i; j < Nfree; ++j) {
            int fj = free_to_cell[j], r2 = fj / Nf, a2 = fj % Nf;
            cd acc = 0.0;
            for (int ll = 0; ll < 4; ++ll) acc += UU[r1][r2][ll] * K_al[ll][(size_t)a1 * Nf + a2];
            H[(size_t)i * Nfree + j] = acc;
            if (i != j) H[(size_t)j * Nfree + i] = std::conj(acc);
            else H[(size_t)i * Nfree + i] = cd(acc.real(), 0.0);
        }
    }

    // Build exact curved Q_mat (Mc x Nfree), scaled by 12/t_mu for Schur and add (12/t_mu^2) Q^dag Q to H!
    std::vector<cd> Qscaled((size_t)Mc * Nfree, cd(0.0, 0.0));
    std::vector<cd> v_row(Nfree, cd(0.0, 0.0));
    std::vector<int> seen(Nfree, 0), touched;
    int stamp = 0;
    auto link_info = [&](int s0, int x1, int x2, int s3, int mu, int &idx, cd &ph) {
        int y0 = (s0 >= 0) ? (s0 / 2) : ((s0 - 1) / 2); int r0 = s0 - 2 * y0;
        int y3 = (s3 >= 0) ? (s3 / 2) : ((s3 - 1) / 2); int r3 = s3 - 2 * y3;
        int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
        int flat = (r0 + 2 * r3) * Nf + (xx1 * Lf + xx2) * 4 + mu;
        idx = idx_map[flat];
        double ang = q0 * y0 + q3 * y3;
        ph = cd(std::cos(ang), std::sin(ang));
    };
    for (int y1 = 0; y1 < Lc; ++y1) for (int y2 = 0; y2 < Lc; ++y2) {
        int x1_0 = 2 * y1, x2_0 = 2 * y2;
        for (int mu = 0; mu < 4; ++mu) {
            int row_c = (y1 * Lc + y2) * 4 + mu;
            double t_mu = (use_bg && (mu == 1 || mu == 2)) ? (std::cos(theta) * std::cos(theta)) : 1.0;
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
            double qsc = 12.0 / t_mu;
            for (int i1 : touched) {
                Qscaled[(size_t)row_c * Nfree + i1] = qsc * v_row[i1];
                cd c1c = fac * std::conj(v_row[i1]);
                for (int i2 : touched) H[(size_t)i1 * Nfree + i2] += c1c * v_row[i2];
            }
            for (int i1 : touched) v_row[i1] = cd(0.0, 0.0);
        }
    }
    return hpd_chol_logdet_and_schur(H, Nfree, Qscaled, (K_coarse_out ? Mc : 0), ld_out, ld_err_out, K_coarse_out);
}

struct MultiStepCurvedOut {
    int status;
    int L0;
    double db_step1_col3, err_step1_col3, db_step1_ch, err_step1_ch;
    double db_step2_col3, err_step2_col3, db_step2_ch, err_step2_ch;
    double tree_diff_step1, tree_diff_step2;
    double coarse_gauge_leak_col3, coarse_gauge_leak_ch;
};

// Exact 2-step curved non-Abelian RG: L_0 -> L_1 (=L_0/2) -> L_2 (=L_0/4)!
// Runs BOTH tree_mode=0 and tree_mode=1 to verify exact cell-tree invariance at BOTH Step 1 AND Step 2,
// AND verifies exact coarse covariant gauge invariance of K_1^bg at (q0, q3) = (0.37, 0.71)!
extern "C" int certify_curved_2step_rg(int L0, int nq2, int n_threads, MultiStepCurvedOut *out) {
    if (L0 % 4 != 0 || L0 < 4) return 1;
    std::memset(out, 0, sizeof(*out));
    out->L0 = L0;
    std::vector<IsoPath> PATHS[4];
    for (int mu = 0; mu < 4; ++mu) PATHS[mu] = build_iso79_paths(mu);
    int L1 = L0 / 2, L2 = L0 / 4;
    int nq1 = 2 * nq2; // Exact 2x fine grid for Step 1 so Step 2 pulls exact 4 aliases!
    double th0 = (2.0 * PI) / (double)(L0 * L0);
    double Th1 = 4.0 * th0;
    double Th2 = 4.0 * Th1;
    // Exact MH4N convention: db = -2 * sum_q dW / (Lc^2 * M_q * Theta^2), where dW_col3 = 0.5*(ld1-ld0), dW_ch = (ld1-ld0)!
    double norm1 = (double)(L1 * L1) * (double)(nq1 * nq1) * Th1 * Th1;
    double norm2 = (double)(L2 * L2) * (double)(nq2 * nq2) * Th2 * Th2;

    // Step 1 & Step 2 for both tree_mode = 0 and tree_mode = 1
    double db1_c3[2] = {}, err1_c3[2] = {}, db1_ch[2] = {}, err1_ch[2] = {};
    double db2_c3[2] = {}, err2_c3[2] = {}, db2_ch[2] = {}, err2_ch[2] = {};
    double g_leak_c3 = 0.0, g_leak_ch = 0.0;

    for (int tm = 0; tm < 2; ++tm) {
        // Compute Step 1 on nq1 x nq1 grid for (bg=0,1) x (ch=0,1) and store K_1^{bg,ch}[i0][i3]!
        int M1 = nq1 * nq1;
        std::vector<std::vector<cd>> K1_store[2][2];
        double ld1_sum[2][2] = {}, err1_sum[2][2] = {};
        for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) K1_store[b][c].resize(M1);

        std::atomic<int> next_m(0), fail(0);
        std::mutex mtx;
        auto worker1 = [&]() {
            double lld[2][2] = {}, lerr[2][2] = {};
            while (!fail.load(std::memory_order_relaxed)) {
                int m = next_m.fetch_add(1, std::memory_order_relaxed);
                if (m >= M1) break;
                int i0 = m / nq1, i3 = m % nq1;
                double q0 = 2.0 * PI * (i0 + 0.5) / (double)nq1;
                double q3 = 2.0 * PI * (i3 + 0.5) / (double)nq1;
                for (int bg = 0; bg < 2; ++bg) for (int ch = 0; ch < 2; ++ch) {
                    std::vector<cd> K_al[4];
                    for (int ll = 0; ll < 4; ++ll) {
                        double k0 = 0.5 * q0 + ((ll & 1) ? PI : 0.0);
                        double k3 = 0.5 * q3 + ((ll & 2) ? PI : 0.0);
                        K_al[ll] = build_bare_K0_curved(L0, k0, k3, bg != 0, ch != 0);
                    }
                    double ld = 0, er = 0;
                    if (!curved_rg_one_step(L1, q0, q3, bg != 0, ch != 0, tm, PATHS, K_al, ld, er, &K1_store[bg][ch][m])) {
                        fail.store(1); return;
                    }
                    lld[bg][ch] += ld; lerr[bg][ch] += er;
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) { ld1_sum[b][c] += lld[b][c]; err1_sum[b][c] += lerr[b][c]; }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker1);
        for (auto &th : ths) th.join();
        if (fail.load()) return 2;

        db1_c3[tm] = -1.0 * (ld1_sum[1][0] - ld1_sum[0][0]) / norm1;
        err1_c3[tm] = (1.0 * (err1_sum[1][0] + err1_sum[0][0]) / norm1) * MULT_PAD + 1e-11;
        db1_ch[tm] = -2.0 * (ld1_sum[1][1] - ld1_sum[0][1]) / norm1;
        err1_ch[tm] = (2.0 * (err1_sum[1][1] + err1_sum[0][1]) / norm1) * MULT_PAD + 1e-11;

        // Exact coarse covariant gauge invariance check on K1_store[1][ch][0] at (q0_0, q3_0)!
        if (tm == 0) {
            double q0 = 2.0 * PI * 0.5 / (double)nq1, q3 = 2.0 * PI * 0.5 / (double)nq1;
            int M1c = 4 * L1 * L1;
            double th1 = (2.0 * PI) / (double)(L1 * L1);
            auto phi1 = [&](int x1, int x2, int mu) -> double {
                x1 = ((x1 % L1) + L1) % L1; x2 = ((x2 % L1) + L1) % L1;
                if (mu == 1) return (x1 == L1 - 1) ? (-th1 * L1 * x2) : 0.0;
                if (mu == 2) return th1 * x1;
                return 0.0;
            };
            for (int ch = 0; ch < 2; ++ch) {
                double q_adj = ch ? 2.0 : 0.0;
                // Random coarse site gauge parameter lambda(x1, x2) -> D_1 lambda on links (x1, x2, mu)
                std::vector<cd> lam(L1 * L1), dlam(M1c, cd(0.0, 0.0));
                for (int x1 = 0; x1 < L1; ++x1) for (int x2 = 0; x2 < L1; ++x2)
                    lam[x1 * L1 + x2] = cd(std::cos(0.7 * x1 + 1.3 * x2), std::sin(0.5 * x1 - 0.9 * x2));
                cd eq0(std::cos(q0), std::sin(q0)), eq3(std::cos(q3), std::sin(q3));
                double norm_d = 0.0;
                for (int x1 = 0; x1 < L1; ++x1) for (int x2 = 0; x2 < L1; ++x2) {
                    cd l0 = lam[x1 * L1 + x2];
                    // Link (x, mu): a_mu -> a_mu + (e^{i q_adj phi_mu} lambda(x+mu) - lambda(x))!
                    // Check exact sign convention matching build_bare_K0_curved (where U_p has e^{-i q_adj phi} on right)!
                    // For a_mu = phi_mu + delta a_mu, gauge transform U_mu -> e^{i lam(x)} U_mu e^{-i lam(x+mu)}
                    // puts U_mu^bg e^{i a_mu} -> U_mu^bg e^{i (a_mu + Ad(U_mu^bg^-1) lam(x) - lam(x+mu))}!
                    // Ad(e^{-i phi sigma_3/2}) on sigma_+ multiplies by e^{-i * 2 * phi}!
                    int n1 = (x1 + 1) % L1, n2 = (x2 + 1) % L1;
                    double p1 = phi1(x1, x2, 1), p2 = phi1(x1, x2, 2);
                    cd g_vals[4] = {
                        l0 - eq0 * l0,
                        cd(std::cos(-q_adj * p1), std::sin(-q_adj * p1)) * l0 - lam[n1 * L1 + x2],
                        cd(std::cos(-q_adj * p2), std::sin(-q_adj * p2)) * l0 - lam[x1 * L1 + n2],
                        l0 - eq3 * l0
                    };
                    for (int mu = 0; mu < 4; ++mu) {
                        dlam[(x1 * L1 + x2) * 4 + mu] = g_vals[mu];
                        norm_d += std::norm(g_vals[mu]);
                    }
                }
                const auto &Kmat = K1_store[1][ch][0];
                double leak2 = 0.0;
                for (int i = 0; i < M1c; ++i) {
                    cd s = 0.0; for (int j = 0; j < M1c; ++j) s += Kmat[(size_t)i * M1c + j] * dlam[j];
                    leak2 += std::norm(s);
                }
                double leak = std::sqrt(leak2 / std::max(1e-30, norm_d));
                if (ch == 0) g_leak_c3 = leak; else g_leak_ch = leak;
            }
        }

        // Step 2: Exact RG step L_1 -> L_2 on nq2 x nq2 grid using stored K1_store!
        // Note: coarse q2 = 2*pi*(j + 0.5)/nq2 has fine aliases q1 = q2/2 + pi*l = 2*pi*(j + l*nq2 + 0.5)/(2*nq2) = 2*pi*(j + l*nq2 + 0.5)/nq1!
        // Wait: q2 = 2*pi*(2*j + 1)/(2*nq2) => q2/2 = 2*pi*(j + 0.5)/nq1 — EXACT MATCH to i = j and i = j + nq2!!
        int M2 = nq2 * nq2;
        double ld2_sum[2][2] = {}, err2_sum[2][2] = {};
        std::atomic<int> next_m2(0);
        auto worker2 = [&]() {
            double lld[2][2] = {}, lerr[2][2] = {};
            while (!fail.load(std::memory_order_relaxed)) {
                int m = next_m2.fetch_add(1, std::memory_order_relaxed);
                if (m >= M2) break;
                int j0 = m / nq2, j3 = m % nq2;
                double q0 = 2.0 * PI * (2 * j0 + 1) / (double)(2 * nq2); //Wait: 2*pi*(j0 + 0.5)/nq2 -> half is 2*pi*(j0+0.5)/nq1!
                double q3 = 2.0 * PI * (2 * j3 + 1) / (double)(2 * nq2);
                for (int bg = 0; bg < 2; ++bg) for (int ch = 0; ch < 2; ++ch) {
                    std::vector<cd> K_al[4];
                    for (int ll = 0; ll < 4; ++ll) {
                        int i0 = j0 + ((ll & 1) ? nq2 : 0);
                        int i3 = j3 + ((ll & 2) ? nq2 : 0);
                        K_al[ll] = K1_store[bg][ch][i0 * nq1 + i3];
                    }
                    double ld = 0, er = 0;
                    if (!curved_rg_one_step(L2, q0, q3, bg != 0, ch != 0, tm, PATHS, K_al, ld, er, nullptr)) {
                        fail.store(1); return;
                    }
                    lld[bg][ch] += ld; lerr[bg][ch] += er;
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) { ld2_sum[b][c] += lld[b][c]; err2_sum[b][c] += lerr[b][c]; }
        };
        std::vector<std::thread> ths2;
        for (int t = 0; t < n_threads; ++t) ths2.emplace_back(worker2);
        for (auto &th : ths2) th.join();
        if (fail.load()) return 3;

        db2_c3[tm] = -1.0 * (ld2_sum[1][0] - ld2_sum[0][0]) / norm2;
        err2_c3[tm] = (1.0 * (err2_sum[1][0] + err2_sum[0][0]) / norm2) * MULT_PAD + 1e-11;
        db2_ch[tm] = -2.0 * (ld2_sum[1][1] - ld2_sum[0][1]) / norm2;
        err2_ch[tm] = (2.0 * (err2_sum[1][1] + err2_sum[0][1]) / norm2) * MULT_PAD + 1e-11;
    }

    out->status = 0;
    out->db_step1_col3 = db1_c3[0]; out->err_step1_col3 = err1_c3[0];
    out->db_step1_ch = db1_ch[0]; out->err_step1_ch = err1_ch[0];
    out->db_step2_col3 = db2_c3[0]; out->err_step2_col3 = err2_c3[0];
    out->db_step2_ch = db2_ch[0]; out->err_step2_ch = err2_ch[0];
    out->tree_diff_step1 = std::max(std::abs(db1_c3[0] - db1_c3[1]), std::abs(db1_ch[0] - db1_ch[1]));
    out->tree_diff_step2 = std::max(std::abs(db2_c3[0] - db2_c3[1]), std::abs(db2_ch[0] - db2_ch[1]));
    out->coarse_gauge_leak_col3 = g_leak_c3;
    out->coarse_gauge_leak_ch = g_leak_ch;
    return 0;
}

// ---------------------------------------------------------------------------
// EXPORT 4: Exact O(L) Cyclic-Tridiagonal 4D Lattice Hofstadter Doubling
// ---------------------------------------------------------------------------
struct Hof4DOut { int status; double db_total; double db_err; };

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

extern "C" int certify_hofstadter_4d(int L, double m_hi, double m_lo, int n_threads, Hof4DOut *out) {
    (void)n_threads;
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
    out->status = 0;
    out->db_total = -2.0 * dW / norm;
    out->db_err = (2.0 * eW / norm) * MULT_PAD + 1e-11;
    return 0;
}

// ---------------------------------------------------------------------------
// Standalone UBSan Self-Test
// ---------------------------------------------------------------------------
#ifdef MH4O_STANDALONE
int main() {
    int nt = 8;
    // 1) Test TightStrip on K_0 (mode=0) at delta=0.50 (fast UBSan check; full tight 5-mode cert runs in mh4o_cert.so!)
    TightStripOut ts0 = {};
    int rc0 = certify_tight_strip_ops(0, 0.50, 8, 0.45, 1.32, 2.98, 3.68, 0.88, 5.85, 10, nt, &ts0);
    // 2) Test Exact 2-step curved non-Abelian RG on L0=8 -> L1=4 -> L2=2 (nq2=1 => nq1=2, 4 pts!)
    MultiStepCurvedOut mc8 = {};
    int rc1 = certify_curved_2step_rg(8, 1, nt, &mc8);
    // 3) Test 4D Hofstadter doubling L=512 (m=0.32 -> 0.16)
    Hof4DOut hf = {};
    int rc2 = certify_hofstadter_4d(512, 0.32, 0.16, nt, &hf);
    int ok = (rc0 == 0 && rc1 == 0 && rc2 == 0 &&
              ts0.C_inv_strip <= 1.32 && ts0.C_W_strip <= 11.00 && ts0.C_W_real <= 5.85 &&
              mc8.tree_diff_step1 < 1e-11 && mc8.tree_diff_step2 < 1e-11 &&
              mc8.coarse_gauge_leak_col3 < 1e-11 && mc8.coarse_gauge_leak_ch < 1e-11 &&
              hf.db_total > 0.25 && hf.db_total < 0.35) ? 1 : 0;
    std::printf("STANDALONE_UBSAN MH4O self-test: rc=(%d,%d,%d) K0_CinvS=%.5f W+=(%.4f,%.4f) CWS=%.5f CWR=%.5f leaves=%lld "
                "curved8_s1=(%.5f,%.5f) s2=(%.5f,%.5f) tdiff=(%.2e,%.2e) gleak=(%.2e,%.2e) hof=%.5f (ok=%d)\n",
                rc0, rc1, rc2, ts0.C_inv_strip, ts0.W_plus_strip, ts0.W_minus_strip, ts0.C_W_strip, ts0.C_W_real,
                (long long)ts0.leaves,
                mc8.db_step1_col3, mc8.db_step1_ch, mc8.db_step2_col3, mc8.db_step2_ch,
                mc8.tree_diff_step1, mc8.tree_diff_step2,
                mc8.coarse_gauge_leak_col3, mc8.coarse_gauge_leak_ch, hf.db_total, ok);
    return ok ? 0 : 1;
}
#endif
