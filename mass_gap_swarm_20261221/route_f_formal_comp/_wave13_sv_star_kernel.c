/*
 * _wave13_sv_star_kernel.c
 *
 * High-speed C kernel for the Wave 13 Nonlinear Spectral Gap & W2 Contraction Probe
 * of Route B's 21-dimensional Even-Star Manifold S_v = G^8 / G_v (K_{2,2,2,2}, 24 edges)
 * across 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2.
 *
 * Uses Apple Accelerate BLAS (cblas_dsyrk / cblas_dgemm) for exact, zero-warning
 * accumulation of covariance matrices B, exact pair-metric Dirichlet matrices A
 * (with exact analytical gradients projected via L_{K_{2,2,2,2}}^+), and lag-1 heat-bath
 * cross-covariance matrices C_lag1, PLUS exact g_pair-preconditioned MALA on SU(2)^8/SU(2)_v!
 *
 * Strictly confined to route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <Accelerate/Accelerate.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ============================================================================
 * Fast SplitMix64 + xoshiro256** PRNG
 * ============================================================================ */
typedef struct {
    uint64_t s[4];
    int has_gauss;
    double gauss_spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0;
    r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline double rng_uniform(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_uniform_pos(rng_t *r) {
    double u = rng_uniform(r);
    return (u < 1e-16) ? 1e-16 : u;
}

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) {
        r->has_gauss = 0;
        return r->gauss_spare;
    }
    double u1 = rng_uniform_pos(r);
    double u2 = rng_uniform(r);
    double rad = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

/* ============================================================================
 * Exact K_{2,2,2,2} Graph Topology (8 spokes, 24 edges, 4 opposite pairs)
 * ============================================================================ */
static const int PAIRS[24][2] = {
    {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7},
    {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}, {1, 7},
    {2, 4}, {2, 5}, {2, 6}, {2, 7},
    {3, 4}, {3, 5}, {3, 6}, {3, 7},
    {4, 6}, {4, 7}, {5, 6}, {5, 7}
};

static const int OPP_PAIRS[4][2] = {
    {0, 1}, {2, 3}, {4, 5}, {6, 7}
};

/* Adjacency table: for each spoke a in 0..7, 6 incident edges (nbr, edge_idx, sgn)
 * sgn = +1 means a == PAIRS[edge_idx][0], sgn = -1 means a == PAIRS[edge_idx][1] */
static int NBR_SPOKE[8][6];
static int NBR_EDGE[8][6];
static int NBR_SGN[8][6];
static int TOPO_INIT = 0;

static void init_topo(void) {
    if (TOPO_INIT) return;
    int deg[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        NBR_SPOKE[a][deg[a]] = b;
        NBR_EDGE[a][deg[a]] = q;
        NBR_SGN[a][deg[a]] = 1;
        deg[a]++;
        NBR_SPOKE[b][deg[b]] = a;
        NBR_EDGE[b][deg[b]] = q;
        NBR_SGN[b][deg[b]] = -1;
        deg[b]++;
    }
    TOPO_INIT = 1;
}

/* ============================================================================
 * Quaternion Utilities for SU(2)
 * ============================================================================ */
static inline void qmul(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    out[1] = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    out[2] = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    out[3] = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
}

static inline void qmul_conj_r(const double a[4], const double b[4], double out[4]) {
    /* a * b^\dagger */
    out[0] =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    out[1] = -a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    out[2] = -a[0]*b[2] + a[1]*b[3] + a[2]*b[0] - a[3]*b[1];
    out[3] = -a[0]*b[3] - a[1]*b[2] + a[2]*b[1] + a[3]*b[0];
}

static inline void qmul_conj_l(const double a[4], const double b[4], double out[4]) {
    /* a^\dagger * b */
    out[0] = a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    out[1] = a[0]*b[1] - a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    out[2] = a[0]*b[2] + a[1]*b[3] - a[2]*b[0] - a[3]*b[1];
    out[3] = a[0]*b[3] - a[1]*b[2] + a[2]*b[1] - a[3]*b[0];
}

static inline void qexp_im(const double v[3], double out[4]) {
    double n = sqrt(v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
    double s;
    if (n > 1e-7) {
        out[0] = cos(n);
        s = sin(n) / n;
    } else {
        double n2 = n * n;
        out[0] = 1.0 - 0.5 * n2 + (1.0 / 24.0) * n2 * n2;
        s = 1.0 - (1.0 / 6.0) * n2 + (1.0 / 120.0) * n2 * n2;
    }
    out[1] = s * v[0];
    out[2] = s * v[1];
    out[3] = s * v[2];
}

static inline void qnorm(double q[4]) {
    double n = sqrt(q[0]*q[0] + q[1]*q[1] + q[2]*q[2] + q[3]*q[3]);
    double inv = 1.0 / n;
    q[0] *= inv; q[1] *= inv; q[2] *= inv; q[3] *= inv;
}

static inline void qrand_haar(rng_t *r, double q[4]) {
    q[0] = rng_normal(r);
    q[1] = rng_normal(r);
    q[2] = rng_normal(r);
    q[3] = rng_normal(r);
    qnorm(q);
}

/* Exact Hybrid Creutz (kappa < 1.2) + Kennedy-Pendleton (kappa >= 1.2) SU(2) heat-bath:
 * sample X ~ exp(kappa * X_0) on S^3 (uniform > 65% acceptance for ALL kappa >= 0!). */
static void sample_su2_hb(rng_t *r, double kappa, double X[4]) {
    if (kappa < 1e-7) {
        qrand_haar(r, X);
        return;
    }
    double x0;
    if (kappa < 1.2) {
        /* Exact Creutz rejection sampler: p(x0) \propto sqrt(1 - x0^2) * exp(kappa * x0) */
        double em = exp(-kappa);
        double ep = exp(kappa);
        double span = ep - em;
        for (;;) {
            double u = rng_uniform(r);
            x0 = log(em + u * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 > 1.0)  x0 = 1.0;
            double v = rng_uniform(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_uniform_pos(r);
            double r2 = rng_uniform_pos(r);
            double r3 = 2.0 * M_PI * rng_uniform(r);
            double c3 = cos(r3);
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_uniform(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    double sc = rad / vn;
    X[0] = x0;
    X[1] = sc * v1;
    X[2] = sc * v2;
    X[3] = sc * v3;
}

/* Exact Best-Fisher (1979) von Mises sampler: sample theta ~ exp(kappa * cos(theta)) */
static double sample_von_mises(rng_t *r, double kappa) {
    if (kappa < 1e-6) {
        return (2.0 * rng_uniform(r) - 1.0) * M_PI;
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(r);
        double z = cos(M_PI * u1);
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_uniform_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double u3 = rng_uniform(r);
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (u3 > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

/* Accurate log(I_0(x)) for all x >= 0 (Abramowitz & Stegun 9.8.1 / 9.8.2, < 2e-7 rel error) */
static double log_bessel_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75);
        y *= y;
        double i0 = 1.0 + y * (3.5156229 + y * (3.0899424 + y * (1.2067492
                    + y * (0.2659732 + y * (0.0360768 + y * 0.0045813)))));
        return log(i0);
    } else {
        double y = 3.75 / ax;
        double p = 0.39894228 + y * (0.01328592 + y * (0.00225319
                   + y * (-0.00157565 + y * (0.00916281 + y * (-0.02057706
                   + y * (0.02635537 + y * (-0.01647633 + y * 0.00392377)))))));
        return ax - 0.5 * log(ax) + log(p);
    }
}

/* ============================================================================
 * Exact L_{K_{2,2,2,2}}^+ Square-Root Transform:
 * Given gauge-invariant spoke gradient g[8][d] (sum_a g[a] == 0),
 * fills Gtilde[8*d] such that <Gtilde(f), Gtilde(h)> == <g(f), L^+ g(h)>!
 * ============================================================================ */
static inline void transform_grad_su2(const double g[8][3], double out[24]) {
    const double inv_s12 = 0.28867513459481288225; /* 1 / sqrt(12) */
    const double inv_s16 = 0.25;                   /* 1 / sqrt(16) */
    for (int k = 0; k < 4; k++) {
        int a = 2 * k, b = 2 * k + 1;
        for (int c = 0; c < 3; c++) {
            out[3 * k + c]      = (g[a][c] - g[b][c]) * inv_s12;
            out[12 + 3 * k + c] = (g[a][c] + g[b][c]) * inv_s16;
        }
    }
}

static inline void transform_grad_u1(const double g[8], double out[8]) {
    const double inv_s12 = 0.28867513459481288225;
    const double inv_s16 = 0.25;
    for (int k = 0; k < 4; k++) {
        int a = 2 * k, b = 2 * k + 1;
        out[k]     = (g[a] - g[b]) * inv_s12;
        out[4 + k] = (g[a] + g[b]) * inv_s16;
    }
}

/* ============================================================================
 * SU(2) 200-Observable Nonlinear Ritz Basis + Exact Analytical Gradients
 *   0..95:   24 edge linear coords (X_q)_0..3  [M_lin = 96]
 *   96..111: 4 opposite-spoke linear coords (X_{2k,2k+1})_0..3
 *   112..135: 24 edge spin-1 adjoint chars 4*(X_q)_0^2 - 1
 *   136..159: 24 edge smooth cluster indicators tanh(2.5*(X_q)_0)
 *   160..183: 24 pin-aligned smooth cluster indicators tanh(2.5*<W_q, X_q>)
 *   184..191: 8 spoke-action collective flip indicators tanh(1.5*E_a)
 *   192..195: 4 opposite-spoke spin-1 adjoint chars 4*(X_{2k,2k+1})_0^2 - 1
 *   196:      global action squared (S_tot / 24)^2
 *   197..199: 3 cross-axis quadratic products (E0+E1)*(E2+E3)/144, etc.
 * ============================================================================ */
#define M_SU2 200
#define M_SU2_LIN 96

/* Helper: Im(Ua^\dagger * e_c * Ub) for c=0..3, stored in g_im[4][3] */
static inline void pair_grad_im_su2(const double Ua[4], const double Ub[4], double g_im[4][3]) {
    /* Let Uac = Ua^\dagger = (a0, -a1, -a2, -a3).
     * For c=0: Uac * Ub (imag part)
     * For c=1: Uac * (i * Ub) where i*Ub = (-b1, b0, -b3, b2)
     * For c=2: Uac * (j * Ub) where j*Ub = (-b2, b3, b0, -b1)
     * For c=3: Uac * (k * Ub) where k*Ub = (-b3, -b2, b1, b0) */
    double tmp[4];
    qmul_conj_l(Ua, Ub, tmp);
    g_im[0][0] = tmp[1]; g_im[0][1] = tmp[2]; g_im[0][2] = tmp[3];

    double iUb[4] = {-Ub[1], Ub[0], -Ub[3], Ub[2]};
    qmul_conj_l(Ua, iUb, tmp);
    g_im[1][0] = tmp[1]; g_im[1][1] = tmp[2]; g_im[1][2] = tmp[3];

    double jUb[4] = {-Ub[2], Ub[3], Ub[0], -Ub[1]};
    qmul_conj_l(Ua, jUb, tmp);
    g_im[2][0] = tmp[1]; g_im[2][1] = tmp[2]; g_im[2][2] = tmp[3];

    double kUb[4] = {-Ub[3], -Ub[2], Ub[1], Ub[0]};
    qmul_conj_l(Ua, kUb, tmp);
    g_im[3][0] = tmp[1]; g_im[3][1] = tmp[2]; g_im[3][2] = tmp[3];
}

static void eval_basis_su2(
    const double U[8][4],
    const double W[24][4],
    int need_grad,
    double f[M_SU2],
    double Gtilde[M_SU2][24] /* row-major: row i has length 24 */
) {
    double X[24][4];
    double Xopp[4][4];
    double dotW[24];
    double E_spoke[8] = {0};
    double S_tot = 0.0;

    double edge_gim[24][4][3];
    double edge_gw[24][3];
    double opp_gim[4][4][3];
    double grad_E[8][8][3];
    double grad_S[8][3];

    if (need_grad) {
        memset(grad_E, 0, sizeof(grad_E));
        memset(grad_S, 0, sizeof(grad_S));
    }

    /* 0..95: 24 edge linear coords + cache dotW, E_spoke, S_tot */
    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        qmul_conj_r(U[a], U[b], X[q]);
        double dw = W[q][0]*X[q][0] + W[q][1]*X[q][1] + W[q][2]*X[q][2] + W[q][3]*X[q][3];
        dotW[q] = dw;
        E_spoke[a] += dw;
        E_spoke[b] += dw;
        S_tot += dw;

        for (int c = 0; c < 4; c++) {
            f[4 * q + c] = X[q][c];
        }
        if (need_grad) {
            pair_grad_im_su2(U[a], U[b], edge_gim[q]);
            for (int c = 0; c < 4; c++) {
                double g[8][3];
                memset(g, 0, sizeof(g));
                for (int d = 0; d < 3; d++) {
                    g[a][d] =  edge_gim[q][c][d];
                    g[b][d] = -edge_gim[q][c][d];
                }
                transform_grad_su2(g, Gtilde[4 * q + c]);
            }
            for (int d = 0; d < 3; d++) {
                double gw = W[q][0]*edge_gim[q][0][d] + W[q][1]*edge_gim[q][1][d]
                          + W[q][2]*edge_gim[q][2][d] + W[q][3]*edge_gim[q][3][d];
                edge_gw[q][d] = gw;
                /* edge q contributes dw to E_spoke[a], E_spoke[b], and S_tot */
                grad_E[a][a][d] += gw; grad_E[a][b][d] -= gw;
                grad_E[b][a][d] += gw; grad_E[b][b][d] -= gw;
                grad_S[a][d] += gw; grad_S[b][d] -= gw;
            }
        }
    }

    /* 96..111: 4 opposite-spoke linear coords */
    for (int k = 0; k < 4; k++) {
        int a = OPP_PAIRS[k][0], b = OPP_PAIRS[k][1];
        qmul_conj_r(U[a], U[b], Xopp[k]);
        for (int c = 0; c < 4; c++) {
            f[96 + 4 * k + c] = Xopp[k][c];
        }
        if (need_grad) {
            pair_grad_im_su2(U[a], U[b], opp_gim[k]);
            for (int c = 0; c < 4; c++) {
                double g[8][3];
                memset(g, 0, sizeof(g));
                for (int d = 0; d < 3; d++) {
                    g[a][d] =  opp_gim[k][c][d];
                    g[b][d] = -opp_gim[k][c][d];
                }
                transform_grad_su2(g, Gtilde[96 + 4 * k + c]);
            }
        }
    }

    /* 112..135: 24 edge spin-1 adjoint chars 4*(X_q)_0^2 - 1 */
    /* 136..159: 24 edge tanh(2.5 * (X_q)_0) */
    /* 160..183: 24 edge tanh(2.5 * dotW[q]) */
    for (int q = 0; q < 24; q++) {
        double x0 = X[q][0];
        f[112 + q] = 4.0 * x0 * x0 - 1.0;
        double th0 = tanh(2.5 * x0);
        f[136 + q] = th0;
        double thw = tanh(2.5 * dotW[q]);
        f[160 + q] = thw;
        if (need_grad) {
            double sc_adj = 8.0 * x0;
            double sc_th0 = 2.5 * (1.0 - th0 * th0);
            double sc_thw = 2.5 * (1.0 - thw * thw);
            int a = PAIRS[q][0], b = PAIRS[q][1];
            for (int j = 0; j < 24; j++) {
                Gtilde[112 + q][j] = sc_adj * Gtilde[4 * q + 0][j];
                Gtilde[136 + q][j] = sc_th0 * Gtilde[4 * q + 0][j];
            }
            double g[8][3];
            memset(g, 0, sizeof(g));
            for (int d = 0; d < 3; d++) {
                g[a][d] =  sc_thw * edge_gw[q][d];
                g[b][d] = -sc_thw * edge_gw[q][d];
            }
            transform_grad_su2(g, Gtilde[160 + q]);
        }
    }

    /* 184..191: 8 spoke-action collective flip indicators tanh(1.5 * E_spoke[a]) */
    for (int a = 0; a < 8; a++) {
        double th = tanh(1.5 * E_spoke[a]);
        f[184 + a] = th;
        if (need_grad) {
            double sc = 1.5 * (1.0 - th * th);
            double g[8][3];
            for (int sp = 0; sp < 8; sp++)
                for (int d = 0; d < 3; d++)
                    g[sp][d] = sc * grad_E[a][sp][d];
            transform_grad_su2(g, Gtilde[184 + a]);
        }
    }

    /* 192..195: 4 opposite-spoke adjoint chars */
    for (int k = 0; k < 4; k++) {
        double x0 = Xopp[k][0];
        f[192 + k] = 4.0 * x0 * x0 - 1.0;
        if (need_grad) {
            double sc = 8.0 * x0;
            for (int j = 0; j < 24; j++)
                Gtilde[192 + k][j] = sc * Gtilde[96 + 4 * k + 0][j];
        }
    }

    /* 196: (S_tot / 24)^2 */
    double s_norm = S_tot / 24.0;
    f[196] = s_norm * s_norm;
    if (need_grad) {
        double sc = 2.0 * s_norm / 24.0;
        double g[8][3];
        for (int sp = 0; sp < 8; sp++)
            for (int d = 0; d < 3; d++)
                g[sp][d] = sc * grad_S[sp][d];
        transform_grad_su2(g, Gtilde[196]);
    }

    /* 197..199: 3 cross-axis quadratic action products A0*A1, A0*A2, A0*A3 where Ak = (E_{2k}+E_{2k+1})/12 */
    double A_ax[4];
    for (int k = 0; k < 4; k++) A_ax[k] = (E_spoke[2 * k] + E_spoke[2 * k + 1]) / 12.0;
    for (int r = 0; r < 3; r++) {
        int k2 = r + 1;
        f[197 + r] = A_ax[0] * A_ax[k2];
        if (need_grad) {
            double g[8][3];
            for (int sp = 0; sp < 8; sp++) {
                for (int d = 0; d < 3; d++) {
                    double dA0 = (grad_E[0][sp][d] + grad_E[1][sp][d]) / 12.0;
                    double dAk = (grad_E[2 * k2][sp][d] + grad_E[2 * k2 + 1][sp][d]) / 12.0;
                    g[sp][d] = A_ax[k2] * dA0 + A_ax[0] * dAk;
                }
            }
            transform_grad_su2(g, Gtilde[197 + r]);
        }
    }
}

/* One full 8-spoke heat-bath sweep on SU(2) S_v (random permutation order for reversibility/ergodicity) */
static void hb_sweep_su2(double U[8][4], const double W[24][4], double beta, rng_t *r) {
    int perm[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    for (int i = 7; i > 0; i--) {
        int j = (int)(rng_u64(r) % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    for (int idx = 0; idx < 8; idx++) {
        int a = perm[idx];
        double S[4] = {0.0, 0.0, 0.0, 0.0};
        for (int m = 0; m < 6; m++) {
            int b = NBR_SPOKE[a][m];
            int q = NBR_EDGE[a][m];
            int sgn = NBR_SGN[a][m];
            double prod[4];
            if (sgn == 1) qmul(W[q], U[b], prod);
            else qmul_conj_l(W[q], U[b], prod);
            S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
        }
        double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
        double X[4];
        sample_su2_hb(r, beta * nrm, X);
        if (nrm > 1e-12) {
            double inv = 1.0 / nrm;
            double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv};
            qmul(X, Sbar, U[a]);
        } else {
            memcpy(U[a], X, 4 * sizeof(double));
        }
    }
}

/* ============================================================================
 * U(1) 144-Observable Nonlinear Ritz Basis + Exact Analytical Gradients
 *   0..47:   24 edge linear coords cos(da), sin(da)  [M_lin = 48]
 *   48..55:  4 opposite-spoke linear coords cos, sin
 *   56..103: 24 edge harmonic-2 cos(2da), sin(2da)
 *   104..127: 24 pin-aligned tanh(2.5*cos(da - phi_q))
 *   128..135: 8 spoke-action collective flip tanh(1.5*E_a)
 *   136..139: 4 opposite-spoke cos(2da)
 *   140:      (S_tot / 24)^2
 *   141..143: 3 cross-axis quadratic action products
 * ============================================================================ */
#define M_U1 144
#define M_U1_LIN 48

static void eval_basis_u1(
    const double th[8],
    const double W_ang[24],
    int need_grad,
    double f[M_U1],
    double Gtilde[M_U1][8]
) {
    double da[24], sda[24], cda[24];
    double dotW[24], sinW[24];
    double E_spoke[8] = {0};
    double S_tot = 0.0;
    double grad_E[8][8];
    double grad_S[8];

    if (need_grad) {
        memset(grad_E, 0, sizeof(grad_E));
        memset(grad_S, 0, sizeof(grad_S));
    }

    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        double d = th[a] - th[b];
        da[q] = d;
        cda[q] = cos(d);
        sda[q] = sin(d);
        f[2 * q + 0] = cda[q];
        f[2 * q + 1] = sda[q];
        double dw = cos(d - W_ang[q]);
        double sw = -sin(d - W_ang[q]); /* d/d(th_a) cos(th_a - th_b - W_q) */
        dotW[q] = dw;
        sinW[q] = sw;
        E_spoke[a] += dw;
        E_spoke[b] += dw;
        S_tot += dw;

        if (need_grad) {
            double g0[8] = {0}, g1[8] = {0};
            g0[a] = -sda[q]; g0[b] =  sda[q];
            g1[a] =  cda[q]; g1[b] = -cda[q];
            transform_grad_u1(g0, Gtilde[2 * q + 0]);
            transform_grad_u1(g1, Gtilde[2 * q + 1]);
            grad_E[a][a] += sw; grad_E[a][b] -= sw;
            grad_E[b][a] += sw; grad_E[b][b] -= sw;
            grad_S[a] += sw; grad_S[b] -= sw;
        }
    }

    /* 48..55: 4 opposite pairs */
    double opp_d[4];
    for (int k = 0; k < 4; k++) {
        int a = OPP_PAIRS[k][0], b = OPP_PAIRS[k][1];
        double d = th[a] - th[b];
        opp_d[k] = d;
        double c = cos(d), s = sin(d);
        f[48 + 2 * k + 0] = c;
        f[48 + 2 * k + 1] = s;
        if (need_grad) {
            double g0[8] = {0}, g1[8] = {0};
            g0[a] = -s; g0[b] =  s;
            g1[a] =  c; g1[b] = -c;
            transform_grad_u1(g0, Gtilde[48 + 2 * k + 0]);
            transform_grad_u1(g1, Gtilde[48 + 2 * k + 1]);
        }
    }

    /* 56..103: harmonic-2; 104..127: pin-aligned tanh */
    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        double c2 = cos(2.0 * da[q]), s2 = sin(2.0 * da[q]);
        f[56 + 2 * q + 0] = c2;
        f[56 + 2 * q + 1] = s2;
        double thw = tanh(2.5 * dotW[q]);
        f[104 + q] = thw;
        if (need_grad) {
            double g0[8] = {0}, g1[8] = {0}, gw[8] = {0};
            g0[a] = -2.0 * s2; g0[b] =  2.0 * s2;
            g1[a] =  2.0 * c2; g1[b] = -2.0 * c2;
            double sc = 2.5 * (1.0 - thw * thw);
            gw[a] =  sc * sinW[q]; gw[b] = -sc * sinW[q];
            transform_grad_u1(g0, Gtilde[56 + 2 * q + 0]);
            transform_grad_u1(g1, Gtilde[56 + 2 * q + 1]);
            transform_grad_u1(gw, Gtilde[104 + q]);
        }
    }

    /* 128..135: 8 spoke-action tanh */
    for (int a = 0; a < 8; a++) {
        double t = tanh(1.5 * E_spoke[a]);
        f[128 + a] = t;
        if (need_grad) {
            double sc = 1.5 * (1.0 - t * t);
            double g[8];
            for (int sp = 0; sp < 8; sp++) g[sp] = sc * grad_E[a][sp];
            transform_grad_u1(g, Gtilde[128 + a]);
        }
    }

    /* 136..139: 4 opposite-spoke cos(2da) */
    for (int k = 0; k < 4; k++) {
        int a = OPP_PAIRS[k][0], b = OPP_PAIRS[k][1];
        double c2 = cos(2.0 * opp_d[k]), s2 = sin(2.0 * opp_d[k]);
        f[136 + k] = c2;
        if (need_grad) {
            double g[8] = {0};
            g[a] = -2.0 * s2; g[b] = 2.0 * s2;
            transform_grad_u1(g, Gtilde[136 + k]);
        }
    }

    /* 140: (S_tot / 24)^2 */
    double s_norm = S_tot / 24.0;
    f[140] = s_norm * s_norm;
    if (need_grad) {
        double sc = 2.0 * s_norm / 24.0;
        double g[8];
        for (int sp = 0; sp < 8; sp++) g[sp] = sc * grad_S[sp];
        transform_grad_u1(g, Gtilde[140]);
    }

    /* 141..143: 3 cross-axis quadratic action products */
    double A_ax[4];
    for (int k = 0; k < 4; k++) A_ax[k] = (E_spoke[2 * k] + E_spoke[2 * k + 1]) / 12.0;
    for (int r = 0; r < 3; r++) {
        int k2 = r + 1;
        f[141 + r] = A_ax[0] * A_ax[k2];
        if (need_grad) {
            double g[8];
            for (int sp = 0; sp < 8; sp++) {
                double dA0 = (grad_E[0][sp] + grad_E[1][sp]) / 12.0;
                double dAk = (grad_E[2 * k2][sp] + grad_E[2 * k2 + 1][sp]) / 12.0;
                g[sp] = A_ax[k2] * dA0 + A_ax[0] * dAk;
            }
            transform_grad_u1(g, Gtilde[141 + r]);
        }
    }
}

static void hb_sweep_u1(double th[8], const double W_ang[24], double beta, rng_t *r) {
    int perm[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    for (int i = 7; i > 0; i--) {
        int j = (int)(rng_u64(r) % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    for (int idx = 0; idx < 8; idx++) {
        int a = perm[idx];
        double Sx = 0.0, Sy = 0.0;
        for (int m = 0; m < 6; m++) {
            int b = NBR_SPOKE[a][m];
            int q = NBR_EDGE[a][m];
            int sgn = NBR_SGN[a][m];
            double ang = th[b] + (double)sgn * W_ang[q];
            Sx += cos(ang);
            Sy += sin(ang);
        }
        double R = sqrt(Sx * Sx + Sy * Sy);
        double phi = atan2(Sy, Sx);
        th[a] = phi + sample_von_mises(r, beta * R);
    }
}

/* ============================================================================
 * O(2) = U(1) \rtimes Z_2 160-Observable Basis + Exact Continuous Gradients + HB
 * Element U = C^sig * R(th), sig in {0,1}.
 * Product: (C^s1 R(t1))(C^s2 R(t2)) = C^(s1^s2) R((s2 ? -t1 : t1) + t2).
 * Transpose: (C^s R(t))^T = C^s R(s ? t : -t).
 * X_{ab} = U_a U_b^T = C^(s_a ^ s_b) R((s_b ? -(t_a - t_b) : (t_a - t_b))).
 * Embedding in R^4: v(0, t) = (cos t, sin t, 0, 0), v(1, t) = (0, 0, cos t, sin t).
 * ============================================================================ */
#define M_O2 160
#define M_O2_LIN 96

static inline void o2_mul(int s1, double t1, int s2, double t2, int *so, double *to) {
    *so = s1 ^ s2;
    *to = (s2 ? -t1 : t1) + t2;
}

static inline void o2_transp(int s, double t, int *so, double *to) {
    *so = s;
    *to = s ? t : -t;
}

static void eval_basis_o2(
    const int sig[8],
    const double th[8],
    const int W_sig[24],
    const double W_ang[24],
    int need_grad,
    double f[M_O2],
    double Gtilde[M_O2][8]
) {
    double dotW[24];
    double d_dotW_da[24]; /* d/d(th_a) dotW[q] */
    double E_spoke[8] = {0};
    double grad_E[8][8];

    if (need_grad) {
        memset(grad_E, 0, sizeof(grad_E));
    }

    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        int sab = sig[a] ^ sig[b];
        double sgn_b = sig[b] ? -1.0 : 1.0;
        double tab = sgn_b * (th[a] - th[b]);
        double ct = cos(tab), st = sin(tab);

        if (sab == 0) {
            f[4*q + 0] = ct;  f[4*q + 1] = st;
            f[4*q + 2] = 0.0; f[4*q + 3] = 0.0;
        } else {
            f[4*q + 0] = 0.0; f[4*q + 1] = 0.0;
            f[4*q + 2] = ct;  f[4*q + 3] = st;
        }
        /* 96..119: pure Z_2 Alice-bit indicators (-1)^(s_a ^ s_b) */
        f[96 + q] = (sab == 0) ? 1.0 : -1.0;

        double dw = 0.0, ddw = 0.0;
        if (sab == W_sig[q]) {
            dw = cos(tab - W_ang[q]);
            ddw = -sin(tab - W_ang[q]) * sgn_b;
        }
        dotW[q] = dw;
        d_dotW_da[q] = ddw;
        E_spoke[a] += dw;
        E_spoke[b] += dw;

        /* 120..143: pin-aligned tanh */
        double thw = tanh(2.5 * dw);
        f[120 + q] = thw;

        if (need_grad) {
            double g0[8] = {0}, g1[8] = {0}, z8[8] = {0};
            g0[a] = -st * sgn_b; g0[b] =  st * sgn_b;
            g1[a] =  ct * sgn_b; g1[b] = -ct * sgn_b;
            if (sab == 0) {
                transform_grad_u1(g0, Gtilde[4*q + 0]);
                transform_grad_u1(g1, Gtilde[4*q + 1]);
                transform_grad_u1(z8, Gtilde[4*q + 2]);
                transform_grad_u1(z8, Gtilde[4*q + 3]);
            } else {
                transform_grad_u1(z8, Gtilde[4*q + 0]);
                transform_grad_u1(z8, Gtilde[4*q + 1]);
                transform_grad_u1(g0, Gtilde[4*q + 2]);
                transform_grad_u1(g1, Gtilde[4*q + 3]);
            }
            transform_grad_u1(z8, Gtilde[96 + q]); /* pure Z_2: zero continuous gradient */
            double sc = 2.5 * (1.0 - thw * thw);
            double gw[8] = {0};
            gw[a] =  sc * ddw; gw[b] = -sc * ddw;
            transform_grad_u1(gw, Gtilde[120 + q]);

            grad_E[a][a] += ddw; grad_E[a][b] -= ddw;
            grad_E[b][a] += ddw; grad_E[b][b] -= ddw;
        }
    }

    /* 144..151: 8 spoke-action tanh */
    for (int a = 0; a < 8; a++) {
        double t = tanh(1.5 * E_spoke[a]);
        f[144 + a] = t;
        if (need_grad) {
            double sc = 1.5 * (1.0 - t * t);
            double g[8];
            for (int sp = 0; sp < 8; sp++) g[sp] = sc * grad_E[a][sp];
            transform_grad_u1(g, Gtilde[144 + a]);
        }
    }

    /* 152..155: 4 opposite-spoke Alice bits; 156..159: 4 opposite-spoke 1_{s=0} cos(d) */
    for (int k = 0; k < 4; k++) {
        int a = OPP_PAIRS[k][0], b = OPP_PAIRS[k][1];
        int sab = sig[a] ^ sig[b];
        double sgn_b = sig[b] ? -1.0 : 1.0;
        double tab = sgn_b * (th[a] - th[b]);
        f[152 + k] = (sab == 0) ? 1.0 : -1.0;
        f[156 + k] = (sab == 0) ? cos(tab) : 0.0;
        if (need_grad) {
            double z8[8] = {0};
            transform_grad_u1(z8, Gtilde[152 + k]);
            double g[8] = {0};
            if (sab == 0) {
                g[a] = -sin(tab) * sgn_b;
                g[b] =  sin(tab) * sgn_b;
            }
            transform_grad_u1(g, Gtilde[156 + k]);
        }
    }
}

static void hb_sweep_o2(int sig[8], double th[8], const int W_sig[24], const double W_ang[24], double beta, rng_t *r) {
    int perm[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    for (int i = 7; i > 0; i--) {
        int j = (int)(rng_u64(r) % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    for (int idx = 0; idx < 8; idx++) {
        int a = perm[idx];
        double H[4] = {0.0, 0.0, 0.0, 0.0}; /* (H0_x, H0_y, H1_x, H1_y) */
        for (int m = 0; m < 6; m++) {
            int b = NBR_SPOKE[a][m];
            int q = NBR_EDGE[a][m];
            int sgn = NBR_SGN[a][m];
            int ws, ps;
            double wt, pt;
            if (sgn == 1) {
                ws = W_sig[q]; wt = W_ang[q];
            } else {
                o2_transp(W_sig[q], W_ang[q], &ws, &wt);
            }
            o2_mul(ws, wt, sig[b], th[b], &ps, &pt);
            if (ps == 0) { H[0] += cos(pt); H[1] += sin(pt); }
            else         { H[2] += cos(pt); H[3] += sin(pt); }
        }
        double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
        double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
        double l0 = log_bessel_i0(beta * R0);
        double l1 = log_bessel_i0(beta * R1);
        double diff = l1 - l0;
        double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
        if (rng_uniform(r) < p0) {
            sig[a] = 0;
            th[a] = atan2(H[1], H[0]) + sample_von_mises(r, beta * R0);
        } else {
            sig[a] = 1;
            th[a] = atan2(H[3], H[2]) + sample_von_mises(r, beta * R1);
        }
    }
}

/* ============================================================================
 * Self-Test: Analytical vs Central Finite-Difference Gradients (< 1e-8 check!)
 * group = 0 (SU2), 1 (U1), 2 (O2)
 * ============================================================================ */
int sv_self_test_gradients(int group, double *max_err_out) {
    init_topo();
    rng_t r;
    rng_init(&r, 20261223ULL + (uint64_t)group * 777ULL);
    const double eps = 1e-6;
    double max_err = 0.0;

    if (group == 0) {
        double U[8][4], W[24][4];
        for (int a = 0; a < 8; a++) qrand_haar(&r, U[a]);
        for (int q = 0; q < 24; q++) qrand_haar(&r, W[q]);
        double f0[M_SU2], G_an[M_SU2][24];
        eval_basis_su2(U, W, 1, f0, G_an);

        /* Compute finite-difference spoke gradients g_fd[M_SU2][8][3] */
        double g_fd[M_SU2][8][3];
        double fp[M_SU2], fm[M_SU2], G_dum[M_SU2][24];
        for (int a = 0; a < 8; a++) {
            for (int d = 0; d < 3; d++) {
                double U_pert[8][4];
                double v[3] = {0, 0, 0};
                double eq[4];

                memcpy(U_pert, U, sizeof(U));
                v[d] = eps; qexp_im(v, eq); qmul(U[a], eq, U_pert[a]);
                eval_basis_su2(U_pert, W, 0, fp, G_dum);

                memcpy(U_pert, U, sizeof(U));
                v[d] = -eps; qexp_im(v, eq); qmul(U[a], eq, U_pert[a]);
                eval_basis_su2(U_pert, W, 0, fm, G_dum);

                for (int i = 0; i < M_SU2; i++) {
                    g_fd[i][a][d] = (fp[i] - fm[i]) / (2.0 * eps);
                }
            }
        }
        for (int i = 0; i < M_SU2; i++) {
            double G_fd[24];
            transform_grad_su2(g_fd[i], G_fd);
            for (int j = 0; j < 24; j++) {
                double e = fabs(G_an[i][j] - G_fd[j]);
                if (e > max_err) max_err = e;
            }
        }
    } else if (group == 1) {
        double th[8], W_ang[24];
        for (int a = 0; a < 8; a++) th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        for (int q = 0; q < 24; q++) W_ang[q] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        double f0[M_U1], G_an[M_U1][8];
        eval_basis_u1(th, W_ang, 1, f0, G_an);

        double g_fd[M_U1][8], fp[M_U1], fm[M_U1], G_dum[M_U1][8];
        for (int a = 0; a < 8; a++) {
            double tp[8], tm[8];
            memcpy(tp, th, sizeof(th)); memcpy(tm, th, sizeof(th));
            tp[a] += eps; tm[a] -= eps;
            eval_basis_u1(tp, W_ang, 0, fp, G_dum);
            eval_basis_u1(tm, W_ang, 0, fm, G_dum);
            for (int i = 0; i < M_U1; i++) g_fd[i][a] = (fp[i] - fm[i]) / (2.0 * eps);
        }
        for (int i = 0; i < M_U1; i++) {
            double G_fd[8];
            transform_grad_u1(g_fd[i], G_fd);
            for (int j = 0; j < 8; j++) {
                double e = fabs(G_an[i][j] - G_fd[j]);
                if (e > max_err) max_err = e;
            }
        }
    } else {
        int sig[8], W_sig[24];
        double th[8], W_ang[24];
        for (int a = 0; a < 8; a++) {
            sig[a] = (int)(rng_u64(&r) & 1ULL);
            th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        }
        for (int q = 0; q < 24; q++) {
            W_sig[q] = (int)(rng_u64(&r) & 1ULL);
            W_ang[q] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        }
        double f0[M_O2], G_an[M_O2][8];
        eval_basis_o2(sig, th, W_sig, W_ang, 1, f0, G_an);

        double g_fd[M_O2][8], fp[M_O2], fm[M_O2], G_dum[M_O2][8];
        for (int a = 0; a < 8; a++) {
            double tp[8], tm[8];
            memcpy(tp, th, sizeof(th)); memcpy(tm, th, sizeof(th));
            tp[a] += eps; tm[a] -= eps;
            eval_basis_o2(sig, tp, W_sig, W_ang, 0, fp, G_dum);
            eval_basis_o2(sig, tm, W_sig, W_ang, 0, fm, G_dum);
            for (int i = 0; i < M_O2; i++) g_fd[i][a] = (fp[i] - fm[i]) / (2.0 * eps);
        }
        for (int i = 0; i < M_O2; i++) {
            double G_fd[8];
            transform_grad_u1(g_fd[i], G_fd);
            for (int j = 0; j < 8; j++) {
                double e = fabs(G_an[i][j] - G_fd[j]);
                if (e > max_err) max_err = e;
            }
        }
    }
    *max_err_out = max_err;
    return (max_err < 1e-7) ? 0 : 1;
}

/* Helper: mirror upper triangle to lower triangle for symmetric M x M matrix */
static void symmetrize(double *mat, int M) {
    for (int i = 0; i < M; i++)
        for (int j = i + 1; j < M; j++)
            mat[j * M + i] = mat[i * M + j];
}

/* ============================================================================
 * Main Blockwise Ritz + Lag-1 HB Sampler for SU(2)
 *   Outputs per block (n_blocks blocks of n_per_block = n_meas / n_blocks samples):
 *     block_means[n_blocks * M_SU2]
 *     block_B[n_blocks * M_SU2 * M_SU2]  (exact sample covariance Cov(f, f))
 *     block_A[n_blocks * M_SU2 * M_SU2]  (exact pair-metric Dirichlet E[G G^T])
 *     C_lag1[M_SU2 * M_SU2]              (symmetrized lag-1 HB cross-cov across run)
 *     summary[4]: mean_plaq_act, var_plaq_act, mean_staple_norm, n_samples_used
 * ============================================================================ */
int sv_measure_ritz_su2(
    double beta,
    const double *W_in, /* 24 * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    int cold_start,
    uint64_t seed,
    double *block_means,
    double *block_B,
    double *block_A,
    double *C_lag1_out,
    double *summary
) {
    init_topo();
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    double W[24][4];
    for (int q = 0; q < 24; q++)
        for (int c = 0; c < 4; c++)
            W[q][c] = W_in[4 * q + c];

    rng_t r;
    rng_init(&r, seed);

    double U[8][4];
    for (int a = 0; a < 8; a++) {
        if (cold_start) {
            U[a][0] = 1.0; U[a][1] = 0.0; U[a][2] = 0.0; U[a][3] = 0.0;
        } else {
            qrand_haar(&r, U[a]);
        }
    }

    for (int t = 0; t < n_therm; t++) hb_sweep_su2(U, W, beta, &r);

    const int B_CHUNK = 256;
    double *F_buf  = (double *)malloc((size_t)M_SU2 * (size_t)B_CHUNK * sizeof(double));
    double *F1_buf = (double *)malloc((size_t)M_SU2 * (size_t)B_CHUNK * sizeof(double));
    double *G_buf  = (double *)malloc((size_t)M_SU2 * (size_t)(24 * B_CHUNK) * sizeof(double));
    if (!F_buf || !F1_buf || !G_buf) {
        free(F_buf); free(F1_buf); free(G_buf);
        return -2;
    }

    double *C_lag1_raw = NULL;
    if (C_lag1_out) {
        C_lag1_raw = (double *)calloc((size_t)M_SU2 * (size_t)M_SU2, sizeof(double));
        if (!C_lag1_raw) { free(F_buf); free(F1_buf); free(G_buf); return -2; }
    }

    double sum_act = 0.0, sum_act2 = 0.0, sum_st = 0.0;
    double f_cur[M_SU2], f_nxt[M_SU2];
    double G_cur[M_SU2][24];
    double G_dum[M_SU2][24];
    double grand_mean0[M_SU2] = {0};
    double grand_mean1[M_SU2] = {0};

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_SU2;
        double *bB = block_B + (size_t)blk * M_SU2 * M_SU2;
        double *bA = block_A + (size_t)blk * M_SU2 * M_SU2;
        memset(bm, 0, M_SU2 * sizeof(double));
        memset(bB, 0, (size_t)M_SU2 * M_SU2 * sizeof(double));
        memset(bA, 0, (size_t)M_SU2 * M_SU2 * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int chunk = per_blk - done;
            if (chunk > B_CHUNK) chunk = B_CHUNK;

            for (int k = 0; k < chunk; k++) {
                /* n_skip - 1 sweeps before measuring (or 0 if n_skip<=1), plus 1 sweep for lag-1 */
                int pre_sw = (C_lag1_out ? (n_skip > 1 ? n_skip - 1 : 0) : n_skip);
                for (int s = 0; s < pre_sw; s++) hb_sweep_su2(U, W, beta, &r);

                eval_basis_su2(U, W, 1, f_cur, G_cur);
                /* Accumulate summary stats */
                double s_act = 0.0;
                for (int q = 0; q < 24; q++) {
                    s_act += W[q][0]*f_cur[4*q+0] + W[q][1]*f_cur[4*q+1]
                           + W[q][2]*f_cur[4*q+2] + W[q][3]*f_cur[4*q+3];
                }
                double pa = s_act / 24.0;
                sum_act += pa;
                sum_act2 += pa * pa;
                /* Staple norm on spoke 0..7 */
                double st_sum = 0.0;
                for (int a = 0; a < 8; a++) {
                    double S[4] = {0, 0, 0, 0};
                    for (int m = 0; m < 6; m++) {
                        int b = NBR_SPOKE[a][m], q = NBR_EDGE[a][m], sgn = NBR_SGN[a][m];
                        double prod[4];
                        if (sgn == 1) qmul(W[q], U[b], prod);
                        else qmul_conj_l(W[q], U[b], prod);
                        S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
                    }
                    st_sum += sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
                }
                sum_st += st_sum / 8.0;

                for (int i = 0; i < M_SU2; i++) {
                    bm[i] += f_cur[i];
                    grand_mean0[i] += f_cur[i];
                    F_buf[i * chunk + k] = f_cur[i];
                    memcpy(&G_buf[(size_t)i * (size_t)(24 * chunk) + (size_t)(24 * k)],
                           G_cur[i], 24 * sizeof(double));
                }

                if (C_lag1_out) {
                    hb_sweep_su2(U, W, beta, &r);
                    eval_basis_su2(U, W, 0, f_nxt, G_dum);
                    for (int i = 0; i < M_SU2; i++) {
                        grand_mean1[i] += f_nxt[i];
                        F1_buf[i * chunk + k] = f_nxt[i];
                    }
                }
            }

            /* BLAS accumulate bB += F_buf * F_buf^T (upper) */
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_SU2, chunk, 1.0, F_buf, chunk, 1.0, bB, M_SU2);
            /* BLAS accumulate bA += G_buf * G_buf^T (upper) */
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_SU2, 24 * chunk, 1.0, G_buf, 24 * chunk, 1.0, bA, M_SU2);
            if (C_lag1_out) {
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            M_SU2, M_SU2, chunk, 1.0, F_buf, chunk, F1_buf, chunk,
                            1.0, C_lag1_raw, M_SU2);
            }
            done += chunk;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_SU2; i++) bm[i] *= inv_pb;
        symmetrize(bB, M_SU2);
        symmetrize(bA, M_SU2);
        for (int i = 0; i < M_SU2; i++) {
            for (int j = 0; j < M_SU2; j++) {
                bB[i * M_SU2 + j] = bB[i * M_SU2 + j] * inv_pb - bm[i] * bm[j];
                bA[i * M_SU2 + j] *= inv_pb;
            }
        }
    }

    if (C_lag1_out) {
        double inv_tot = 1.0 / (double)total_n;
        for (int i = 0; i < M_SU2; i++) {
            grand_mean0[i] *= inv_tot;
            grand_mean1[i] *= inv_tot;
        }
        /* Symmetrized lag-1 covariance (C + C^T) / 2 */
        for (int i = 0; i < M_SU2; i++) {
            for (int j = i; j < M_SU2; j++) {
                double cij = C_lag1_raw[i * M_SU2 + j] * inv_tot - grand_mean0[i] * grand_mean1[j];
                double cji = C_lag1_raw[j * M_SU2 + i] * inv_tot - grand_mean0[j] * grand_mean1[i];
                double sym = 0.5 * (cij + cji);
                C_lag1_out[i * M_SU2 + j] = sym;
                C_lag1_out[j * M_SU2 + i] = sym;
            }
        }
        free(C_lag1_raw);
    }

    double inv_tot = 1.0 / (double)total_n;
    double ma = sum_act * inv_tot;
    summary[0] = ma;
    summary[1] = sum_act2 * inv_tot - ma * ma;
    summary[2] = sum_st * inv_tot;
    summary[3] = (double)total_n;

    free(F_buf); free(F1_buf); free(G_buf);
    return 0;
}

/* ============================================================================
 * Main Blockwise Ritz + Lag-1 HB Sampler for U(1)
 * ============================================================================ */
int sv_measure_ritz_u1(
    double beta,
    const double *W_ang_in, /* 24 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    int cold_start,
    uint64_t seed,
    double *block_means,
    double *block_B,
    double *block_A,
    double *C_lag1_out,
    double *summary
) {
    init_topo();
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    double W_ang[24];
    for (int q = 0; q < 24; q++) W_ang[q] = W_ang_in[q];

    rng_t r;
    rng_init(&r, seed);

    double th[8];
    for (int a = 0; a < 8; a++)
        th[a] = cold_start ? 0.0 : (2.0 * rng_uniform(&r) - 1.0) * M_PI;

    for (int t = 0; t < n_therm; t++) hb_sweep_u1(th, W_ang, beta, &r);

    const int B_CHUNK = 256;
    double *F_buf  = (double *)malloc((size_t)M_U1 * (size_t)B_CHUNK * sizeof(double));
    double *F1_buf = (double *)malloc((size_t)M_U1 * (size_t)B_CHUNK * sizeof(double));
    double *G_buf  = (double *)malloc((size_t)M_U1 * (size_t)(8 * B_CHUNK) * sizeof(double));
    if (!F_buf || !F1_buf || !G_buf) {
        free(F_buf); free(F1_buf); free(G_buf);
        return -2;
    }

    double *C_lag1_raw = NULL;
    if (C_lag1_out) {
        C_lag1_raw = (double *)calloc((size_t)M_U1 * (size_t)M_U1, sizeof(double));
        if (!C_lag1_raw) { free(F_buf); free(F1_buf); free(G_buf); return -2; }
    }

    double sum_act = 0.0, sum_act2 = 0.0, sum_st = 0.0;
    double f_cur[M_U1], f_nxt[M_U1];
    double G_cur[M_U1][8], G_dum[M_U1][8];
    double grand_mean0[M_U1] = {0}, grand_mean1[M_U1] = {0};

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_U1;
        double *bB = block_B + (size_t)blk * M_U1 * M_U1;
        double *bA = block_A + (size_t)blk * M_U1 * M_U1;
        memset(bm, 0, M_U1 * sizeof(double));
        memset(bB, 0, (size_t)M_U1 * M_U1 * sizeof(double));
        memset(bA, 0, (size_t)M_U1 * M_U1 * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int chunk = per_blk - done;
            if (chunk > B_CHUNK) chunk = B_CHUNK;

            for (int k = 0; k < chunk; k++) {
                int pre_sw = (C_lag1_out ? (n_skip > 1 ? n_skip - 1 : 0) : n_skip);
                for (int s = 0; s < pre_sw; s++) hb_sweep_u1(th, W_ang, beta, &r);

                eval_basis_u1(th, W_ang, 1, f_cur, G_cur);
                double s_act = 0.0;
                for (int q = 0; q < 24; q++) {
                    int a = PAIRS[q][0], b = PAIRS[q][1];
                    s_act += cos(th[a] - th[b] - W_ang[q]);
                }
                double pa = s_act / 24.0;
                sum_act += pa;
                sum_act2 += pa * pa;

                double st_sum = 0.0;
                for (int a = 0; a < 8; a++) {
                    double Sx = 0.0, Sy = 0.0;
                    for (int m = 0; m < 6; m++) {
                        int b = NBR_SPOKE[a][m], q = NBR_EDGE[a][m], sgn = NBR_SGN[a][m];
                        double ang = th[b] + (double)sgn * W_ang[q];
                        Sx += cos(ang); Sy += sin(ang);
                    }
                    st_sum += sqrt(Sx * Sx + Sy * Sy);
                }
                sum_st += st_sum / 8.0;

                for (int i = 0; i < M_U1; i++) {
                    bm[i] += f_cur[i];
                    grand_mean0[i] += f_cur[i];
                    F_buf[i * chunk + k] = f_cur[i];
                    memcpy(&G_buf[(size_t)i * (size_t)(8 * chunk) + (size_t)(8 * k)],
                           G_cur[i], 8 * sizeof(double));
                }

                if (C_lag1_out) {
                    hb_sweep_u1(th, W_ang, beta, &r);
                    eval_basis_u1(th, W_ang, 0, f_nxt, G_dum);
                    for (int i = 0; i < M_U1; i++) {
                        grand_mean1[i] += f_nxt[i];
                        F1_buf[i * chunk + k] = f_nxt[i];
                    }
                }
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_U1, chunk, 1.0, F_buf, chunk, 1.0, bB, M_U1);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_U1, 8 * chunk, 1.0, G_buf, 8 * chunk, 1.0, bA, M_U1);
            if (C_lag1_out) {
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            M_U1, M_U1, chunk, 1.0, F_buf, chunk, F1_buf, chunk,
                            1.0, C_lag1_raw, M_U1);
            }
            done += chunk;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_U1; i++) bm[i] *= inv_pb;
        symmetrize(bB, M_U1);
        symmetrize(bA, M_U1);
        for (int i = 0; i < M_U1; i++) {
            for (int j = 0; j < M_U1; j++) {
                bB[i * M_U1 + j] = bB[i * M_U1 + j] * inv_pb - bm[i] * bm[j];
                bA[i * M_U1 + j] *= inv_pb;
            }
        }
    }

    if (C_lag1_out) {
        double inv_tot = 1.0 / (double)total_n;
        for (int i = 0; i < M_U1; i++) {
            grand_mean0[i] *= inv_tot;
            grand_mean1[i] *= inv_tot;
        }
        for (int i = 0; i < M_U1; i++) {
            for (int j = i; j < M_U1; j++) {
                double cij = C_lag1_raw[i * M_U1 + j] * inv_tot - grand_mean0[i] * grand_mean1[j];
                double cji = C_lag1_raw[j * M_U1 + i] * inv_tot - grand_mean0[j] * grand_mean1[i];
                double sym = 0.5 * (cij + cji);
                C_lag1_out[i * M_U1 + j] = sym;
                C_lag1_out[j * M_U1 + i] = sym;
            }
        }
        free(C_lag1_raw);
    }

    double inv_tot = 1.0 / (double)total_n;
    double ma = sum_act * inv_tot;
    summary[0] = ma;
    summary[1] = sum_act2 * inv_tot - ma * ma;
    summary[2] = sum_st * inv_tot;
    summary[3] = (double)total_n;

    free(F_buf); free(F1_buf); free(G_buf);
    return 0;
}

/* ============================================================================
 * Main Blockwise Ritz + Lag-1 HB Sampler for O(2)
 * ============================================================================ */
int sv_measure_ritz_o2(
    double beta,
    const int *W_sig_in,    /* 24 */
    const double *W_ang_in, /* 24 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    int cold_start,
    uint64_t seed,
    double *block_means,
    double *block_B,
    double *block_A,
    double *C_lag1_out,
    double *summary
) {
    init_topo();
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    int W_sig[24];
    double W_ang[24];
    for (int q = 0; q < 24; q++) {
        W_sig[q] = W_sig_in[q];
        W_ang[q] = W_ang_in[q];
    }

    rng_t r;
    rng_init(&r, seed);

    int sig[8];
    double th[8];
    for (int a = 0; a < 8; a++) {
        if (cold_start) {
            sig[a] = 0; th[a] = 0.0;
        } else {
            sig[a] = (int)(rng_u64(&r) & 1ULL);
            th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        }
    }

    for (int t = 0; t < n_therm; t++) hb_sweep_o2(sig, th, W_sig, W_ang, beta, &r);

    const int B_CHUNK = 256;
    double *F_buf  = (double *)malloc((size_t)M_O2 * (size_t)B_CHUNK * sizeof(double));
    double *F1_buf = (double *)malloc((size_t)M_O2 * (size_t)B_CHUNK * sizeof(double));
    double *G_buf  = (double *)malloc((size_t)M_O2 * (size_t)(8 * B_CHUNK) * sizeof(double));
    if (!F_buf || !F1_buf || !G_buf) {
        free(F_buf); free(F1_buf); free(G_buf);
        return -2;
    }

    double *C_lag1_raw = NULL;
    if (C_lag1_out) {
        C_lag1_raw = (double *)calloc((size_t)M_O2 * (size_t)M_O2, sizeof(double));
        if (!C_lag1_raw) { free(F_buf); free(F1_buf); free(G_buf); return -2; }
    }

    double sum_act = 0.0, sum_act2 = 0.0, sum_alice = 0.0;
    double f_cur[M_O2], f_nxt[M_O2];
    double G_cur[M_O2][8], G_dum[M_O2][8];
    double grand_mean0[M_O2] = {0}, grand_mean1[M_O2] = {0};

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_O2;
        double *bB = block_B + (size_t)blk * M_O2 * M_O2;
        double *bA = block_A + (size_t)blk * M_O2 * M_O2;
        memset(bm, 0, M_O2 * sizeof(double));
        memset(bB, 0, (size_t)M_O2 * M_O2 * sizeof(double));
        memset(bA, 0, (size_t)M_O2 * M_O2 * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int chunk = per_blk - done;
            if (chunk > B_CHUNK) chunk = B_CHUNK;

            for (int k = 0; k < chunk; k++) {
                int pre_sw = (C_lag1_out ? (n_skip > 1 ? n_skip - 1 : 0) : n_skip);
                for (int s = 0; s < pre_sw; s++) hb_sweep_o2(sig, th, W_sig, W_ang, beta, &r);

                eval_basis_o2(sig, th, W_sig, W_ang, 1, f_cur, G_cur);
                double s_act = 0.0, n_al = 0.0;
                for (int q = 0; q < 24; q++) {
                    int a = PAIRS[q][0], b = PAIRS[q][1];
                    int sab = sig[a] ^ sig[b];
                    if (sab) n_al += 1.0;
                    if (sab == W_sig[q]) {
                        double sgn_b = sig[b] ? -1.0 : 1.0;
                        s_act += cos(sgn_b * (th[a] - th[b]) - W_ang[q]);
                    }
                }
                double pa = s_act / 24.0;
                sum_act += pa;
                sum_act2 += pa * pa;
                sum_alice += n_al / 24.0;

                for (int i = 0; i < M_O2; i++) {
                    bm[i] += f_cur[i];
                    grand_mean0[i] += f_cur[i];
                    F_buf[i * chunk + k] = f_cur[i];
                    memcpy(&G_buf[(size_t)i * (size_t)(8 * chunk) + (size_t)(8 * k)],
                           G_cur[i], 8 * sizeof(double));
                }

                if (C_lag1_out) {
                    hb_sweep_o2(sig, th, W_sig, W_ang, beta, &r);
                    eval_basis_o2(sig, th, W_sig, W_ang, 0, f_nxt, G_dum);
                    for (int i = 0; i < M_O2; i++) {
                        grand_mean1[i] += f_nxt[i];
                        F1_buf[i * chunk + k] = f_nxt[i];
                    }
                }
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_O2, chunk, 1.0, F_buf, chunk, 1.0, bB, M_O2);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                        M_O2, 8 * chunk, 1.0, G_buf, 8 * chunk, 1.0, bA, M_O2);
            if (C_lag1_out) {
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            M_O2, M_O2, chunk, 1.0, F_buf, chunk, F1_buf, chunk,
                            1.0, C_lag1_raw, M_O2);
            }
            done += chunk;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_O2; i++) bm[i] *= inv_pb;
        symmetrize(bB, M_O2);
        symmetrize(bA, M_O2);
        for (int i = 0; i < M_O2; i++) {
            for (int j = 0; j < M_O2; j++) {
                bB[i * M_O2 + j] = bB[i * M_O2 + j] * inv_pb - bm[i] * bm[j];
                bA[i * M_O2 + j] *= inv_pb;
            }
        }
    }

    if (C_lag1_out) {
        double inv_tot = 1.0 / (double)total_n;
        for (int i = 0; i < M_O2; i++) {
            grand_mean0[i] *= inv_tot;
            grand_mean1[i] *= inv_tot;
        }
        for (int i = 0; i < M_O2; i++) {
            for (int j = i; j < M_O2; j++) {
                double cij = C_lag1_raw[i * M_O2 + j] * inv_tot - grand_mean0[i] * grand_mean1[j];
                double cji = C_lag1_raw[j * M_O2 + i] * inv_tot - grand_mean0[j] * grand_mean1[i];
                double sym = 0.5 * (cij + cji);
                C_lag1_out[i * M_O2 + j] = sym;
                C_lag1_out[j * M_O2 + i] = sym;
            }
        }
        free(C_lag1_raw);
    }

    double inv_tot = 1.0 / (double)total_n;
    double ma = sum_act * inv_tot;
    summary[0] = ma;
    summary[1] = sum_act2 * inv_tot - ma * ma;
    summary[2] = sum_alice * inv_tot;
    summary[3] = (double)total_n;

    free(F_buf); free(F1_buf); free(G_buf);
    return 0;
}

/* ============================================================================
 * Exact g_pair-Preconditioned MALA on SU(2)^8 / SU(2)_v
 *   Target: pi(U) \propto exp(beta * sum_{q} <W_q, X_q>)
 *   Generator as dt -> 0: L_{g_pair, mu_W}, whose exact spectral gap IS lambda_1^{pair}(b; W)!
 *   Tracks K_obs observables (defined by linear combinations c_mat[K_obs * M_SU2] of Ritz basis)
 *   and returns their normalized autocorrelation functions acf[K_obs * (max_lag + 1)]!
 * ============================================================================ */
static double su2_action_and_grad(
    const double U[8][4],
    const double W[24][4],
    double beta,
    double grad_spoke[8][3]
) {
    memset(grad_spoke, 0, 8 * 3 * sizeof(double));
    double S = 0.0;
    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        /* Ua^\dagger * W_q * Ub: scalar part is <W_q, Ua Ub^\dagger>, imag part is grad_a! */
        double wu[4], prod[4];
        qmul(W[q], U[b], wu);
        qmul_conj_l(U[a], wu, prod);
        S += prod[0];
        for (int d = 0; d < 3; d++) {
            double g = beta * prod[d + 1];
            grad_spoke[a][d] += g;
            grad_spoke[b][d] -= g;
        }
    }
    return beta * S;
}

/* Apply L_{K_{2,2,2,2}}^+ to a gauge-invariant vector g[8][3] (sum_a g[a] == 0) */
static void apply_Lpinv_su2(const double g[8][3], double out[8][3]) {
    const double c1 = 1.0 / 6.0;
    const double c2 = 1.0 / 48.0;
    for (int k = 0; k < 4; k++) {
        int a = 2 * k, b = 2 * k + 1;
        for (int d = 0; d < 3; d++) {
            double s = g[a][d] + g[b][d];
            out[a][d] = c1 * g[a][d] - c2 * s;
            out[b][d] = c1 * g[b][d] - c2 * s;
        }
    }
}

/* Quadratic form <v, L_{K_{2,2,2,2}} v> = sum_{(a,b) in P_v} |v_a - v_b|^2 */
static double quad_L_su2(const double v[8][3]) {
    double acc = 0.0;
    for (int q = 0; q < 24; q++) {
        int a = PAIRS[q][0], b = PAIRS[q][1];
        for (int d = 0; d < 3; d++) {
            double diff = v[a][d] - v[b][d];
            acc += diff * diff;
        }
    }
    return acc;
}

/* Sample xi ~ N(0, L^+) in H_v = {sum_a xi_a = 0} */
static void sample_Lpinv_noise_su2(rng_t *r, double xi[8][3]) {
    const double inv_s12 = 0.28867513459481288225; /* 1 / sqrt(12) */
    const double inv_s16 = 0.25;                   /* 1 / sqrt(16) */
    double zm[4][3], zp[4][3];
    double mean_p[3] = {0.0, 0.0, 0.0};
    for (int k = 0; k < 4; k++) {
        for (int d = 0; d < 3; d++) {
            zm[k][d] = rng_normal(r);
            zp[k][d] = rng_normal(r);
            mean_p[d] += zp[k][d];
        }
    }
    for (int d = 0; d < 3; d++) mean_p[d] *= 0.25;
    for (int k = 0; k < 4; k++) {
        int a = 2 * k, b = 2 * k + 1;
        for (int d = 0; d < 3; d++) {
            double p8 = (zp[k][d] - mean_p[d]) * inv_s16;
            double p6 = zm[k][d] * inv_s12;
            xi[a][d] =  p6 + p8;
            xi[b][d] = -p6 + p8;
        }
    }
}

int sv_mala_autocorr_su2(
    double beta,
    const double *W_in,   /* 24 * 4 */
    const double *c_mat,  /* K_obs * M_SU2 row-major */
    int K_obs,
    int n_therm_hb,
    int n_steps,
    double dt,
    int stride,
    int max_lag,
    uint64_t seed,
    double *acf_out,      /* K_obs * (max_lag + 1) */
    double *acc_rate_out
) {
    init_topo();
    if (K_obs < 1 || n_steps < 10 || stride < 1 || max_lag < 1) return -1;
    int n_rec = n_steps / stride;
    if (n_rec <= max_lag + 10) return -2;

    double W[24][4];
    for (int q = 0; q < 24; q++)
        for (int c = 0; c < 4; c++)
            W[q][c] = W_in[4 * q + c];

    rng_t r;
    rng_init(&r, seed);

    double U[8][4];
    for (int a = 0; a < 8; a++) qrand_haar(&r, U[a]);
    for (int t = 0; t < n_therm_hb; t++) hb_sweep_su2(U, W, beta, &r);

    double g[8][3], mu[8][3];
    double S_cur = su2_action_and_grad(U, W, beta, g);
    apply_Lpinv_su2(g, mu);

    double *series = (double *)malloc((size_t)K_obs * (size_t)n_rec * sizeof(double));
    if (!series) return -3;

    const double s2dt = sqrt(2.0 * dt);
    const double inv_4dt = 1.0 / (4.0 * dt);
    long n_acc = 0;
    int rec_idx = 0;
    double f_cur[M_SU2], G_dum[M_SU2][24];

    for (int step = 0; step < n_steps; step++) {
        double xi[8][3], delta[8][3], U_prop[8][4];
        sample_Lpinv_noise_su2(&r, xi);
        for (int a = 0; a < 8; a++) {
            for (int d = 0; d < 3; d++) {
                delta[a][d] = dt * mu[a][d] + s2dt * xi[a][d];
            }
            double eq[4];
            qexp_im(delta[a], eq);
            qmul(U[a], eq, U_prop[a]);
            /* Periodically renormalize */
            if ((step & 63) == 0) qnorm(U_prop[a]);
        }

        double g_prop[8][3], mu_prop[8][3];
        double S_prop = su2_action_and_grad(U_prop, W, beta, g_prop);
        apply_Lpinv_su2(g_prop, mu_prop);

        /* Forward residual: delta - dt*mu == s2dt*xi; Reverse residual: -delta - dt*mu_prop */
        double res_f[8][3], res_r[8][3];
        for (int a = 0; a < 8; a++) {
            for (int d = 0; d < 3; d++) {
                res_f[a][d] =  delta[a][d] - dt * mu[a][d];
                res_r[a][d] = -delta[a][d] - dt * mu_prop[a][d];
            }
        }
        double log_alpha = (S_prop - S_cur)
                         - inv_4dt * (quad_L_su2(res_r) - quad_L_su2(res_f));

        if (log_alpha >= 0.0 || log(rng_uniform_pos(&r)) < log_alpha) {
            memcpy(U, U_prop, sizeof(U));
            memcpy(mu, mu_prop, sizeof(mu));
            S_cur = S_prop;
            n_acc++;
        }

        if ((step % stride) == 0 && rec_idx < n_rec) {
            eval_basis_su2(U, W, 0, f_cur, G_dum);
            for (int k = 0; k < K_obs; k++) {
                const double *ck = c_mat + (size_t)k * M_SU2;
                double val = 0.0;
                for (int i = 0; i < M_SU2; i++) val += ck[i] * f_cur[i];
                series[(size_t)k * (size_t)n_rec + (size_t)rec_idx] = val;
            }
            rec_idx++;
        }
    }

    *acc_rate_out = (double)n_acc / (double)n_steps;

    /* Compute normalized autocorrelation for each observable k = 0..K_obs-1 */
    for (int k = 0; k < K_obs; k++) {
        const double *x = series + (size_t)k * (size_t)n_rec;
        double mean = 0.0;
        for (int t = 0; t < n_rec; t++) mean += x[t];
        mean /= (double)n_rec;

        double var = 0.0;
        for (int t = 0; t < n_rec; t++) {
            double dx = x[t] - mean;
            var += dx * dx;
        }
        var /= (double)n_rec;
        double *outk = acf_out + (size_t)k * (size_t)(max_lag + 1);
        outk[0] = 1.0;
        if (var < 1e-18) {
            for (int lag = 1; lag <= max_lag; lag++) outk[lag] = 0.0;
            continue;
        }
        for (int lag = 1; lag <= max_lag; lag++) {
            double acc = 0.0;
            int cnt = n_rec - lag;
            for (int t = 0; t < cnt; t++) {
                acc += (x[t] - mean) * (x[t + lag] - mean);
            }
            outk[lag] = (acc / (double)cnt) / var;
        }
    }

    free(series);
    return 0;
}
