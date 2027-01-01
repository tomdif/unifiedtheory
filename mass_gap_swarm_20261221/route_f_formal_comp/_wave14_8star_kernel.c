/*
 * _wave14_8star_kernel.c
 *
 * Block-Diagonal-Accelerated (64x faster!) 8-Star Unit 4-Cube W2 Contraction Kernel
 * (B_8STAR: 8 even vertices of [0,1]^4, 64 spokes, 24 internal plaquettes = 48 int pairs,
 *  144 boundary pairs; exact overlapping W2 multiplier sqrt(144/48) = sqrt(3) = 1.73205)
 * for 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2.
 *
 * Exploits exact block-diagonality of L_{bdy}^+ = \bigoplus_{s=0}^7 L_{bdy,s}^+
 * and L_{int}^+ = \bigoplus_{s=0}^7 L_{int,s}^+:
 *   - A_bdy is 8 independent M_bdy_s x M_bdy_s blocks (72x72 for SU2/O2, 36x36 for U1)
 *   - A_int is 8 independent M_int_s x M_int_s blocks (24x24 for SU2/O2, 12x12 for U1)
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
    uint64_t x = seed ^ 0xbb67ae8584caa73bULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0; r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_uniform(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_uniform_pos(rng_t *r) { double u = rng_uniform(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_uniform_pos(r)));
    double ang = 2.0 * M_PI * rng_uniform(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

/* Quaternion & Group Primitives */
static inline void qmul(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    out[1] = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    out[2] = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    out[3] = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
}

static inline void qmul_conj_r(const double a[4], const double b[4], double out[4]) {
    out[0] =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    out[1] = -a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    out[2] = -a[0]*b[2] + a[1]*b[3] + a[2]*b[0] - a[3]*b[1];
    out[3] = -a[0]*b[3] - a[1]*b[2] + a[2]*b[1] + a[3]*b[0];
}

static inline void qmul_conj_l(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    out[1] = a[0]*b[1] - a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    out[2] = a[0]*b[2] + a[1]*b[3] - a[2]*b[0] - a[3]*b[1];
    out[3] = a[0]*b[3] - a[1]*b[2] + a[2]*b[1] - a[3]*b[0];
}

static inline void qrand_haar(rng_t *r, double q[4]) {
    q[0] = rng_normal(r); q[1] = rng_normal(r); q[2] = rng_normal(r); q[3] = rng_normal(r);
    double inv = 1.0 / sqrt(q[0]*q[0] + q[1]*q[1] + q[2]*q[2] + q[3]*q[3]);
    q[0] *= inv; q[1] *= inv; q[2] *= inv; q[3] *= inv;
}

static void sample_su2_hb(rng_t *r, double kappa, double X[4]) {
    if (kappa < 1e-7) { qrand_haar(r, X); return; }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_uniform(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 > 1.0)  x0 = 1.0;
            double v = rng_uniform(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_uniform_pos(r), r2 = rng_uniform_pos(r);
            double c3 = cos(2.0 * M_PI * rng_uniform(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_uniform(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double sc = rad / sqrt(v1*v1 + v2*v2 + v3*v3);
    X[0] = x0; X[1] = sc * v1; X[2] = sc * v2; X[3] = sc * v3;
}

static double sample_von_mises(rng_t *r, double kappa) {
    if (kappa < 1e-6) return (2.0 * rng_uniform(r) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_uniform(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_uniform_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_uniform(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

static double log_bessel_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75); y *= y;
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

static inline void o2_mul(int s1, double t1, int s2, double t2, int *so, double *to) {
    *so = s1 ^ s2;
    *to = (s2 ? -t1 : t1) + t2;
}

static inline void o2_inv(int s, double t, int *so, double *to) {
    *so = s;
    *to = s ? t : -t;
}

static inline void pair_grad_im_su2(const double Ua[4], const double Ub[4], double g_im[4][3]) {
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

static void symmetrize_mat(double *mat, int M) {
    for (int i = 0; i < M; i++)
        for (int j = i + 1; j < M; j++)
            mat[j * M + i] = mat[i * M + j];
}

/* ============================================================================
 * Block-Diagonal B_8STAR Sampler (n_stars = 8, n_bdy_s = 18, n_int_s = 6)
 *
 * Ordering convention (enforced by Python geometry builder!):
 *   bdy_pairs[144 * 2] : grouped by star s = 0..7, 18 pairs per star!
 *   int_pairs[48 * 2]  : grouped by star s = 0..7,  6 pairs per star!
 *   int_plaqs[24 * 4]  : (a1, a2, b1, b2) gluing X_{a1,a2} to X_{b1,b2}.
 *
 * Outputs (for n_blocks blocks):
 *   block_means[n_blocks * M]
 *   block_B[n_blocks * M * M]                      (M = (144 + 48) * d_G)
 *   block_Abdy_diag[n_blocks * 8 * M_bs * M_bs]    (8 star-diagonal blocks!)
 *   block_Aint_diag[n_blocks * 8 * M_is * M_is]    (8 star-diagonal blocks!)
 *   summary[4]
 * ============================================================================ */
#define N_STARS 8
#define N_SPOKES 64
#define N_BDY_S 18
#define N_INT_S 6
#define N_BDY_TOT 144
#define N_INT_TOT 48
#define N_INT_PLAQS 24

/* ---------- 1. 4D SU(2) B_8STAR ---------- */
int b8star_measure_su2(
    const int *bdy_pairs,       /* 144 * 2, grouped 18/star */
    const int *int_pairs,       /* 48 * 2, grouped 6/star */
    const int *int_plaqs,       /* 24 * 4 */
    const double *Lbdy_sr,      /* 8 * 8 * 8 */
    const double *Lint_sr,      /* 8 * 8 * 8 */
    double beta,
    const double *W_bdy,        /* 144 * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * 768 */
    double *block_B,            /* n_blocks * 768 * 768 */
    double *block_Abdy_diag,    /* n_blocks * 8 * 72 * 72 */
    double *block_Aint_diag,    /* n_blocks * 8 * 24 * 24 */
    double *summary             /* [4]: bdy_act, int_act, n_used, 0 */
) {
    const int M_bs = 4 * N_BDY_S;   /* 72 */
    const int M_is = 4 * N_INT_S;   /* 24 */
    const int M_bdy = 4 * N_BDY_TOT;/* 576 */
    const int M_int = 4 * N_INT_TOT;/* 192 */
    const int M = M_bdy + M_int;    /* 768 */
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    int bdy_deg[N_SPOKES] = {0};
    int bdy_nbr[N_SPOKES][6], bdy_edge[N_SPOKES][6], bdy_sgn[N_SPOKES][6];
    for (int q = 0; q < N_BDY_TOT; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[N_SPOKES] = {0};
    int int_partner[N_SPOKES][6], int_o1[N_SPOKES][6], int_o2[N_SPOKES][6];
    for (int p = 0; p < N_INT_PLAQS; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    double U[N_SPOKES][4];
    for (int a = 0; a < N_SPOKES; a++) qrand_haar(&r, U[a]);
    int perm[N_SPOKES];
    for (int i = 0; i < N_SPOKES; i++) perm[i] = i;

    /* Thermalize */
    for (int t = 0; t < n_therm; t++) {
        for (int i = N_SPOKES - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < N_SPOKES; idx++) {
            int a = perm[idx];
            double S[4] = {0, 0, 0, 0};
            for (int m = 0; m < bdy_deg[a]; m++) {
                double prod[4];
                if (bdy_sgn[a][m] == 1) qmul(&W_bdy[4*bdy_edge[a][m]], U[bdy_nbr[a][m]], prod);
                else qmul_conj_l(&W_bdy[4*bdy_edge[a][m]], U[bdy_nbr[a][m]], prod);
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
            }
            for (int m = 0; m < int_deg[a]; m++) {
                double xo[4], prod[4];
                qmul_conj_r(U[int_o1[a][m]], U[int_o2[a][m]], xo);
                qmul(xo, U[int_partner[a][m]], prod);
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
            }
            double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
            double X[4];
            sample_su2_hb(&r, beta * nrm, X);
            if (nrm > 1e-12) {
                double inv = 1.0 / nrm;
                double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv};
                qmul(X, Sbar, U[a]);
            } else memcpy(U[a], X, 4 * sizeof(double));
        }
    }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *Gb_s = (double *)malloc((size_t)N_STARS * (size_t)M_bs * (size_t)(24 * CHUNK) * sizeof(double));
    double *Gi_s = (double *)malloc((size_t)N_STARS * (size_t)M_is * (size_t)(24 * CHUNK) * sizeof(double));
    if (!F_buf || !Gb_s || !Gi_s) { free(F_buf); free(Gb_s); free(Gi_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M;
        double *bB = block_B + (size_t)blk * M * M;
        double *bAb = block_Abdy_diag + (size_t)blk * N_STARS * M_bs * M_bs;
        double *bAi = block_Aint_diag + (size_t)blk * N_STARS * M_is * M_is;
        memset(bm, 0, (size_t)M * sizeof(double));
        memset(bB, 0, (size_t)M * M * sizeof(double));
        memset(bAb, 0, (size_t)N_STARS * M_bs * M_bs * sizeof(double));
        memset(bAi, 0, (size_t)N_STARS * M_is * M_is * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = N_SPOKES - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < N_SPOKES; idx++) {
                        int a = perm[idx];
                        double S[4] = {0, 0, 0, 0};
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            double prod[4];
                            if (bdy_sgn[a][m] == 1) qmul(&W_bdy[4*bdy_edge[a][m]], U[bdy_nbr[a][m]], prod);
                            else qmul_conj_l(&W_bdy[4*bdy_edge[a][m]], U[bdy_nbr[a][m]], prod);
                            S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            double xo[4], prod[4];
                            qmul_conj_r(U[int_o1[a][m]], U[int_o2[a][m]], xo);
                            qmul(xo, U[int_partner[a][m]], prod);
                            S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
                        }
                        double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
                        double X[4];
                        sample_su2_hb(&r, beta * nrm, X);
                        if (nrm > 1e-12) {
                            double inv = 1.0 / nrm;
                            double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv};
                            qmul(X, Sbar, U[a]);
                        } else memcpy(U[a], X, 4 * sizeof(double));
                    }
                }

                double act_b = 0.0;
                for (int st = 0; st < N_STARS; st++) {
                    const double *Rs = Lbdy_sr + (size_t)st * 64;
                    double *Gb_st = Gb_s + (size_t)st * M_bs * (24 * ch);
                    for (int lq = 0; lq < N_BDY_S; lq++) {
                        int q = st * N_BDY_S + lq;
                        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                        int la = a & 7, lb = b & 7;
                        double Xq[4], gim[4][3];
                        qmul_conj_r(U[a], U[b], Xq);
                        act_b += W_bdy[4*q]*Xq[0] + W_bdy[4*q+1]*Xq[1] + W_bdy[4*q+2]*Xq[2] + W_bdy[4*q+3]*Xq[3];
                        pair_grad_im_su2(U[a], U[b], gim);
                        for (int c = 0; c < 4; c++) {
                            int row_f = 4 * q + c;
                            int row_l = 4 * lq + c;
                            bm[row_f] += Xq[c];
                            F_buf[row_f * ch + k] = Xq[c];
                            double *gr = Gb_st + (size_t)row_l * (size_t)(24 * ch) + (size_t)(24 * k);
                            for (int ri = 0; ri < 8; ri++) {
                                double coef = Rs[ri * 8 + la] - Rs[ri * 8 + lb];
                                gr[3*ri+0] = coef * gim[c][0];
                                gr[3*ri+1] = coef * gim[c][1];
                                gr[3*ri+2] = coef * gim[c][2];
                            }
                        }
                    }

                    const double *Qs = Lint_sr + (size_t)st * 64;
                    double *Gi_st = Gi_s + (size_t)st * M_is * (24 * ch);
                    for (int lr = 0; lr < N_INT_S; lr++) {
                        int rp = st * N_INT_S + lr;
                        int a = int_pairs[2*rp], b = int_pairs[2*rp + 1];
                        int la = a & 7, lb = b & 7;
                        double Xr[4], gim[4][3];
                        qmul_conj_r(U[a], U[b], Xr);
                        pair_grad_im_su2(U[a], U[b], gim);
                        for (int c = 0; c < 4; c++) {
                            int row_f = M_bdy + 4 * rp + c;
                            int row_l = 4 * lr + c;
                            bm[row_f] += Xr[c];
                            F_buf[row_f * ch + k] = Xr[c];
                            double *gr = Gi_st + (size_t)row_l * (size_t)(24 * ch) + (size_t)(24 * k);
                            for (int ri = 0; ri < 8; ri++) {
                                double coef = Qs[ri * 8 + la] - Qs[ri * 8 + lb];
                                gr[3*ri+0] = coef * gim[c][0];
                                gr[3*ri+1] = coef * gim[c][1];
                                gr[3*ri+2] = coef * gim[c][2];
                            }
                        }
                    }
                }
                sum_bdy_act += act_b / (double)N_BDY_TOT;
                double act_i = 0.0;
                for (int p = 0; p < N_INT_PLAQS; p++) {
                    double x1[4], x2[4];
                    qmul_conj_r(U[int_plaqs[4*p+0]], U[int_plaqs[4*p+1]], x1);
                    qmul_conj_r(U[int_plaqs[4*p+2]], U[int_plaqs[4*p+3]], x2);
                    act_i += x1[0]*x2[0] + x1[1]*x2[1] + x1[2]*x2[2] + x1[3]*x2[3];
                }
                sum_int_act += act_i / (double)N_INT_PLAQS;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, ch, 1.0, F_buf, ch, 1.0, bB, M);
            for (int st = 0; st < N_STARS; st++) {
                double *Gb_st = Gb_s + (size_t)st * M_bs * (24 * ch);
                double *Gi_st = Gi_s + (size_t)st * M_is * (24 * ch);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_bs, 24 * ch, 1.0, Gb_st, 24 * ch, 1.0, bAb + (size_t)st * M_bs * M_bs, M_bs);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_is, 24 * ch, 1.0, Gi_st, 24 * ch, 1.0, bAi + (size_t)st * M_is * M_is, M_is);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                bB[i * M + j] = bB[i * M + j] * inv_pb - bm[i] * bm[j];
        for (int st = 0; st < N_STARS; st++) {
            double *Ab_st = bAb + (size_t)st * M_bs * M_bs;
            double *Ai_st = bAi + (size_t)st * M_is * M_is;
            symmetrize_mat(Ab_st, M_bs);
            symmetrize_mat(Ai_st, M_is);
            for (int i = 0; i < M_bs * M_bs; i++) Ab_st[i] *= inv_pb;
            for (int i = 0; i < M_is * M_is; i++) Ai_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)total_n;
    summary[1] = sum_int_act / (double)total_n;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gb_s); free(Gi_s);
    return 0;
}

/* ---------- 2. 4D U(1) B_8STAR (KT-1 Control) ---------- */
int b8star_measure_u1(
    const int *bdy_pairs,
    const int *int_pairs,
    const int *int_plaqs,
    const double *Lbdy_sr,
    const double *Lint_sr,
    double beta,
    const double *W_ang_bdy,    /* 144 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * 384 */
    double *block_B,            /* n_blocks * 384 * 384 */
    double *block_Abdy_diag,    /* n_blocks * 8 * 36 * 36 */
    double *block_Aint_diag,    /* n_blocks * 8 * 12 * 12 */
    double *summary
) {
    const int M_bs = 2 * N_BDY_S;   /* 36 */
    const int M_is = 2 * N_INT_S;   /* 12 */
    const int M_bdy = 2 * N_BDY_TOT;/* 288 */
    const int M_int = 2 * N_INT_TOT;/* 96 */
    const int M = M_bdy + M_int;    /* 384 */
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    int bdy_deg[N_SPOKES] = {0};
    int bdy_nbr[N_SPOKES][6], bdy_edge[N_SPOKES][6], bdy_sgn[N_SPOKES][6];
    for (int q = 0; q < N_BDY_TOT; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[N_SPOKES] = {0};
    int int_partner[N_SPOKES][6], int_o1[N_SPOKES][6], int_o2[N_SPOKES][6];
    for (int p = 0; p < N_INT_PLAQS; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    double th[N_SPOKES];
    for (int a = 0; a < N_SPOKES; a++) th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
    int perm[N_SPOKES];
    for (int i = 0; i < N_SPOKES; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = N_SPOKES - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < N_SPOKES; idx++) {
            int a = perm[idx];
            double Sx = 0.0, Sy = 0.0;
            for (int m = 0; m < bdy_deg[a]; m++) {
                double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * W_ang_bdy[bdy_edge[a][m]];
                Sx += cos(ang); Sy += sin(ang);
            }
            for (int m = 0; m < int_deg[a]; m++) {
                double ang = th[int_partner[a][m]] + (th[int_o1[a][m]] - th[int_o2[a][m]]);
                Sx += cos(ang); Sy += sin(ang);
            }
            th[a] = atan2(Sy, Sx) + sample_von_mises(&r, beta * sqrt(Sx*Sx + Sy*Sy));
        }
    }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *Gb_s = (double *)malloc((size_t)N_STARS * (size_t)M_bs * (size_t)(8 * CHUNK) * sizeof(double));
    double *Gi_s = (double *)malloc((size_t)N_STARS * (size_t)M_is * (size_t)(8 * CHUNK) * sizeof(double));
    if (!F_buf || !Gb_s || !Gi_s) { free(F_buf); free(Gb_s); free(Gi_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M;
        double *bB = block_B + (size_t)blk * M * M;
        double *bAb = block_Abdy_diag + (size_t)blk * N_STARS * M_bs * M_bs;
        double *bAi = block_Aint_diag + (size_t)blk * N_STARS * M_is * M_is;
        memset(bm, 0, (size_t)M * sizeof(double));
        memset(bB, 0, (size_t)M * M * sizeof(double));
        memset(bAb, 0, (size_t)N_STARS * M_bs * M_bs * sizeof(double));
        memset(bAi, 0, (size_t)N_STARS * M_is * M_is * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = N_SPOKES - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < N_SPOKES; idx++) {
                        int a = perm[idx];
                        double Sx = 0.0, Sy = 0.0;
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * W_ang_bdy[bdy_edge[a][m]];
                            Sx += cos(ang); Sy += sin(ang);
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            double ang = th[int_partner[a][m]] + (th[int_o1[a][m]] - th[int_o2[a][m]]);
                            Sx += cos(ang); Sy += sin(ang);
                        }
                        th[a] = atan2(Sy, Sx) + sample_von_mises(&r, beta * sqrt(Sx*Sx + Sy*Sy));
                    }
                }

                double act_b = 0.0;
                for (int st = 0; st < N_STARS; st++) {
                    const double *Rs = Lbdy_sr + (size_t)st * 64;
                    double *Gb_st = Gb_s + (size_t)st * M_bs * (8 * ch);
                    for (int lq = 0; lq < N_BDY_S; lq++) {
                        int q = st * N_BDY_S + lq;
                        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                        int la = a & 7, lb = b & 7;
                        double d = th[a] - th[b], cd = cos(d), sd = sin(d);
                        act_b += cos(d - W_ang_bdy[q]);
                        int r0 = 2 * q, r1 = 2 * q + 1;
                        bm[r0] += cd; bm[r1] += sd;
                        F_buf[r0 * ch + k] = cd; F_buf[r1 * ch + k] = sd;
                        double *g0 = Gb_st + (size_t)(2*lq) * (size_t)(8 * ch) + (size_t)(8 * k);
                        double *g1 = Gb_st + (size_t)(2*lq+1) * (size_t)(8 * ch) + (size_t)(8 * k);
                        for (int ri = 0; ri < 8; ri++) {
                            double coef = Rs[ri * 8 + la] - Rs[ri * 8 + lb];
                            g0[ri] = -coef * sd;
                            g1[ri] =  coef * cd;
                        }
                    }

                    const double *Qs = Lint_sr + (size_t)st * 64;
                    double *Gi_st = Gi_s + (size_t)st * M_is * (8 * ch);
                    for (int lr = 0; lr < N_INT_S; lr++) {
                        int rp = st * N_INT_S + lr;
                        int a = int_pairs[2*rp], b = int_pairs[2*rp + 1];
                        int la = a & 7, lb = b & 7;
                        double d = th[a] - th[b], cd = cos(d), sd = sin(d);
                        int r0 = M_bdy + 2 * rp, r1 = M_bdy + 2 * rp + 1;
                        bm[r0] += cd; bm[r1] += sd;
                        F_buf[r0 * ch + k] = cd; F_buf[r1 * ch + k] = sd;
                        double *g0 = Gi_st + (size_t)(2*lr) * (size_t)(8 * ch) + (size_t)(8 * k);
                        double *g1 = Gi_st + (size_t)(2*lr+1) * (size_t)(8 * ch) + (size_t)(8 * k);
                        for (int ri = 0; ri < 8; ri++) {
                            double coef = Qs[ri * 8 + la] - Qs[ri * 8 + lb];
                            g0[ri] = -coef * sd;
                            g1[ri] =  coef * cd;
                        }
                    }
                }
                sum_bdy_act += act_b / (double)N_BDY_TOT;
                double act_i = 0.0;
                for (int p = 0; p < N_INT_PLAQS; p++) {
                    double d1 = th[int_plaqs[4*p+0]] - th[int_plaqs[4*p+1]];
                    double d2 = th[int_plaqs[4*p+2]] - th[int_plaqs[4*p+3]];
                    act_i += cos(d1 - d2);
                }
                sum_int_act += act_i / (double)N_INT_PLAQS;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, ch, 1.0, F_buf, ch, 1.0, bB, M);
            for (int st = 0; st < N_STARS; st++) {
                double *Gb_st = Gb_s + (size_t)st * M_bs * (8 * ch);
                double *Gi_st = Gi_s + (size_t)st * M_is * (8 * ch);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_bs, 8 * ch, 1.0, Gb_st, 8 * ch, 1.0, bAb + (size_t)st * M_bs * M_bs, M_bs);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_is, 8 * ch, 1.0, Gi_st, 8 * ch, 1.0, bAi + (size_t)st * M_is * M_is, M_is);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                bB[i * M + j] = bB[i * M + j] * inv_pb - bm[i] * bm[j];
        for (int st = 0; st < N_STARS; st++) {
            double *Ab_st = bAb + (size_t)st * M_bs * M_bs;
            double *Ai_st = bAi + (size_t)st * M_is * M_is;
            symmetrize_mat(Ab_st, M_bs);
            symmetrize_mat(Ai_st, M_is);
            for (int i = 0; i < M_bs * M_bs; i++) Ab_st[i] *= inv_pb;
            for (int i = 0; i < M_is * M_is; i++) Ai_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)total_n;
    summary[1] = sum_int_act / (double)total_n;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gb_s); free(Gi_s);
    return 0;
}

/* ---------- 3. 4D O(2) = U(1) \rtimes Z_2 B_8STAR (KT-2 Control) ---------- */
int b8star_measure_o2(
    const int *bdy_pairs,
    const int *int_pairs,
    const int *int_plaqs,
    const double *Lbdy_sr,
    const double *Lint_sr,
    double beta,
    const int *W_sig_bdy,       /* 144 */
    const double *W_ang_bdy,    /* 144 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * 768 */
    double *block_B,            /* n_blocks * 768 * 768 */
    double *block_Abdy_diag,    /* n_blocks * 8 * 72 * 72 */
    double *block_Aint_diag,    /* n_blocks * 8 * 24 * 24 */
    double *summary             /* [4]: bdy_act, int_act, mean_alice_dens, n_used */
) {
    const int M_bs = 4 * N_BDY_S;   /* 72 */
    const int M_is = 4 * N_INT_S;   /* 24 */
    const int M_bdy = 4 * N_BDY_TOT;/* 576 */
    const int M_int = 4 * N_INT_TOT;/* 192 */
    const int M = M_bdy + M_int;    /* 768 */
    if (n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    int bdy_deg[N_SPOKES] = {0};
    int bdy_nbr[N_SPOKES][6], bdy_edge[N_SPOKES][6], bdy_sgn[N_SPOKES][6];
    for (int q = 0; q < N_BDY_TOT; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[N_SPOKES] = {0};
    int int_partner[N_SPOKES][6], int_o1[N_SPOKES][6], int_o2[N_SPOKES][6];
    for (int p = 0; p < N_INT_PLAQS; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    int sig[N_SPOKES];
    double th[N_SPOKES];
    for (int a = 0; a < N_SPOKES; a++) {
        sig[a] = (int)(rng_u64(&r) & 1ULL);
        th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
    }
    int perm[N_SPOKES];
    for (int i = 0; i < N_SPOKES; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = N_SPOKES - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < N_SPOKES; idx++) {
            int a = perm[idx];
            double H[4] = {0, 0, 0, 0};
            for (int m = 0; m < bdy_deg[a]; m++) {
                int b = bdy_nbr[a][m], q = bdy_edge[a][m], sgn = bdy_sgn[a][m];
                int ws, ps; double wt, pt;
                if (sgn == 1) { ws = W_sig_bdy[q]; wt = W_ang_bdy[q]; }
                else o2_inv(W_sig_bdy[q], W_ang_bdy[q], &ws, &wt);
                o2_mul(ws, wt, sig[b], th[b], &ps, &pt);
                if (ps == 0) { H[0] += cos(pt); H[1] += sin(pt); }
                else         { H[2] += cos(pt); H[3] += sin(pt); }
            }
            for (int m = 0; m < int_deg[a]; m++) {
                int o1 = int_o1[a][m], o2 = int_o2[a][m], pt_sp = int_partner[a][m];
                int s2i, sx, ps; double t2i, tx, pt;
                o2_inv(sig[o2], th[o2], &s2i, &t2i);
                o2_mul(sig[o1], th[o1], s2i, t2i, &sx, &tx);
                o2_mul(sx, tx, sig[pt_sp], th[pt_sp], &ps, &pt);
                if (ps == 0) { H[0] += cos(pt); H[1] += sin(pt); }
                else         { H[2] += cos(pt); H[3] += sin(pt); }
            }
            double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
            double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
            double diff = log_bessel_i0(beta * R1) - log_bessel_i0(beta * R0);
            double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
            if (rng_uniform(&r) < p0) {
                sig[a] = 0; th[a] = atan2(H[1], H[0]) + sample_von_mises(&r, beta * R0);
            } else {
                sig[a] = 1; th[a] = atan2(H[3], H[2]) + sample_von_mises(&r, beta * R1);
            }
        }
    }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *Gb_s = (double *)malloc((size_t)N_STARS * (size_t)M_bs * (size_t)(8 * CHUNK) * sizeof(double));
    double *Gi_s = (double *)malloc((size_t)N_STARS * (size_t)M_is * (size_t)(8 * CHUNK) * sizeof(double));
    if (!F_buf || !Gb_s || !Gi_s) { free(F_buf); free(Gb_s); free(Gi_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0, sum_alice = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M;
        double *bB = block_B + (size_t)blk * M * M;
        double *bAb = block_Abdy_diag + (size_t)blk * N_STARS * M_bs * M_bs;
        double *bAi = block_Aint_diag + (size_t)blk * N_STARS * M_is * M_is;
        memset(bm, 0, (size_t)M * sizeof(double));
        memset(bB, 0, (size_t)M * M * sizeof(double));
        memset(bAb, 0, (size_t)N_STARS * M_bs * M_bs * sizeof(double));
        memset(bAi, 0, (size_t)N_STARS * M_is * M_is * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = N_SPOKES - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < N_SPOKES; idx++) {
                        int a = perm[idx];
                        double H[4] = {0, 0, 0, 0};
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            int b = bdy_nbr[a][m], q = bdy_edge[a][m], sgn = bdy_sgn[a][m];
                            int ws, ps; double wt, pt;
                            if (sgn == 1) { ws = W_sig_bdy[q]; wt = W_ang_bdy[q]; }
                            else o2_inv(W_sig_bdy[q], W_ang_bdy[q], &ws, &wt);
                            o2_mul(ws, wt, sig[b], th[b], &ps, &pt);
                            if (ps == 0) { H[0] += cos(pt); H[1] += sin(pt); }
                            else         { H[2] += cos(pt); H[3] += sin(pt); }
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            int o1 = int_o1[a][m], o2 = int_o2[a][m], pt_sp = int_partner[a][m];
                            int s2i, sx, ps; double t2i, tx, pt;
                            o2_inv(sig[o2], th[o2], &s2i, &t2i);
                            o2_mul(sig[o1], th[o1], s2i, t2i, &sx, &tx);
                            o2_mul(sx, tx, sig[pt_sp], th[pt_sp], &ps, &pt);
                            if (ps == 0) { H[0] += cos(pt); H[1] += sin(pt); }
                            else         { H[2] += cos(pt); H[3] += sin(pt); }
                        }
                        double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
                        double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
                        double diff = log_bessel_i0(beta * R1) - log_bessel_i0(beta * R0);
                        double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
                        if (rng_uniform(&r) < p0) {
                            sig[a] = 0; th[a] = atan2(H[1], H[0]) + sample_von_mises(&r, beta * R0);
                        } else {
                            sig[a] = 1; th[a] = atan2(H[3], H[2]) + sample_von_mises(&r, beta * R1);
                        }
                    }
                }

                double act_b = 0.0, n_al = 0.0;
                for (int st = 0; st < N_STARS; st++) {
                    const double *Rs = Lbdy_sr + (size_t)st * 64;
                    double *Gb_st = Gb_s + (size_t)st * M_bs * (8 * ch);
                    for (int lq = 0; lq < N_BDY_S; lq++) {
                        int q = st * N_BDY_S + lq;
                        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                        int la = a & 7, lb = b & 7;
                        int sab = sig[a] ^ sig[b];
                        double sgn_b = sig[b] ? -1.0 : 1.0;
                        double tab = sgn_b * (th[a] - th[b]);
                        double ct = cos(tab), st_v = sin(tab);
                        if (sab) n_al += 1.0;
                        if (sab == W_sig_bdy[q]) act_b += cos(tab - W_ang_bdy[q]);
                        double vx[4] = {0, 0, 0, 0};
                        if (sab == 0) { vx[0] = ct; vx[1] = st_v; }
                        else          { vx[2] = ct; vx[3] = st_v; }
                        for (int c = 0; c < 4; c++) {
                            int row_f = 4 * q + c;
                            bm[row_f] += vx[c];
                            F_buf[row_f * ch + k] = vx[c];
                            double *gr = Gb_st + (size_t)(4*lq + c) * (size_t)(8 * ch) + (size_t)(8 * k);
                            int active = (sab == 0) ? (c < 2) : (c >= 2);
                            if (!active) {
                                memset(gr, 0, 8 * sizeof(double));
                            } else {
                                double deriv = ((c & 1) == 0 ? -st_v : ct) * sgn_b;
                                for (int ri = 0; ri < 8; ri++)
                                    gr[ri] = (Rs[ri * 8 + la] - Rs[ri * 8 + lb]) * deriv;
                            }
                        }
                    }

                    const double *Qs = Lint_sr + (size_t)st * 64;
                    double *Gi_st = Gi_s + (size_t)st * M_is * (8 * ch);
                    for (int lr = 0; lr < N_INT_S; lr++) {
                        int rp = st * N_INT_S + lr;
                        int a = int_pairs[2*rp], b = int_pairs[2*rp + 1];
                        int la = a & 7, lb = b & 7;
                        int sab = sig[a] ^ sig[b];
                        double sgn_b = sig[b] ? -1.0 : 1.0;
                        double tab = sgn_b * (th[a] - th[b]);
                        double ct = cos(tab), st_v = sin(tab);
                        double vx[4] = {0, 0, 0, 0};
                        if (sab == 0) { vx[0] = ct; vx[1] = st_v; }
                        else          { vx[2] = ct; vx[3] = st_v; }
                        for (int c = 0; c < 4; c++) {
                            int row_f = M_bdy + 4 * rp + c;
                            bm[row_f] += vx[c];
                            F_buf[row_f * ch + k] = vx[c];
                            double *gr = Gi_st + (size_t)(4*lr + c) * (size_t)(8 * ch) + (size_t)(8 * k);
                            int active = (sab == 0) ? (c < 2) : (c >= 2);
                            if (!active) {
                                memset(gr, 0, 8 * sizeof(double));
                            } else {
                                double deriv = ((c & 1) == 0 ? -st_v : ct) * sgn_b;
                                for (int ri = 0; ri < 8; ri++)
                                    gr[ri] = (Qs[ri * 8 + la] - Qs[ri * 8 + lb]) * deriv;
                            }
                        }
                    }
                }
                sum_bdy_act += act_b / (double)N_BDY_TOT;
                sum_alice += n_al / (double)N_BDY_TOT;
                double act_i = 0.0;
                for (int p = 0; p < N_INT_PLAQS; p++) {
                    int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
                    int s1 = sig[a1] ^ sig[a2], s2 = sig[b1] ^ sig[b2];
                    if (s1 == s2) {
                        double t1 = (sig[a2] ? -1.0 : 1.0) * (th[a1] - th[a2]);
                        double t2 = (sig[b2] ? -1.0 : 1.0) * (th[b1] - th[b2]);
                        act_i += cos(t1 - t2);
                    }
                }
                sum_int_act += act_i / (double)N_INT_PLAQS;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, ch, 1.0, F_buf, ch, 1.0, bB, M);
            for (int st = 0; st < N_STARS; st++) {
                double *Gb_st = Gb_s + (size_t)st * M_bs * (8 * ch);
                double *Gi_st = Gi_s + (size_t)st * M_is * (8 * ch);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_bs, 8 * ch, 1.0, Gb_st, 8 * ch, 1.0, bAb + (size_t)st * M_bs * M_bs, M_bs);
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans,
                            M_is, 8 * ch, 1.0, Gi_st, 8 * ch, 1.0, bAi + (size_t)st * M_is * M_is, M_is);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                bB[i * M + j] = bB[i * M + j] * inv_pb - bm[i] * bm[j];
        for (int st = 0; st < N_STARS; st++) {
            double *Ab_st = bAb + (size_t)st * M_bs * M_bs;
            double *Ai_st = bAi + (size_t)st * M_is * M_is;
            symmetrize_mat(Ab_st, M_bs);
            symmetrize_mat(Ai_st, M_is);
            for (int i = 0; i < M_bs * M_bs; i++) Ab_st[i] *= inv_pb;
            for (int i = 0; i < M_is * M_is; i++) Ai_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)total_n;
    summary[1] = sum_int_act / (double)total_n;
    summary[2] = sum_alice / (double)total_n;
    summary[3] = (double)total_n;

    free(F_buf); free(Gb_s); free(Gi_s);
    return 0;
}
