/*
 * _wave14_5_e2_kernel.c
 *
 * Route E Theorem E2: Rigorous Global Overlapping FULL-Block W2 Contraction Kernel
 * for B_4STAR (n_stars=4, 32 spokes, 84 bdy + 12 int = 96 full pairs, mult = sqrt(7/8))
 * and B_8STAR (n_stars=8, 64 spokes, 144 bdy + 48 int = 192 full pairs, mult = sqrt(3)/2)
 * across 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2.
 *
 * Uses exact FULL K_{2,2,2,2} metric Lfull_sr = (L_{K_{2,2,2,2}}^+)^{1/2} on EVERY star,
 * exploiting exact star-block-diagonality of A_full = \bigoplus_{s=0}^{n_stars-1} A_{full,s}.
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
    uint64_t x = seed ^ 0x517cc1b727220a95ULL;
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
        return log(1.0 + y*(3.5156229 + y*(3.0899424 + y*(1.2067492 + y*(0.2659732 + y*(0.0360768 + y*0.0045813))))));
    } else {
        double y = 3.75 / ax;
        double p = 0.39894228 + y*(0.01328592 + y*(0.00225319 + y*(-0.00157565
                   + y*(0.00916281 + y*(-0.02057706 + y*(0.02635537 + y*(-0.01647633 + y*0.00392377)))))));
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
 * Generic Multi-Star Theorem E2 Sampler (works for BOTH B_4STAR and B_8STAR!)
 *
 * Geometry ordering (enforced by Python builder):
 *   - n_stars in {4, 8}; n_spokes = 8 * n_stars.
 *   - Each star s has 24 total pairs: n_bdy_s boundary pairs + n_int_s interior pairs
 *     (n_bdy_s + n_int_s == 24: B_4STAR -> 21 + 3; B_8STAR -> 18 + 6).
 *   - full_pairs[n_stars * 24 * 2]: grouped by star s=0..n_stars-1; within star s,
 *     the FIRST n_bdy_s pairs are the boundary pairs, the LAST n_int_s pairs are interior pairs!
 *   - bdy_pairs[n_bdy_tot * 2] matches the boundary subset (in star-major order!).
 *   - Lfull_sr[64]: single 8x8 matrix (L_{K_{2,2,2,2}}^+)^{1/2} (identical for every star!).
 *   - Outputs:
 *       block_means[n_blocks * M_full]
 *       block_B[n_blocks * M_full * M_full]
 *       block_Afull_diag[n_blocks * n_stars * M_fs * M_fs]
 *       (where M_fs = 24 * d_obs: 96 for SU2/O2, 48 for U1; M_full = n_stars * M_fs)
 * ============================================================================ */

#define MAX_SPOKES 64

int e2_multistar_su2(
    int n_stars,
    int n_bdy_s,
    int n_int_s,
    int n_int_plaqs,
    const int *bdy_pairs,       /* (n_stars * n_bdy_s) * 2 */
    const int *int_pairs,       /* (n_stars * n_int_s) * 2 */
    const int *int_plaqs,       /* n_int_plaqs * 4 */
    const double *Lfull_sr,     /* 8 * 8 */
    double beta,
    const double *W_bdy,        /* (n_stars * n_bdy_s) * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * M_full */
    double *block_B,            /* n_blocks * M_full * M_full */
    double *block_Afull_diag,   /* n_blocks * n_stars * 96 * 96 */
    double *summary             /* [4]: bdy_act, int_act, n_used, 0 */
) {
    if (n_stars < 1 || n_stars > 8 || (n_bdy_s + n_int_s) != 24 || n_blocks < 1 || n_meas < n_blocks) return -1;
    const int n_spokes = 8 * n_stars;
    const int n_bdy_tot = n_stars * n_bdy_s;
    const int M_fs = 24 * 4; /* 96 */
    const int M_full = n_stars * M_fs;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    int bdy_deg[MAX_SPOKES] = {0};
    int bdy_nbr[MAX_SPOKES][6], bdy_edge[MAX_SPOKES][6], bdy_sgn[MAX_SPOKES][6];
    for (int q = 0; q < n_bdy_tot; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[MAX_SPOKES] = {0};
    int int_partner[MAX_SPOKES][6], int_o1[MAX_SPOKES][6], int_o2[MAX_SPOKES][6];
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    /* Pre-pack per-star pair list: first n_bdy_s are bdy, last n_int_s are int */
    int star_pairs[8][24][2];
    for (int st = 0; st < n_stars; st++) {
        for (int i = 0; i < n_bdy_s; i++) {
            star_pairs[st][i][0] = bdy_pairs[2*(st*n_bdy_s + i) + 0];
            star_pairs[st][i][1] = bdy_pairs[2*(st*n_bdy_s + i) + 1];
        }
        for (int i = 0; i < n_int_s; i++) {
            star_pairs[st][n_bdy_s + i][0] = int_pairs[2*(st*n_int_s + i) + 0];
            star_pairs[st][n_bdy_s + i][1] = int_pairs[2*(st*n_int_s + i) + 1];
        }
    }

    rng_t r;
    rng_init(&r, seed);
    double U[MAX_SPOKES][4];
    for (int a = 0; a < n_spokes; a++) qrand_haar(&r, U[a]);
    int perm[MAX_SPOKES];
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = n_spokes - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < n_spokes; idx++) {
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
    double *F_buf = (double *)malloc((size_t)M_full * (size_t)CHUNK * sizeof(double));
    double *Gf_s  = (double *)malloc((size_t)n_stars * (size_t)M_fs * (size_t)(24 * CHUNK) * sizeof(double));
    if (!F_buf || !Gf_s) { free(F_buf); free(Gf_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_full;
        double *bB = block_B + (size_t)blk * M_full * M_full;
        double *bAf = block_Afull_diag + (size_t)blk * n_stars * M_fs * M_fs;
        memset(bm, 0, (size_t)M_full * sizeof(double));
        memset(bB, 0, (size_t)M_full * M_full * sizeof(double));
        memset(bAf, 0, (size_t)n_stars * M_fs * M_fs * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = n_spokes - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < n_spokes; idx++) {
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
                for (int st = 0; st < n_stars; st++) {
                    double *Gf_st = Gf_s + (size_t)st * M_fs * (24 * ch);
                    for (int lp = 0; lp < 24; lp++) {
                        int a = star_pairs[st][lp][0], b = star_pairs[st][lp][1];
                        int la = a & 7, lb = b & 7;
                        double Xq[4], gim[4][3];
                        qmul_conj_r(U[a], U[b], Xq);
                        if (lp < n_bdy_s) {
                            int q = st * n_bdy_s + lp;
                            act_b += W_bdy[4*q]*Xq[0] + W_bdy[4*q+1]*Xq[1] + W_bdy[4*q+2]*Xq[2] + W_bdy[4*q+3]*Xq[3];
                        }
                        pair_grad_im_su2(U[a], U[b], gim);
                        for (int c = 0; c < 4; c++) {
                            int row_l = 4 * lp + c;
                            int row_f = st * M_fs + row_l;
                            bm[row_f] += Xq[c];
                            F_buf[row_f * ch + k] = Xq[c];
                            double *gr = Gf_st + (size_t)row_l * (size_t)(24 * ch) + (size_t)(24 * k);
                            for (int ri = 0; ri < 8; ri++) {
                                double coef = Lfull_sr[ri * 8 + la] - Lfull_sr[ri * 8 + lb];
                                gr[3*ri+0] = coef * gim[c][0];
                                gr[3*ri+1] = coef * gim[c][1];
                                gr[3*ri+2] = coef * gim[c][2];
                            }
                        }
                    }
                }
                sum_bdy_act += act_b;
                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    double xa[4], xb[4];
                    qmul_conj_r(U[int_plaqs[4*p+0]], U[int_plaqs[4*p+1]], xa);
                    qmul_conj_r(U[int_plaqs[4*p+2]], U[int_plaqs[4*p+3]], xb);
                    act_i += xa[0]*xb[0] + xa[1]*xb[1] + xa[2]*xb[2] + xa[3]*xb[3];
                }
                sum_int_act += act_i;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_full, ch, 1.0, F_buf, ch, 1.0, bB, M_full);
            for (int st = 0; st < n_stars; st++) {
                double *Gf_st = Gf_s + (size_t)st * M_fs * (24 * ch);
                double *Af_st = bAf + (size_t)st * M_fs * M_fs;
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_fs, 24 * ch, 1.0, Gf_st, 24 * ch, 1.0, Af_st, M_fs);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_full; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M_full);
        for (int i = 0; i < M_full * M_full; i++) bB[i] *= inv_pb;
        for (int st = 0; st < n_stars; st++) {
            double *Af_st = bAf + (size_t)st * M_fs * M_fs;
            symmetrize_mat(Af_st, M_fs);
            for (int i = 0; i < M_fs * M_fs; i++) Af_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy_tot);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gf_s);
    return 0;
}

/* ---------- 2. 4D U(1) Multi-Star Theorem E2 ---------- */
int e2_multistar_u1(
    int n_stars,
    int n_bdy_s,
    int n_int_s,
    int n_int_plaqs,
    const int *bdy_pairs,
    const int *int_pairs,
    const int *int_plaqs,
    const double *Lfull_sr,     /* 8 * 8 */
    double beta,
    const double *phi_bdy,      /* n_stars * n_bdy_s */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * M_full (M_fs = 48) */
    double *block_B,            /* n_blocks * M_full * M_full */
    double *block_Afull_diag,   /* n_blocks * n_stars * 48 * 48 */
    double *summary
) {
    if (n_stars < 1 || n_stars > 8 || (n_bdy_s + n_int_s) != 24 || n_blocks < 1 || n_meas < n_blocks) return -1;
    const int n_spokes = 8 * n_stars;
    const int n_bdy_tot = n_stars * n_bdy_s;
    const int M_fs = 24 * 2; /* 48 */
    const int M_full = n_stars * M_fs;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    int bdy_deg[MAX_SPOKES] = {0};
    int bdy_nbr[MAX_SPOKES][6], bdy_edge[MAX_SPOKES][6], bdy_sgn[MAX_SPOKES][6];
    for (int q = 0; q < n_bdy_tot; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[MAX_SPOKES] = {0};
    int int_partner[MAX_SPOKES][6], int_o1[MAX_SPOKES][6], int_o2[MAX_SPOKES][6];
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    int star_pairs[8][24][2];
    for (int st = 0; st < n_stars; st++) {
        for (int i = 0; i < n_bdy_s; i++) {
            star_pairs[st][i][0] = bdy_pairs[2*(st*n_bdy_s + i) + 0];
            star_pairs[st][i][1] = bdy_pairs[2*(st*n_bdy_s + i) + 1];
        }
        for (int i = 0; i < n_int_s; i++) {
            star_pairs[st][n_bdy_s + i][0] = int_pairs[2*(st*n_int_s + i) + 0];
            star_pairs[st][n_bdy_s + i][1] = int_pairs[2*(st*n_int_s + i) + 1];
        }
    }

    rng_t r;
    rng_init(&r, seed);
    double th[MAX_SPOKES];
    for (int a = 0; a < n_spokes; a++) th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
    int perm[MAX_SPOKES];
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = n_spokes - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < n_spokes; idx++) {
            int a = perm[idx];
            double sx = 0.0, sy = 0.0;
            for (int m = 0; m < bdy_deg[a]; m++) {
                double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * phi_bdy[bdy_edge[a][m]];
                sx += cos(ang); sy += sin(ang);
            }
            for (int m = 0; m < int_deg[a]; m++) {
                double ang = th[int_partner[a][m]] + (th[int_o1[a][m]] - th[int_o2[a][m]]);
                sx += cos(ang); sy += sin(ang);
            }
            double R = sqrt(sx*sx + sy*sy);
            th[a] = atan2(sy, sx) + sample_von_mises(&r, beta * R);
        }
    }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M_full * (size_t)CHUNK * sizeof(double));
    double *Gf_s  = (double *)malloc((size_t)n_stars * (size_t)M_fs * (size_t)(8 * CHUNK) * sizeof(double));
    if (!F_buf || !Gf_s) { free(F_buf); free(Gf_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_full;
        double *bB = block_B + (size_t)blk * M_full * M_full;
        double *bAf = block_Afull_diag + (size_t)blk * n_stars * M_fs * M_fs;
        memset(bm, 0, (size_t)M_full * sizeof(double));
        memset(bB, 0, (size_t)M_full * M_full * sizeof(double));
        memset(bAf, 0, (size_t)n_stars * M_fs * M_fs * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = n_spokes - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < n_spokes; idx++) {
                        int a = perm[idx];
                        double sx = 0.0, sy = 0.0;
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * phi_bdy[bdy_edge[a][m]];
                            sx += cos(ang); sy += sin(ang);
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            double ang = th[int_partner[a][m]] + (th[int_o1[a][m]] - th[int_o2[a][m]]);
                            sx += cos(ang); sy += sin(ang);
                        }
                        double R = sqrt(sx*sx + sy*sy);
                        th[a] = atan2(sy, sx) + sample_von_mises(&r, beta * R);
                    }
                }

                double act_b = 0.0;
                for (int st = 0; st < n_stars; st++) {
                    double *Gf_st = Gf_s + (size_t)st * M_fs * (8 * ch);
                    for (int lp = 0; lp < 24; lp++) {
                        int a = star_pairs[st][lp][0], b = star_pairs[st][lp][1];
                        int la = a & 7, lb = b & 7;
                        double d = th[a] - th[b];
                        double cd = cos(d), sd = sin(d);
                        if (lp < n_bdy_s) {
                            int q = st * n_bdy_s + lp;
                            act_b += cos(d - phi_bdy[q]);
                        }
                        int r0 = 2 * lp, r1 = 2 * lp + 1;
                        int f0 = st * M_fs + r0, f1 = st * M_fs + r1;
                        bm[f0] += cd; bm[f1] += sd;
                        F_buf[f0 * ch + k] = cd; F_buf[f1 * ch + k] = sd;
                        double *g0 = Gf_st + (size_t)r0 * (size_t)(8 * ch) + (size_t)(8 * k);
                        double *g1 = Gf_st + (size_t)r1 * (size_t)(8 * ch) + (size_t)(8 * k);
                        for (int ri = 0; ri < 8; ri++) {
                            double coef = Lfull_sr[ri * 8 + la] - Lfull_sr[ri * 8 + lb];
                            g0[ri] = -sd * coef;
                            g1[ri] =  cd * coef;
                        }
                    }
                }
                sum_bdy_act += act_b;
                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    double da = th[int_plaqs[4*p+0]] - th[int_plaqs[4*p+1]];
                    double db = th[int_plaqs[4*p+2]] - th[int_plaqs[4*p+3]];
                    act_i += cos(da - db);
                }
                sum_int_act += act_i;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_full, ch, 1.0, F_buf, ch, 1.0, bB, M_full);
            for (int st = 0; st < n_stars; st++) {
                double *Gf_st = Gf_s + (size_t)st * M_fs * (8 * ch);
                double *Af_st = bAf + (size_t)st * M_fs * M_fs;
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_fs, 8 * ch, 1.0, Gf_st, 8 * ch, 1.0, Af_st, M_fs);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_full; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M_full);
        for (int i = 0; i < M_full * M_full; i++) bB[i] *= inv_pb;
        for (int st = 0; st < n_stars; st++) {
            double *Af_st = bAf + (size_t)st * M_fs * M_fs;
            symmetrize_mat(Af_st, M_fs);
            for (int i = 0; i < M_fs * M_fs; i++) Af_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy_tot);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gf_s);
    return 0;
}

/* ---------- 3. 4D O(2) Multi-Star Theorem E2 (continuous angular sector) ---------- */
int e2_multistar_o2(
    int n_stars,
    int n_bdy_s,
    int n_int_s,
    int n_int_plaqs,
    const int *bdy_pairs,
    const int *int_pairs,
    const int *int_plaqs,
    const double *Lfull_sr,
    double beta,
    const int *W_s,
    const double *W_th,
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * M_full (M_fs = 96) */
    double *block_B,            /* n_blocks * M_full * M_full */
    double *block_Afull_diag,   /* n_blocks * n_stars * 96 * 96 */
    double *summary
) {
    if (n_stars < 1 || n_stars > 8 || (n_bdy_s + n_int_s) != 24 || n_blocks < 1 || n_meas < n_blocks) return -1;
    const int n_spokes = 8 * n_stars;
    const int n_bdy_tot = n_stars * n_bdy_s;
    const int M_fs = 24 * 4; /* 96 */
    const int M_full = n_stars * M_fs;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    int bdy_deg[MAX_SPOKES] = {0};
    int bdy_nbr[MAX_SPOKES][6], bdy_edge[MAX_SPOKES][6], bdy_sgn[MAX_SPOKES][6];
    for (int q = 0; q < n_bdy_tot; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[MAX_SPOKES] = {0};
    int int_partner[MAX_SPOKES][6], int_o1[MAX_SPOKES][6], int_o2[MAX_SPOKES][6];
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    int star_pairs[8][24][2];
    for (int st = 0; st < n_stars; st++) {
        for (int i = 0; i < n_bdy_s; i++) {
            star_pairs[st][i][0] = bdy_pairs[2*(st*n_bdy_s + i) + 0];
            star_pairs[st][i][1] = bdy_pairs[2*(st*n_bdy_s + i) + 1];
        }
        for (int i = 0; i < n_int_s; i++) {
            star_pairs[st][n_bdy_s + i][0] = int_pairs[2*(st*n_int_s + i) + 0];
            star_pairs[st][n_bdy_s + i][1] = int_pairs[2*(st*n_int_s + i) + 1];
        }
    }

    rng_t r;
    rng_init(&r, seed);
    int Us[MAX_SPOKES];
    double Uth[MAX_SPOKES];
    for (int a = 0; a < n_spokes; a++) { Us[a] = 0; Uth[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI; }
    int perm[MAX_SPOKES];
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = n_spokes - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < n_spokes; idx++) {
            int a = perm[idx];
            double sx0 = 0.0, sy0 = 0.0, sx1 = 0.0, sy1 = 0.0;
            for (int m = 0; m < bdy_deg[a]; m++) {
                int q = bdy_edge[a][m], nb = bdy_nbr[a][m];
                int ws = W_s[q]; double wt = W_th[q];
                if (bdy_sgn[a][m] == -1) o2_inv(ws, wt, &ws, &wt);
                int ts; double tt;
                o2_mul(ws, wt, Us[nb], Uth[nb], &ts, &tt);
                if (ts == 0) { sx0 += cos(tt); sy0 += sin(tt); }
                else         { sx1 += cos(tt); sy1 += sin(tt); }
            }
            for (int m = 0; m < int_deg[a]; m++) {
                int o1 = int_o1[a][m], o2 = int_o2[a][m], pt = int_partner[a][m];
                int i2s; double i2t; o2_inv(Us[o2], Uth[o2], &i2s, &i2t);
                int xs; double xt; o2_mul(Us[o1], Uth[o1], i2s, i2t, &xs, &xt);
                int ts; double tt; o2_mul(xs, xt, Us[pt], Uth[pt], &ts, &tt);
                if (ts == 0) { sx0 += cos(tt); sy0 += sin(tt); }
                else         { sx1 += cos(tt); sy1 += sin(tt); }
            }
            double r0 = sqrt(sx0*sx0 + sy0*sy0), r1 = sqrt(sx1*sx1 + sy1*sy1);
            double diff = log_bessel_i0(beta * r1) - log_bessel_i0(beta * r0);
            double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
            if (rng_uniform(&r) < p0) { Us[a] = 0; Uth[a] = atan2(sy0, sx0) + sample_von_mises(&r, beta * r0); }
            else                      { Us[a] = 1; Uth[a] = atan2(sy1, sx1) + sample_von_mises(&r, beta * r1); }
        }
    }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M_full * (size_t)CHUNK * sizeof(double));
    double *Gf_s  = (double *)malloc((size_t)n_stars * (size_t)M_fs * (size_t)(8 * CHUNK) * sizeof(double));
    if (!F_buf || !Gf_s) { free(F_buf); free(Gf_s); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M_full;
        double *bB = block_B + (size_t)blk * M_full * M_full;
        double *bAf = block_Afull_diag + (size_t)blk * n_stars * M_fs * M_fs;
        memset(bm, 0, (size_t)M_full * sizeof(double));
        memset(bB, 0, (size_t)M_full * M_full * sizeof(double));
        memset(bAf, 0, (size_t)n_stars * M_fs * M_fs * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = n_spokes - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < n_spokes; idx++) {
                        int a = perm[idx];
                        double sx0 = 0.0, sy0 = 0.0, sx1 = 0.0, sy1 = 0.0;
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            int q = bdy_edge[a][m], nb = bdy_nbr[a][m];
                            int ws = W_s[q]; double wt = W_th[q];
                            if (bdy_sgn[a][m] == -1) o2_inv(ws, wt, &ws, &wt);
                            int ts; double tt;
                            o2_mul(ws, wt, Us[nb], Uth[nb], &ts, &tt);
                            if (ts == 0) { sx0 += cos(tt); sy0 += sin(tt); }
                            else         { sx1 += cos(tt); sy1 += sin(tt); }
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            int o1 = int_o1[a][m], o2 = int_o2[a][m], pt = int_partner[a][m];
                            int i2s; double i2t; o2_inv(Us[o2], Uth[o2], &i2s, &i2t);
                            int xs; double xt; o2_mul(Us[o1], Uth[o1], i2s, i2t, &xs, &xt);
                            int ts; double tt; o2_mul(xs, xt, Us[pt], Uth[pt], &ts, &tt);
                            if (ts == 0) { sx0 += cos(tt); sy0 += sin(tt); }
                            else         { sx1 += cos(tt); sy1 += sin(tt); }
                        }
                        double r0 = sqrt(sx0*sx0 + sy0*sy0), r1 = sqrt(sx1*sx1 + sy1*sy1);
                        double diff = log_bessel_i0(beta * r1) - log_bessel_i0(beta * r0);
                        double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
                        if (rng_uniform(&r) < p0) { Us[a] = 0; Uth[a] = atan2(sy0, sx0) + sample_von_mises(&r, beta * r0); }
                        else                      { Us[a] = 1; Uth[a] = atan2(sy1, sx1) + sample_von_mises(&r, beta * r1); }
                    }
                }

                double act_b = 0.0;
                for (int st = 0; st < n_stars; st++) {
                    double *Gf_st = Gf_s + (size_t)st * M_fs * (8 * ch);
                    for (int lp = 0; lp < 24; lp++) {
                        int a = star_pairs[st][lp][0], b = star_pairs[st][lp][1];
                        int la = a & 7, lb = b & 7;
                        int ibs; double ibt; o2_inv(Us[b], Uth[b], &ibs, &ibt);
                        int xs; double xt; o2_mul(Us[a], Uth[a], ibs, ibt, &xs, &xt);
                        double f4[4] = {0.0, 0.0, 0.0, 0.0};
                        double d4[4] = {0.0, 0.0, 0.0, 0.0};
                        if (xs == 0) { f4[0] = cos(xt); f4[1] = sin(xt); d4[0] = -sin(xt); d4[1] = cos(xt); }
                        else         { f4[2] = cos(xt); f4[3] = sin(xt); d4[2] = -sin(xt); d4[3] = cos(xt); }
                        if (lp < n_bdy_s) {
                            int q = st * n_bdy_s + lp;
                            if (xs == W_s[q]) act_b += cos(xt - W_th[q]);
                        }
                        double sb_fac = (Us[b] == 0) ? 1.0 : -1.0;
                        double d_da = sb_fac, d_db = -sb_fac;
                        for (int c = 0; c < 4; c++) {
                            int row_l = 4 * lp + c;
                            int row_f = st * M_fs + row_l;
                            bm[row_f] += f4[c];
                            F_buf[row_f * ch + k] = f4[c];
                            double *gr = Gf_st + (size_t)row_l * (size_t)(8 * ch) + (size_t)(8 * k);
                            for (int ri = 0; ri < 8; ri++) {
                                double coef = Lfull_sr[ri * 8 + la] * d_da + Lfull_sr[ri * 8 + lb] * d_db;
                                gr[ri] = d4[c] * coef;
                            }
                        }
                    }
                }
                sum_bdy_act += act_b;
                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    int s1, s2, i1, i2; double t1, t2, it1, it2;
                    o2_inv(Us[int_plaqs[4*p+1]], Uth[int_plaqs[4*p+1]], &i1, &it1);
                    o2_mul(Us[int_plaqs[4*p+0]], Uth[int_plaqs[4*p+0]], i1, it1, &s1, &t1);
                    o2_inv(Us[int_plaqs[4*p+3]], Uth[int_plaqs[4*p+3]], &i2, &it2);
                    o2_mul(Us[int_plaqs[4*p+2]], Uth[int_plaqs[4*p+2]], i2, it2, &s2, &t2);
                    if (s1 == s2) act_i += cos(t1 - t2);
                }
                sum_int_act += act_i;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_full, ch, 1.0, F_buf, ch, 1.0, bB, M_full);
            for (int st = 0; st < n_stars; st++) {
                double *Gf_st = Gf_s + (size_t)st * M_fs * (8 * ch);
                double *Af_st = bAf + (size_t)st * M_fs * M_fs;
                cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_fs, 8 * ch, 1.0, Gf_st, 8 * ch, 1.0, Af_st, M_fs);
            }
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M_full; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M_full);
        for (int i = 0; i < M_full * M_full; i++) bB[i] *= inv_pb;
        for (int st = 0; st < n_stars; st++) {
            double *Af_st = bAf + (size_t)st * M_fs * M_fs;
            symmetrize_mat(Af_st, M_fs);
            for (int i = 0; i < M_fs * M_fs; i++) Af_st[i] *= inv_pb;
        }
    }

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy_tot);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gf_s);
    return 0;
}
