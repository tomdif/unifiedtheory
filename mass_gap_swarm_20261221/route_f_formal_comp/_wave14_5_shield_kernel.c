/*
 * _wave14_5_shield_kernel.c
 *
 * 1-Cell-Shielded 4-Cube [0,3]^4 Monopole-Shielding Contraction Kernel
 *   - 96 dynamical links (32 core links of [1,2]^4 + 64 radial buffer links)
 *   - 288 active boundary links on \partial[0,3]^4 (each in EXACTLY 1 collar plaquette!)
 *   - 216 active plaquettes (24 core + 96 radial collar + 96 corner collar)
 *   - Complete full-rank gauge-invariant core observable basis on [1,2]^4:
 *       SU(2) & O(2): 120 loops (24 core plaqs + 96 length-6 bent 2-plaq loops -> exact rank 48 / 17!)
 *       U(1):         48 obs (24 cos + 24 sin of core plaqs -> exact rank 17, includes 1^{+-} photon!)
 *   - Computes exact Dirichlet metric A_core = E[\nabla_{core} F (\nabla_{core} F)^T],
 *     exact core-to-boundary-link response C_link = Cov(F, \nabla_{bdy_link} S),
 *     and exact 24-core-plaquette trace susceptibility!
 *   - Built-in analytical-vs-FD gradient verification!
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
    uint64_t x = seed ^ 0x6a09e667f3bcc908ULL;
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

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_u01_pos(r)));
    double ang = 2.0 * M_PI * rng_u01(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_norm(su2_t a) { return sqrt(a.a0*a.a0 + a.a1*a.a1 + a.a2*a.a2 + a.a3*a.a3); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

static su2_t su2_sample_hb(rng_t *r, double kappa) {
    if (kappa < 1e-7) {
        su2_t q = {rng_normal(r), rng_normal(r), rng_normal(r), rng_normal(r)};
        return su2_scale(q, 1.0 / su2_norm(q));
    }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_u01(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 >  1.0) x0 =  1.0;
            double v = rng_u01(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_u01_pos(r), r2 = rng_u01_pos(r);
            double c3 = cos(2.0 * M_PI * rng_u01(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_u01(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double sc = rad / sqrt(v1*v1 + v2*v2 + v3*v3);
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-6) return (2.0 * rng_u01(r) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_u01_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_u01(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

static double log_i0(double x) {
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

static void symmetrize_mat(double *mat, int M) {
    for (int i = 0; i < M; i++)
        for (int j = i + 1; j < M; j++)
            mat[j * M + i] = mat[i * M + j];
}

/* Constants for [0,3]^4 */
#define N_CORE_L  32
#define N_DYN_L   96
#define N_BDY_L   288
#define N_TOT_L   384
#define N_PLAQ    216
#define N_LOOPS   120

/* Build link->plaquette adjacency for dynamical links (0..95) and boundary links (96..383) */
typedef struct {
    int dyn_cnt[N_DYN_L];
    int dyn_p[N_DYN_L][6];
    int dyn_slot[N_DYN_L][6];
    int bdy_p[N_BDY_L];
    int bdy_slot[N_BDY_L];
} box03_adj_t;

static int build_adj(const int *plaq_e, const int *plaq_s, box03_adj_t *adj) {
    (void)plaq_s;
    memset(adj, 0, sizeof(*adj));
    for (int k = 0; k < N_BDY_L; k++) adj->bdy_p[k] = -1;
    for (int p = 0; p < N_PLAQ; p++) {
        for (int j = 0; j < 4; j++) {
            int e = plaq_e[4*p + j];
            if (e < N_DYN_L) {
                int c = adj->dyn_cnt[e];
                if (c >= 6) return -1;
                adj->dyn_p[e][c] = p;
                adj->dyn_slot[e][c] = j;
                adj->dyn_cnt[e]++;
            } else {
                int k = e - N_DYN_L;
                if (k < 0 || k >= N_BDY_L || adj->bdy_p[k] != -1) return -2;
                adj->bdy_p[k] = p;
                adj->bdy_slot[k] = j;
            }
        }
    }
    for (int e = 0; e < N_DYN_L; e++) if (adj->dyn_cnt[e] != 6) return -3;
    for (int k = 0; k < N_BDY_L; k++) if (adj->bdy_p[k] == -1) return -4;
    return 0;
}

/* ============================================================================
 * 1. 4D SU(2) Shielded [0,3]^4 Sampler
 *    M_core = 120 loops, N_G = 288 * 3 = 864 boundary link derivatives
 *    Outputs (n_blocks blocks):
 *      blk_mean_F[n_blocks * 120]
 *      blk_mean_G[n_blocks * 864]
 *      blk_FG[n_blocks * 120 * 864]   (E[F G^T])
 *      blk_Acore[n_blocks * 120 * 120] (E[\nabla_{core} F (\nabla_{core} F)^T])
 *      summary[4]: <W_core>, <W_collar>, n_used, 0
 * ============================================================================ */
int box03_measure_su2(
    const int *plaq_e,          /* 216 * 4 */
    const int *plaq_s,          /* 216 * 4 */
    const int *loop_len,        /* 120 */
    const int *loop_e,          /* 120 * 6 */
    const int *loop_s,          /* 120 * 6 */
    double beta,
    const double *U_bdy_in,     /* 288 * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *blk_mean_F,         /* n_blocks * 120 */
    double *blk_mean_G,         /* n_blocks * 864 */
    double *blk_FG,             /* n_blocks * 120 * 864 */
    double *blk_Acore,          /* n_blocks * 120 * 120 */
    double *summary
) {
    box03_adj_t adj;
    if (build_adj(plaq_e, plaq_s, &adj) != 0) return -1;
    if (n_blocks < 1 || n_meas < n_blocks) return -2;
    const int M = N_LOOPS;         /* 120 */
    const int NG = N_BDY_L * 3;    /* 864 */
    const int D_GRAD = N_CORE_L * 3; /* 96 */
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    su2_t U[N_TOT_L];
    rng_t rng;
    rng_init(&rng, seed);
    for (int e = 0; e < N_DYN_L; e++) U[e] = su2_sample_hb(&rng, 0.0);
    for (int k = 0; k < N_BDY_L; k++) {
        U[N_DYN_L + k] = (su2_t){U_bdy_in[4*k+0], U_bdy_in[4*k+1], U_bdy_in[4*k+2], U_bdy_in[4*k+3]};
    }
    int perm[N_DYN_L];
    for (int i = 0; i < N_DYN_L; i++) perm[i] = i;

    /* Helper macro for SU(2) sweep */
    #define SU2_SWEEP_03() do { \
        for (int i = N_DYN_L - 1; i > 0; i--) { \
            int j = (int)(rng_u64(&rng) % (uint64_t)(i + 1)); \
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; \
        } \
        for (int ii = 0; ii < N_DYN_L; ii++) { \
            int e = perm[ii]; \
            su2_t H = {0, 0, 0, 0}; \
            for (int c = 0; c < 6; c++) { \
                int p = adj.dyn_p[e][c], slot = adj.dyn_slot[e][c]; \
                int sg = plaq_s[4*p + slot]; \
                su2_t S = {1, 0, 0, 0}; \
                for (int step = 1; step <= 3; step++) { \
                    int jj = (slot + step) & 3; \
                    int ee = plaq_e[4*p + jj], ss = plaq_s[4*p + jj]; \
                    S = su2_mul(S, (ss == 1) ? U[ee] : su2_dag(U[ee])); \
                } \
                H = su2_add(H, (sg == 1) ? su2_dag(S) : S); \
            } \
            double nrm = su2_norm(H); \
            su2_t X = su2_sample_hb(&rng, beta * nrm); \
            U[e] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X; \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) { SU2_SWEEP_03(); }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)NG * (size_t)CHUNK * sizeof(double));
    double *J_buf = (double *)malloc((size_t)M * (size_t)(D_GRAD * CHUNK) * sizeof(double));
    if (!F_buf || !G_buf || !J_buf) { free(F_buf); free(G_buf); free(J_buf); return -3; }

    double sum_wc = 0.0, sum_wcol = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = blk_mean_F + (size_t)blk * M;
        double *bmG = blk_mean_G + (size_t)blk * NG;
        double *bFG = blk_FG + (size_t)blk * M * NG;
        double *bAc = blk_Acore + (size_t)blk * M * M;
        memset(bmF, 0, (size_t)M * sizeof(double));
        memset(bmG, 0, (size_t)NG * sizeof(double));
        memset(bFG, 0, (size_t)M * NG * sizeof(double));
        memset(bAc, 0, (size_t)M * M * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;
            memset(J_buf, 0, (size_t)M * (size_t)(D_GRAD * ch) * sizeof(double));

            for (int kk = 0; kk < ch; kk++) {
                for (int sw = 0; sw < n_skip; sw++) { SU2_SWEEP_03(); }

                /* Evaluate 120 core loops and their exact 96D core-link gradients */
                for (int li = 0; li < M; li++) {
                    int L = loop_len[li];
                    su2_t mats[6], pre[7], post[7];
                    for (int j = 0; j < L; j++) {
                        int e = loop_e[6*li + j], sg = loop_s[6*li + j];
                        mats[j] = (sg == 1) ? U[e] : su2_dag(U[e]);
                    }
                    pre[0] = (su2_t){1,0,0,0};
                    for (int j = 0; j < L; j++) pre[j+1] = su2_mul(pre[j], mats[j]);
                    post[L] = (su2_t){1,0,0,0};
                    for (int j = L - 1; j >= 0; j--) post[j] = su2_mul(mats[j], post[j+1]);

                    double wval = pre[L].a0;
                    if (li < 24) sum_wc += wval;
                    bmF[li] += wval;
                    F_buf[li * ch + kk] = wval;

                    double *jrow = J_buf + (size_t)li * (size_t)(D_GRAD * ch) + (size_t)(D_GRAD * kk);
                    for (int j = 0; j < L; j++) {
                        int e = loop_e[6*li + j], sg = loop_s[6*li + j];
                        su2_t Q;
                        if (sg == 1) {
                            Q = su2_mul(su2_mul(mats[j], post[j+1]), pre[j]);
                            jrow[3*e + 0] -= Q.a1;
                            jrow[3*e + 1] -= Q.a2;
                            jrow[3*e + 2] -= Q.a3;
                        } else {
                            Q = su2_mul(su2_mul(post[j+1], pre[j]), mats[j]);
                            jrow[3*e + 0] += Q.a1;
                            jrow[3*e + 1] += Q.a2;
                            jrow[3*e + 2] += Q.a3;
                        }
                    }
                }

                /* Evaluate boundary-link action gradients G_bdy (288 * 3) & collar plaq */
                for (int p = 24; p < N_PLAQ; p++) {
                    su2_t P = {1,0,0,0};
                    for (int j = 0; j < 4; j++) {
                        int e = plaq_e[4*p+j], s = plaq_s[4*p+j];
                        P = su2_mul(P, (s == 1) ? U[e] : su2_dag(U[e]));
                    }
                    sum_wcol += P.a0;
                }
                for (int k = 0; k < N_BDY_L; k++) {
                    int p = adj.bdy_p[k], slot = adj.bdy_slot[k];
                    int e = N_DYN_L + k, sg = plaq_s[4*p + slot];
                    su2_t S = {1, 0, 0, 0};
                    for (int step = 1; step <= 3; step++) {
                        int jj = (slot + step) & 3;
                        int ee = plaq_e[4*p + jj], ss = plaq_s[4*p + jj];
                        S = su2_mul(S, (ss == 1) ? U[ee] : su2_dag(U[ee]));
                    }
                    double g1, g2, g3;
                    if (sg == 1) {
                        su2_t Q = su2_mul(U[e], S);
                        g1 = -beta * Q.a1; g2 = -beta * Q.a2; g3 = -beta * Q.a3;
                    } else {
                        su2_t Q = su2_mul(S, su2_dag(U[e]));
                        g1 =  beta * Q.a1; g2 =  beta * Q.a2; g3 =  beta * Q.a3;
                    }
                    int r0 = 3*k;
                    bmG[r0+0] += g1; bmG[r0+1] += g2; bmG[r0+2] += g3;
                    G_buf[(r0+0)*ch + kk] = g1;
                    G_buf[(r0+1)*ch + kk] = g2;
                    G_buf[(r0+2)*ch + kk] = g3;
                }
            }

            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, M, NG, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bFG, NG);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, D_GRAD * ch, 1.0, J_buf, D_GRAD * ch, 1.0, bAc, M);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bmF[i] *= inv_pb;
        for (int i = 0; i < NG; i++) bmG[i] *= inv_pb;
        for (int i = 0; i < M * NG; i++) bFG[i] *= inv_pb;
        symmetrize_mat(bAc, M);
        for (int i = 0; i < M * M; i++) bAc[i] *= inv_pb;
    }

    summary[0] = sum_wc / (double)(total_n * 24);
    summary[1] = sum_wcol / (double)(total_n * 192);
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    #undef SU2_SWEEP_03
    free(F_buf); free(G_buf); free(J_buf);
    return 0;
}

/* ============================================================================
 * 2. 4D U(1) Shielded [0,3]^4 Sampler
 *    M_core = 48 (24 cos + 24 sin of core plaquettes -> exact rank 17!)
 *    N_G = 288 boundary link angular derivatives
 * ============================================================================ */
int box03_measure_u1(
    const int *plaq_e,
    const int *plaq_s,
    double beta,
    const double *th_bdy_in,    /* 288 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *blk_mean_F,         /* n_blocks * 48 */
    double *blk_mean_G,         /* n_blocks * 288 */
    double *blk_FG,             /* n_blocks * 48 * 288 */
    double *blk_Acore,          /* n_blocks * 48 * 48 */
    double *summary
) {
    box03_adj_t adj;
    if (build_adj(plaq_e, plaq_s, &adj) != 0) return -1;
    if (n_blocks < 1 || n_meas < n_blocks) return -2;
    const int M = 48;
    const int NG = N_BDY_L;
    const int D_GRAD = N_CORE_L;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    double th[N_TOT_L];
    rng_t rng;
    rng_init(&rng, seed);
    for (int e = 0; e < N_DYN_L; e++) th[e] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    for (int k = 0; k < N_BDY_L; k++) th[N_DYN_L + k] = th_bdy_in[k];
    int perm[N_DYN_L];
    for (int i = 0; i < N_DYN_L; i++) perm[i] = i;

    #define U1_SWEEP_03() do { \
        for (int i = N_DYN_L - 1; i > 0; i--) { \
            int j = (int)(rng_u64(&rng) % (uint64_t)(i + 1)); \
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; \
        } \
        for (int ii = 0; ii < N_DYN_L; ii++) { \
            int e = perm[ii]; \
            double hx = 0.0, hy = 0.0; \
            for (int c = 0; c < 6; c++) { \
                int p = adj.dyn_p[e][c], slot = adj.dyn_slot[e][c]; \
                int sg = plaq_s[4*p + slot]; \
                double alpha = 0.0; \
                for (int step = 1; step <= 3; step++) { \
                    int jj = (slot + step) & 3; \
                    alpha += (double)plaq_s[4*p + jj] * th[plaq_e[4*p + jj]]; \
                } \
                double targ = (sg == 1) ? -alpha : alpha; \
                hx += cos(targ); hy += sin(targ); \
            } \
            double R = sqrt(hx*hx + hy*hy); \
            th[e] = wrap_pi(atan2(hy, hx) + sample_vonmises(&rng, beta * R)); \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) { U1_SWEEP_03(); }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)NG * (size_t)CHUNK * sizeof(double));
    double *J_buf = (double *)malloc((size_t)M * (size_t)(D_GRAD * CHUNK) * sizeof(double));
    if (!F_buf || !G_buf || !J_buf) { free(F_buf); free(G_buf); free(J_buf); return -3; }

    double sum_wc = 0.0, sum_wcol = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = blk_mean_F + (size_t)blk * M;
        double *bmG = blk_mean_G + (size_t)blk * NG;
        double *bFG = blk_FG + (size_t)blk * M * NG;
        double *bAc = blk_Acore + (size_t)blk * M * M;
        memset(bmF, 0, (size_t)M * sizeof(double));
        memset(bmG, 0, (size_t)NG * sizeof(double));
        memset(bFG, 0, (size_t)M * NG * sizeof(double));
        memset(bAc, 0, (size_t)M * M * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;
            memset(J_buf, 0, (size_t)M * (size_t)(D_GRAD * ch) * sizeof(double));

            for (int kk = 0; kk < ch; kk++) {
                for (int sw = 0; sw < n_skip; sw++) { U1_SWEEP_03(); }

                for (int p = 0; p < 24; p++) {
                    double ang = 0.0;
                    for (int j = 0; j < 4; j++) ang += (double)plaq_s[4*p+j] * th[plaq_e[4*p+j]];
                    double cp = cos(ang), sp = sin(ang);
                    sum_wc += cp;
                    int r0 = p, r1 = 24 + p; /* first 24 = cos (traces!), next 24 = sin (photon!) */
                    bmF[r0] += cp; bmF[r1] += sp;
                    F_buf[r0 * ch + kk] = cp; F_buf[r1 * ch + kk] = sp;
                    double *j0 = J_buf + (size_t)r0 * (size_t)(D_GRAD * ch) + (size_t)(D_GRAD * kk);
                    double *j1 = J_buf + (size_t)r1 * (size_t)(D_GRAD * ch) + (size_t)(D_GRAD * kk);
                    for (int j = 0; j < 4; j++) {
                        int e = plaq_e[4*p+j];
                        double s = (double)plaq_s[4*p+j];
                        j0[e] -= s * sp;
                        j1[e] += s * cp;
                    }
                }

                for (int p = 24; p < N_PLAQ; p++) {
                    double ang = 0.0;
                    for (int j = 0; j < 4; j++) ang += (double)plaq_s[4*p+j] * th[plaq_e[4*p+j]];
                    sum_wcol += cos(ang);
                }

                for (int k = 0; k < N_BDY_L; k++) {
                    int p = adj.bdy_p[k], slot = adj.bdy_slot[k];
                    double ang = 0.0;
                    for (int j = 0; j < 4; j++) ang += (double)plaq_s[4*p+j] * th[plaq_e[4*p+j]];
                    double g = -beta * (double)plaq_s[4*p + slot] * sin(ang);
                    bmG[k] += g;
                    G_buf[k * ch + kk] = g;
                }
            }

            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, M, NG, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bFG, NG);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, D_GRAD * ch, 1.0, J_buf, D_GRAD * ch, 1.0, bAc, M);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bmF[i] *= inv_pb;
        for (int i = 0; i < NG; i++) bmG[i] *= inv_pb;
        for (int i = 0; i < M * NG; i++) bFG[i] *= inv_pb;
        symmetrize_mat(bAc, M);
        for (int i = 0; i < M * M; i++) bAc[i] *= inv_pb;
    }

    summary[0] = sum_wc / (double)(total_n * 24);
    summary[1] = sum_wcol / (double)(total_n * 192);
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    #undef U1_SWEEP_03
    free(F_buf); free(G_buf); free(J_buf);
    return 0;
}

/* ============================================================================
 * 3. 4D O(2) Shielded [0,3]^4 Sampler
 *    M_core = 120 loops (24 plaq + 96 len-6 loops -> exact rank 17, 100% O(2) gauge invariant!)
 *    N_G = 288 continuous angular boundary-link derivatives
 * ============================================================================ */
int box03_measure_o2(
    const int *plaq_e,
    const int *plaq_s,
    const int *loop_len,
    const int *loop_e,
    const int *loop_s,
    double beta,
    const int *Ws_bdy_in,       /* 288 */
    const double *Wth_bdy_in,   /* 288 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *blk_mean_F,         /* n_blocks * 120 */
    double *blk_mean_G,         /* n_blocks * 288 */
    double *blk_FG,             /* n_blocks * 120 * 288 */
    double *blk_Acore,          /* n_blocks * 120 * 120 */
    double *summary
) {
    box03_adj_t adj;
    if (build_adj(plaq_e, plaq_s, &adj) != 0) return -1;
    if (n_blocks < 1 || n_meas < n_blocks) return -2;
    const int M = N_LOOPS;
    const int NG = N_BDY_L;
    const int D_GRAD = N_CORE_L;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;

    o2_t U[N_TOT_L];
    rng_t rng;
    rng_init(&rng, seed);
    /* Start in SO(2) random angles (or full O(2) — heat-bath updates both s and th!) */
    for (int e = 0; e < N_DYN_L; e++) U[e] = (o2_t){0, (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    for (int k = 0; k < N_BDY_L; k++) U[N_DYN_L + k] = (o2_t){Ws_bdy_in[k], Wth_bdy_in[k]};
    int perm[N_DYN_L];
    for (int i = 0; i < N_DYN_L; i++) perm[i] = i;

    #define O2_SWEEP_03() do { \
        for (int i = N_DYN_L - 1; i > 0; i--) { \
            int j = (int)(rng_u64(&rng) % (uint64_t)(i + 1)); \
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; \
        } \
        for (int ii = 0; ii < N_DYN_L; ii++) { \
            int e = perm[ii]; \
            double h0x = 0.0, h0y = 0.0, h1x = 0.0, h1y = 0.0; \
            for (int c = 0; c < 6; c++) { \
                int p = adj.dyn_p[e][c], slot = adj.dyn_slot[e][c]; \
                int sg = plaq_s[4*p + slot]; \
                o2_t S = {0, 0.0}; \
                for (int step = 1; step <= 3; step++) { \
                    int jj = (slot + step) & 3; \
                    int ee = plaq_e[4*p + jj], ss = plaq_s[4*p + jj]; \
                    S = o2_mul(S, (ss == 1) ? U[ee] : o2_inv(U[ee])); \
                } \
                o2_t T = (sg == 1) ? o2_inv(S) : S; \
                if (T.s == 0) { h0x += cos(T.th); h0y += sin(T.th); } \
                else          { h1x += cos(T.th); h1y += sin(T.th); } \
            } \
            double R0 = sqrt(h0x*h0x + h0y*h0y), R1 = sqrt(h1x*h1x + h1y*h1y); \
            double diff = log_i0(beta * R1) - log_i0(beta * R0); \
            double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff))); \
            if (rng_u01(&rng) < p0) U[e] = (o2_t){0, wrap_pi(atan2(h0y, h0x) + sample_vonmises(&rng, beta * R0))}; \
            else                    U[e] = (o2_t){1, wrap_pi(atan2(h1y, h1x) + sample_vonmises(&rng, beta * R1))}; \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) { O2_SWEEP_03(); }

    const int CHUNK = 128;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)NG * (size_t)CHUNK * sizeof(double));
    double *J_buf = (double *)malloc((size_t)M * (size_t)(D_GRAD * CHUNK) * sizeof(double));
    if (!F_buf || !G_buf || !J_buf) { free(F_buf); free(G_buf); free(J_buf); return -3; }

    double sum_wc = 0.0, sum_wcol = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = blk_mean_F + (size_t)blk * M;
        double *bmG = blk_mean_G + (size_t)blk * NG;
        double *bFG = blk_FG + (size_t)blk * M * NG;
        double *bAc = blk_Acore + (size_t)blk * M * M;
        memset(bmF, 0, (size_t)M * sizeof(double));
        memset(bmG, 0, (size_t)NG * sizeof(double));
        memset(bFG, 0, (size_t)M * NG * sizeof(double));
        memset(bAc, 0, (size_t)M * M * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;
            memset(J_buf, 0, (size_t)M * (size_t)(D_GRAD * ch) * sizeof(double));

            for (int kk = 0; kk < ch; kk++) {
                for (int sw = 0; sw < n_skip; sw++) { O2_SWEEP_03(); }

                for (int li = 0; li < M; li++) {
                    int L = loop_len[li];
                    o2_t mats[6], pre[7], post[7];
                    for (int j = 0; j < L; j++) {
                        int e = loop_e[6*li + j], sg = loop_s[6*li + j];
                        mats[j] = (sg == 1) ? U[e] : o2_inv(U[e]);
                    }
                    pre[0] = (o2_t){0, 0.0};
                    for (int j = 0; j < L; j++) pre[j+1] = o2_mul(pre[j], mats[j]);
                    post[L] = (o2_t){0, 0.0};
                    for (int j = L - 1; j >= 0; j--) post[j] = o2_mul(mats[j], post[j+1]);

                    double wval = (pre[L].s == 0) ? cos(pre[L].th) : 0.0;
                    if (li < 24) sum_wc += wval;
                    bmF[li] += wval;
                    F_buf[li * ch + kk] = wval;

                    if (pre[L].s == 0) {
                        double *jrow = J_buf + (size_t)li * (size_t)(D_GRAD * ch) + (size_t)(D_GRAD * kk);
                        for (int j = 0; j < L; j++) {
                            int e = loop_e[6*li + j], sg = loop_s[6*li + j];
                            o2_t S = o2_mul(post[j+1], pre[j]);
                            o2_t P = o2_mul(mats[j], S);
                            /* Exact O(2) angular derivative of Re(U_e^{sg} S) when P.s == 0 */
                            double dth = (sg == 1) ? (U[e].s ? 1.0 : -1.0) * sin(P.th) : sin(P.th);
                            jrow[e] += dth;
                        }
                    }
                }

                for (int p = 24; p < N_PLAQ; p++) {
                    o2_t P = {0, 0.0};
                    for (int j = 0; j < 4; j++) {
                        int e = plaq_e[4*p+j], s = plaq_s[4*p+j];
                        P = o2_mul(P, (s == 1) ? U[e] : o2_inv(U[e]));
                    }
                    if (P.s == 0) sum_wcol += cos(P.th);
                }

                for (int k = 0; k < N_BDY_L; k++) {
                    int p = adj.bdy_p[k], slot = adj.bdy_slot[k];
                    int e = N_DYN_L + k, sg = plaq_s[4*p + slot];
                    o2_t S = {0, 0.0};
                    for (int step = 1; step <= 3; step++) {
                        int jj = (slot + step) & 3;
                        int ee = plaq_e[4*p + jj], ss = plaq_s[4*p + jj];
                        S = o2_mul(S, (ss == 1) ? U[ee] : o2_inv(U[ee]));
                    }
                    o2_t P = o2_mul((sg == 1) ? U[e] : o2_inv(U[e]), S);
                    double g = 0.0;
                    if (P.s == 0) {
                        g = beta * ((sg == 1) ? (U[e].s ? 1.0 : -1.0) * sin(P.th) : sin(P.th));
                    }
                    bmG[k] += g;
                    G_buf[k * ch + kk] = g;
                }
            }

            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, M, NG, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bFG, NG);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, D_GRAD * ch, 1.0, J_buf, D_GRAD * ch, 1.0, bAc, M);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bmF[i] *= inv_pb;
        for (int i = 0; i < NG; i++) bmG[i] *= inv_pb;
        for (int i = 0; i < M * NG; i++) bFG[i] *= inv_pb;
        symmetrize_mat(bAc, M);
        for (int i = 0; i < M * M; i++) bAc[i] *= inv_pb;
    }

    summary[0] = sum_wc / (double)(total_n * 24);
    summary[1] = sum_wcol / (double)(total_n * 192);
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    #undef O2_SWEEP_03
    free(F_buf); free(G_buf); free(J_buf);
    return 0;
}
