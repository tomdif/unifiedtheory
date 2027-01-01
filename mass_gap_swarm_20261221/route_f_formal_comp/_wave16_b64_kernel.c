/*
 * _wave15_b44_kernel.c
 *
 * Wave 15 Crown-Jewel Chasm Lab Kernel:
 * Universal B_{L^4} (L = 2: B_8STAR [8 stars, 64 spokes, 0 int odd] AND
 *                    L = 4: B_{4^4} [128 stars, 1024 spokes, 8 int odd])
 * Theorem E2 / Route C Wave 17 Theorem W17-1A Global Overlapping Full-Block W2
 * Contraction Kernel across 4D SU(2), 4D U(1), and 4D O(2) = U(1) \rtimes Z_2.
 *
 * Key exact features:
 *  1. Exact G_even x G_{odd,int}-invariant dressed corner-pair features via
 *     canonical anchor paths P_o(U) = U_{out} U_{in}^\dagger on the (L-2)^4/2
 *     interior odd vertices.
 *  2. Exact analytical right-invariant gradients (including anchor-path chain
 *     rule terms!) + exact rational L_8^+ metric action (7/48 I - 1/48 P_opp)
 *     certified in SwarmWave13.lean Theorem 9.
 *  3. Exported feature/gradient evaluator for 1e-10 finite-difference & gauge-
 *     invariance verification BEFORE any MC sampling.
 *  4. 16-block unbiased U-statistic cross-covariance accumulation across ALL
 *     boundary tangent perturbations (D_bdy = 4,032 for B_{4^4} SU(2)) via
 *     Apple Accelerate BLAS.
 *
 * Strictly confined to route_f_formal_comp/.
 */

#define ACCELERATE_NEW_LAPACK
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <Accelerate/Accelerate.h>

#define MAX_ODD_INT 256

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ============================================================================
 * PRNG (xoshiro256**) & Basic Group Primitives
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
    uint64_t x = seed ^ 0x517cc1b727220a95ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0;
    r->gauss_spare = 0.0;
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

/* SU(2) quaternion ops: q = (q0, q1, q2, q3) */
static inline void qmul(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    out[1] = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    out[2] = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    out[3] = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
}

/* a * b^\dagger */
static inline void qmul_conj_r(const double a[4], const double b[4], double out[4]) {
    out[0] =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    out[1] = -a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    out[2] = -a[0]*b[2] + a[1]*b[3] + a[2]*b[0] - a[3]*b[1];
    out[3] = -a[0]*b[3] - a[1]*b[2] + a[2]*b[1] + a[3]*b[0];
}

/* a^\dagger * b */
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

/* 2x2 real matrix ops for O(2): m = (m00, m01, m10, m11) */
static inline void m2_from_o2(int sig, double th, double m[4]) {
    double c = cos(th), s = sin(th);
    if (sig == 0) {
        m[0] = c; m[1] = -s; m[2] = s; m[3] = c;
    } else {
        /* C * R(th) where C = diag(1, -1) */
        m[0] = c; m[1] = -s; m[2] = -s; m[3] = -c;
    }
}

static inline void m2_mul(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] + a[1]*b[2];
    out[1] = a[0]*b[1] + a[1]*b[3];
    out[2] = a[2]*b[0] + a[3]*b[2];
    out[3] = a[2]*b[1] + a[3]*b[3];
}

/* a * b^T */
static inline void m2_mul_tr(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] + a[1]*b[1];
    out[1] = a[0]*b[2] + a[1]*b[3];
    out[2] = a[2]*b[0] + a[3]*b[1];
    out[3] = a[2]*b[2] + a[3]*b[3];
}

/* a^T * b */
static inline void m2_mul_tl(const double a[4], const double b[4], double out[4]) {
    out[0] = a[0]*b[0] + a[2]*b[2];
    out[1] = a[0]*b[1] + a[2]*b[3];
    out[2] = a[1]*b[0] + a[3]*b[2];
    out[3] = a[1]*b[1] + a[3]*b[3];
}

static inline void o2_mul(int s1, double t1, int s2, double t2, int *so, double *to) {
    *so = s1 ^ s2;
    *to = (s2 ? -t1 : t1) + t2;
}

static inline void o2_inv(int s, double t, int *so, double *to) {
    *so = s;
    *to = s ? t : -t;
}

/* Exact rational L_8^+ action on a single star's 8 spokes (d components per spoke):
 * Since sum_{j=0}^7 g[j] == 0 (G_even-invariance), L_8^+ = (7/48) I - (1/48) S_opp
 * where opposite spoke of j is j ^ 1. */
static inline void apply_L8_pinv_star(const double *g_star, double *h_star, int d) {
    const double c_diag = 7.0 / 48.0;
    const double c_opp  = -1.0 / 48.0;
    for (int j = 0; j < 8; j++) {
        int jo = j ^ 1;
        for (int c = 0; c < d; c++) {
            h_star[j * d + c] = c_diag * g_star[j * d + c] + c_opp * g_star[jo * d + c];
        }
    }
}

/* ============================================================================
 * PART 1: SU(2) FEATURE & EXACT ANALYTICAL GRADIENT EVALUATOR + MC SAMPLER
 * ============================================================================ */

/* Evaluate K sparse dressed-pair features F[0..K-1] and their exact right-invariant
 * gradients grad[k * (3*n_spokes) + 3*e + c] for SU(2).
 *
 * Sign convention: under right perturbation U_e -> U_e * exp(eps * xi_e)
 * (where xi_e = xi_0 i + xi_1 j + xi_2 k),
 *   d/deps <W, U_a U_b^\dagger> = +<Im(U_a^\dagger W U_b), xi_a> - <Im(U_a^\dagger W U_b), xi_b>.
 * We store grad = +dF/dxi.
 */
void b44_eval_su2(
    int n_stars,
    int n_odd_int,
    const int *anchor_in,       /* n_odd_int: spoke index e_in touching o */
    const int *anchor_out,      /* n_odd_int: spoke index e_out touching boundary odd */
    const int *spoke_odd_id,    /* n_spokes: -1 if boundary odd, else 0..n_odd_int-1 */
    const int *all_pairs,       /* (24 * n_stars) * 2: (a, b) spoke indices */
    const double *U,            /* n_spokes * 4 */
    int K,
    const int *csr_ptr,         /* K + 1 */
    const int *csr_pair,        /* nnz: index in 0 .. 24*n_stars - 1 */
    const double *csr_w,        /* nnz * 4: quaternion weight W_e */
    double *F_out,              /* K */
    double *G_out               /* K * (3 * n_spokes) */
) {
    const int n_spokes = 8 * n_stars;
    const int D_g = 3 * n_spokes;

    /* 1. Compute anchor paths P_o = U_{out} U_{in}^\dagger and dressed spokes U_tilde */
    double P_anc[MAX_ODD_INT][4]; /* up to 32 interior odd vertices (8 for L=4) */
    for (int o = 0; o < n_odd_int; o++) {
        qmul_conj_r(&U[4 * anchor_out[o]], &U[4 * anchor_in[o]], P_anc[o]);
    }
    double *Ut = (double *)malloc((size_t)n_spokes * 4 * sizeof(double));
    for (int e = 0; e < n_spokes; e++) {
        int oi = spoke_odd_id[e];
        if (oi >= 0) qmul(P_anc[oi], &U[4 * e], &Ut[4 * e]);
        else memcpy(&Ut[4 * e], &U[4 * e], 4 * sizeof(double));
    }

    /* 2. Precompute all dressed pairs X_tilde[p] = Ut[a] * Ut[b]^\dagger */
    const int n_pairs = 24 * n_stars;
    double *Xt = (double *)malloc((size_t)n_pairs * 4 * sizeof(double));
    for (int p = 0; p < n_pairs; p++) {
        int a = all_pairs[2 * p], b = all_pairs[2 * p + 1];
        qmul_conj_r(&Ut[4 * a], &Ut[4 * b], &Xt[4 * p]);
    }

    /* 3. Accumulate features and exact gradients (direct + anchor chain rule) */
    memset(G_out, 0, (size_t)K * (size_t)D_g * sizeof(double));
    for (int k = 0; k < K; k++) {
        double val = 0.0;
        double *gk = G_out + (size_t)k * D_g;
        /* Accumulate anchor weights Q_anc[o] across all pairs touching interior odd o */
        double Q_anc[MAX_ODD_INT][4];
        for (int o = 0; o < n_odd_int; o++) {
            Q_anc[o][0] = Q_anc[o][1] = Q_anc[o][2] = Q_anc[o][3] = 0.0;
        }
        int p0 = csr_ptr[k], p1 = csr_ptr[k + 1];
        for (int idx = p0; idx < p1; idx++) {
            int pid = csr_pair[idx];
            const double *w = &csr_w[4 * idx];
            const double *xp = &Xt[4 * pid];
            val += w[0]*xp[0] + w[1]*xp[1] + w[2]*xp[2] + w[3]*xp[3];

            int a = all_pairs[2 * pid], b = all_pairs[2 * pid + 1];
            int oa = spoke_odd_id[a], ob = spoke_odd_id[b];

            /* W_eff = P_{oa}^\dagger * w * P_{ob} */
            double tmp1[4], Weff[4];
            if (oa >= 0) qmul_conj_l(P_anc[oa], w, tmp1);
            else memcpy(tmp1, w, 4 * sizeof(double));
            if (ob >= 0) qmul(tmp1, P_anc[ob], Weff);
            else memcpy(Weff, tmp1, 4 * sizeof(double));

            /* Direct gradient on spokes a, b: g_dir = Im(U_a^\dagger * Weff * U_b) */
            double t2[4], gd[4];
            qmul(Weff, &U[4 * b], t2);
            qmul_conj_l(&U[4 * a], t2, gd);
            gk[3*a + 0] += gd[1]; gk[3*a + 1] += gd[2]; gk[3*a + 2] += gd[3];
            gk[3*b + 0] -= gd[1]; gk[3*b + 1] -= gd[2]; gk[3*b + 2] -= gd[3];

            /* Anchor chain rule for oa: term is <w * Ut[b] * U[a]^\dagger, U_out U_in^\dagger> */
            if (oa >= 0) {
                double qa1[4], qa[4];
                qmul(w, &Ut[4 * b], qa1);
                qmul_conj_r(qa1, &U[4 * a], qa);
                Q_anc[oa][0] += qa[0]; Q_anc[oa][1] += qa[1];
                Q_anc[oa][2] += qa[2]; Q_anc[oa][3] += qa[3];
            }
            /* Anchor chain rule for ob:
             * <w, Ut[a] U[b]^\dagger P_{ob}^\dagger> = <w^\dagger Ut[a] U[b]^\dagger, P_{ob}^\dagger>
             * = <(w^\dagger Ut[a] U[b]^\dagger)^\dagger, P_{ob}> = <U[b] Ut[a]^\dagger w, U_out U_in^\dagger>
             * Wait: CHECK CONJUGATE!
             * <A, B^\dagger> = Re(A^\dagger B^\dagger) = Re((B A)^\dagger) = Re(B A) = Re(A B) = <A^\dagger, B>!
             * Let A = Ut[a] U[b]^\dagger, B = P_{ob}:
             * <w, A B^\dagger> = Re(w^\dagger A B^\dagger) = Re((A^\dagger w)^\dagger B^\dagger) = <(A^\dagger w)^\dagger, B^\dagger>
             * = <A^\dagger w, B> = <U[b] Ut[a]^\dagger w, P_{ob}>!
             * WAIT: verify directly! Re((U_b Ut_a^\dagger w)^\dagger P_{ob}) = Re(w^\dagger Ut_a U_b^\dagger P_{ob})!
             * NO! We want Re(w^\dagger Ut_a U_b^\dagger P_{ob}^\dagger) = Re((w^\dagger Ut_a U_b^\dagger)^\dagger P_{ob})
             * = Re((U_b Ut_a^\dagger w) P_{ob}) = <(U_b Ut_a^\dagger w)^\dagger, P_{ob}> = <w^\dagger Ut_a U_b^\dagger, P_{ob}>!
             * Let's double check: <Q, P> = Re(Q^\dagger P).
             * Set Q = (w^\dagger Ut_a U_b^\dagger)^\dagger? Then Q^\dagger = w^\dagger Ut_a U_b^\dagger, so Re(Q^\dagger P) = Re(w^\dagger Ut_a U_b^\dagger P), NOT P^\dagger!
             * To get Re(w^\dagger Ut_a U_b^\dagger P^\dagger) = Re(P (w^\dagger Ut_a U_b^\dagger)^\dagger) = Re((U_b Ut_a^\dagger w) P)
             * = Re(Q^\dagger P) with Q^\dagger = U_b Ut_a^\dagger w, i.e., Q = w^\dagger Ut_a U_b^\dagger!
             * YES! Q_b = w^\dagger Ut_a U_b^\dagger satisfies Re(Q_b^\dagger P_{ob}) = Re(U_b Ut_a^\dagger w P_{ob}) = Re((U_b Ut_a^\dagger w P_{ob})^\dagger)
             * = Re(P_{ob}^\dagger w^\dagger Ut_a U_b^\dagger) = Re(w^\dagger Ut_a U_b^\dagger P_{ob}^\dagger) = <w, Ut_a U_b^\dagger P_{ob}^\dagger>! EXACT! */
            if (ob >= 0) {
                double qb1[4], qb[4];
                qmul_conj_l(w, &Ut[4 * a], qb1);
                qmul_conj_r(qb1, &U[4 * b], qb);
                Q_anc[ob][0] += qb[0]; Q_anc[ob][1] += qb[1];
                Q_anc[ob][2] += qb[2]; Q_anc[ob][3] += qb[3];
            }
        }
        /* Apply accumulated anchor pair derivatives on (anchor_out[o], anchor_in[o]) */
        for (int o = 0; o < n_odd_int; o++) {
            int eout = anchor_out[o], ein = anchor_in[o];
            double t2[4], gd[4];
            qmul(Q_anc[o], &U[4 * ein], t2);
            qmul_conj_l(&U[4 * eout], t2, gd);
            gk[3*eout + 0] += gd[1]; gk[3*eout + 1] += gd[2]; gk[3*eout + 2] += gd[3];
            gk[3*ein  + 0] -= gd[1]; gk[3*ein  + 1] -= gd[2]; gk[3*ein  + 2] -= gd[3];
        }
        F_out[k] = val;
    }

    free(Ut);
    free(Xt);
}

int b44_sample_su2(
    int n_stars,
    int n_bdy,
    int n_int_plaqs,
    int n_odd_int,
    const int *bdy_pairs,       /* n_bdy * 2 */
    const int *int_plaqs,       /* n_int_plaqs * 4 */
    const int *anchor_in,       /* n_odd_int */
    const int *anchor_out,      /* n_odd_int */
    const int *spoke_odd_id,    /* n_spokes */
    const int *all_pairs,       /* (24 * n_stars) * 2 */
    double beta,
    const double *W_bdy,        /* n_bdy * 4 */
    const double *U_init,       /* n_spokes * 4 (or NULL for Haar start) */
    int K,
    const int *csr_ptr,
    const int *csr_pair,
    const double *csr_w,
    int n_therm,
    int n_meas,
    int n_skip,
    int n_or,
    int n_blocks,
    uint64_t seed,
    double *block_F_mean,       /* n_blocks * K */
    double *block_G_mean,       /* n_blocks * (3 * n_bdy) */
    double *block_B,            /* n_blocks * K * (3 * n_bdy) : Cov(F, G_bdy) */
    double *block_A,            /* n_blocks * K * K : E[grad F L_8^+ grad F^T] */
    double *summary             /* [4]: bdy_act, int_act, n_used, 0 */
) {
    const int n_spokes = 8 * n_stars;
    const int D_bdy = 3 * n_bdy;
    const int D_g = 3 * n_spokes;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;
    if (n_stars < 1 || n_blocks < 1 || per_blk < 1 || n_odd_int > MAX_ODD_INT) return -1;

    /* Build spoke adjacency tables dynamically */
    int *bdy_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*bdy_nbr)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_nbr));
    int (*bdy_edge)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_edge));
    int (*bdy_sgn)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_sgn));
    for (int q = 0; q < n_bdy; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int *int_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*int_partner)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_partner));
    int (*int_o1)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o1));
    int (*int_o2)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o2));
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    double *U = (double *)malloc((size_t)n_spokes * 4 * sizeof(double));
    if (U_init) {
        memcpy(U, U_init, (size_t)n_spokes * 4 * sizeof(double));
    } else {
        for (int a = 0; a < n_spokes; a++) qrand_haar(&r, &U[4 * a]);
    }
    int *perm = (int *)malloc((size_t)n_spokes * sizeof(int));
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    /* Helper macro for one sweep (mode=0: heat-bath, mode=1: microcanonical OR) */
    #define DO_SU2_SWEEP(MODE) do { \
        for (int ii = n_spokes - 1; ii > 0; ii--) { \
            int jj = (int)(rng_u64(&r) % (uint64_t)(ii + 1)); \
            int tmp = perm[ii]; perm[ii] = perm[jj]; perm[jj] = tmp; \
        } \
        for (int idx_s = 0; idx_s < n_spokes; idx_s++) { \
            int a = perm[idx_s]; \
            double S[4] = {0, 0, 0, 0}; \
            for (int m = 0; m < bdy_deg[a]; m++) { \
                double prod[4]; \
                if (bdy_sgn[a][m] == 1) qmul(&W_bdy[4*bdy_edge[a][m]], &U[4*bdy_nbr[a][m]], prod); \
                else qmul_conj_l(&W_bdy[4*bdy_edge[a][m]], &U[4*bdy_nbr[a][m]], prod); \
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3]; \
            } \
            for (int m = 0; m < int_deg[a]; m++) { \
                double xo[4], prod[4]; \
                qmul_conj_r(&U[4*int_o1[a][m]], &U[4*int_o2[a][m]], xo); \
                qmul(xo, &U[4*int_partner[a][m]], prod); \
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3]; \
            } \
            double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]); \
            if ((MODE) == 0) { \
                double X[4]; \
                sample_su2_hb(&r, beta * nrm, X); \
                if (nrm > 1e-12) { \
                    double inv = 1.0 / nrm; \
                    double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv}; \
                    qmul(X, Sbar, &U[4 * a]); \
                } else memcpy(&U[4 * a], X, 4 * sizeof(double)); \
            } else if (nrm > 1e-12) { \
                double inv = 1.0 / nrm; \
                double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv}; \
                double t1[4], Unew[4]; \
                qmul_conj_r(Sbar, &U[4 * a], t1); \
                qmul(t1, Sbar, Unew); \
                memcpy(&U[4 * a], Unew, 4 * sizeof(double)); \
            } \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) {
        DO_SU2_SWEEP(0);
        for (int o = 0; o < n_or; o++) DO_SU2_SWEEP(1);
    }

    const int CHUNK = 64;
    double *F_buf = (double *)malloc((size_t)K * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)D_bdy * (size_t)CHUNK * sizeof(double));
    double *grad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *hgrad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *F_one = (double *)malloc((size_t)K * sizeof(double));
    if (!F_buf || !G_buf || !grad_tmp || !hgrad_tmp || !F_one) {
        free(F_buf); free(G_buf); free(grad_tmp); free(hgrad_tmp); free(F_one);
        free(bdy_deg); free(bdy_nbr); free(bdy_edge); free(bdy_sgn);
        free(int_deg); free(int_partner); free(int_o1); free(int_o2);
        free(U); free(perm);
        return -2;
    }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = block_F_mean + (size_t)blk * K;
        double *bmG = block_G_mean + (size_t)blk * D_bdy;
        double *bB  = block_B + (size_t)blk * (size_t)K * (size_t)D_bdy;
        double *bA  = block_A + (size_t)blk * (size_t)K * (size_t)K;
        memset(bmF, 0, (size_t)K * sizeof(double));
        memset(bmG, 0, (size_t)D_bdy * sizeof(double));
        memset(bB,  0, (size_t)K * (size_t)D_bdy * sizeof(double));
        memset(bA,  0, (size_t)K * (size_t)K * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int t = 0; t < ch; t++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    DO_SU2_SWEEP(0);
                    for (int o = 0; o < n_or; o++) DO_SU2_SWEEP(1);
                }

                /* Evaluate K features and exact gradients */
                b44_eval_su2(n_stars, n_odd_int, anchor_in, anchor_out, spoke_odd_id,
                             all_pairs, U, K, csr_ptr, csr_pair, csr_w, F_one, grad_tmp);
                for (int k = 0; k < K; k++) {
                    bmF[k] += F_one[k];
                    F_buf[(size_t)k * ch + t] = F_one[k];
                    double *gk = grad_tmp + (size_t)k * D_g;
                    double *hk = hgrad_tmp + (size_t)k * D_g;
                    for (int st = 0; st < n_stars; st++) {
                        apply_L8_pinv_star(gk + 24 * st, hk + 24 * st, 3);
                    }
                }
                /* Accumulate A += grad_tmp * hgrad_tmp^T (K x K) */
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            K, K, D_g, 1.0, grad_tmp, D_g, hgrad_tmp, D_g, 1.0, bA, K);

                /* Evaluate ALL D_bdy = 3*n_bdy tangent boundary observables Im(W_q^\dagger X_q) */
                double act_b = 0.0;
                for (int q = 0; q < n_bdy; q++) {
                    double Xq[4], Yq[4];
                    qmul_conj_r(&U[4 * bdy_pairs[2*q]], &U[4 * bdy_pairs[2*q + 1]], Xq);
                    qmul_conj_l(&W_bdy[4 * q], Xq, Yq);
                    act_b += Yq[0];
                    bmG[3*q + 0] += Yq[1];
                    bmG[3*q + 1] += Yq[2];
                    bmG[3*q + 2] += Yq[3];
                    G_buf[(size_t)(3*q + 0) * ch + t] = Yq[1];
                    G_buf[(size_t)(3*q + 1) * ch + t] = Yq[2];
                    G_buf[(size_t)(3*q + 2) * ch + t] = Yq[3];
                }
                sum_bdy_act += act_b;

                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    double xa[4], xb[4];
                    qmul_conj_r(&U[4 * int_plaqs[4*p+0]], &U[4 * int_plaqs[4*p+1]], xa);
                    qmul_conj_r(&U[4 * int_plaqs[4*p+2]], &U[4 * int_plaqs[4*p+3]], xb);
                    act_i += xa[0]*xb[0] + xa[1]*xb[1] + xa[2]*xb[2] + xa[3]*xb[3];
                }
                sum_int_act += act_i;
            }

            /* Accumulate raw second moment B += F_buf * G_buf^T (K x D_bdy) */
            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                        K, D_bdy, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bB, D_bdy);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int k = 0; k < K; k++) bmF[k] *= inv_pb;
        for (int j = 0; j < D_bdy; j++) bmG[j] *= inv_pb;
        for (size_t i = 0; i < (size_t)K * (size_t)K; i++) bA[i] *= inv_pb;
        /* Convert B to centered covariance: (1/per_blk) sum F G^T - mean(F) mean(G)^T */
        for (int k = 0; k < K; k++) {
            double fk = bmF[k];
            double *row = bB + (size_t)k * D_bdy;
            for (int j = 0; j < D_bdy; j++) {
                row[j] = row[j] * inv_pb - fk * bmG[j];
            }
        }
    }

    #undef DO_SU2_SWEEP

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(G_buf); free(grad_tmp); free(hgrad_tmp); free(F_one);
    free(bdy_deg); free(bdy_nbr); free(bdy_edge); free(bdy_sgn);
    free(int_deg); free(int_partner); free(int_o1); free(int_o2);
    free(U); free(perm);
    return 0;
}

/* ============================================================================
 * PART 2: U(1) FEATURE & EXACT ANALYTICAL GRADIENT EVALUATOR + MC SAMPLER
 * ============================================================================ */

void b44_eval_u1(
    int n_stars,
    int n_odd_int,
    const int *anchor_in,
    const int *anchor_out,
    const int *spoke_odd_id,
    const int *all_pairs,
    const double *th,           /* n_spokes */
    int K,
    const int *csr_ptr,
    const int *csr_pair,
    const double *csr_w,        /* nnz * 2: (c_cos, c_sin) */
    double *F_out,              /* K */
    double *G_out               /* K * n_spokes */
) {
    const int n_spokes = 8 * n_stars;
    double phi_anc[MAX_ODD_INT];
    for (int o = 0; o < n_odd_int; o++) {
        phi_anc[o] = th[anchor_out[o]] - th[anchor_in[o]];
    }
    double *tht = (double *)malloc((size_t)n_spokes * sizeof(double));
    for (int e = 0; e < n_spokes; e++) {
        int oi = spoke_odd_id[e];
        tht[e] = (oi >= 0) ? (th[e] + phi_anc[oi]) : th[e];
    }

    const int n_pairs = 24 * n_stars;
    double *cp = (double *)malloc((size_t)n_pairs * sizeof(double));
    double *sp = (double *)malloc((size_t)n_pairs * sizeof(double));
    for (int p = 0; p < n_pairs; p++) {
        double d = tht[all_pairs[2*p]] - tht[all_pairs[2*p + 1]];
        cp[p] = cos(d); sp[p] = sin(d);
    }

    memset(G_out, 0, (size_t)K * (size_t)n_spokes * sizeof(double));
    for (int k = 0; k < K; k++) {
        double val = 0.0;
        double *gk = G_out + (size_t)k * n_spokes;
        double q_anc[MAX_ODD_INT];
        for (int o = 0; o < n_odd_int; o++) q_anc[o] = 0.0;

        int p0 = csr_ptr[k], p1 = csr_ptr[k + 1];
        for (int idx = p0; idx < p1; idx++) {
            int pid = csr_pair[idx];
            double wc = csr_w[2*idx], ws = csr_w[2*idx + 1];
            val += wc * cp[pid] + ws * sp[pid];
            double deriv = -wc * sp[pid] + ws * cp[pid];
            int a = all_pairs[2*pid], b = all_pairs[2*pid + 1];
            gk[a] += deriv;
            gk[b] -= deriv;
            int oa = spoke_odd_id[a], ob = spoke_odd_id[b];
            if (oa >= 0) q_anc[oa] += deriv;
            if (ob >= 0) q_anc[ob] -= deriv;
        }
        for (int o = 0; o < n_odd_int; o++) {
            gk[anchor_out[o]] += q_anc[o];
            gk[anchor_in[o]]  -= q_anc[o];
        }
        F_out[k] = val;
    }

    free(tht); free(cp); free(sp);
}

int b44_sample_u1(
    int n_stars,
    int n_bdy,
    int n_int_plaqs,
    int n_odd_int,
    const int *bdy_pairs,
    const int *int_plaqs,
    const int *anchor_in,
    const int *anchor_out,
    const int *spoke_odd_id,
    const int *all_pairs,
    double beta,
    const double *phi_bdy,      /* n_bdy */
    const double *th_init,      /* n_spokes or NULL */
    int K,
    const int *csr_ptr,
    const int *csr_pair,
    const double *csr_w,        /* nnz * 2 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_or,
    int n_blocks,
    uint64_t seed,
    double *block_F_mean,       /* n_blocks * K */
    double *block_G_mean,       /* n_blocks * n_bdy */
    double *block_B,            /* n_blocks * K * n_bdy */
    double *block_A,            /* n_blocks * K * K */
    double *summary
) {
    const int n_spokes = 8 * n_stars;
    const int D_bdy = n_bdy;
    const int D_g = n_spokes;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;
    if (n_stars < 1 || n_blocks < 1 || per_blk < 1 || n_odd_int > MAX_ODD_INT) return -1;

    int *bdy_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*bdy_nbr)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_nbr));
    int (*bdy_edge)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_edge));
    int (*bdy_sgn)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_sgn));
    for (int q = 0; q < n_bdy; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int *int_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*int_partner)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_partner));
    int (*int_o1)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o1));
    int (*int_o2)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o2));
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    double *th = (double *)malloc((size_t)n_spokes * sizeof(double));
    if (th_init) memcpy(th, th_init, (size_t)n_spokes * sizeof(double));
    else for (int a = 0; a < n_spokes; a++) th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
    int *perm = (int *)malloc((size_t)n_spokes * sizeof(int));
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    #define DO_U1_SWEEP(MODE) do { \
        for (int ii = n_spokes - 1; ii > 0; ii--) { \
            int jj = (int)(rng_u64(&r) % (uint64_t)(ii + 1)); \
            int tmp = perm[ii]; perm[ii] = perm[jj]; perm[jj] = tmp; \
        } \
        for (int idx_s = 0; idx_s < n_spokes; idx_s++) { \
            int a = perm[idx_s]; \
            double sx = 0.0, sy = 0.0; \
            for (int m = 0; m < bdy_deg[a]; m++) { \
                double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * phi_bdy[bdy_edge[a][m]]; \
                sx += cos(ang); sy += sin(ang); \
            } \
            for (int m = 0; m < int_deg[a]; m++) { \
                double ang = th[int_partner[a][m]] + th[int_o1[a][m]] - th[int_o2[a][m]]; \
                sx += cos(ang); sy += sin(ang); \
            } \
            double kap = beta * sqrt(sx * sx + sy * sy); \
            double psi = atan2(sy, sx); \
            if ((MODE) == 0) { \
                th[a] = psi + sample_von_mises(&r, kap); \
            } else if (kap > 1e-12) { \
                double d = 2.0 * psi - th[a]; \
                th[a] = atan2(sin(d), cos(d)); \
            } \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) {
        DO_U1_SWEEP(0);
        for (int o = 0; o < n_or; o++) DO_U1_SWEEP(1);
    }

    const int CHUNK = 64;
    double *F_buf = (double *)malloc((size_t)K * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)D_bdy * (size_t)CHUNK * sizeof(double));
    double *grad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *hgrad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *F_one = (double *)malloc((size_t)K * sizeof(double));

    double sum_bdy_act = 0.0, sum_int_act = 0.0;
    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = block_F_mean + (size_t)blk * K;
        double *bmG = block_G_mean + (size_t)blk * D_bdy;
        double *bB  = block_B + (size_t)blk * (size_t)K * (size_t)D_bdy;
        double *bA  = block_A + (size_t)blk * (size_t)K * (size_t)K;
        memset(bmF, 0, (size_t)K * sizeof(double));
        memset(bmG, 0, (size_t)D_bdy * sizeof(double));
        memset(bB,  0, (size_t)K * (size_t)D_bdy * sizeof(double));
        memset(bA,  0, (size_t)K * (size_t)K * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int t = 0; t < ch; t++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    DO_U1_SWEEP(0);
                    for (int o = 0; o < n_or; o++) DO_U1_SWEEP(1);
                }

                b44_eval_u1(n_stars, n_odd_int, anchor_in, anchor_out, spoke_odd_id,
                            all_pairs, th, K, csr_ptr, csr_pair, csr_w, F_one, grad_tmp);
                for (int k = 0; k < K; k++) {
                    bmF[k] += F_one[k];
                    F_buf[(size_t)k * ch + t] = F_one[k];
                    double *gk = grad_tmp + (size_t)k * D_g;
                    double *hk = hgrad_tmp + (size_t)k * D_g;
                    for (int st = 0; st < n_stars; st++) {
                        apply_L8_pinv_star(gk + 8 * st, hk + 8 * st, 1);
                    }
                }
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            K, K, D_g, 1.0, grad_tmp, D_g, hgrad_tmp, D_g, 1.0, bA, K);

                double act_b = 0.0;
                for (int q = 0; q < n_bdy; q++) {
                    double d = th[bdy_pairs[2*q]] - th[bdy_pairs[2*q + 1]] - phi_bdy[q];
                    double sd = sin(d);
                    act_b += cos(d);
                    bmG[q] += sd;
                    G_buf[(size_t)q * ch + t] = sd;
                }
                sum_bdy_act += act_b;

                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    double d = (th[int_plaqs[4*p+0]] - th[int_plaqs[4*p+1]])
                             - (th[int_plaqs[4*p+2]] - th[int_plaqs[4*p+3]]);
                    act_i += cos(d);
                }
                sum_int_act += act_i;
            }

            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                        K, D_bdy, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bB, D_bdy);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int k = 0; k < K; k++) bmF[k] *= inv_pb;
        for (int j = 0; j < D_bdy; j++) bmG[j] *= inv_pb;
        for (size_t i = 0; i < (size_t)K * (size_t)K; i++) bA[i] *= inv_pb;
        for (int k = 0; k < K; k++) {
            double fk = bmF[k];
            double *row = bB + (size_t)k * D_bdy;
            for (int j = 0; j < D_bdy; j++) row[j] = row[j] * inv_pb - fk * bmG[j];
        }
    }

    #undef DO_U1_SWEEP

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(G_buf); free(grad_tmp); free(hgrad_tmp); free(F_one);
    free(bdy_deg); free(bdy_nbr); free(bdy_edge); free(bdy_sgn);
    free(int_deg); free(int_partner); free(int_o1); free(int_o2);
    free(th); free(perm);
    return 0;
}

/* ============================================================================
 * PART 3: O(2) = U(1) \rtimes Z_2 CONTINUOUS-TANGENT FEATURE EVALUATOR + MC
 * ============================================================================ */

/* Under right continuous rotation M_e -> M_e R(eps) = M_e (I + eps J),
 * d/deps Tr(W^T M_a M_b^T) = (T10 - T01) for a, and -(T10 - T01) for b,
 * where T = M_a^T W M_b. */
static inline double o2_pair_deriv(const double Ma[4], const double W[4], const double Mb[4]) {
    double t1[4], T[4];
    m2_mul(W, Mb, t1);
    m2_mul_tl(Ma, t1, T);
    return T[2] - T[1];
}

void b44_eval_o2(
    int n_stars,
    int n_odd_int,
    const int *anchor_in,
    const int *anchor_out,
    const int *spoke_odd_id,
    const int *all_pairs,
    const int *sig,             /* n_spokes */
    const double *th,           /* n_spokes */
    int K,
    const int *csr_ptr,
    const int *csr_pair,
    const double *csr_w,        /* nnz * 4: 2x2 matrix weight W_e */
    double *F_out,              /* K */
    double *G_out               /* K * n_spokes */
) {
    const int n_spokes = 8 * n_stars;
    double *M = (double *)malloc((size_t)n_spokes * 4 * sizeof(double));
    for (int e = 0; e < n_spokes; e++) m2_from_o2(sig[e], th[e], &M[4 * e]);

    double P_anc[MAX_ODD_INT][4];
    for (int o = 0; o < n_odd_int; o++) {
        m2_mul_tr(&M[4 * anchor_out[o]], &M[4 * anchor_in[o]], P_anc[o]);
    }
    double *Mt = (double *)malloc((size_t)n_spokes * 4 * sizeof(double));
    for (int e = 0; e < n_spokes; e++) {
        int oi = spoke_odd_id[e];
        if (oi >= 0) m2_mul(P_anc[oi], &M[4 * e], &Mt[4 * e]);
        else memcpy(&Mt[4 * e], &M[4 * e], 4 * sizeof(double));
    }

    const int n_pairs = 24 * n_stars;
    double *Xt = (double *)malloc((size_t)n_pairs * 4 * sizeof(double));
    for (int p = 0; p < n_pairs; p++) {
        m2_mul_tr(&Mt[4 * all_pairs[2*p]], &Mt[4 * all_pairs[2*p + 1]], &Xt[4 * p]);
    }

    memset(G_out, 0, (size_t)K * (size_t)n_spokes * sizeof(double));
    for (int k = 0; k < K; k++) {
        double val = 0.0;
        double *gk = G_out + (size_t)k * n_spokes;
        double Q_anc[MAX_ODD_INT][4];
        for (int o = 0; o < n_odd_int; o++) {
            Q_anc[o][0] = Q_anc[o][1] = Q_anc[o][2] = Q_anc[o][3] = 0.0;
        }
        int p0 = csr_ptr[k], p1 = csr_ptr[k + 1];
        for (int idx = p0; idx < p1; idx++) {
            int pid = csr_pair[idx];
            const double *w = &csr_w[4 * idx];
            const double *xp = &Xt[4 * pid];
            val += w[0]*xp[0] + w[1]*xp[1] + w[2]*xp[2] + w[3]*xp[3];

            int a = all_pairs[2*pid], b = all_pairs[2*pid + 1];
            int oa = spoke_odd_id[a], ob = spoke_odd_id[b];

            double tmp1[4], Weff[4];
            if (oa >= 0) m2_mul_tl(P_anc[oa], w, tmp1);
            else memcpy(tmp1, w, 4 * sizeof(double));
            if (ob >= 0) m2_mul(tmp1, P_anc[ob], Weff);
            else memcpy(Weff, tmp1, 4 * sizeof(double));

            double gd = o2_pair_deriv(&M[4 * a], Weff, &M[4 * b]);
            gk[a] += gd;
            gk[b] -= gd;

            if (oa >= 0) {
                double qa1[4], qa[4];
                m2_mul(w, &Mt[4 * b], qa1);
                m2_mul_tr(qa1, &M[4 * a], qa);
                for (int c = 0; c < 4; c++) Q_anc[oa][c] += qa[c];
            }
            if (ob >= 0) {
                double qb1[4], qb[4];
                m2_mul_tl(w, &Mt[4 * a], qb1);
                m2_mul_tr(qb1, &M[4 * b], qb);
                for (int c = 0; c < 4; c++) Q_anc[ob][c] += qb[c];
            }
        }
        for (int o = 0; o < n_odd_int; o++) {
            int eout = anchor_out[o], ein = anchor_in[o];
            double gd = o2_pair_deriv(&M[4 * eout], Q_anc[o], &M[4 * ein]);
            gk[eout] += gd;
            gk[ein]  -= gd;
        }
        F_out[k] = val;
    }

    free(M); free(Mt); free(Xt);
}

int b44_sample_o2(
    int n_stars,
    int n_bdy,
    int n_int_plaqs,
    int n_odd_int,
    const int *bdy_pairs,
    const int *int_plaqs,
    const int *anchor_in,
    const int *anchor_out,
    const int *spoke_odd_id,
    const int *all_pairs,
    double beta,
    const int *W_sig,           /* n_bdy */
    const double *W_th,         /* n_bdy */
    const int *sig_init,        /* n_spokes or NULL */
    const double *th_init,      /* n_spokes or NULL */
    int K,
    const int *csr_ptr,
    const int *csr_pair,
    const double *csr_w,        /* nnz * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_F_mean,       /* n_blocks * K */
    double *block_G_mean,       /* n_blocks * n_bdy */
    double *block_B,            /* n_blocks * K * n_bdy */
    double *block_A,            /* n_blocks * K * K */
    double *summary             /* [4]: bdy_act, int_act, alice_frac, n_used */
) {
    const int n_spokes = 8 * n_stars;
    const int D_bdy = n_bdy;
    const int D_g = n_spokes;
    const int per_blk = n_meas / n_blocks;
    const int total_n = per_blk * n_blocks;
    if (n_stars < 1 || n_blocks < 1 || per_blk < 1 || n_odd_int > MAX_ODD_INT) return -1;

    int *bdy_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*bdy_nbr)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_nbr));
    int (*bdy_edge)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_edge));
    int (*bdy_sgn)[6]  = (int (*)[6])calloc((size_t)n_spokes, sizeof(*bdy_sgn));
    for (int q = 0; q < n_bdy; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int *int_deg = (int *)calloc((size_t)n_spokes, sizeof(int));
    int (*int_partner)[6] = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_partner));
    int (*int_o1)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o1));
    int (*int_o2)[6]      = (int (*)[6])calloc((size_t)n_spokes, sizeof(*int_o2));
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_o1[a1][int_deg[a1]] = b1; int_o2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_o1[a2][int_deg[a2]] = b2; int_o2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_o1[b1][int_deg[b1]] = a1; int_o2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_o1[b2][int_deg[b2]] = a2; int_o2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    rng_t r;
    rng_init(&r, seed);
    int *sig = (int *)malloc((size_t)n_spokes * sizeof(int));
    double *th = (double *)malloc((size_t)n_spokes * sizeof(double));
    if (sig_init && th_init) {
        memcpy(sig, sig_init, (size_t)n_spokes * sizeof(int));
        memcpy(th, th_init, (size_t)n_spokes * sizeof(double));
    } else {
        for (int a = 0; a < n_spokes; a++) {
            sig[a] = (int)(rng_u64(&r) & 1ULL);
            th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        }
    }
    int *perm = (int *)malloc((size_t)n_spokes * sizeof(int));
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    #define DO_O2_SWEEP() do { \
        for (int ii = n_spokes - 1; ii > 0; ii--) { \
            int jj = (int)(rng_u64(&r) % (uint64_t)(ii + 1)); \
            int tmp = perm[ii]; perm[ii] = perm[jj]; perm[jj] = tmp; \
        } \
        for (int idx_s = 0; idx_s < n_spokes; idx_s++) { \
            int a = perm[idx_s]; \
            double sx[2] = {0.0, 0.0}, sy[2] = {0.0, 0.0}; \
            for (int m = 0; m < bdy_deg[a]; m++) { \
                int q = bdy_edge[a][m], nb = bdy_nbr[a][m]; \
                int sb; double tb; \
                if (bdy_sgn[a][m] == 1) { \
                    o2_mul(W_sig[q], W_th[q], sig[nb], th[nb], &sb, &tb); \
                } else { \
                    int wsi; double wti; \
                    o2_inv(W_sig[q], W_th[q], &wsi, &wti); \
                    o2_mul(wsi, wti, sig[nb], th[nb], &sb, &tb); \
                } \
                sx[sb] += cos(tb); sy[sb] += sin(tb); \
            } \
            for (int m = 0; m < int_deg[a]; m++) { \
                int o1 = int_o1[a][m], o2 = int_o2[a][m], pt = int_partner[a][m]; \
                int so2i, sxo, sb; double to2i, txo, tb; \
                o2_inv(sig[o2], th[o2], &so2i, &to2i); \
                o2_mul(sig[o1], th[o1], so2i, to2i, &sxo, &txo); \
                o2_mul(sxo, txo, sig[pt], th[pt], &sb, &tb); \
                sx[sb] += cos(tb); sy[sb] += sin(tb); \
            } \
            double k0 = beta * sqrt(sx[0]*sx[0] + sy[0]*sy[0]); \
            double k1 = beta * sqrt(sx[1]*sx[1] + sy[1]*sy[1]); \
            double l0 = log_bessel_i0(k0), l1 = log_bessel_i0(k1); \
            double p1 = 1.0 / (1.0 + exp(l0 - l1)); \
            int sn = (rng_uniform(&r) < p1) ? 1 : 0; \
            sig[a] = sn; \
            double kap = (sn == 0) ? k0 : k1; \
            double psi = atan2(sy[sn], sx[sn]); \
            th[a] = psi + sample_von_mises(&r, kap); \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) DO_O2_SWEEP();

    const int CHUNK = 64;
    double *F_buf = (double *)malloc((size_t)K * (size_t)CHUNK * sizeof(double));
    double *G_buf = (double *)malloc((size_t)D_bdy * (size_t)CHUNK * sizeof(double));
    double *grad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *hgrad_tmp = (double *)malloc((size_t)K * (size_t)D_g * sizeof(double));
    double *F_one = (double *)malloc((size_t)K * sizeof(double));

    double sum_bdy_act = 0.0, sum_int_act = 0.0, sum_alice = 0.0;
    for (int blk = 0; blk < n_blocks; blk++) {
        double *bmF = block_F_mean + (size_t)blk * K;
        double *bmG = block_G_mean + (size_t)blk * D_bdy;
        double *bB  = block_B + (size_t)blk * (size_t)K * (size_t)D_bdy;
        double *bA  = block_A + (size_t)blk * (size_t)K * (size_t)K;
        memset(bmF, 0, (size_t)K * sizeof(double));
        memset(bmG, 0, (size_t)D_bdy * sizeof(double));
        memset(bB,  0, (size_t)K * (size_t)D_bdy * sizeof(double));
        memset(bA,  0, (size_t)K * (size_t)K * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;

            for (int t = 0; t < ch; t++) {
                for (int sw = 0; sw < n_skip; sw++) DO_O2_SWEEP();

                b44_eval_o2(n_stars, n_odd_int, anchor_in, anchor_out, spoke_odd_id,
                            all_pairs, sig, th, K, csr_ptr, csr_pair, csr_w, F_one, grad_tmp);
                for (int k = 0; k < K; k++) {
                    bmF[k] += F_one[k];
                    F_buf[(size_t)k * ch + t] = F_one[k];
                    double *gk = grad_tmp + (size_t)k * D_g;
                    double *hk = hgrad_tmp + (size_t)k * D_g;
                    for (int st = 0; st < n_stars; st++) {
                        apply_L8_pinv_star(gk + 8 * st, hk + 8 * st, 1);
                    }
                }
                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                            K, K, D_g, 1.0, grad_tmp, D_g, hgrad_tmp, D_g, 1.0, bA, K);

                /* Boundary tangent observable: d/dphi_q [0.5 Tr(W_q^T X_q)]
                 * = (1/2) Tr(J^T W_q^T X_q) = sin(theta(W_q^{-1} X_q)) if non-Alice, else 0! */
                double act_b = 0.0;
                for (int q = 0; q < n_bdy; q++) {
                    int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                    int sbi, sx, swi, sy; double tbi, tx, twi, ty;
                    o2_inv(sig[b], th[b], &sbi, &tbi);
                    o2_mul(sig[a], th[a], sbi, tbi, &sx, &tx);
                    o2_inv(W_sig[q], W_th[q], &swi, &twi);
                    o2_mul(swi, twi, sx, tx, &sy, &ty);
                    double gq = 0.0;
                    if (sy == 0) {
                        act_b += cos(ty);
                        gq = sin(ty);
                    } else {
                        sum_alice += 1.0;
                    }
                    bmG[q] += gq;
                    G_buf[(size_t)q * ch + t] = gq;
                }
                sum_bdy_act += act_b;

                double act_i = 0.0;
                for (int p = 0; p < n_int_plaqs; p++) {
                    int s1i, sa, s2i, sb, sbi, sy;
                    double t1i, ta, t2i, tb, tbi, ty;
                    o2_inv(sig[int_plaqs[4*p+1]], th[int_plaqs[4*p+1]], &s1i, &t1i);
                    o2_mul(sig[int_plaqs[4*p+0]], th[int_plaqs[4*p+0]], s1i, t1i, &sa, &ta);
                    o2_inv(sig[int_plaqs[4*p+3]], th[int_plaqs[4*p+3]], &s2i, &t2i);
                    o2_mul(sig[int_plaqs[4*p+2]], th[int_plaqs[4*p+2]], s2i, t2i, &sb, &tb);
                    o2_inv(sb, tb, &sbi, &tbi);
                    o2_mul(sa, ta, sbi, tbi, &sy, &ty);
                    if (sy == 0) act_i += cos(ty);
                    else sum_alice += 1.0;
                }
                sum_int_act += act_i;
            }

            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans,
                        K, D_bdy, ch, 1.0, F_buf, ch, G_buf, ch, 1.0, bB, D_bdy);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int k = 0; k < K; k++) bmF[k] *= inv_pb;
        for (int j = 0; j < D_bdy; j++) bmG[j] *= inv_pb;
        for (size_t i = 0; i < (size_t)K * (size_t)K; i++) bA[i] *= inv_pb;
        for (int k = 0; k < K; k++) {
            double fk = bmF[k];
            double *row = bB + (size_t)k * D_bdy;
            for (int j = 0; j < D_bdy; j++) row[j] = row[j] * inv_pb - fk * bmG[j];
        }
    }

    #undef DO_O2_SWEEP

    summary[0] = sum_bdy_act / (double)(total_n * n_bdy);
    summary[1] = (n_int_plaqs > 0) ? (sum_int_act / (double)(total_n * n_int_plaqs)) : 0.0;
    summary[2] = sum_alice / (double)(total_n * (n_bdy + n_int_plaqs));
    summary[3] = (double)total_n;

    free(F_buf); free(G_buf); free(grad_tmp); free(hgrad_tmp); free(F_one);
    free(bdy_deg); free(bdy_nbr); free(bdy_edge); free(bdy_sgn);
    free(int_deg); free(int_partner); free(int_o1); free(int_o2);
    free(sig); free(th); free(perm);
    return 0;
}
