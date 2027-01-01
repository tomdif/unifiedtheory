/*
 * _wave13_2star_and_o2_kernel.c
 *
 * Dual-purpose C + Accelerate BLAS kernel for Wave 13.5:
 *   Part A: Direct 4D O(2) Zero-Action Twist-Eater (U_0 = r, U_1 = R_{pi/2}) MC confirmation
 *           on L^4 tori vs untwisted cold (I,I) and metastable SO(2) pi-flux cold.
 *   Part B: Disjoint & Overlapping Multi-Star W2 Contraction Engine on:
 *           - B_2STAR: 2 diagonally-adjacent even stars (16 spokes, 1 int plaq, 46 bdy pairs)
 *           - B_4STAR: 4 even stars of a unit 3-cube (32 spokes, 6 int plaqs, 84 bdy pairs)
 *           for 4D SU(2) and 4D U(1), with exact analytical boundary & interior gradients!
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
    uint64_t x = seed ^ 0x6a09e667f3bcc908ULL;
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

/* ============================================================================
 * Quaternion, SU(2), U(1), and O(2) Heat-Bath Primitives
 * ============================================================================ */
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

/* ============================================================================
 * PART A: Direct 4D O(2) Zero-Action Twist-Eater MC Confirmation on L^4 Torus
 *   O(2) element: U = C^sig * R(th), C = diag(1, -1).
 *   Product: (C^s1 R(t1))(C^s2 R(t2)) = C^(s1^s2) R((s2 ? -t1 : t1) + t2).
 *   Inverse/Transpose: (C^s R(t))^T = C^s R(s ? t : -t).
 *   Plaquette U_{mu,nu}(x) = U_mu(x) U_nu(x+mu) U_mu(x+nu)^T U_nu(x)^T.
 *   Action: S_W = sum_{x, mu<nu} (1 - eta_{x,mu,nu} * 1_{sig_p==0} * cos(th_p)),
 *   where eta_{x,0,1} = -1 iff (twisted && x0 == L-1 && x1 == L-1), else +1.
 *   init_mode:
 *     0 = untwisted cold (I, I)
 *     1 = twisted SO(2) pi-flux cold (uniform F_{01} = pi/L^2, sig == 0)
 *     2 = twisted O(2) zero-action twist-eater (U_0(x0=L-1)=C, U_1(x1=L-1)=R_{pi/2})
 *     3 = twisted hot
 * ============================================================================ */
static inline void o2_mul(int s1, double t1, int s2, double t2, int *so, double *to) {
    *so = s1 ^ s2;
    *to = (s2 ? -t1 : t1) + t2;
}
static inline void o2_inv(int s, double t, int *so, double *to) {
    *so = s;
    *to = s ? t : -t;
}

static inline int site_idx4(int x0, int x1, int x2, int x3, int L) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void o2_measure_torus(
    int L, int twisted, const int *sig, const double *th,
    double *S_wilson_out, double *alice_cnt_out
) {
    double S_w = 0.0;
    double n_al = 0.0;
    for (int x0 = 0; x0 < L; x0++) {
      for (int x1 = 0; x1 < L; x1++) {
        for (int x2 = 0; x2 < L; x2++) {
          for (int x3 = 0; x3 < L; x3++) {
            int c[4] = {x0, x1, x2, x3};
            int s0 = site_idx4(x0, x1, x2, x3, L);
            for (int mu = 0; mu < 4; mu++) {
              for (int nu = mu + 1; nu < 4; nu++) {
                int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + 1) % L;
                int cn[4] = {c[0], c[1], c[2], c[3]}; cn[nu] = (cn[nu] + 1) % L;
                int sm = site_idx4(cm[0], cm[1], cm[2], cm[3], L);
                int sn = site_idx4(cn[0], cn[1], cn[2], cn[3], L);
                int e1 = 4 * s0 + mu, e2 = 4 * sm + nu, e3 = 4 * sn + mu, e4 = 4 * s0 + nu;
                int sp1, sp2, sp3, s3i, s4i;
                double tp1, tp2, tp3, t3i, t4i;
                o2_mul(sig[e1], th[e1], sig[e2], th[e2], &sp1, &tp1);
                o2_inv(sig[e3], th[e3], &s3i, &t3i);
                o2_inv(sig[e4], th[e4], &s4i, &t4i);
                o2_mul(sp1, tp1, s3i, t3i, &sp2, &tp2);
                o2_mul(sp2, tp2, s4i, t4i, &sp3, &tp3);
                double eta = (twisted && mu == 0 && nu == 1 && x0 == L - 1 && x1 == L - 1) ? -1.0 : 1.0;
                if (sp3 != 0) {
                    n_al += 1.0;
                    S_w += 1.0;
                } else {
                    S_w += 1.0 - eta * cos(tp3);
                }
              }
            }
          }
        }
      }
    }
    *S_wilson_out = S_w;
    *alice_cnt_out = n_al;
}

int o2_twisteater_confirm(
    int L,
    double beta,
    int init_mode,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_stats /* [6]: mean_Sw, se_Sw, mean_alice, mean_plaq, init_Sw, init_alice */
) {
    int V = L * L * L * L;
    int E = 4 * V;
    int twisted = (init_mode != 0) ? 1 : 0;

    int *sig = (int *)calloc((size_t)E, sizeof(int));
    double *th = (double *)calloc((size_t)E, sizeof(double));
    if (!sig || !th) { free(sig); free(th); return -1; }

    rng_t r;
    rng_init(&r, seed);

    /* Initialize configuration */
    if (init_mode == 1) {
        /* Exact classical SO(2) uniform pi-flux minimum: F_{01} = pi/L^2 everywhere */
        double alpha = M_PI / (double)(L * L);
        for (int x0 = 0; x0 < L; x0++) {
          for (int x1 = 0; x1 < L; x1++) {
            for (int x2 = 0; x2 < L; x2++) {
              for (int x3 = 0; x3 < L; x3++) {
                int s = site_idx4(x0, x1, x2, x3, L);
                th[4 * s + 1] = alpha * (double)x0;
                if (x0 == L - 1) th[4 * s + 0] = -alpha * (double)L * (double)x1;
              }
            }
          }
        }
    } else if (init_mode == 2) {
        /* Route C Theorem W13-2A exact zero-action O(2) twist-eater:
         * U_0(x0 = L-1) = C = diag(1,-1) (sig=1, th=0), U_1(x1 = L-1) = R_{pi/2} (sig=0, th=pi/2) */
        for (int x0 = 0; x0 < L; x0++) {
          for (int x1 = 0; x1 < L; x1++) {
            for (int x2 = 0; x2 < L; x2++) {
              for (int x3 = 0; x3 < L; x3++) {
                int s = site_idx4(x0, x1, x2, x3, L);
                if (x0 == L - 1) { sig[4 * s + 0] = 1; th[4 * s + 0] = 0.0; }
                if (x1 == L - 1) { sig[4 * s + 1] = 0; th[4 * s + 1] = 0.5 * M_PI; }
              }
            }
          }
        }
    } else if (init_mode == 3) {
        for (int e = 0; e < E; e++) {
            sig[e] = (int)(rng_u64(&r) & 1ULL);
            th[e] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;
        }
    }

    double init_Sw = 0.0, init_al = 0.0;
    o2_measure_torus(L, twisted, sig, th, &init_Sw, &init_al);

    /* Precompute staple neighbor link indices for fast heat-bath sweeps */
    /* Action term for U_e = U_mu(x) in plaquette (mu, nu) fwd/bwd:
     *   fwd: eta * (1/2) Tr(U_mu(x) * U_nu(x+mu) U_mu(x+nu)^T U_nu(x)^T) = eta * <U_mu(x), U_nu(x) U_mu(x+nu) U_nu(x+mu)^T>
     *   bwd (at y = x - nu): eta * (1/2) Tr(U_mu(y) U_nu(y+mu) U_mu(x)^T U_nu(y)^T) = eta * <U_mu(x), U_nu(y)^T U_mu(y) U_nu(y+mu)>
     */
    const int n_blk = 16;
    int per_blk = n_meas / n_blk;
    if (per_blk < 1) per_blk = 1;
    int tot_meas = per_blk * n_blk;
    double blk_Sw[16] = {0};
    double sum_Sw = 0.0, sum_al = 0.0;

    int total_sweeps = n_therm + tot_meas * n_skip;
    int meas_idx = 0;
    for (int sw = 0; sw < total_sweeps; sw++) {
        for (int parity = 0; parity < 2; parity++) {
          for (int x0 = 0; x0 < L; x0++) {
            for (int x1 = 0; x1 < L; x1++) {
              for (int x2 = 0; x2 < L; x2++) {
                for (int x3 = 0; x3 < L; x3++) {
                  if (((x0 + x1 + x2 + x3) & 1) != parity) continue;
                  int c[4] = {x0, x1, x2, x3};
                  int s0 = site_idx4(x0, x1, x2, x3, L);
                  for (int mu = 0; mu < 4; mu++) {
                    double H[4] = {0.0, 0.0, 0.0, 0.0};
                    int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + 1) % L;
                    int sm = site_idx4(cm[0], cm[1], cm[2], cm[3], L);
                    for (int nu = 0; nu < 4; nu++) {
                      if (nu == mu) continue;
                      /* Forward staple: U_nu(x) * U_mu(x+nu) * U_nu(x+mu)^T */
                      int cn[4] = {c[0], c[1], c[2], c[3]}; cn[nu] = (cn[nu] + 1) % L;
                      int sn = site_idx4(cn[0], cn[1], cn[2], cn[3], L);
                      int s1, s2, s3, s_inv;
                      double t1, t2, t3, t_inv;
                      o2_mul(sig[4*s0 + nu], th[4*s0 + nu], sig[4*sn + mu], th[4*sn + mu], &s1, &t1);
                      o2_inv(sig[4*sm + nu], th[4*sm + nu], &s_inv, &t_inv);
                      o2_mul(s1, t1, s_inv, t_inv, &s2, &t2);
                      double eta_f = 1.0;
                      if (twisted && ((mu == 0 && nu == 1) || (mu == 1 && nu == 0)) && x0 == L - 1 && x1 == L - 1)
                          eta_f = -1.0;
                      if (s2 == 0) { H[0] += eta_f * cos(t2); H[1] += eta_f * sin(t2); }
                      else         { H[2] += eta_f * cos(t2); H[3] += eta_f * sin(t2); }

                      /* Backward staple at y = x - nu: U_nu(y)^T * U_mu(y) * U_nu(y+mu) */
                      int cy[4] = {c[0], c[1], c[2], c[3]}; cy[nu] = (cy[nu] + L - 1) % L;
                      int sy = site_idx4(cy[0], cy[1], cy[2], cy[3], L);
                      int cym[4] = {cy[0], cy[1], cy[2], cy[3]}; cym[mu] = (cym[mu] + 1) % L;
                      int sym = site_idx4(cym[0], cym[1], cym[2], cym[3], L);
                      o2_inv(sig[4*sy + nu], th[4*sy + nu], &s_inv, &t_inv);
                      o2_mul(s_inv, t_inv, sig[4*sy + mu], th[4*sy + mu], &s1, &t1);
                      o2_mul(s1, t1, sig[4*sym + nu], th[4*sym + nu], &s3, &t3);
                      double eta_b = 1.0;
                      if (twisted && ((mu == 0 && nu == 1) || (mu == 1 && nu == 0)) && cy[0] == L - 1 && cy[1] == L - 1)
                          eta_b = -1.0;
                      if (s3 == 0) { H[0] += eta_b * cos(t3); H[1] += eta_b * sin(t3); }
                      else         { H[2] += eta_b * cos(t3); H[3] += eta_b * sin(t3); }
                    }
                    double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
                    double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
                    double diff = log_bessel_i0(beta * R1) - log_bessel_i0(beta * R0);
                    double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
                    int e_cur = 4 * s0 + mu;
                    if (rng_uniform(&r) < p0) {
                        sig[e_cur] = 0;
                        th[e_cur] = atan2(H[1], H[0]) + sample_von_mises(&r, beta * R0);
                    } else {
                        sig[e_cur] = 1;
                        th[e_cur] = atan2(H[3], H[2]) + sample_von_mises(&r, beta * R1);
                    }
                  }
                }
              }
            }
          }
        }

        if (sw >= n_therm && ((sw - n_therm) % n_skip) == 0 && meas_idx < tot_meas) {
            double sw_val = 0.0, al_val = 0.0;
            o2_measure_torus(L, twisted, sig, th, &sw_val, &al_val);
            sum_Sw += sw_val;
            sum_al += al_val;
            blk_Sw[meas_idx / per_blk] += sw_val;
            meas_idx++;
        }
    }

    double mean_Sw = sum_Sw / (double)tot_meas;
    double mean_al = sum_al / (double)tot_meas;
    double var_blk = 0.0;
    for (int b = 0; b < n_blk; b++) {
        double bm = blk_Sw[b] / (double)per_blk;
        var_blk += (bm - mean_Sw) * (bm - mean_Sw);
    }
    double se_Sw = sqrt(var_blk / (double)(n_blk * (n_blk - 1)));

    out_stats[0] = mean_Sw;
    out_stats[1] = se_Sw;
    out_stats[2] = mean_al / (6.0 * (double)V);
    out_stats[3] = 1.0 - mean_Sw / (6.0 * (double)V);
    out_stats[4] = init_Sw;
    out_stats[5] = init_al;

    free(sig); free(th);
    return 0;
}

/* ============================================================================
 * PART B: General Multi-Star Block W2 Contraction Engine (B_2STAR & B_4STAR)
 *
 * Accepts arbitrary multi-star block geometry passed from Python:
 *   n_stars      : 2 (B_2STAR) or 4 (B_4STAR)  [n_spokes = 8 * n_stars]
 *   n_bdy        : 46 (B_2STAR) or 84 (B_4STAR)
 *   bdy_pairs    : [n_bdy * 2] global spoke indices (a, b) with a/8 == b/8
 *   n_int_plaqs  : 1 (B_2STAR) or 6 (B_4STAR)  [n_int_pairs = 2 * n_int_plaqs]
 *   int_plaqs    : [n_int_plaqs * 4] = (a1, a2, b1, b2) gluing X_{a1,a2} to X_{b1,b2}
 *   Lpinv_bdy_sr : [n_stars * 8 * 8] square-root factor R_s (R_s^T R_s = L_{bdy,s}^+)
 *                  for each star s = 0..n_stars-1
 *   Lpinv_int_sr : [n_stars * 8 * 8] square-root factor Q_s (Q_s^T Q_s = L_{int,s}^+)
 *                  for the internalized-pair submanifold metric on each star!
 *
 * Computes per block (n_blocks blocks):
 *   1. Full linear boundary + interior observable vector f of length M = (n_bdy + n_int_pairs) * d_G
 *      (d_G = 4 for SU(2), 2 for U(1)):
 *        0 .. n_bdy*d_G - 1           : boundary pairs X_q
 *        n_bdy*d_G .. M - 1           : interior pairs X_r
 *   2. Exact block covariance B[blk, M, M]
 *   3. Exact boundary-metric Dirichlet matrix A_bdy[blk, M_bdy, M_bdy] (for disjoint tiling alpha_2)
 *   4. Exact interior-submanifold Dirichlet matrix A_int[blk, M_int, M_int] (for overlapping alpha_2!)
 * ============================================================================ */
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

/* SU(2) Multi-Star Block Sampler */
int block_measure_w2_su2(
    int n_stars,
    int n_bdy,
    const int *bdy_pairs,       /* n_bdy * 2 */
    int n_int_plaqs,
    const int *int_plaqs,       /* n_int_plaqs * 4: (a1, a2, b1, b2) */
    const double *Lpinv_bdy_sr, /* n_stars * 8 * 8 (row-major R_s: row r, col local_spoke) */
    const double *Lpinv_int_sr, /* n_stars * 8 * 8 (row-major Q_s: row r, col local_spoke) */
    double beta,
    const double *W_bdy,        /* n_bdy * 4 */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,        /* n_blocks * M */
    double *block_B,            /* n_blocks * M * M */
    double *block_Abdy,         /* n_blocks * M_bdy * M_bdy */
    double *block_Aint,         /* n_blocks * M_int * M_int */
    double *summary             /* [4]: mean_bdy_act, mean_int_act, n_used, 0 */
) {
    int n_spokes = 8 * n_stars;
    int n_int_pairs = 2 * n_int_plaqs;
    int M_bdy = 4 * n_bdy;
    int M_int = 4 * n_int_pairs;
    int M = M_bdy + M_int;
    if (n_stars > 4 || n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    /* Build spoke adjacency lists for boundary pairs & internal plaquettes */
    int bdy_deg[32] = {0};
    int bdy_nbr[32][6], bdy_edge[32][6], bdy_sgn[32][6];
    for (int q = 0; q < n_bdy; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    /* For each spoke a, list internal plaquettes touching a:
     * Action term is <U_{a1} U_{a2}^\dagger, U_{b1} U_{b2}^\dagger>
     *   for U_{a1}: staple = (U_{b1} U_{b2}^\dagger) * U_{a2}
     *   for U_{a2}: staple = (U_{b2} U_{b1}^\dagger) * U_{a1}
     *   for U_{b1}: staple = (U_{a1} U_{a2}^\dagger) * U_{b2}
     *   for U_{b2}: staple = (U_{a2} U_{a1}^\dagger) * U_{b1} */
    int int_deg[32] = {0};
    int int_partner[32][6], int_other1[32][6], int_other2[32][6]; /* staple = (U_o1 U_o2^\dagger) * U_partner */
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_other1[a1][int_deg[a1]] = b1; int_other2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_other1[a2][int_deg[a2]] = b2; int_other2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_other1[b1][int_deg[b1]] = a1; int_other2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_other1[b2][int_deg[b2]] = a2; int_other2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    /* Interior pair list: 2*p -> (a1, a2), 2*p+1 -> (b1, b2) */
    int int_pair_sp[24][2];
    for (int p = 0; p < n_int_plaqs; p++) {
        int_pair_sp[2*p+0][0] = int_plaqs[4*p+0]; int_pair_sp[2*p+0][1] = int_plaqs[4*p+1];
        int_pair_sp[2*p+1][0] = int_plaqs[4*p+2]; int_pair_sp[2*p+1][1] = int_plaqs[4*p+3];
    }

    rng_t r;
    rng_init(&r, seed);
    double U[32][4];
    for (int a = 0; a < n_spokes; a++) qrand_haar(&r, U[a]);

    /* Helper lambda-style macro for 1 heat-bath sweep */
    int perm[32];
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
                int b = bdy_nbr[a][m], q = bdy_edge[a][m], sgn = bdy_sgn[a][m];
                double prod[4];
                if (sgn == 1) qmul(&W_bdy[4*q], U[b], prod);
                else qmul_conj_l(&W_bdy[4*q], U[b], prod);
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
            }
            for (int m = 0; m < int_deg[a]; m++) {
                double x_o[4], prod[4];
                qmul_conj_r(U[int_other1[a][m]], U[int_other2[a][m]], x_o);
                qmul(x_o, U[int_partner[a][m]], prod);
                S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
            }
            double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
            double X[4];
            sample_su2_hb(&r, beta * nrm, X);
            if (nrm > 1e-12) {
                double inv = 1.0 / nrm;
                double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv};
                qmul(X, Sbar, U[a]);
            } else {
                memcpy(U[a], X, 4 * sizeof(double));
            }
        }
    }

    const int CHUNK = 128;
    int dim_gb = 24 * n_stars; /* 8 * 3 * n_stars */
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *Gb_buf = (double *)malloc((size_t)M_bdy * (size_t)(dim_gb * CHUNK) * sizeof(double));
    double *Gi_buf = (double *)malloc((size_t)M_int * (size_t)(dim_gb * CHUNK) * sizeof(double));
    if (!F_buf || !Gb_buf || !Gi_buf) { free(F_buf); free(Gb_buf); free(Gi_buf); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M;
        double *bB = block_B + (size_t)blk * M * M;
        double *bAb = block_Abdy + (size_t)blk * M_bdy * M_bdy;
        double *bAi = block_Aint + (size_t)blk * M_int * M_int;
        memset(bm, 0, (size_t)M * sizeof(double));
        memset(bB, 0, (size_t)M * M * sizeof(double));
        memset(bAb, 0, (size_t)M_bdy * M_bdy * sizeof(double));
        memset(bAi, 0, (size_t)M_int * M_int * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;
            memset(Gb_buf, 0, (size_t)M_bdy * (size_t)(dim_gb * ch) * sizeof(double));
            memset(Gi_buf, 0, (size_t)M_int * (size_t)(dim_gb * ch) * sizeof(double));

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
                            int b = bdy_nbr[a][m], q = bdy_edge[a][m], sgn = bdy_sgn[a][m];
                            double prod[4];
                            if (sgn == 1) qmul(&W_bdy[4*q], U[b], prod);
                            else qmul_conj_l(&W_bdy[4*q], U[b], prod);
                            S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            double x_o[4], prod[4];
                            qmul_conj_r(U[int_other1[a][m]], U[int_other2[a][m]], x_o);
                            qmul(x_o, U[int_partner[a][m]], prod);
                            S[0] += prod[0]; S[1] += prod[1]; S[2] += prod[2]; S[3] += prod[3];
                        }
                        double nrm = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
                        double X[4];
                        sample_su2_hb(&r, beta * nrm, X);
                        if (nrm > 1e-12) {
                            double inv = 1.0 / nrm;
                            double Sbar[4] = {S[0]*inv, S[1]*inv, S[2]*inv, S[3]*inv};
                            qmul(X, Sbar, U[a]);
                        } else {
                            memcpy(U[a], X, 4 * sizeof(double));
                        }
                    }
                }

                /* Boundary pairs: values & L_{bdy,s}^+ square-root gradients */
                double act_b = 0.0;
                for (int q = 0; q < n_bdy; q++) {
                    int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                    int st = a >> 3, la = a & 7, lb = b & 7;
                    double Xq[4];
                    qmul_conj_r(U[a], U[b], Xq);
                    act_b += W_bdy[4*q+0]*Xq[0] + W_bdy[4*q+1]*Xq[1] + W_bdy[4*q+2]*Xq[2] + W_bdy[4*q+3]*Xq[3];
                    double gim[4][3];
                    pair_grad_im_su2(U[a], U[b], gim);
                    const double *Rs = Lpinv_bdy_sr + (size_t)st * 64;
                    for (int c = 0; c < 4; c++) {
                        int row = 4 * q + c;
                        bm[row] += Xq[c];
                        F_buf[row * ch + k] = Xq[c];
                        double *grow = Gb_buf + (size_t)row * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(24 * st);
                        for (int r_idx = 0; r_idx < 8; r_idx++) {
                            double coef = Rs[r_idx * 8 + la] - Rs[r_idx * 8 + lb];
                            grow[3*r_idx + 0] = coef * gim[c][0];
                            grow[3*r_idx + 1] = coef * gim[c][1];
                            grow[3*r_idx + 2] = coef * gim[c][2];
                        }
                    }
                }
                sum_bdy_act += act_b / (double)n_bdy;

                /* Interior pairs: values & L_{int,s}^+ square-root gradients */
                double act_i = 0.0;
                for (int r_p = 0; r_p < n_int_pairs; r_p++) {
                    int a = int_pair_sp[r_p][0], b = int_pair_sp[r_p][1];
                    int st = a >> 3, la = a & 7, lb = b & 7;
                    double Xr[4];
                    qmul_conj_r(U[a], U[b], Xr);
                    double gim[4][3];
                    pair_grad_im_su2(U[a], U[b], gim);
                    const double *Qs = Lpinv_int_sr + (size_t)st * 64;
                    for (int c = 0; c < 4; c++) {
                        int row_f = M_bdy + 4 * r_p + c;
                        int row_i = 4 * r_p + c;
                        bm[row_f] += Xr[c];
                        F_buf[row_f * ch + k] = Xr[c];
                        double *grow = Gi_buf + (size_t)row_i * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(24 * st);
                        for (int r_idx = 0; r_idx < 8; r_idx++) {
                            double coef = Qs[r_idx * 8 + la] - Qs[r_idx * 8 + lb];
                            grow[3*r_idx + 0] = coef * gim[c][0];
                            grow[3*r_idx + 1] = coef * gim[c][1];
                            grow[3*r_idx + 2] = coef * gim[c][2];
                        }
                    }
                }
                for (int p = 0; p < n_int_plaqs; p++) {
                    int i1 = M_bdy + 4 * (2*p), i2 = M_bdy + 4 * (2*p + 1);
                    act_i += F_buf[(i1+0)*ch+k]*F_buf[(i2+0)*ch+k] + F_buf[(i1+1)*ch+k]*F_buf[(i2+1)*ch+k]
                           + F_buf[(i1+2)*ch+k]*F_buf[(i2+2)*ch+k] + F_buf[(i1+3)*ch+k]*F_buf[(i2+3)*ch+k];
                }
                sum_int_act += act_i / (double)n_int_plaqs;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, ch, 1.0, F_buf, ch, 1.0, bB, M);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_bdy, dim_gb * ch, 1.0, Gb_buf, dim_gb * ch, 1.0, bAb, M_bdy);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_int, dim_gb * ch, 1.0, Gi_buf, dim_gb * ch, 1.0, bAi, M_int);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M);
        symmetrize_mat(bAb, M_bdy);
        symmetrize_mat(bAi, M_int);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                bB[i * M + j] = bB[i * M + j] * inv_pb - bm[i] * bm[j];
        for (int i = 0; i < M_bdy * M_bdy; i++) bAb[i] *= inv_pb;
        for (int i = 0; i < M_int * M_int; i++) bAi[i] *= inv_pb;
    }

    summary[0] = sum_bdy_act / (double)total_n;
    summary[1] = sum_int_act / (double)total_n;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gb_buf); free(Gi_buf);
    return 0;
}

/* U(1) Multi-Star Block Sampler (KT-1 Control!) */
int block_measure_w2_u1(
    int n_stars,
    int n_bdy,
    const int *bdy_pairs,
    int n_int_plaqs,
    const int *int_plaqs,
    const double *Lpinv_bdy_sr,
    const double *Lpinv_int_sr,
    double beta,
    const double *W_ang_bdy,    /* n_bdy */
    int n_therm,
    int n_meas,
    int n_skip,
    int n_blocks,
    uint64_t seed,
    double *block_means,
    double *block_B,
    double *block_Abdy,
    double *block_Aint,
    double *summary
) {
    int n_spokes = 8 * n_stars;
    int n_int_pairs = 2 * n_int_plaqs;
    int M_bdy = 2 * n_bdy;
    int M_int = 2 * n_int_pairs;
    int M = M_bdy + M_int;
    if (n_stars > 4 || n_blocks < 1 || n_meas < n_blocks) return -1;
    int per_blk = n_meas / n_blocks;
    int total_n = per_blk * n_blocks;

    int bdy_deg[32] = {0};
    int bdy_nbr[32][6], bdy_edge[32][6], bdy_sgn[32][6];
    for (int q = 0; q < n_bdy; q++) {
        int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
        bdy_nbr[a][bdy_deg[a]] = b; bdy_edge[a][bdy_deg[a]] = q; bdy_sgn[a][bdy_deg[a]] = 1;  bdy_deg[a]++;
        bdy_nbr[b][bdy_deg[b]] = a; bdy_edge[b][bdy_deg[b]] = q; bdy_sgn[b][bdy_deg[b]] = -1; bdy_deg[b]++;
    }

    int int_deg[32] = {0};
    int int_partner[32][6], int_other1[32][6], int_other2[32][6];
    for (int p = 0; p < n_int_plaqs; p++) {
        int a1 = int_plaqs[4*p+0], a2 = int_plaqs[4*p+1], b1 = int_plaqs[4*p+2], b2 = int_plaqs[4*p+3];
        int_partner[a1][int_deg[a1]] = a2; int_other1[a1][int_deg[a1]] = b1; int_other2[a1][int_deg[a1]] = b2; int_deg[a1]++;
        int_partner[a2][int_deg[a2]] = a1; int_other1[a2][int_deg[a2]] = b2; int_other2[a2][int_deg[a2]] = b1; int_deg[a2]++;
        int_partner[b1][int_deg[b1]] = b2; int_other1[b1][int_deg[b1]] = a1; int_other2[b1][int_deg[b1]] = a2; int_deg[b1]++;
        int_partner[b2][int_deg[b2]] = b1; int_other1[b2][int_deg[b2]] = a2; int_other2[b2][int_deg[b2]] = a1; int_deg[b2]++;
    }

    int int_pair_sp[24][2];
    for (int p = 0; p < n_int_plaqs; p++) {
        int_pair_sp[2*p+0][0] = int_plaqs[4*p+0]; int_pair_sp[2*p+0][1] = int_plaqs[4*p+1];
        int_pair_sp[2*p+1][0] = int_plaqs[4*p+2]; int_pair_sp[2*p+1][1] = int_plaqs[4*p+3];
    }

    rng_t r;
    rng_init(&r, seed);
    double th[32];
    for (int a = 0; a < n_spokes; a++) th[a] = (2.0 * rng_uniform(&r) - 1.0) * M_PI;

    int perm[32];
    for (int i = 0; i < n_spokes; i++) perm[i] = i;

    for (int t = 0; t < n_therm; t++) {
        for (int i = n_spokes - 1; i > 0; i--) {
            int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < n_spokes; idx++) {
            int a = perm[idx];
            double Sx = 0.0, Sy = 0.0;
            for (int m = 0; m < bdy_deg[a]; m++) {
                double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * W_ang_bdy[bdy_edge[a][m]];
                Sx += cos(ang); Sy += sin(ang);
            }
            for (int m = 0; m < int_deg[a]; m++) {
                double ang = th[int_partner[a][m]] + (th[int_other1[a][m]] - th[int_other2[a][m]]);
                Sx += cos(ang); Sy += sin(ang);
            }
            double R = sqrt(Sx*Sx + Sy*Sy);
            th[a] = atan2(Sy, Sx) + sample_von_mises(&r, beta * R);
        }
    }

    const int CHUNK = 128;
    int dim_gb = 8 * n_stars;
    double *F_buf = (double *)malloc((size_t)M * (size_t)CHUNK * sizeof(double));
    double *Gb_buf = (double *)malloc((size_t)M_bdy * (size_t)(dim_gb * CHUNK) * sizeof(double));
    double *Gi_buf = (double *)malloc((size_t)M_int * (size_t)(dim_gb * CHUNK) * sizeof(double));
    if (!F_buf || !Gb_buf || !Gi_buf) { free(F_buf); free(Gb_buf); free(Gi_buf); return -2; }

    double sum_bdy_act = 0.0, sum_int_act = 0.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = block_means + (size_t)blk * M;
        double *bB = block_B + (size_t)blk * M * M;
        double *bAb = block_Abdy + (size_t)blk * M_bdy * M_bdy;
        double *bAi = block_Aint + (size_t)blk * M_int * M_int;
        memset(bm, 0, (size_t)M * sizeof(double));
        memset(bB, 0, (size_t)M * M * sizeof(double));
        memset(bAb, 0, (size_t)M_bdy * M_bdy * sizeof(double));
        memset(bAi, 0, (size_t)M_int * M_int * sizeof(double));

        int done = 0;
        while (done < per_blk) {
            int ch = per_blk - done;
            if (ch > CHUNK) ch = CHUNK;
            memset(Gb_buf, 0, (size_t)M_bdy * (size_t)(dim_gb * ch) * sizeof(double));
            memset(Gi_buf, 0, (size_t)M_int * (size_t)(dim_gb * ch) * sizeof(double));

            for (int k = 0; k < ch; k++) {
                for (int sw = 0; sw < n_skip; sw++) {
                    for (int i = n_spokes - 1; i > 0; i--) {
                        int j = (int)(rng_u64(&r) % (uint64_t)(i + 1));
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    for (int idx = 0; idx < n_spokes; idx++) {
                        int a = perm[idx];
                        double Sx = 0.0, Sy = 0.0;
                        for (int m = 0; m < bdy_deg[a]; m++) {
                            double ang = th[bdy_nbr[a][m]] + (double)bdy_sgn[a][m] * W_ang_bdy[bdy_edge[a][m]];
                            Sx += cos(ang); Sy += sin(ang);
                        }
                        for (int m = 0; m < int_deg[a]; m++) {
                            double ang = th[int_partner[a][m]] + (th[int_other1[a][m]] - th[int_other2[a][m]]);
                            Sx += cos(ang); Sy += sin(ang);
                        }
                        double R = sqrt(Sx*Sx + Sy*Sy);
                        th[a] = atan2(Sy, Sx) + sample_von_mises(&r, beta * R);
                    }
                }

                double act_b = 0.0;
                for (int q = 0; q < n_bdy; q++) {
                    int a = bdy_pairs[2*q], b = bdy_pairs[2*q + 1];
                    int st = a >> 3, la = a & 7, lb = b & 7;
                    double d = th[a] - th[b];
                    double cd = cos(d), sd = sin(d);
                    act_b += cos(d - W_ang_bdy[q]);
                    const double *Rs = Lpinv_bdy_sr + (size_t)st * 64;
                    int r0 = 2 * q, r1 = 2 * q + 1;
                    bm[r0] += cd; bm[r1] += sd;
                    F_buf[r0 * ch + k] = cd; F_buf[r1 * ch + k] = sd;
                    double *g0 = Gb_buf + (size_t)r0 * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(8 * st);
                    double *g1 = Gb_buf + (size_t)r1 * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(8 * st);
                    for (int r_idx = 0; r_idx < 8; r_idx++) {
                        double coef = Rs[r_idx * 8 + la] - Rs[r_idx * 8 + lb];
                        g0[r_idx] = -coef * sd;
                        g1[r_idx] =  coef * cd;
                    }
                }
                sum_bdy_act += act_b / (double)n_bdy;

                double act_i = 0.0;
                for (int r_p = 0; r_p < n_int_pairs; r_p++) {
                    int a = int_pair_sp[r_p][0], b = int_pair_sp[r_p][1];
                    int st = a >> 3, la = a & 7, lb = b & 7;
                    double d = th[a] - th[b];
                    double cd = cos(d), sd = sin(d);
                    const double *Qs = Lpinv_int_sr + (size_t)st * 64;
                    int rf0 = M_bdy + 2 * r_p, rf1 = M_bdy + 2 * r_p + 1;
                    int ri0 = 2 * r_p, ri1 = 2 * r_p + 1;
                    bm[rf0] += cd; bm[rf1] += sd;
                    F_buf[rf0 * ch + k] = cd; F_buf[rf1 * ch + k] = sd;
                    double *g0 = Gi_buf + (size_t)ri0 * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(8 * st);
                    double *g1 = Gi_buf + (size_t)ri1 * (size_t)(dim_gb * ch) + (size_t)(dim_gb * k) + (size_t)(8 * st);
                    for (int r_idx = 0; r_idx < 8; r_idx++) {
                        double coef = Qs[r_idx * 8 + la] - Qs[r_idx * 8 + lb];
                        g0[r_idx] = -coef * sd;
                        g1[r_idx] =  coef * cd;
                    }
                }
                for (int p = 0; p < n_int_plaqs; p++) {
                    int i1 = M_bdy + 2 * (2*p), i2 = M_bdy + 2 * (2*p + 1);
                    act_i += F_buf[(i1+0)*ch+k]*F_buf[(i2+0)*ch+k] + F_buf[(i1+1)*ch+k]*F_buf[(i2+1)*ch+k];
                }
                sum_int_act += act_i / (double)n_int_plaqs;
            }

            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M, ch, 1.0, F_buf, ch, 1.0, bB, M);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_bdy, dim_gb * ch, 1.0, Gb_buf, dim_gb * ch, 1.0, bAb, M_bdy);
            cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, M_int, dim_gb * ch, 1.0, Gi_buf, dim_gb * ch, 1.0, bAi, M_int);
            done += ch;
        }

        double inv_pb = 1.0 / (double)per_blk;
        for (int i = 0; i < M; i++) bm[i] *= inv_pb;
        symmetrize_mat(bB, M);
        symmetrize_mat(bAb, M_bdy);
        symmetrize_mat(bAi, M_int);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                bB[i * M + j] = bB[i * M + j] * inv_pb - bm[i] * bm[j];
        for (int i = 0; i < M_bdy * M_bdy; i++) bAb[i] *= inv_pb;
        for (int i = 0; i < M_int * M_int; i++) bAi[i] *= inv_pb;
    }

    summary[0] = sum_bdy_act / (double)total_n;
    summary[1] = sum_int_act / (double)total_n;
    summary[2] = (double)total_n;
    summary[3] = 0.0;

    free(F_buf); free(Gb_buf); free(Gi_buf);
    return 0;
}
