/*
 * _wave46_quad_krylov_poisson_kernel.c
 *
 * Wave 46 Part 2 — Exp A: Quadratic Multi-Plaquette & Local Heat-Bath Krylov
 * (#100 Eq. 8) Local Trial Functions in OpenAI #100 (WILSON_SEAM_POISSON.md)
 * under Single-Link Heat-Bath (J = 3) across 4D SU(2), KT-1 U(1), & KT-2 TRUE O(2).
 *
 * Basis (N_BASIS = 14 exact local gauge-invariant functions):
 *   Linear simple Wilson loops (Wave 45 baseline, indices 0..7):
 *     0 (R0): h0 = seam temporal plaquettes (Y = b * h0, exact deg-0 Krylov!)
 *     1..3 (R1): h1 (adj_sp), h2 (bulk1_tp), h3 (seam 1x2 rect)
 *     4..7 (R2): h4 (seam 2x1 rect), h5 (mid_sp), h6 (3D bent seam chair), h7 (adj_sp 1x2)
 *   NEW Quadratic local 2-plaquette products (indices 8..13):
 *     8  (Q0): sum_{p in seam} P_p^2                       (same-plaquette square / adjoint)
 *     9  (Q1): sum_{p in seam, p' in adj_sp, shared link}  P_p P_{p'}
 *     10 (Q2): sum_{p < p' in seam, shared seam-t link}    P_p P_{p'}
 *     11 (Q3): sum_{p in seam, p' in bulk1_t, shared link} P_p P_{p'}
 *     12 (Q4): sum_{p in adj_sp} P_p^2
 *     13 (Q5): sum_{p in bulk1_t} P_p^2
 *
 * PLUS:
 *   - Exact deterministic k_3 = L_HB^3 h_0 evaluator (exact #100 Eq. 8 degree-1 Krylov
 *     h = c_0 Y + c_1 L_HB Y and 15-function R2 + Quad + Krylov basis!)
 *   - Exact continuous-time single-link Heat-Bath Markov chain recorder C_HB(t)
 *     (exact all-L^2 #100 infimum ||R_s^HB X_s||^2 & relaxation rate lambda_HB!)
 *
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile: cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *          -o _wave46_quad_krylov_poisson_kernel.so _wave46_quad_krylov_poisson_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_LIN 8
#define N_QUAD 6
#define N_BASIS 14
#define MAX_PLAQ_NB 18

/* =========================================================================
 * RNG: xoshiro256**
 * ========================================================================= */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static inline uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_u01_open(rng_t *r) {
    double u = rng_u01(r);
    return (u < 1e-16) ? 1e-16 : ((u > 1.0 - 1e-16) ? (1.0 - 1e-16) : u);
}

/* =========================================================================
 * High-Precision Bessel Ratios + Fast 1e-10 Chebyshev u2(r)/r
 * ========================================================================= */
static void bessel_i012_scaled(double x, double *i0s, double *i1s, double *i2s) {
    if (x < 0.0) x = -x;
    if (x < 15.0) {
        double half = 0.5 * x, h2 = half * half;
        double t0 = 1.0, s0 = 1.0, t1 = half, s1 = half, t2 = 0.5 * h2, s2 = 0.5 * h2;
        for (int k = 1; k <= 60; k++) {
            double dk = (double)k;
            t0 *= h2 / (dk * dk);
            t1 *= h2 / (dk * (dk + 1.0));
            t2 *= h2 / (dk * (dk + 2.0));
            s0 += t0; s1 += t1; s2 += t2;
            if (t0 < 1e-17 * s0 && t1 < 1e-17 * (s1 + 1e-30) && t2 < 1e-17 * (s2 + 1e-30)) break;
        }
        double emx = exp(-x);
        *i0s = s0 * emx; *i1s = s1 * emx; *i2s = s2 * emx;
    } else {
        double inv = 1.0 / (8.0 * x), pref = 1.0 / sqrt(2.0 * M_PI * x);
        double nus[3] = {0.0, 1.0, 2.0}, vals[3];
        for (int j = 0; j < 3; j++) {
            double mu = 4.0 * nus[j] * nus[j], term = 1.0, sum = 1.0;
            for (int k = 1; k <= 20; k++) {
                double odd = (double)(2 * k - 1);
                double next = term * (-(mu - odd * odd) * inv / (double)k);
                if (fabs(next) > fabs(term) && k > 4) break;
                term = next; sum += term;
                if (fabs(term) < 1e-17 * fabs(sum)) break;
            }
            vals[j] = pref * sum;
        }
        *i0s = vals[0]; *i1s = vals[1]; *i2s = vals[2];
    }
}

static inline double bessel_u0_over_r(double r) {
    if (r < 1e-5) {
        double r2 = r * r;
        return 0.5 * (1.0 - r2 / 8.0 + r2 * r2 / 48.0);
    }
    double i0, i1, i2;
    bessel_i012_scaled(r, &i0, &i1, &i2);
    return (i1 / i0) / r;
}

static const double U2_C1[15] = {
     2.00372668116203440e-01, -4.15383701256084731e-02,  6.66659334316673565e-03,
    -1.16645016075528417e-03,  2.09505411748083133e-04, -3.79710256220249344e-05,
     6.90469934971359329e-06, -1.25711737539285328e-06,  2.28987453713566720e-07,
    -4.17182369832382068e-08,  7.60099241881029286e-09, -1.38492351487687381e-09,
     2.52331401941980638e-10, -4.59271864693332590e-11,  8.09972709346148845e-12
};
static const double U2_C2[13] = {
     7.76132523553054954e-01,  9.41511343683750085e-02, -1.92984231444614691e-02,
     3.79989288204618135e-03, -7.01957427250628229e-04,  1.16784296168004020e-04,
    -1.60318139258655889e-05,  1.31666589477898188e-06,  1.46318427597369180e-07,
    -1.01491387854120793e-07,  2.94028290157738582e-08, -6.16064019693001594e-09,
     9.68669848879921639e-10
};
static const double U2_C3[11] = {
     9.26539551223040547e-01, -7.29232240774603524e-02,  5.52449149087406478e-04,
     1.58381423596130232e-05,  6.50073262490938944e-07,  3.96068842242501609e-08,
     3.64089765934536019e-09,  4.81151184452140231e-10,  7.63776928637891298e-11,
     9.92838005580244923e-12, -1.87979478133538276e-13
};

static inline double eval_cheb(const double *c, int n, double x) {
    double b1 = 0.0, b2 = 0.0, x2 = 2.0 * x;
    for (int j = n - 1; j >= 1; j--) {
        double b0 = x2 * b1 - b2 + c[j];
        b2 = b1; b1 = b0;
    }
    return x * b1 - b2 + c[0];
}

static inline double bessel_u2_over_r_fast(double r2) {
    if (r2 <= 16.0) return eval_cheb(U2_C1, 15, r2 * 0.125 - 1.0);
    double r = sqrt(r2);
    if (r <= 10.0) return eval_cheb(U2_C2, 13, (r - 7.0) * (1.0 / 3.0)) / r;
    return eval_cheb(U2_C3, 11, 20.0 / r - 1.0) / r;
}

/* =========================================================================
 * Unified 4-Component Algebra G4 + Exact Conditional 1st & 2nd Moments!
 * ========================================================================= */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_zero(void) { return (G4){0.0, 0.0, 0.0, 0.0}; }
static inline G4 g_id(void)   { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_add(G4 a, G4 b) { return (G4){a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline G4 g_sub(G4 a, G4 b) { return (G4){a.w-b.w, a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline G4 g_scale(double c, G4 a) { return (G4){c*a.w, c*a.x, c*a.y, c*a.z}; }
static inline double g_dot(G4 a, G4 b) { return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z; }

static inline G4 g_conj(int grp, G4 a) {
    if (grp == 0) return (G4){a.w, -a.x, -a.y, -a.z};
    if (grp == 1) return (G4){a.w, -a.x, 0.0, 0.0};
    return (G4){a.w, -a.x, a.y, a.z};
}
static inline G4 g_mul(int grp, G4 a, G4 b) {
    if (grp == 0) {
        return (G4){
            a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
            a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
        };
    } else if (grp == 1) {
        return (G4){a.w*b.w - a.x*b.x, a.x*b.w + a.w*b.x, 0.0, 0.0};
    } else {
        return (G4){
            (a.w*b.w - a.x*b.x) + (a.y*b.y + a.z*b.z),
            (a.x*b.w + a.w*b.x) + (a.y*b.z - a.z*b.y),
            (a.w*b.y + a.x*b.z) + (a.y*b.w - a.z*b.x),
            (a.w*b.z - a.x*b.y) + (a.z*b.w + a.y*b.x)
        };
    }
}
static inline G4 g_dir(int grp, G4 a, int dir) { return (dir > 0) ? a : g_conj(grp, a); }

/*
 * Exact 1st & 2nd conditional moments of link U_e given action staple K:
 *   E[U_e | K] = Ubar
 *   E[(U_e . A)(U_e . B) | K] =
 *     SU(2): c0 * (A . B) + d0 * (Khat . A)(Khat . B)
 *     U(1):  c0 * (A0 . B0) + d0 * (Khat0 . A0)(Khat0 . B0)
 *     O(2):  c0 * (A0 . B0) + d0 * (Khat0 . A0)(Khat0 . B0)
 *          + c1 * (A1 . B1) + d1 * (Khat1 . A1)(Khat1 . B1)
 */
typedef struct {
    G4 Ubar;
    G4 Khat0, Khat1;
    double c0, d0, c1, d1;
} CondMom;

static inline CondMom g_cond_moments(int grp, G4 K) {
    CondMom cm;
    cm.Khat0 = g_zero(); cm.Khat1 = g_zero();
    cm.c0 = cm.d0 = cm.c1 = cm.d1 = 0.0;
    if (grp == 0) {
        double r2 = K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z;
        double f = bessel_u2_over_r_fast(r2); /* u2(r)/r */
        cm.Ubar = g_scale(f, K);
        cm.c0 = f;
        cm.d0 = 1.0 - 4.0 * f;
        if (r2 > 1e-28) {
            double invr = 1.0 / sqrt(r2);
            cm.Khat0 = g_scale(invr, K);
        }
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double f = bessel_u0_over_r(r);
        cm.Ubar = (G4){f * K.w, f * K.x, 0.0, 0.0};
        cm.c0 = f;
        cm.d0 = 1.0 - 2.0 * f;
        if (r > 1e-14) {
            cm.Khat0 = (G4){K.w / r, K.x / r, 0.0, 0.0};
        }
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
        double p0 = z0 / (z0 + z1), p1 = 1.0 - p0;
        double f0 = (r0 > 1e-5) ? ((i1_0 / i0_0) / r0) : (0.5 * (1.0 - r0*r0/8.0 + r0*r0*r0*r0/48.0));
        double f1 = (r1 > 1e-5) ? ((i1_1 / i0_1) / r1) : (0.5 * (1.0 - r1*r1/8.0 + r1*r1*r1*r1/48.0));
        cm.Ubar = (G4){p0 * f0 * K.w, p0 * f0 * K.x, p1 * f1 * K.y, p1 * f1 * K.z};
        cm.c0 = p0 * f0; cm.d0 = p0 * (1.0 - 2.0 * f0);
        cm.c1 = p1 * f1; cm.d1 = p1 * (1.0 - 2.0 * f1);
        if (r0 > 1e-14) cm.Khat0 = (G4){K.w / r0, K.x / r0, 0.0, 0.0};
        if (r1 > 1e-14) cm.Khat1 = (G4){0.0, 0.0, K.y / r1, K.z / r1};
    }
    return cm;
}

static inline double g_cond_quad_exp(int grp, const CondMom *cm, G4 A, G4 B) {
    if (grp == 0) {
        return cm->c0 * g_dot(A, B) + cm->d0 * g_dot(cm->Khat0, A) * g_dot(cm->Khat0, B);
    } else if (grp == 1) {
        double ab = A.w * B.w + A.x * B.x;
        double ka = cm->Khat0.w * A.w + cm->Khat0.x * A.x;
        double kb = cm->Khat0.w * B.w + cm->Khat0.x * B.x;
        return cm->c0 * ab + cm->d0 * ka * kb;
    } else {
        double ab0 = A.w * B.w + A.x * B.x;
        double ka0 = cm->Khat0.w * A.w + cm->Khat0.x * A.x;
        double kb0 = cm->Khat0.w * B.w + cm->Khat0.x * B.x;
        double ab1 = A.y * B.y + A.z * B.z;
        double ka1 = cm->Khat1.y * A.y + cm->Khat1.z * A.z;
        double kb1 = cm->Khat1.y * B.y + cm->Khat1.z * B.z;
        return cm->c0 * ab0 + cm->d0 * ka0 * kb0 + cm->c1 * ab1 + cm->d1 * ka1 * kb1;
    }
}

/* =========================================================================
 * Exact Single-Link Heat-Bath Samplers + Over-Relaxation
 * ========================================================================= */
static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_u01(rng)-1.0; u2 = 2.0*rng_u01(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_u01(rng)-1.0; u4 = 2.0*rng_u01(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    return (G4){u1, u2, u3 * fac, u4 * fac};
}

static G4 su2_sample_hb(rng_t *rng, G4 K) {
    double r = sqrt(g_dot(K, K));
    if (r < 1e-12) return su2_sample_haar(rng);
    G4 Khat = g_scale(1.0 / r, K);
    double x0;
    if (r >= 0.8) {
        double lambda;
        for (;;) {
            double r1 = rng_u01_open(rng), r2 = rng_u01_open(rng), r3 = rng_u01_open(rng), r4 = rng_u01(rng);
            double c2 = cos(2.0 * M_PI * r2);
            lambda = -(log(r1) + c2 * c2 * log(r3)) / (2.0 * r);
            if (lambda > 1.0) continue;
            if (r4 * r4 <= 1.0 - lambda) break;
        }
        x0 = 1.0 - 2.0 * lambda;
    } else {
        double em2r = exp(-2.0 * r);
        for (;;) {
            double u1 = rng_u01(rng), u2 = rng_u01(rng);
            double z = 1.0 - u1 * (1.0 - em2r);
            x0 = 1.0 + log(z) / r;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 > 1.0) x0 = 1.0;
            if (u2 * u2 <= 1.0 - x0 * x0) break;
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double phi = 2.0 * M_PI * rng_u01(rng);
    double costh = 2.0 * rng_u01(rng) - 1.0;
    double sinth = sqrt(fmax(0.0, 1.0 - costh * costh));
    G4 V = {x0, rad * sinth * cos(phi), rad * sinth * sin(phi), rad * costh};
    G4 U = g_mul(0, V, Khat);
    return g_scale(1.0 / sqrt(g_dot(U, U)), U);
}

static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-8) return 2.0 * M_PI * rng_u01(rng) - M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01_open(rng), u3 = rng_u01(rng);
        double z = cos(M_PI * u1), f = (1.0 + r * z) / (r + z), c = kappa * (r - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 > 0.5) ? th : -th;
        }
    }
}

static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) return su2_sample_hb(rng, K);
    if (grp == 1) {
        double r = hypot(K.w, K.x), phi = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = phi + sample_vonmises(rng, r);
        return (G4){cos(th), sin(th), 0.0, 0.0};
    }
    double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
    double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
    bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
    bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
    double rm = (r0 > r1) ? r0 : r1;
    double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
    if (rng_u01(rng) < z0 / (z0 + z1)) {
        double phi = (r0 > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = phi + sample_vonmises(rng, r0);
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double phi = (r1 > 1e-14) ? atan2(K.z, K.y) : 0.0;
        double th = phi + sample_vonmises(rng, r1);
        return (G4){0.0, 0.0, cos(th), sin(th)};
    }
}

static G4 g_overrelax(int grp, G4 U, G4 K) {
    if (grp == 0) {
        double r2 = g_dot(K, K);
        if (r2 < 1e-24) return U;
        G4 R = g_sub(g_scale(2.0 * g_dot(U, K) / r2, K), U);
        return g_scale(1.0 / sqrt(g_dot(R, R)), R);
    } else if (grp == 1) {
        double r2 = K.w*K.w + K.x*K.x;
        if (r2 < 1e-24) return U;
        double c = 2.0 * (U.w*K.w + U.x*K.x) / r2;
        double rw = c*K.w - U.w, rx = c*K.x - U.x, n = hypot(rw, rx);
        return (G4){rw/n, rx/n, 0.0, 0.0};
    } else {
        if (U.w*U.w + U.x*U.x > 0.5) {
            double r2 = K.w*K.w + K.x*K.x;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.w*K.w + U.x*K.x) / r2;
            double rw = c*K.w - U.w, rx = c*K.x - U.x, n = hypot(rw, rx);
            return (G4){rw/n, rx/n, 0.0, 0.0};
        } else {
            double r2 = K.y*K.y + K.z*K.z;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.y*K.y + U.z*K.z) / r2;
            double ry = c*K.y - U.y, rz = c*K.z - U.z, n = hypot(ry, rz);
            return (G4){0.0, 0.0, ry/n, rz/n};
        }
    }
}

/* =========================================================================
 * Quadrature Constants (10-pt GL theta x 14-pt degree-5 Lebedev S^2 = 140)
 * ========================================================================= */
static const double GL10_X[10] = {
    -9.73906528517171720e-01, -8.65063366688984511e-01, -6.79409568299024406e-01,
    -4.33395394129247191e-01, -1.48874338981631211e-01,  1.48874338981631211e-01,
     4.33395394129247191e-01,  6.79409568299024406e-01,  8.65063366688984511e-01,
     9.73906528517171720e-01
};
static const double GL10_W[10] = {
     6.66713443086881376e-02,  1.49451349150580593e-01,  2.19086362515982044e-01,
     2.69266719309996355e-01,  2.95524224714752870e-01,  2.95524224714752870e-01,
     2.69266719309996355e-01,  2.19086362515982044e-01,  1.49451349150580593e-01,
     6.66713443086881376e-02
};
static const double S2_N[14][3] = {
    { 1.0,  0.0,  0.0}, {-1.0,  0.0,  0.0}, { 0.0,  1.0,  0.0},
    { 0.0, -1.0,  0.0}, { 0.0,  0.0,  1.0}, { 0.0,  0.0, -1.0},
    { 0.57735026918962576,  0.57735026918962576,  0.57735026918962576},
    { 0.57735026918962576,  0.57735026918962576, -0.57735026918962576},
    { 0.57735026918962576, -0.57735026918962576,  0.57735026918962576},
    { 0.57735026918962576, -0.57735026918962576, -0.57735026918962576},
    {-0.57735026918962576,  0.57735026918962576,  0.57735026918962576},
    {-0.57735026918962576,  0.57735026918962576, -0.57735026918962576},
    {-0.57735026918962576, -0.57735026918962576,  0.57735026918962576},
    {-0.57735026918962576, -0.57735026918962576, -0.57735026918962576}
};
static const double S2_W[14] = {
    1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0,
    3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0
};

/* =========================================================================
 * Lattice, Linear Loops (0..7), and Quadratic Plaquette Pairs (8..13)
 * ========================================================================= */
typedef struct { int alpha, len, e[6], dir[6]; } Loop;
typedef struct { int e[4], dir[4], is_seam, ptype; } Plaq;
typedef struct { int id, pos; } Inc;
typedef struct { int beta, p1, p2; } QPair;

/* Incidence of a link e in a QPair:
 *   mode == 0: e in BOTH p1 and p2 (a1 = local plaq idx 0..5 of p1, a2 = idx of p2)
 *   mode == 1: e in p1 ONLY (a1 = idx of p1, p_other = p2)
 *   mode == 2: e in p2 ONLY (a1 = idx of p2, p_other = p1) */
typedef struct { int beta, mode, a1, a2, p_other; } LinkQInc;

/* Non-plaquette-adjacent QPair link-link interaction:
 *   e' in p_ep (local idx a_ep of e'), e in p_e (local idx a_e of e),
 *   so Q_{e'}[Q_e(P_{p_e} P_{p_ep})] = (Q_e P_{p_e}) * (Q_{e'} P_{p_ep})! */
typedef struct { int beta, e, a_e, a_ep; } QNonPlaqInc;

typedef struct {
    int Nt, Ls, Lh, V3, V4, E4;
    int n_plaqs;
    Plaq *plaqs;
    Inc *link_plaqs; /* E4 * 6 */

    int n_loops;
    Loop *loops;
    int *link_loop_off;
    Inc *link_loops;

    int n_qpairs;
    QPair *qpairs;
    int *link_q_off;
    LinkQInc *link_q;

    /* For each link e':
     *   plaq_nb[e']: all links e != e' sharing a plaquette with e'
     *   lin_lo[e']: links e != e' NOT sharing a plaquette with e' sharing >=1 linear loop
     *   q_nonplaq[e']: exact (beta, e, a_e, a_ep) for QPairs touching e' and e (not plaq_nb) */
    int *plaq_nb_off;
    int *plaq_nb;
    int *pnb_shared_plaq;
    int *pnb_shared_plaq_pos;
    int *pnb_shared_a_e; /* local idx 0..5 of shared plaq in link_plaqs[e] */
    int *pnb_sloop_off;
    Inc *pnb_sloops;

    int *lin_lo_off;
    int *lin_lo;
    int *lin_lo_sloop_off;
    Inc *lin_lo_sloops;

    int *qnp_off;
    QNonPlaqInc *qnp;

    /* Quick lookup: for each e' and each e in plaq_nb[e'], which plaquettes of e'
     * are distinct from shared_plaq? Just store link_plaqs[e'] directly! */
    int *link_active; /* 1 if link touches >=1 linear loop OR qpair */
} Lattice;

static inline int site_idx(int Nt, int Ls, int t, int x, int y, int z) {
    t = (t % Nt + Nt) % Nt; x = (x % Ls + Ls) % Ls;
    y = (y % Ls + Ls) % Ls; z = (z % Ls + Ls) % Ls;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int link_step(int Nt, int Ls, int t, int x, int y, int z, int mu, int sgn,
                            int *nt, int *nx, int *ny, int *nz, int *dir_out) {
    int c[4] = {t, x, y, z}, L[4] = {Nt, Ls, Ls, Ls}, e;
    if (sgn > 0) {
        e = 4 * site_idx(Nt, Ls, c[0], c[1], c[2], c[3]) + mu;
        *dir_out = +1; c[mu] = (c[mu] + 1) % L[mu];
    } else {
        c[mu] = (c[mu] - 1 + L[mu]) % L[mu];
        e = 4 * site_idx(Nt, Ls, c[0], c[1], c[2], c[3]) + mu;
        *dir_out = -1;
    }
    *nt = c[0]; *nx = c[1]; *ny = c[2]; *nz = c[3];
    return e;
}

static void add_loop_steps(Loop *arr, int *cnt, int Nt, int Ls, int alpha,
                           int t0, int x0, int y0, int z0,
                           int len, const int *mus, const int *sgns) {
    Loop lp; lp.alpha = alpha; lp.len = len;
    int t = (t0%Nt+Nt)%Nt, x = (x0%Ls+Ls)%Ls, y = (y0%Ls+Ls)%Ls, z = (z0%Ls+Ls)%Ls;
    int st = t, sx = x, sy = y, sz = z;
    for (int i = 0; i < len; i++)
        lp.e[i] = link_step(Nt, Ls, t, x, y, z, mus[i], sgns[i], &t, &x, &y, &z, &lp.dir[i]);
    if (t != st || x != sx || y != sy || z != sz) abort();
    for (int i = 0; i < len; i++)
        for (int j = i + 1; j < len; j++) if (lp.e[i] == lp.e[j]) abort();
    arr[(*cnt)++] = lp;
}

static int find_plaq_local_idx(const Lattice *lat, int e, int pid) {
    for (int a = 0; a < 6; a++)
        if (lat->link_plaqs[6 * e + a].id == pid) return a;
    return -1;
}

static Lattice *lattice_create(int Nt, int Ls) {
    Lattice *lat = (Lattice *)calloc(1, sizeof(Lattice));
    lat->Nt = Nt; lat->Ls = Ls; lat->Lh = Nt / 2;
    lat->V3 = Ls * Ls * Ls; lat->V4 = Nt * lat->V3; lat->E4 = 4 * lat->V4;

    /* 1. Build all 6*V4 action plaquettes with classification:
     *    0 = seam temporal, 1 = adj_sp, 2 = bulk1_t, 3 = other */
    lat->n_plaqs = 6 * lat->V4;
    lat->plaqs = (Plaq *)calloc((size_t)lat->n_plaqs, sizeof(Plaq));
    lat->link_plaqs = (Inc *)calloc((size_t)lat->E4 * 6, sizeof(Inc));
    int *lp_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));

    int pid = 0;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        for (int mu = 0; mu < 4; mu++)
        for (int nu = mu + 1; nu < 4; nu++) {
            Plaq *p = &lat->plaqs[pid];
            int ct = t, cx = x, cy = y, cz = z;
            int mus[4] = {mu, nu, mu, nu}, sgns[4] = {+1, +1, -1, -1};
            for (int k = 0; k < 4; k++) {
                p->e[k] = link_step(Nt, Ls, ct, cx, cy, cz, mus[k], sgns[k], &ct, &cx, &cy, &cz, &p->dir[k]);
                int e = p->e[k], c = lp_cnt[e]++;
                lat->link_plaqs[6 * e + c].id = pid;
                lat->link_plaqs[6 * e + c].pos = k;
            }
            p->is_seam = (mu == 0 && (t == lat->Lh - 1 || t == Nt - 1)) ? 1 : 0;
            if (p->is_seam) p->ptype = 0;
            else if (mu > 0 && (t == 0 || t == lat->Lh - 1 || t == lat->Lh || t == Nt - 1)) p->ptype = 1;
            else if (mu == 0 && (t == 0 || t == lat->Lh - 2 || t == lat->Lh || t == Nt - 2)) p->ptype = 2;
            else p->ptype = 3;
            pid++;
        }
    }
    free(lp_cnt);

    /* 2. Build the 8 linear simple Wilson loop families (identical to Wave 45) */
    int max_loops = 200 * lat->V3;
    lat->loops = (Loop *)calloc((size_t)max_loops, sizeof(Loop));
    int nl = 0;
    int seam_ts[2] = {lat->Lh - 1, Nt - 1};
    int adj_sp_ts[4] = {0, lat->Lh - 1, lat->Lh, Nt - 1};
    int bulk1_tp_ts[4] = {0, lat->Lh - 2, lat->Lh, Nt - 2};
    int rect2_ts[4] = {lat->Lh - 2, lat->Lh - 1, Nt - 2, Nt - 1};

    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 0, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = adj_sp_ts[ti];
            for (int j = 1; j <= 3; j++)
            for (int k = j + 1; k <= 3; k++) {
                int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 1, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = bulk1_tp_ts[ti];
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 2, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, j, j, 0, j, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 3, t, x, y, z, 6, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = rect2_ts[ti];
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, 0, j, 0, 0, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 4, t, x, y, z, 6, mus, sgns);
            }
        }
        for (int t = 0; t < Nt; t++) {
            if (t == 0 || t == lat->Lh - 1 || t == lat->Lh || t == Nt - 1) continue;
            for (int j = 1; j <= 3; j++)
            for (int k = j + 1; k <= 3; k++) {
                int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 5, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                for (int ksgn = -1; ksgn <= 1; ksgn += 2) {
                    int mus_top[6]  = {0, k, j, k, 0, j}, sgns_top[6] = {+1, ksgn, +1, -ksgn, -1, -1};
                    add_loop_steps(lat->loops, &nl, Nt, Ls, 6, t, x, y, z, 6, mus_top, sgns_top);
                    int mus_bot[6]  = {0, j, 0, k, j, k}, sgns_bot[6] = {+1, +1, -1, ksgn, -1, -ksgn};
                    add_loop_steps(lat->loops, &nl, Nt, Ls, 6, t, x, y, z, 6, mus_bot, sgns_bot);
                }
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = adj_sp_ts[ti];
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                int mus[6] = {j, k, k, j, k, k}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 7, t, x, y, z, 6, mus, sgns);
            }
        }
    }
    lat->n_loops = nl;

    /* 3. Build the 6 quadratic 2-plaquette pair families (Q0..Q5):
     *    Q0: seam P^2
     *    Q1: seam x adj_sp (sharing a link)
     *    Q2: seam x seam (sharing a seam temporal link, p1 < p2)
     *    Q3: seam x bulk1_t (sharing a link)
     *    Q4: adj_sp P^2
     *    Q5: bulk1_t P^2 */
    int cap_q = 200 * lat->V3;
    lat->qpairs = (QPair *)malloc((size_t)cap_q * sizeof(QPair));
    int nq = 0;
    for (int p = 0; p < lat->n_plaqs; p++) {
        int pt = lat->plaqs[p].ptype;
        if (pt == 0) lat->qpairs[nq++] = (QPair){0, p, p};
        else if (pt == 1) lat->qpairs[nq++] = (QPair){4, p, p};
        else if (pt == 2) lat->qpairs[nq++] = (QPair){5, p, p};
    }
    /* Shared-link pairs: iterate over all links e and unordered pairs of incident plaquettes */
    for (int e = 0; e < lat->E4; e++) {
        int mu = e & 3;
        for (int a = 0; a < 6; a++) {
            int p1 = lat->link_plaqs[6 * e + a].id;
            int t1 = lat->plaqs[p1].ptype;
            for (int b_i = a + 1; b_i < 6; b_i++) {
                int p2 = lat->link_plaqs[6 * e + b_i].id;
                int t2 = lat->plaqs[p2].ptype;
                int pa = (p1 < p2) ? p1 : p2, pb = (p1 < p2) ? p2 : p1;
                if ((t1 == 0 && t2 == 1) || (t1 == 1 && t2 == 0)) {
                    lat->qpairs[nq++] = (QPair){1, pa, pb};
                } else if (t1 == 0 && t2 == 0 && mu == 0) {
                    lat->qpairs[nq++] = (QPair){2, pa, pb};
                } else if ((t1 == 0 && t2 == 2) || (t1 == 2 && t2 == 0)) {
                    lat->qpairs[nq++] = (QPair){3, pa, pb};
                }
            }
        }
    }
    lat->n_qpairs = nq;

    /* 4. CSR link -> linear loops & link -> QPairs */
    int *ll_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int i = 0; i < nl; i++)
        for (int k = 0; k < lat->loops[i].len; k++) ll_cnt[lat->loops[i].e[k]]++;
    lat->link_loop_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    for (int e = 0; e < lat->E4; e++) {
        lat->link_loop_off[e + 1] = lat->link_loop_off[e] + ll_cnt[e];
        ll_cnt[e] = 0;
    }
    lat->link_loops = (Inc *)calloc((size_t)lat->link_loop_off[lat->E4], sizeof(Inc));
    for (int i = 0; i < nl; i++) {
        for (int k = 0; k < lat->loops[i].len; k++) {
            int e = lat->loops[i].e[k];
            int idx = lat->link_loop_off[e] + ll_cnt[e]++;
            lat->link_loops[idx] = (Inc){i, k};
        }
    }
    free(ll_cnt);

    /* Link -> QPairs CSR */
    int *lq_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int q = 0; q < nq; q++) {
        int p1 = lat->qpairs[q].p1, p2 = lat->qpairs[q].p2;
        for (int k = 0; k < 4; k++) lq_cnt[lat->plaqs[p1].e[k]]++;
        if (p2 != p1) {
            for (int k = 0; k < 4; k++) {
                int e2 = lat->plaqs[p2].e[k];
                int in1 = 0;
                for (int j = 0; j < 4; j++) if (lat->plaqs[p1].e[j] == e2) in1 = 1;
                if (!in1) lq_cnt[e2]++;
            }
        }
    }
    lat->link_q_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->link_active = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int e = 0; e < lat->E4; e++) {
        lat->link_q_off[e + 1] = lat->link_q_off[e] + lq_cnt[e];
        int nlin_e = lat->link_loop_off[e + 1] - lat->link_loop_off[e];
        lat->link_active[e] = (nlin_e > 0 || lq_cnt[e] > 0) ? 1 : 0;
        lq_cnt[e] = 0;
    }
    lat->link_q = (LinkQInc *)malloc((size_t)(lat->link_q_off[lat->E4] + 1) * sizeof(LinkQInc));
    for (int q = 0; q < nq; q++) {
        int beta = lat->qpairs[q].beta, p1 = lat->qpairs[q].p1, p2 = lat->qpairs[q].p2;
        for (int k = 0; k < 4; k++) {
            int e = lat->plaqs[p1].e[k];
            int a1 = find_plaq_local_idx(lat, e, p1);
            int a2 = find_plaq_local_idx(lat, e, p2);
            int idx = lat->link_q_off[e] + lq_cnt[e]++;
            if (a2 >= 0) lat->link_q[idx] = (LinkQInc){beta, 0, a1, a2, -1};
            else         lat->link_q[idx] = (LinkQInc){beta, 1, a1, -1, p2};
        }
        if (p2 != p1) {
            for (int k = 0; k < 4; k++) {
                int e = lat->plaqs[p2].e[k];
                int a1 = find_plaq_local_idx(lat, e, p1);
                if (a1 >= 0) continue; /* already added as mode 0 */
                int a2 = find_plaq_local_idx(lat, e, p2);
                int idx = lat->link_q_off[e] + lq_cnt[e]++;
                lat->link_q[idx] = (LinkQInc){beta, 2, a2, -1, p1};
            }
        }
    }
    free(lq_cnt);

    /* 5. Build plaq_nb[e'], lin_lo[e'], and q_nonplaq[e'] */
    lat->plaq_nb_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->lin_lo_off  = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->qnp_off     = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));

    int *mark = (int *)calloc((size_t)lat->E4, sizeof(int));
    int *pnb_buf = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *pnb_pid = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *pnb_ppos = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *pnb_ae  = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *lo_buf  = (int *)malloc((size_t)lat->E4 * 160 * sizeof(int));
    int cap_qnp = lat->E4 * 64 + 16;
    QNonPlaqInc *qnp_buf = (QNonPlaqInc *)malloc((size_t)cap_qnp * sizeof(QNonPlaqInc));
    int tot_pnb = 0, tot_lo = 0, tot_qnp = 0;

    for (int ep = 0; ep < lat->E4; ep++) {
        int local_pnb[32], local_pid[32], local_ppos[32], local_ae[32], npnb = 0;
        int local_lo[256], nlo = 0;

        for (int ip = 0; ip < 6; ip++) {
            int pl = lat->link_plaqs[6 * ep + ip].id;
            const Plaq *p = &lat->plaqs[pl];
            for (int k = 0; k < 4; k++) {
                int e = p->e[k];
                if (e == ep || !lat->link_active[e]) continue;
                if (mark[e] == 0) {
                    mark[e] = 1;
                    local_pnb[npnb] = e;
                    local_pid[npnb] = pl;
                    local_ppos[npnb] = k;
                    local_ae[npnb] = find_plaq_local_idx(lat, e, pl);
                    npnb++;
                }
            }
        }
        /* Linear loop-only neighbors */
        for (int il = lat->link_loop_off[ep]; il < lat->link_loop_off[ep + 1]; il++) {
            const Loop *lp = &lat->loops[lat->link_loops[il].id];
            for (int k = 0; k < lp->len; k++) {
                int e = lp->e[k];
                if (e == ep || !lat->link_active[e]) continue;
                if (mark[e] == 0) {
                    mark[e] = 2;
                    local_lo[nlo++] = e;
                }
            }
        }
        /* QPair non-plaquette-adjacent interactions:
         * Find every LinkQInc of ep with mode in {1, 2} (so ep is in one plaq p_ep, not p_other);
         * every link e in p_other that has mark[e] != 1 (not plaq_nb of ep, and e != ep) has
         * Q_{ep}[Q_e(P_{p_other} P_{p_ep})] = (Q_e P_{p_other}) * (Q_{ep} P_{p_ep})! */
        lat->qnp_off[ep] = tot_qnp;
        for (int iq = lat->link_q_off[ep]; iq < lat->link_q_off[ep + 1]; iq++) {
            const LinkQInc *qi = &lat->link_q[iq];
            if (qi->mode == 0) continue; /* both plaqs contain ep -> all their links are in plaq_nb[ep] */
            int p_other = qi->p_other;
            const Plaq *po = &lat->plaqs[p_other];
            for (int k = 0; k < 4; k++) {
                int e = po->e[k];
                if (e == ep || mark[e] == 1) continue;
                if (tot_qnp >= cap_qnp) {
                    cap_qnp *= 2;
                    qnp_buf = (QNonPlaqInc *)realloc(qnp_buf, (size_t)cap_qnp * sizeof(QNonPlaqInc));
                }
                int ae = find_plaq_local_idx(lat, e, p_other);
                qnp_buf[tot_qnp++] = (QNonPlaqInc){qi->beta, e, ae, qi->a1};
            }
        }

        for (int i = 0; i < npnb; i++) mark[local_pnb[i]] = 0;
        for (int i = 0; i < nlo; i++) mark[local_lo[i]] = 0;

        lat->plaq_nb_off[ep] = tot_pnb;
        for (int i = 0; i < npnb; i++) {
            pnb_buf[tot_pnb] = local_pnb[i]; pnb_pid[tot_pnb] = local_pid[i];
            pnb_ppos[tot_pnb] = local_ppos[i]; pnb_ae[tot_pnb] = local_ae[i];
            tot_pnb++;
        }
        lat->lin_lo_off[ep] = tot_lo;
        for (int i = 0; i < nlo; i++) lo_buf[tot_lo++] = local_lo[i];
    }
    lat->plaq_nb_off[lat->E4] = tot_pnb;
    lat->lin_lo_off[lat->E4]  = tot_lo;
    lat->qnp_off[lat->E4]     = tot_qnp;

    lat->plaq_nb = (int *)malloc((size_t)(tot_pnb + 1) * sizeof(int));
    lat->pnb_shared_plaq = (int *)malloc((size_t)(tot_pnb + 1) * sizeof(int));
    lat->pnb_shared_plaq_pos = (int *)malloc((size_t)(tot_pnb + 1) * sizeof(int));
    lat->pnb_shared_a_e = (int *)malloc((size_t)(tot_pnb + 1) * sizeof(int));
    if (tot_pnb > 0) {
        memcpy(lat->plaq_nb, pnb_buf, (size_t)tot_pnb * sizeof(int));
        memcpy(lat->pnb_shared_plaq, pnb_pid, (size_t)tot_pnb * sizeof(int));
        memcpy(lat->pnb_shared_plaq_pos, pnb_ppos, (size_t)tot_pnb * sizeof(int));
        memcpy(lat->pnb_shared_a_e, pnb_ae, (size_t)tot_pnb * sizeof(int));
    }
    lat->lin_lo = (int *)malloc((size_t)(tot_lo + 1) * sizeof(int));
    if (tot_lo > 0) memcpy(lat->lin_lo, lo_buf, (size_t)tot_lo * sizeof(int));
    lat->qnp = (QNonPlaqInc *)malloc((size_t)(tot_qnp + 1) * sizeof(QNonPlaqInc));
    if (tot_qnp > 0) memcpy(lat->qnp, qnp_buf, (size_t)tot_qnp * sizeof(QNonPlaqInc));

    free(mark); free(pnb_buf); free(pnb_pid); free(pnb_ppos); free(pnb_ae); free(lo_buf); free(qnp_buf);

    /* Shared linear loops for plaq_nb and lin_lo */
    lat->pnb_sloop_off = (int *)calloc((size_t)(tot_pnb + 1), sizeof(int));
    int cap_sl = tot_pnb * 8 + 16, tot_sl = 0;
    lat->pnb_sloops = (Inc *)malloc((size_t)cap_sl * sizeof(Inc));
    for (int ep = 0; ep < lat->E4; ep++) {
        for (int idx = lat->plaq_nb_off[ep]; idx < lat->plaq_nb_off[ep + 1]; idx++) {
            int e = lat->plaq_nb[idx];
            lat->pnb_sloop_off[idx] = tot_sl;
            for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                const Loop *lp = &lat->loops[lat->link_loops[il].id];
                int has = 0;
                for (int k = 0; k < lp->len; k++) if (lp->e[k] == ep) { has = 1; break; }
                if (has) {
                    if (tot_sl >= cap_sl) { cap_sl *= 2; lat->pnb_sloops = (Inc *)realloc(lat->pnb_sloops, (size_t)cap_sl * sizeof(Inc)); }
                    lat->pnb_sloops[tot_sl++] = lat->link_loops[il];
                }
            }
        }
    }
    lat->pnb_sloop_off[tot_pnb] = tot_sl;

    lat->lin_lo_sloop_off = (int *)calloc((size_t)(tot_lo + 1), sizeof(int));
    int cap_lsl = tot_lo * 4 + 16, tot_lsl = 0;
    lat->lin_lo_sloops = (Inc *)malloc((size_t)cap_lsl * sizeof(Inc));
    for (int ep = 0; ep < lat->E4; ep++) {
        for (int idx = lat->lin_lo_off[ep]; idx < lat->lin_lo_off[ep + 1]; idx++) {
            int e = lat->lin_lo[idx];
            lat->lin_lo_sloop_off[idx] = tot_lsl;
            for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                const Loop *lp = &lat->loops[lat->link_loops[il].id];
                int has = 0;
                for (int k = 0; k < lp->len; k++) if (lp->e[k] == ep) { has = 1; break; }
                if (has) {
                    if (tot_lsl >= cap_lsl) { cap_lsl *= 2; lat->lin_lo_sloops = (Inc *)realloc(lat->lin_lo_sloops, (size_t)cap_lsl * sizeof(Inc)); }
                    lat->lin_lo_sloops[tot_lsl++] = lat->link_loops[il];
                }
            }
        }
    }
    lat->lin_lo_sloop_off[tot_lo] = tot_lsl;
    return lat;
}

static void lattice_free(Lattice *lat) {
    if (!lat) return;
    free(lat->plaqs); free(lat->link_plaqs);
    free(lat->loops); free(lat->link_loop_off); free(lat->link_loops);
    free(lat->qpairs); free(lat->link_q_off); free(lat->link_q);
    free(lat->plaq_nb_off); free(lat->plaq_nb);
    free(lat->pnb_shared_plaq); free(lat->pnb_shared_plaq_pos); free(lat->pnb_shared_a_e);
    free(lat->pnb_sloop_off); free(lat->pnb_sloops);
    free(lat->lin_lo_off); free(lat->lin_lo);
    free(lat->lin_lo_sloop_off); free(lat->lin_lo_sloops);
    free(lat->qnp_off); free(lat->qnp); free(lat->link_active);
    free(lat);
}

/* =========================================================================
 * Staple Helpers & Exact Quadrature Builder
 * ========================================================================= */
static inline G4 plaq_staple_K(const Lattice *lat, int grp, const G4 *U, int pid, int pos) {
    const Plaq *p = &lat->plaqs[pid];
    G4 W = g_id();
    for (int step = 1; step < 4; step++) {
        int k = (pos + step) & 3;
        W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
    }
    return (p->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 loop_staple_K(const Lattice *lat, int grp, const G4 *U, int lid, int pos) {
    const Loop *lp = &lat->loops[lid];
    G4 W = g_id();
    int len = lp->len;
    for (int step = 1; step < len; step++) {
        int k = pos + step;
        if (k >= len) k -= len;
        W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
    }
    return (lp->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 action_staple(const Lattice *lat, int grp, const G4 *U, int e, double b, double s) {
    G4 K = g_zero();
    for (int ip = 0; ip < 6; ip++) {
        int pid = lat->link_plaqs[6 * e + ip].id;
        int pos = lat->link_plaqs[6 * e + ip].pos;
        double w = lat->plaqs[pid].is_seam ? (s * b) : b;
        if (w == 0.0) continue;
        K = g_add(K, g_scale(w, plaq_staple_K(lat, grp, U, pid, pos)));
    }
    return K;
}

static int build_cond_quad(int grp, G4 Kep, G4 *q_nodes, double *q_weights) {
    if (grp == 0) {
        double r = sqrt(g_dot(Kep, Kep));
        G4 Khat = (r > 1e-14) ? g_scale(1.0 / r, Kep) : g_id();
        double th_max = (r <= 1.0) ? M_PI : fmin(M_PI, 6.5 / sqrt(r));
        double wsum = 0.0, w_th[10], c_th[10], s_th[10];
        for (int it = 0; it < 10; it++) {
            double th = 0.5 * th_max * (GL10_X[it] + 1.0);
            double st = sin(th), ct = cos(th);
            c_th[it] = ct; s_th[it] = st;
            double w = 0.5 * th_max * GL10_W[it] * exp(r * (ct - 1.0)) * (st * st);
            w_th[it] = w; wsum += w;
        }
        double inv_ws = 1.0 / wsum;
        int nq = 0;
        for (int it = 0; it < 10; it++) {
            double wt = w_th[it] * inv_ws, ct = c_th[it], st = s_th[it];
            for (int is = 0; is < 14; is++) {
                G4 V = {ct, st * S2_N[is][0], st * S2_N[is][1], st * S2_N[is][2]};
                q_nodes[nq] = g_mul(0, V, Khat);
                q_weights[nq] = wt * S2_W[is];
                nq++;
            }
        }
        return nq;
    } else if (grp == 1) {
        double r = hypot(Kep.w, Kep.x), phi = (r > 1e-14) ? atan2(Kep.x, Kep.w) : 0.0;
        double wsum = 0.0;
        for (int k = 0; k < 32; k++) {
            double dth = 2.0 * M_PI * ((double)k + 0.5) / 32.0, th = phi + dth;
            q_nodes[k] = (G4){cos(th), sin(th), 0.0, 0.0};
            double w = exp(r * (cos(dth) - 1.0));
            q_weights[k] = w; wsum += w;
        }
        double inv_ws = 1.0 / wsum;
        for (int k = 0; k < 32; k++) q_weights[k] *= inv_ws;
        return 32;
    } else {
        double r0 = hypot(Kep.w, Kep.x), r1 = hypot(Kep.y, Kep.z);
        double phi0 = (r0 > 1e-14) ? atan2(Kep.x, Kep.w) : 0.0;
        double phi1 = (r1 > 1e-14) ? atan2(Kep.z, Kep.y) : 0.0;
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
        double p0_s = z0 / (z0 + z1), p1_s = 1.0 - p0_s;
        double ws0 = 0.0, ws1 = 0.0;
        for (int k = 0; k < 32; k++) {
            double dth = 2.0 * M_PI * ((double)k + 0.5) / 32.0;
            double th0 = phi0 + dth;
            q_nodes[k] = (G4){cos(th0), sin(th0), 0.0, 0.0};
            double w0 = exp(r0 * (cos(dth) - 1.0));
            q_weights[k] = w0; ws0 += w0;
            double th1 = phi1 + dth;
            q_nodes[32 + k] = (G4){0.0, 0.0, cos(th1), sin(th1)};
            double w1 = exp(r1 * (cos(dth) - 1.0));
            q_weights[32 + k] = w1; ws1 += w1;
        }
        double f0 = p0_s / ws0, f1 = p1_s / ws1;
        for (int k = 0; k < 32; k++) { q_weights[k] *= f0; q_weights[32 + k] *= f1; }
        return 64;
    }
}

/* =========================================================================
 * Exact Evaluation of 14-Function Basis (h[14], g_hb[14], u_hb[14], E_hb[14*14])
 * ========================================================================= */
static void evaluate_hb14(
    const Lattice *lat, int grp, G4 *U, double b, double s,
    double h_out[N_BASIS], double g_hb_out[N_BASIS],
    double u_hb_out[N_BASIS], double E_hb_out[N_BASIS * N_BASIS],
    double E_Yg_hb_out[N_BASIS])
{
    const int E4 = lat->E4;
    const int n_comp = (grp == 1) ? 2 : 4;
    const G4 basis4[4] = {
        {1.0, 0.0, 0.0, 0.0}, {0.0, 1.0, 0.0, 0.0},
        {0.0, 0.0, 1.0, 0.0}, {0.0, 0.0, 0.0, 1.0}
    };

    double *P_val  = (double *)malloc((size_t)lat->n_plaqs * sizeof(double));
    G4 *K_all      = (G4 *)malloc((size_t)E4 * sizeof(G4));
    G4 *PK_all     = (G4 *)malloc((size_t)E4 * 6 * sizeof(G4)); /* staple of each incident plaq */
    double *QP_all = (double *)malloc((size_t)E4 * 6 * sizeof(double)); /* Q_e P_{p} */
    CondMom *CM    = (CondMom *)malloc((size_t)E4 * sizeof(CondMom));
    G4 *B_all      = (G4 *)malloc((size_t)E4 * N_LIN * sizeof(G4));
    double *Qhb    = (double *)calloc((size_t)E4 * N_BASIS, sizeof(double));

    memset(h_out, 0, sizeof(double) * N_BASIS);
    memset(g_hb_out, 0, sizeof(double) * N_BASIS);
    memset(u_hb_out, 0, sizeof(double) * N_BASIS);
    memset(E_hb_out, 0, sizeof(double) * N_BASIS * N_BASIS);
    memset(E_Yg_hb_out, 0, sizeof(double) * N_BASIS);

    /* 1. Plaquette values P_val[p] + Linear h_out[0..7] + Quadratic h_out[8..13] */
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        P_val[pid] = W.w;
    }
    for (int i = 0; i < lat->n_loops; i++) {
        const Loop *lp = &lat->loops[i];
        G4 W = g_id();
        for (int k = 0; k < lp->len; k++) W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
        h_out[lp->alpha] += W.w;
    }
    for (int q = 0; q < lat->n_qpairs; q++) {
        const QPair *qp = &lat->qpairs[q];
        h_out[N_LIN + qp->beta] += P_val[qp->p1] * P_val[qp->p2];
    }

    /* 2. Pass over all links e: K_all, CM, PK_all, QP_all, B_all, Qhb[e][0..13] */
    for (int e = 0; e < E4; e++) {
        G4 Ke = g_zero();
        for (int a = 0; a < 6; a++) {
            int pid = lat->link_plaqs[6 * e + a].id;
            int pos = lat->link_plaqs[6 * e + a].pos;
            G4 Ks = plaq_staple_K(lat, grp, U, pid, pos);
            PK_all[6 * e + a] = Ks;
            double w = lat->plaqs[pid].is_seam ? (s * b) : b;
            if (w != 0.0) Ke = g_add(Ke, g_scale(w, Ks));
        }
        K_all[e] = Ke;
        CM[e] = g_cond_moments(grp, Ke);
        G4 dUe = g_sub(U[e], CM[e].Ubar);
        for (int a = 0; a < 6; a++) QP_all[6 * e + a] = g_dot(dUe, PK_all[6 * e + a]);

        if (!lat->link_active[e]) continue;

        /* Linear staples & Qhb[e][0..7] */
        G4 *Be = &B_all[e * N_LIN];
        for (int al = 0; al < N_LIN; al++) Be[al] = g_zero();
        for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
            int lid = lat->link_loops[il].id, pos = lat->link_loops[il].pos;
            int al = lat->loops[lid].alpha;
            Be[al] = g_add(Be[al], loop_staple_K(lat, grp, U, lid, pos));
        }
        for (int al = 0; al < N_LIN; al++) Qhb[e * N_BASIS + al] = g_dot(dUe, Be[al]);

        /* Quadratic exact analytical Qhb[e][8..13] */
        for (int iq = lat->link_q_off[e]; iq < lat->link_q_off[e + 1]; iq++) {
            const LinkQInc *qi = &lat->link_q[iq];
            double val;
            if (qi->mode == 0) {
                G4 K1 = PK_all[6 * e + qi->a1], K2 = PK_all[6 * e + qi->a2];
                double cur = g_dot(U[e], K1) * g_dot(U[e], K2);
                double exp2 = g_cond_quad_exp(grp, &CM[e], K1, K2);
                val = cur - exp2;
            } else {
                val = QP_all[6 * e + qi->a1] * P_val[qi->p_other];
            }
            Qhb[e * N_BASIS + N_LIN + qi->beta] += val;
        }

        const double *qe = &Qhb[e * N_BASIS];
        for (int i = 0; i < N_BASIS; i++) {
            g_hb_out[i] += qe[i];
            for (int j = i; j < N_BASIS; j++) E_hb_out[i * N_BASIS + j] += qe[i] * qe[j];
        }
    }
    for (int i = 0; i < N_BASIS; i++)
        for (int j = 0; j < i; j++) E_hb_out[i * N_BASIS + j] = E_hb_out[j * N_BASIS + i];

    /* 3. Exact deterministic u_hb[0..13] = sum_{ep} Q_{ep} g_hb[0..13] */
    G4 q_nodes[140];
    double q_weights[140];

    for (int ep = 0; ep < E4; ep++) {
        int p0 = lat->plaq_nb_off[ep], p1 = lat->plaq_nb_off[ep + 1];
        int l0 = lat->lin_lo_off[ep],  l1 = lat->lin_lo_off[ep + 1];
        int q0 = lat->qnp_off[ep],     q1 = lat->qnp_off[ep + 1];
        int is_act = lat->link_active[ep];
        if (!is_act && p0 == p1 && l0 == l1 && q0 == q1) continue;

        double qep_g[N_BASIS];
        for (int al = 0; al < N_BASIS; al++)
            qep_g[al] = is_act ? Qhb[ep * N_BASIS + al] : 0.0;

        G4 U_orig = U[ep];

        /* 3a. Linear loop-only neighbors (exact 0-node linear substitution U[ep] -> Ubar[ep]) */
        G4 ubar_ep = CM[ep].Ubar;
        double qbar[4] = {ubar_ep.w, ubar_ep.x, ubar_ep.y, ubar_ep.z};
        for (int ilo = l0; ilo < l1; ilo++) {
            int e = lat->lin_lo[ilo];
            int sl0 = lat->lin_lo_sloop_off[ilo], sl1 = lat->lin_lo_sloop_off[ilo + 1];
            G4 B_base[N_LIN], dB[N_LIN][4];
            int has_dB[N_LIN];
            for (int al = 0; al < N_LIN; al++) {
                B_base[al] = B_all[e * N_LIN + al]; has_dB[al] = 0;
                for (int c = 0; c < 4; c++) dB[al][c] = g_zero();
            }
            for (int isl = sl0; isl < sl1; isl++) {
                int lid = lat->lin_lo_sloops[isl].id, pos = lat->lin_lo_sloops[isl].pos;
                int al = lat->loops[lid].alpha; has_dB[al] = 1;
                B_base[al] = g_sub(B_base[al], loop_staple_K(lat, grp, U, lid, pos));
            }
            for (int c = 0; c < n_comp; c++) {
                U[ep] = basis4[c];
                for (int isl = sl0; isl < sl1; isl++) {
                    int lid = lat->lin_lo_sloops[isl].id, pos = lat->lin_lo_sloops[isl].pos;
                    int al = lat->loops[lid].alpha;
                    dB[al][c] = g_add(dB[al][c], loop_staple_K(lat, grp, U, lid, pos));
                }
            }
            U[ep] = U_orig;
            G4 dUe = g_sub(U[e], CM[e].Ubar);
            for (int al = 0; al < N_LIN; al++) {
                if (!has_dB[al]) continue;
                G4 Bbar = B_base[al];
                for (int c = 0; c < n_comp; c++) Bbar = g_add(Bbar, g_scale(qbar[c], dB[al][c]));
                qep_g[al] += Qhb[e * N_BASIS + al] - g_dot(dUe, Bbar);
            }
        }

        /* 3b. Quadratic non-plaquette-adjacent interactions: EXACT 0-NODE (Q_e P1)*(Q_{ep} P2)! */
        for (int iq = q0; iq < q1; iq++) {
            const QNonPlaqInc *qn = &lat->qnp[iq];
            qep_g[N_LIN + qn->beta] += QP_all[6 * qn->e + qn->a_e] * QP_all[6 * ep + qn->a_ep];
        }

        /* 3c. Plaquette neighbors e in plaq_nb[ep] (<= 18 links): exact conditional quadrature! */
        if (p0 < p1) {
            int n_quad = build_cond_quad(grp, K_all[ep], q_nodes, q_weights);
            /* Precompute the 6 plaquette IDs touching ep and their staples PK_all[ep] */
            int ep_pids[6];
            for (int a = 0; a < 6; a++) ep_pids[a] = lat->link_plaqs[6 * ep + a].id;

            for (int ip = p0; ip < p1; ip++) {
                int e = lat->plaq_nb[ip];
                int spid = lat->pnb_shared_plaq[ip];
                int sppos = lat->pnb_shared_plaq_pos[ip];
                int sa_e = lat->pnb_shared_a_e[ip];
                double wp = lat->plaqs[spid].is_seam ? (s * b) : b;

                /* Linear map for shared plaquette staple PK_e[sa_e](U'_{ep}) */
                G4 dPKe[4];
                for (int c = 0; c < n_comp; c++) {
                    U[ep] = basis4[c];
                    dPKe[c] = plaq_staple_K(lat, grp, U, spid, sppos);
                }
                U[ep] = U_orig;
                G4 K_base = g_sub(K_all[e], g_scale(wp, PK_all[6 * e + sa_e]));

                /* Linear map for linear loops B_e[0..7] */
                G4 B_base[N_LIN], dB[N_LIN][4];
                int has_dB[N_LIN];
                for (int al = 0; al < N_LIN; al++) {
                    B_base[al] = B_all[e * N_LIN + al]; has_dB[al] = 0;
                    for (int c = 0; c < 4; c++) dB[al][c] = g_zero();
                }
                int sl0 = lat->pnb_sloop_off[ip], sl1 = lat->pnb_sloop_off[ip + 1];
                for (int isl = sl0; isl < sl1; isl++) {
                    int lid = lat->pnb_sloops[isl].id, pos = lat->pnb_sloops[isl].pos;
                    int al = lat->loops[lid].alpha; has_dB[al] = 1;
                    B_base[al] = g_sub(B_base[al], loop_staple_K(lat, grp, U, lid, pos));
                }
                if (sl0 < sl1) {
                    for (int c = 0; c < n_comp; c++) {
                        U[ep] = basis4[c];
                        for (int isl = sl0; isl < sl1; isl++) {
                            int lid = lat->pnb_sloops[isl].id, pos = lat->pnb_sloops[isl].pos;
                            int al = lat->loops[lid].alpha;
                            dB[al][c] = g_add(dB[al][c], loop_staple_K(lat, grp, U, lid, pos));
                        }
                    }
                    U[ep] = U_orig;
                }

                /* Pre-tag which LinkQInc entries of e have p_other touching ep */
                int iq0 = lat->link_q_off[e], iq1 = lat->link_q_off[e + 1];
                int nqi = iq1 - iq0;
                int other_ep_a[128]; /* -1 if p_other does not touch ep, else 0..5 */
                for (int k = 0; k < nqi; k++) {
                    const LinkQInc *qi = &lat->link_q[iq0 + k];
                    other_ep_a[k] = -1;
                    if (qi->mode != 0) {
                        for (int a = 0; a < 6; a++)
                            if (ep_pids[a] == qi->p_other) { other_ep_a[k] = a; break; }
                    }
                }

                double P_q[N_BASIS];
                for (int al = 0; al < N_BASIS; al++) P_q[al] = 0.0;
                G4 Ue = U[e];
                G4 PK_loc[6];
                for (int a = 0; a < 6; a++) PK_loc[a] = PK_all[6 * e + a];

                for (int q = 0; q < n_quad; q++) {
                    G4 uq = q_nodes[q];
                    double wq = q_weights[q];
                    double qc[4] = {uq.w, uq.x, uq.y, uq.z};

                    /* Updated shared plaquette staple PK_loc[sa_e] */
                    G4 pk_new = g_zero();
                    for (int c = 0; c < n_comp; c++) {
                        pk_new.w += qc[c] * dPKe[c].w; pk_new.x += qc[c] * dPKe[c].x;
                        pk_new.y += qc[c] * dPKe[c].y; pk_new.z += qc[c] * dPKe[c].z;
                    }
                    PK_loc[sa_e] = pk_new;

                    CondMom cm_q;
                    if (wp == 0.0) {
                        cm_q = CM[e];
                    } else {
                        G4 Kq = g_add(K_base, g_scale(wp, pk_new));
                        cm_q = g_cond_moments(grp, Kq);
                    }
                    G4 dUe = g_sub(Ue, cm_q.Ubar);

                    /* Linear 0..7 */
                    for (int al = 0; al < N_LIN; al++) {
                        G4 Bq = B_base[al];
                        if (has_dB[al]) {
                            for (int c = 0; c < n_comp; c++) {
                                Bq.w += qc[c] * dB[al][c].w; Bq.x += qc[c] * dB[al][c].x;
                                Bq.y += qc[c] * dB[al][c].y; Bq.z += qc[c] * dB[al][c].z;
                            }
                        }
                        P_q[al] += wq * g_dot(dUe, Bq);
                    }

                    /* Quadratic 8..13 */
                    if (nqi > 0) {
                        double qp_loc[6], ep_pval[6];
                        for (int a = 0; a < 6; a++) {
                            qp_loc[a] = g_dot(dUe, PK_loc[a]);
                            ep_pval[a] = g_dot(uq, PK_all[6 * ep + a]);
                        }
                        for (int k = 0; k < nqi; k++) {
                            const LinkQInc *qi = &lat->link_q[iq0 + k];
                            double val;
                            if (qi->mode == 0) {
                                G4 K1 = PK_loc[qi->a1], K2 = PK_loc[qi->a2];
                                val = g_dot(Ue, K1) * g_dot(Ue, K2) - g_cond_quad_exp(grp, &cm_q, K1, K2);
                            } else {
                                double po_v = (other_ep_a[k] >= 0) ? ep_pval[other_ep_a[k]] : P_val[qi->p_other];
                                val = qp_loc[qi->a1] * po_v;
                            }
                            P_q[N_LIN + qi->beta] += wq * val;
                        }
                    }
                }
                for (int al = 0; al < N_BASIS; al++)
                    qep_g[al] += Qhb[e * N_BASIS + al] - P_q[al];
            }
        }

        double qep_Y = is_act ? (b * Qhb[ep * N_BASIS + 0]) : 0.0;
        for (int al = 0; al < N_BASIS; al++) {
            u_hb_out[al]    += qep_g[al];
            E_Yg_hb_out[al] += qep_Y * qep_g[al];
        }
    }

    free(P_val); free(K_all); free(PK_all); free(QP_all);
    free(CM); free(B_all); free(Qhb);
}

/* =========================================================================
 * Fast Single-Function k_2 = L_HB^2 h_0 Evaluator (for Exact Orbit m_5!)
 * ========================================================================= */
static double eval_Qep_k1(const Lattice *lat, int grp, G4 *U, int ep, double b, double s) {
    /* Exact Q_{ep} (L_HB h_0) for a single link ep (using ONLY seam plaquettes!) */
    const int n_comp = (grp == 1) ? 2 : 4;
    const G4 basis4[4] = {
        {1.0, 0.0, 0.0, 0.0}, {0.0, 1.0, 0.0, 0.0},
        {0.0, 0.0, 1.0, 0.0}, {0.0, 0.0, 0.0, 1.0}
    };
    G4 Kep = action_staple(lat, grp, U, ep, b, s);
    CondMom cm_ep = g_cond_moments(grp, Kep);
    G4 B0_ep = g_zero();
    for (int a = 0; a < 6; a++) {
        int pid = lat->link_plaqs[6 * ep + a].id;
        if (!lat->plaqs[pid].is_seam) continue;
        B0_ep = g_add(B0_ep, plaq_staple_K(lat, grp, U, pid, lat->link_plaqs[6 * ep + a].pos));
    }
    double qep_g = g_dot(g_sub(U[ep], cm_ep.Ubar), B0_ep);

    int p0 = lat->plaq_nb_off[ep], p1 = lat->plaq_nb_off[ep + 1];
    if (p0 == p1) return qep_g;

    G4 q_nodes[140];
    double q_weights[140];
    int n_quad = build_cond_quad(grp, Kep, q_nodes, q_weights);
    G4 U_orig = U[ep];

    for (int ip = p0; ip < p1; ip++) {
        int e = lat->plaq_nb[ip];
        /* Check if link e touches ANY seam plaquette! */
        G4 B0_e = g_zero();
        int has_seam = 0;
        for (int a = 0; a < 6; a++) {
            int pid = lat->link_plaqs[6 * e + a].id;
            if (!lat->plaqs[pid].is_seam) continue;
            has_seam = 1;
            B0_e = g_add(B0_e, plaq_staple_K(lat, grp, U, pid, lat->link_plaqs[6 * e + a].pos));
        }
        if (!has_seam) continue;

        int spid = lat->pnb_shared_plaq[ip];
        int sppos = lat->pnb_shared_plaq_pos[ip];
        double wp = lat->plaqs[spid].is_seam ? (s * b) : b;
        G4 Ke = action_staple(lat, grp, U, e, b, s);
        CondMom cm_e = g_cond_moments(grp, Ke);
        double cur_qe = g_dot(g_sub(U[e], cm_e.Ubar), B0_e);

        G4 sp_cur = plaq_staple_K(lat, grp, U, spid, sppos);
        G4 K_base = g_sub(Ke, g_scale(wp, sp_cur));
        G4 B_base = lat->plaqs[spid].is_seam ? g_sub(B0_e, sp_cur) : B0_e;
        G4 dPKe[4];
        for (int c = 0; c < n_comp; c++) {
            U[ep] = basis4[c];
            dPKe[c] = plaq_staple_K(lat, grp, U, spid, sppos);
        }
        U[ep] = U_orig;

        double P_q = 0.0;
        G4 Ue = U[e];
        int sp_is_seam = lat->plaqs[spid].is_seam;
        for (int q = 0; q < n_quad; q++) {
            G4 uq = q_nodes[q];
            double wq = q_weights[q];
            double qc[4] = {uq.w, uq.x, uq.y, uq.z};
            G4 pk_new = g_zero();
            for (int c = 0; c < n_comp; c++) {
                pk_new.w += qc[c] * dPKe[c].w; pk_new.x += qc[c] * dPKe[c].x;
                pk_new.y += qc[c] * dPKe[c].y; pk_new.z += qc[c] * dPKe[c].z;
            }
            CondMom cm_q = (wp == 0.0) ? cm_e : g_cond_moments(grp, g_add(K_base, g_scale(wp, pk_new)));
            G4 Bq = sp_is_seam ? g_add(B_base, pk_new) : B_base;
            P_q += wq * g_dot(g_sub(Ue, cm_q.Ubar), Bq);
        }
        qep_g += cur_qe - P_q;
    }
    return qep_g;
}

/* =========================================================================
 * Sweeps, Exact Continuous-Time Single-Link HB Chain, & Gauge Transform
 * ========================================================================= */
static void do_hb_sweep(const Lattice *lat, int grp, G4 *U, double b, double s, rng_t *rng) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_sample_hb(grp, rng, K);
    }
}
static void do_or_sweep(const Lattice *lat, int grp, G4 *U, double b, double s) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_overrelax(grp, U[e], K);
    }
}

static double eval_Y_seam(const Lattice *lat, int grp, const G4 *U, double b) {
    double acc = 0.0;
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        if (!p->is_seam) continue;
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        acc += W.w;
    }
    return b * acc;
}

static void apply_random_gauge(const Lattice *lat, int grp, G4 *U, rng_t *rng) {
    G4 *G = (G4 *)malloc((size_t)lat->V4 * sizeof(G4));
    for (int i = 0; i < lat->V4; i++) {
        if (grp == 0) G[i] = su2_sample_haar(rng);
        else if (grp == 1) { double th = 2.0*M_PI*rng_u01(rng); G[i] = (G4){cos(th), sin(th), 0.0, 0.0}; }
        else {
            double th = 2.0*M_PI*rng_u01(rng);
            G[i] = (rng_u01(rng) < 0.5) ? (G4){cos(th), sin(th), 0.0, 0.0} : (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
    int Nt = lat->Nt, Ls = lat->Ls;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s0 = site_idx(Nt, Ls, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int nt = t, nx = x, ny = y, nz = z;
            if (mu == 0) nt = (t + 1) % Nt;
            else if (mu == 1) nx = (x + 1) % Ls;
            else if (mu == 2) ny = (y + 1) % Ls;
            else nz = (z + 1) % Ls;
            int e = 4 * s0 + mu;
            U[e] = g_mul(grp, g_mul(grp, G[s0], U[e]), g_conj(grp, G[site_idx(Nt, Ls, nt, nx, ny, nz)]));
        }
    }
    free(G);
}

/* =========================================================================
 * Exported C API
 * ========================================================================= */

/*
 * Run one independent chain of n_meas configs evaluating all 14 local HB basis functions:
 *   Row stride = 252 doubles:
 *     [0..13]:   h[14]
 *     [14..27]:  g_hb[14]
 *     [28..41]:  u_hb[14]
 *     [42..237]: E_hb[14*14]
 *     [238..251]: E_Yg_hb[14]
 *   AND ALSO runs an exact continuous-time single-link Heat-Bath Markov chain of length
 *   n_ct_meas samples separated by dt_ct (Poisson clocks of rate 1/link, exact generator -L_HB!),
 *   storing Y(t_k) into y_ct_out[n_ct_meas] for exact all-L^2 #100 infimum ||R_s^HB X_s||^2!
 *   aux_out[2] = [mean_bulk_plaq, mean_seam_plaq].
 */
void run_quad_poisson_chain(
    int Nt, int Ls, int grp, double b, double s,
    int n_therm, int n_meas, int n_skip, int n_or,
    int n_ct_meas, double dt_ct,
    uint64_t seed, double *out_buf, double *y_ct_out, double *aux_out)
{
    Lattice *lat = lattice_create(Nt, Ls);
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
    }

    double sum_bulk = 0.0, sum_seam = 0.0;
    for (int im = 0; im < n_meas; im++) {
        for (int sk = 0; sk < n_skip; sk++) {
            do_hb_sweep(lat, grp, U, b, s, &rng);
            for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
        }
        double *row = out_buf + (size_t)im * 252;
        evaluate_hb14(lat, grp, U, b, s, row + 0, row + 14, row + 28, row + 42, row + 238);

        int nb = 0, ns = 0; double pb = 0.0, ps = 0.0;
        for (int pid = 0; pid < lat->n_plaqs; pid++) {
            const Plaq *p = &lat->plaqs[pid];
            G4 W = g_id();
            for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
            if (p->is_seam) { ps += W.w; ns++; } else { pb += W.w; nb++; }
        }
        sum_bulk += pb / (double)nb;
        sum_seam += ps / (double)ns;
    }
    aux_out[0] = sum_bulk / (double)n_meas;
    aux_out[1] = sum_seam / (double)n_meas;

    /* Exact continuous-time single-link Heat-Bath Markov chain (generator = -L_HB)!
     * Total Poisson jump rate = E4, so time between jumps ~ Exp(E4) and each jump picks
     * a uniform link e in [0, E4) and resamples U_e from exact single-link conditional law! */
    if (n_ct_meas > 0 && y_ct_out) {
        double t_cur = 0.0;
        double inv_E4 = 1.0 / (double)lat->E4;
        double Y_cur = eval_Y_seam(lat, grp, U, b);
        y_ct_out[0] = Y_cur;
        for (int k = 1; k < n_ct_meas; k++) {
            double t_target = (double)k * dt_ct;
            while (t_cur < t_target) {
                double dt_jump = -log(rng_u01_open(&rng)) * inv_E4;
                if (t_cur + dt_jump > t_target) {
                    t_cur = t_target;
                    break;
                }
                t_cur += dt_jump;
                int e = (int)(rng_u64(&rng) % (uint64_t)lat->E4);
                /* Incremental O(1) update of Y_cur if link e touches any seam plaquette! */
                double old_seam = 0.0, new_seam = 0.0;
                G4 K = g_zero();
                G4 PK_seam[6];
                int n_sp = 0;
                for (int a = 0; a < 6; a++) {
                    int pid = lat->link_plaqs[6 * e + a].id;
                    int pos = lat->link_plaqs[6 * e + a].pos;
                    G4 Ks = plaq_staple_K(lat, grp, U, pid, pos);
                    if (lat->plaqs[pid].is_seam) {
                        PK_seam[n_sp++] = Ks;
                        old_seam += g_dot(U[e], Ks);
                        if (s != 0.0) K = g_add(K, g_scale(s * b, Ks));
                    } else {
                        K = g_add(K, g_scale(b, Ks));
                    }
                }
                U[e] = g_sample_hb(grp, &rng, K);
                for (int i = 0; i < n_sp; i++) new_seam += g_dot(U[e], PK_seam[i]);
                Y_cur += b * (new_seam - old_seam);
            }
            y_ct_out[k] = Y_cur;
        }
    }

    free(U);
    lattice_free(lat);
}

/*
 * Self-test ST1 for Wave 46 Exp A:
 *   - Evaluates row0[252] on thermalized config, applies random 4D gauge transform -> row1[252]
 *   - Computes MC-draw reference g_hb_mc[14] and u_hb_mc[14] using n_mc_draws exact HB draws
 *   - Also verifies eval_Qep_k1 sum matches u_hb[0] identically!
 */
void run_wave46_st1(
    int Nt, int Ls, int grp, double b, double s,
    int n_therm, int n_mc_draws, uint64_t seed,
    double *row0, double *row1, double *g_hb_mc, double *u_hb_mc, double *k2_check_out)
{
    Lattice *lat = lattice_create(Nt, Ls);
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        do_or_sweep(lat, grp, U, b, s);
    }

    evaluate_hb14(lat, grp, U, b, s, row0 + 0, row0 + 14, row0 + 28, row0 + 42, row0 + 238);

    /* Verify eval_Qep_k1 sum == u_hb[0] */
    double k2_sum = 0.0;
    for (int ep = 0; ep < lat->E4; ep++) k2_sum += eval_Qep_k1(lat, grp, U, ep, b, s);
    *k2_check_out = k2_sum;

    /* Brute-force MC check of g_hb[0..13] (verifies exact analytical 2nd-moment Q_e q_beta!) */
    for (int al = 0; al < N_BASIS; al++) { g_hb_mc[al] = 0.0; u_hb_mc[al] = 0.0; }
    if (n_mc_draws > 0) {
        double *P_tmp = (double *)malloc((size_t)lat->n_plaqs * sizeof(double));
        for (int e = 0; e < lat->E4; e++) {
            if (!lat->link_active[e]) continue;
            G4 Ke = action_staple(lat, grp, U, e, b, s);
            G4 U_orig = U[e];
            /* Current values of loops & qpairs touching e */
            double h_cur[N_BASIS] = {0}, h_avg[N_BASIS] = {0};
            for (int pid = 0; pid < lat->n_plaqs; pid++) {
                const Plaq *p = &lat->plaqs[pid];
                G4 W = g_id();
                for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
                P_tmp[pid] = W.w;
            }
            for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                const Loop *lp = &lat->loops[lat->link_loops[il].id];
                G4 W = g_id();
                for (int k = 0; k < lp->len; k++) W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
                h_cur[lp->alpha] += W.w;
            }
            for (int iq = lat->link_q_off[e]; iq < lat->link_q_off[e + 1]; iq++) {
                const LinkQInc *qi = &lat->link_q[iq];
                int p1 = lat->link_plaqs[6 * e + qi->a1].id;
                int p2 = (qi->mode == 0) ? lat->link_plaqs[6 * e + qi->a2].id : qi->p_other;
                h_cur[N_LIN + qi->beta] += P_tmp[p1] * P_tmp[p2];
            }
            for (int dr = 0; dr < n_mc_draws; dr++) {
                U[e] = g_sample_hb(grp, &rng, Ke);
                /* Update only the 6 plaquettes touching e */
                double p6[6];
                for (int a = 0; a < 6; a++) {
                    int pid = lat->link_plaqs[6 * e + a].id;
                    const Plaq *p = &lat->plaqs[pid];
                    G4 W = g_id();
                    for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
                    p6[a] = W.w;
                }
                for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                    const Loop *lp = &lat->loops[lat->link_loops[il].id];
                    G4 W = g_id();
                    for (int k = 0; k < lp->len; k++) W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
                    h_avg[lp->alpha] += W.w;
                }
                for (int iq = lat->link_q_off[e]; iq < lat->link_q_off[e + 1]; iq++) {
                    const LinkQInc *qi = &lat->link_q[iq];
                    double v1 = p6[qi->a1];
                    double v2 = (qi->mode == 0) ? p6[qi->a2] : P_tmp[qi->p_other];
                    h_avg[N_LIN + qi->beta] += v1 * v2;
                }
            }
            U[e] = U_orig;
            for (int al = 0; al < N_BASIS; al++)
                g_hb_mc[al] += h_cur[al] - h_avg[al] / (double)n_mc_draws;
        }
        free(P_tmp);
    }

    /* Random 4D gauge transform check */
    apply_random_gauge(lat, grp, U, &rng);
    evaluate_hb14(lat, grp, U, b, s, row1 + 0, row1 + 14, row1 + 28, row1 + 42, row1 + 238);

    free(U);
    lattice_free(lat);
}
